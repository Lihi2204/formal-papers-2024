module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori Karagulyan, "On the best constants
   in Khintchine type inequalities for martingales", arXiv:2401.16153,
   https://arxiv.org/abs/2401.16153, DOI: https://doi.org/10.1090/proc/17420. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16153.Defs
public import Papers.arxiv_2401_16153.CalculusLemmas
public import Papers.arxiv_2401_16153.HaarRademacher

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-!
# Theorem 2: The `m`-Rademacher Reduction and Haar/Rademacher Best Constants

This file proves the Rademacher `L^p` extremization lemma on `[0, 1)` (`lemma_L6_rademacher_le`,
`lemma_L6_rademacher_eq_iff`), defines `m`-Rademacher dyadic martingale-difference systems
(`DiscreteMDSystem.IsMRademacher`), implements Karagulyan's two-procedure downward reduction from
`m`-Rademacher to `(m - 1)`-Rademacher Haar systems (`procedure1_haar`, `procedure2_haar`,
`haar_mRademacher_step`), evaluates the ratio of any `1`-Rademacher Haar system, and deduces the
sharp Khintchine constant for all dyadic, Haar, and Rademacher MD-systems for `p ≥ 3`:

`A_{p,n}(dyadic) = A_{p,n}(Haar) = A_{p,n}(Rademacher) = ‖n^{-1/2} ∑_{k=1}^n r_k‖_p`.

All results rely only on standard Lean axioms.

References: Karagulyan, *On the best constants in Khintchine type inequalities for martingales*,
arXiv:2401.16153, Section 3 (Lemma `L6` and Proof of Theorem `T2`).
-/

namespace Papers.arxiv_2401_16153

universe u

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators

/-! ### Private Helpers on Dyadic Atoms, Step Functions, and Cube Moments -/

private lemma floor_div_eq_of_mem_dyadicAtom {t k j : ℕ} (htk : t ≤ k) {x : UnitIco}
    (hx : x ∈ dyadicAtom t j) :
    ⌊(2 : ℝ) ^ k * x.1⌋₊ / 2 ^ (k - t) = j := by
  have hx1 : x ∈ dyadicAtom k ⌊(2 : ℝ) ^ k * x.1⌋₊ := mem_dyadicAtom_iff_floor.mpr rfl
  have hx2 : x ∈ dyadicAtom t (⌊(2 : ℝ) ^ k * x.1⌋₊ / 2 ^ (k - t)) :=
    dyadicAtom_subset_ancestor htk _ hx1
  by_contra hne
  exact Set.disjoint_left.mp (dyadicAtom_disjoint hne) hx2 hx

private lemma nat_log_two_pow_add' {k j : ℕ} (hj : j < 2 ^ k) :
    Nat.log 2 (2 ^ k + j) = k := by
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)]
  exact ⟨Nat.le_add_right _ _, by rw [pow_succ]; omega⟩

private lemma haarMDSystem_isDyadic (n : ℕ) (a : ℕ → ℝ) :
    (haarMDSystem n a).filt.IsDyadic := by
  rw [haarMDSystem_filt]
  exact dyadicPartitionFiltration_isDyadic n

private lemma haarMDSystem_diff_on_left {n : ℕ} (a : ℕ → ℝ) (k : Fin n) {j : ℕ}
    (hj : j < 2 ^ k.1) {x : UnitIco} (hx : x ∈ dyadicAtom (k.1 + 1) (2 * j)) :
    (haarMDSystem n a).diff k x = a (2 ^ k.1 + j + 1) := by
  have hxj : x.1 ∈ dyadicIco k.1 j := by
    have hsub := dyadicAtom_succ_subset k.1 (2 * j) hx
    rw [show 2 * j / 2 = j by omega] at hsub
    exact mem_dyadicAtom.mp hsub
  rw [haarMDSystem_diff, Finset.sum_eq_single j]
  · rw [haarFun_eq_one_of_mem_left hj (mem_dyadicAtom.mp hx), mul_one]
  · intro l hl hne
    rw [haarFun_eq_zero_of_notMem (Finset.mem_range.mp hl)
        (Set.disjoint_left.mp (dyadicIco_disjoint hne.symm) hxj), mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot

private lemma haarMDSystem_diff_on_right {n : ℕ} (a : ℕ → ℝ) (k : Fin n) {j : ℕ}
    (hj : j < 2 ^ k.1) {x : UnitIco} (hx : x ∈ dyadicAtom (k.1 + 1) (2 * j + 1)) :
    (haarMDSystem n a).diff k x = -a (2 ^ k.1 + j + 1) := by
  have hxj : x.1 ∈ dyadicIco k.1 j := by
    have hsub := dyadicAtom_succ_subset k.1 (2 * j + 1) hx
    rw [show (2 * j + 1) / 2 = j by omega] at hsub
    exact mem_dyadicAtom.mp hsub
  rw [haarMDSystem_diff, Finset.sum_eq_single j]
  · rw [haarFun_eq_neg_one_of_mem_right hj (mem_dyadicAtom.mp hx), mul_neg_one]
  · intro l hl hne
    rw [haarFun_eq_zero_of_notMem (Finset.mem_range.mp hl)
        (Set.disjoint_left.mp (dyadicIco_disjoint hne.symm) hxj), mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot

private lemma abs_haarMDSystem_diff_on_atom {n : ℕ} (a : ℕ → ℝ) (k : Fin n) {j : ℕ}
    (hj : j < 2 ^ k.1) {x : UnitIco} (hx : x ∈ dyadicAtom k.1 j) :
    |(haarMDSystem n a).diff k x| = |a (2 ^ k.1 + j + 1)| := by
  rw [dyadicAtom_split k.1 j] at hx
  rcases hx with hx1 | hx2
  · rw [haarMDSystem_diff_on_left a k hj hx1]
  · rw [haarMDSystem_diff_on_right a k hj hx2, abs_neg]

private lemma abs_haarMDSystem_diff_eq_floor {n : ℕ} (a : ℕ → ℝ) (k : Fin n) (x : UnitIco) :
    |(haarMDSystem n a).diff k x| = |a (2 ^ k.1 + ⌊(2 : ℝ) ^ k.1 * x.1⌋₊ + 1)| :=
  abs_haarMDSystem_diff_on_atom a k (floor_two_pow_mul_lt k.1 x) (mem_dyadicAtom_iff_floor.mpr rfl)

private lemma haarMDSystem_diff_const_on_atom_of_lt {n : ℕ} (a : ℕ → ℝ) (k : Fin n)
    {t j : ℕ} (hkt : k.1 < t) (hj : j < 2 ^ t) :
    ∃ c : ℝ, ∀ x ∈ dyadicAtom t j, (haarMDSystem n a).diff k x = c := by
  have hlt : j / 2 ^ (t - (k.1 + 1)) < 2 ^ (k.1 + 1) := by
    have hpow : 2 ^ t = 2 ^ (k.1 + 1) * 2 ^ (t - (k.1 + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' hkt]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; omega
  have hmem : dyadicAtom (k.1 + 1) (j / 2 ^ (t - (k.1 + 1))) ∈
      (haarMDSystem n a).filt.atoms k.succ := by
    rw [haarMDSystem_filt, mem_dyadicPartitionFiltration_atoms]
    exact ⟨j / 2 ^ (t - (k.1 + 1)), hlt, rfl⟩
  rcases (haarMDSystem n a).const_on_atom k _ hmem with ⟨c, hc⟩
  exact ⟨c, fun x hx ↦ hc x (dyadicAtom_subset_ancestor hkt j hx)⟩

private lemma haarMDSystem_prefix_const_on_atom {n : ℕ} (a : ℕ → ℝ) {t j : ℕ}
    (hj : j < 2 ^ t) :
    ∃ ξ : ℝ, ∀ x ∈ dyadicAtom t j,
      ∑ k : Fin n with k.1 < t, (haarMDSystem n a).diff k x = ξ := by
  have hstep : ∀ s : Finset (Fin n), (∀ k ∈ s, k.1 < t) →
      ∃ ξ : ℝ, ∀ x ∈ dyadicAtom t j, ∑ k ∈ s, (haarMDSystem n a).diff k x = ξ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _; exact ⟨0, fun _ _ ↦ by simp⟩
    | cons k s hks ih =>
      intro hall
      rcases haarMDSystem_diff_const_on_atom_of_lt a k (hall k (Finset.mem_cons_self k s)) hj
        with ⟨c, hc⟩
      rcases ih (fun l hl ↦ hall l (Finset.mem_cons_of_mem hl)) with ⟨ξ, hξ⟩
      refine ⟨c + ξ, fun x hx ↦ ?_⟩
      rw [Finset.sum_cons, hc x hx, hξ x hx]
  exact hstep _ (fun k hk ↦ (Finset.mem_filter.mp hk).2)

private lemma measurable_and_bounded_of_const_on_dyadicAtom {n : ℕ} {f : UnitIco → ℝ}
    (hconst : ∀ l < 2 ^ n, ∃ c : ℝ, ∀ x ∈ dyadicAtom n l, f x = c) :
    Measurable f ∧ ∃ M : ℝ, ∀ x : UnitIco, ‖f x‖ ≤ M := by
  choose C hC using hconst
  let val (l : ℕ) : ℝ := if h : l < 2 ^ n then C l h else 0
  have hfeq : f = fun x ↦ ∑ l ∈ Finset.range (2 ^ n),
      (dyadicAtom n l).indicator (fun _ ↦ val l) x := by
    funext x
    set l₀ := ⌊(2 : ℝ) ^ n * x.1⌋₊
    have hl₀ : l₀ < 2 ^ n := floor_two_pow_mul_lt n x
    have hxl₀ : x ∈ dyadicAtom n l₀ := mem_dyadicAtom_iff_floor.mpr rfl
    rw [Finset.sum_eq_single l₀]
    · simp only [Set.indicator_of_mem hxl₀, val, hl₀, ↓reduceDIte]
      exact hC l₀ hl₀ x hxl₀
    · intro l _ hne
      rw [Set.indicator_of_notMem (Set.disjoint_left.mp (dyadicAtom_disjoint hne.symm) hxl₀)]
    · intro hnot; exact absurd (Finset.mem_range.mpr hl₀) hnot
  refine ⟨?_, ∑ l ∈ Finset.range (2 ^ n), |val l|, ?_⟩
  · rw [hfeq]
    exact Finset.measurable_sum _
      (fun l _ ↦ measurable_const.indicator (measurableSet_dyadicAtom n l))
  · intro x
    set l₀ := ⌊(2 : ℝ) ^ n * x.1⌋₊
    have hl₀ : l₀ < 2 ^ n := floor_two_pow_mul_lt n x
    have hxl₀ : x ∈ dyadicAtom n l₀ := mem_dyadicAtom_iff_floor.mpr rfl
    rw [Real.norm_eq_abs, hC l₀ hl₀ x hxl₀]
    have hval : |C l₀ hl₀| = |val l₀| := by simp [val, hl₀]
    rw [hval]
    exact Finset.single_le_sum (f := fun l ↦ |val l|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr hl₀)

private lemma memLp_of_const_on_dyadicAtom {n : ℕ} {ν : Measure UnitIco} [IsFiniteMeasure ν]
    {q : ℝ≥0∞} {f : UnitIco → ℝ}
    (hconst : ∀ l < 2 ^ n, ∃ c : ℝ, ∀ x ∈ dyadicAtom n l, f x = c) :
    MemLp f q ν := by
  obtain ⟨hm, M, hM⟩ := measurable_and_bounded_of_const_on_dyadicAtom hconst
  exact MemLp.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall hM)

private lemma integrable_of_const_on_dyadicAtom {n : ℕ} {ν : Measure UnitIco} [IsFiniteMeasure ν]
    {f : UnitIco → ℝ}
    (hconst : ∀ l < 2 ^ n, ∃ c : ℝ, ∀ x ∈ dyadicAtom n l, f x = c) :
    Integrable f ν :=
  (memLp_of_const_on_dyadicAtom (q := 1) hconst).integrable le_rfl

private lemma haarMDSystem_comp_const_on_leaf {n : ℕ} (a : ℕ → ℝ)
    (Φ : (Fin n → ℝ) → ℝ) :
    ∀ l < 2 ^ n, ∃ c : ℝ, ∀ x ∈ dyadicAtom n l,
      Φ (fun k : Fin n ↦ (haarMDSystem n a).diff k x) = c := by
  intro l hl
  have hdiff : ∀ k : Fin n, ∃ c : ℝ, ∀ x ∈ dyadicAtom n l, (haarMDSystem n a).diff k x = c :=
    fun k ↦ haarMDSystem_diff_const_on_atom_of_lt a k k.2 hl
  choose c hc using hdiff
  refine ⟨Φ c, fun x hx ↦ ?_⟩
  congr 1; funext k; exact hc k x hx

private lemma integrable_abs_sumDiff_rpow (p : ℝ) (n : ℕ) (a : ℕ → ℝ) :
    Integrable (fun x : UnitIco ↦ |(haarMDSystem n a).sumDiff x| ^ p) unitIcoMeasure := by
  have hfun : (fun x : UnitIco ↦ |(haarMDSystem n a).sumDiff x| ^ p) =
      fun x : UnitIco ↦ |∑ k : Fin n, (haarMDSystem n a).diff k x| ^ p := by
    funext x; simp [DiscreteMDSystem.sumDiff_apply]
  rw [hfun]
  exact integrable_of_const_on_dyadicAtom
    (haarMDSystem_comp_const_on_leaf a (fun v ↦ |∑ k : Fin n, v k| ^ p))

private lemma eLpNorm_toReal_eq_integral_rpow {p : ℝ} (hp : 0 < p) {f : UnitIco → ℝ}
    (hsm : AEStronglyMeasurable f unitIcoMeasure)
    (hint : Integrable (fun x : UnitIco ↦ |f x| ^ p) unitIcoMeasure) :
    (eLpNorm f (ENNReal.ofReal p) unitIcoMeasure).toReal =
      (∫ x : UnitIco, |f x| ^ p ∂unitIcoMeasure) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hsm, ENNReal.toReal_ofReal hp.le]
  have hlint : ∫⁻ x : UnitIco, ‖f x‖ₑ ^ p ∂unitIcoMeasure =
      ENNReal.ofReal (∫ x : UnitIco, |f x| ^ p ∂unitIcoMeasure) := by
    have hfun : (fun x : UnitIco ↦ ‖f x‖ₑ ^ p) = fun x ↦ ENNReal.ofReal (|f x| ^ p) := by
      funext x
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    rw [hfun]
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (fun x ↦ Real.rpow_nonneg (abs_nonneg _) p))).symm
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg (fun x ↦ Real.rpow_nonneg (abs_nonneg _) p)) (one_div_nonneg.mpr hp.le),
    ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg (fun x ↦ Real.rpow_nonneg (abs_nonneg _) p)) _)]

private lemma haarMDSystem_lpNorm_eq_integral_rpow {p : ℝ} (hp : 0 < p) (n : ℕ) (a : ℕ → ℝ) :
    (haarMDSystem n a).lpNorm p =
      (∫ x : UnitIco, |(haarMDSystem n a).sumDiff x| ^ p ∂unitIcoMeasure) ^ (1 / p) := by
  rw [DiscreteMDSystem.lpNorm_def]
  exact eLpNorm_toReal_eq_integral_rpow hp
    (haarMDSystem n a).measurable_sumDiff.aestronglyMeasurable
    (integrable_abs_sumDiff_rpow p n a)

private lemma integral_eq_sum_dyadicAtom (t : ℕ) {f : UnitIco → ℝ}
    (hf : Integrable f unitIcoMeasure) :
    ∫ x : UnitIco, f x ∂unitIcoMeasure =
      ∑ j ∈ Finset.range (2 ^ t), ∫ x in dyadicAtom t j, f x ∂unitIcoMeasure := by
  rw [← setIntegral_univ, ← dyadicAtom_biUnion_eq_univ t]
  exact integral_biUnion_finset (Finset.range (2 ^ t)) (fun j _ ↦ measurableSet_dyadicAtom t j)
    (fun i _ j _ hne ↦ dyadicAtom_disjoint hne) (fun j _ ↦ hf.integrableOn)

private lemma eLpNorm_rademacher_shift_toReal {p : ℝ} (hp : 0 < p) (ξ : ℝ) {n : ℕ}
    (a : Fin n → ℝ) :
    (eLpNorm (fun x : UnitIco ↦ ξ + ∑ k : Fin n, a k * rademacherFun (k.1 + 1) x.1)
      (ENNReal.ofReal p) unitIcoMeasure).toReal =
      (rademacherCubeMomentPow p ξ a) ^ (1 / p) := by
  let f : UnitIco → ℝ := fun x ↦ ξ + ∑ k : Fin n, a k * rademacherFun (k.1 + 1) x.1
  have hf_meas : Measurable f :=
    measurable_const.add (Finset.measurable_sum _ (fun k _ ↦
      measurable_const.mul ((measurable_rademacherFun (k.1 + 1)).comp measurable_subtype_coe)))
  have hf_pow_meas : Measurable (fun x : UnitIco ↦ |f x| ^ p) :=
    (continuous_abs.rpow_const (fun _ ↦ Or.inr hp.le)).measurable.comp hf_meas
  have hbound : ∀ x : UnitIco, ‖|f x| ^ p‖ ≤ (|ξ| + ∑ k : Fin n, |a k|) ^ p := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
    calc |ξ + ∑ k : Fin n, a k * rademacherFun (k.1 + 1) x.1|
        ≤ |ξ| + |∑ k : Fin n, a k * rademacherFun (k.1 + 1) x.1| := abs_add_le _ _
      _ ≤ |ξ| + ∑ k : Fin n, |a k * rademacherFun (k.1 + 1) x.1| :=
          add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
      _ = |ξ| + ∑ k : Fin n, |a k| := by
          congr 1; refine Finset.sum_congr rfl (fun k _ ↦ ?_)
          rw [abs_mul, abs_rademacherFun_eq_one k.1 x.2, mul_one]
  have hint : Integrable (fun x : UnitIco ↦ |f x| ^ p) unitIcoMeasure :=
    Integrable.of_bound hf_pow_meas.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound)
  rw [eLpNorm_toReal_eq_integral_rpow hp hf_meas.aestronglyMeasurable hint]
  congr 1
  have havg := integral_rademacherFun_eq_cube_avg n
    (fun v : Fin n → ℝ ↦ |ξ + ∑ k : Fin n, a k * v k| ^ p)
  have hbool : ∀ b : Bool, (if b = true then (1 : ℝ) else -1) = boolSign b := by
    intro b; cases b <;> simp
  rw [rademacherCubeMomentPow_def]
  simpa [f, hbool] using havg

private lemma rademacherCubeMomentPow_nonneg (p ξ : ℝ) {n : ℕ} (a : Fin n → ℝ) :
    0 ≤ rademacherCubeMomentPow p ξ a := by
  rw [rademacherCubeMomentPow_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p))

private lemma rademacherUnitNorm_eq_cubeMomentPow {p : ℝ} (hp : 0 < p) (n : ℕ) :
    rademacherUnitNorm p n =
      (rademacherCubeMomentPow p 0 (fun _ : Fin n ↦ (Real.sqrt n)⁻¹)) ^ (1 / p) := by
  rw [rademacherUnitNorm_def]
  have hfun : (fun x : UnitIco ↦ (Real.sqrt n)⁻¹ * ∑ k : Fin n, rademacherFun (k.1 + 1) x.1) =
      fun x : UnitIco ↦ (0 : ℝ) + ∑ k : Fin n, (Real.sqrt n)⁻¹ * rademacherFun (k.1 + 1) x.1 := by
    funext x; rw [zero_add, Finset.mul_sum]
  rw [hfun]
  exact eLpNorm_rademacher_shift_toReal hp 0 (fun _ : Fin n ↦ (Real.sqrt n)⁻¹)

private lemma rademacherCubeMomentPow_zero_scale {p c : ℝ} (hc : 0 ≤ c) {n : ℕ} (a : Fin n → ℝ) :
    rademacherCubeMomentPow p 0 (fun k ↦ c * a k) =
      c ^ p * rademacherCubeMomentPow p 0 a := by
  simp only [rademacherCubeMomentPow_def, zero_add]
  have hsum : ∀ ε : Fin n → Bool,
      |∑ k : Fin n, (c * a k) * boolSign (ε k)| ^ p =
        c ^ p * |∑ k : Fin n, a k * boolSign (ε k)| ^ p := by
    intro ε
    have hmul : ∑ k : Fin n, (c * a k) * boolSign (ε k) =
        c * ∑ k : Fin n, a k * boolSign (ε k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ ↦ by ring)
    rw [hmul, abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
  simp_rw [hsum, ← Finset.mul_sum]
  ring

private lemma sum_bool_fin_succ {L : ℕ} (F : (Fin (L + 1) → Bool) → ℝ) :
    ∑ ε : Fin (L + 1) → Bool, F ε =
      (∑ ε' : Fin L → Bool, F (Fin.cases true ε')) +
        ∑ ε' : Fin L → Bool, F (Fin.cases false ε') := by
  let e : Bool × (Fin L → Bool) ≃ (Fin (L + 1) → Bool) :=
    { toFun := fun p ↦ Fin.cases p.1 p.2
      invFun := fun ε ↦ (ε 0, fun r ↦ ε r.succ)
      left_inv := fun ⟨b, ε'⟩ ↦ Prod.ext rfl (funext (fun _ ↦ rfl))
      right_inv := fun ε ↦ funext (fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k) }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- Key distributional identity: on any dyadic atom `dyadicAtom s i`, if the tail Haar differences
at levels `s, s + 1, ..., n - 1` have constant magnitudes `|v r|` on `dyadicAtom s i`, then the
integral of `φ (ξ + tail)` over `dyadicAtom s i` equals `2⁻ˢ` times the discrete-cube average of
`φ (ξ + ∑ r, v r * boolSign (ε r))`. -/
private lemma setIntegral_dyadicAtom_haar_tail_eq_cube :
    ∀ (L s n : ℕ) (hsn : s + L = n) (i : ℕ), i < 2 ^ s → ∀ (a : ℕ → ℝ) (v : Fin L → ℝ)
      (ξ : ℝ) (φ : ℝ → ℝ),
      (∀ (r : Fin L) (x : UnitIco), x ∈ dyadicAtom s i →
        |(haarMDSystem n a).diff ⟨s + r.1, by omega⟩ x| = |v r|) →
      ∫ x in dyadicAtom s i,
          φ (ξ + ∑ r : Fin L, (haarMDSystem n a).diff ⟨s + r.1, by omega⟩ x) ∂unitIcoMeasure =
        ((2 : ℝ) ^ s)⁻¹ *
          (((2 : ℝ) ^ L)⁻¹ * ∑ ε : Fin L → Bool, φ (ξ + ∑ r : Fin L, v r * boolSign (ε r))) := by
  intro L
  induction L with
  | zero =>
    intro s n _ i hi a v ξ φ _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, pow_zero, inv_one, one_mul,
      setIntegral_const, smul_eq_mul, Measure.real_def, unitIcoMeasure_dyadicAtom hi]
    rw [show (∑ _ε : Fin 0 → Bool, φ ξ) = φ ξ by simp,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow]
  | succ L ih =>
    intro s n hsn i hi a v ξ φ hmag
    have h1 : 2 * i < 2 ^ (s + 1) := by rw [pow_succ]; omega
    have h2 : 2 * i + 1 < 2 ^ (s + 1) := by rw [pow_succ]; omega
    have hsub1 : dyadicAtom (s + 1) (2 * i) ⊆ dyadicAtom s i := by
      simpa [show 2 * i / 2 = i by omega] using dyadicAtom_succ_subset s (2 * i)
    have hsub2 : dyadicAtom (s + 1) (2 * i + 1) ⊆ dyadicAtom s i := by
      simpa [show (2 * i + 1) / 2 = i by omega] using dyadicAtom_succ_subset s (2 * i + 1)
    let F : UnitIco → ℝ := fun x ↦
      φ (ξ + ∑ r : Fin (L + 1), (haarMDSystem n a).diff ⟨s + r.1, by omega⟩ x)
    have hF_int : Integrable F unitIcoMeasure :=
      integrable_of_const_on_dyadicAtom (haarMDSystem_comp_const_on_leaf a
        (fun w ↦ φ (ξ + ∑ r : Fin (L + 1), w ⟨s + r.1, by omega⟩)))
    have hsplit : ∫ x in dyadicAtom s i, F x ∂unitIcoMeasure =
        (∫ x in dyadicAtom (s + 1) (2 * i), F x ∂unitIcoMeasure) +
          ∫ x in dyadicAtom (s + 1) (2 * i + 1), F x ∂unitIcoMeasure := by
      rw [dyadicAtom_split s i, setIntegral_union (dyadicAtom_disjoint (by omega))
        (measurableSet_dyadicAtom _ _) hF_int.integrableOn hF_int.integrableOn]
    set c₀ := a (2 ^ s + i + 1)
    have hF_left : ∀ x ∈ dyadicAtom (s + 1) (2 * i), F x = φ ((ξ + c₀) +
        ∑ r' : Fin L, (haarMDSystem n a).diff ⟨(s + 1) + r'.1, by omega⟩ x) := fun x hx ↦ by
      dsimp only [F]; rw [Fin.sum_univ_succ,
        show (⟨s + (0 : Fin (L + 1)).1, by omega⟩ : Fin n) = ⟨s, by omega⟩ from Fin.ext rfl,
        haarMDSystem_diff_on_left a ⟨s, by omega⟩ hi hx, ← add_assoc]
      congr 2; exact Finset.sum_congr rfl fun r' _ ↦
        congrArg ((haarMDSystem n a).diff · x) (Fin.ext (by simp; omega))
    have hF_right : ∀ x ∈ dyadicAtom (s + 1) (2 * i + 1), F x = φ ((ξ - c₀) +
        ∑ r' : Fin L, (haarMDSystem n a).diff ⟨(s + 1) + r'.1, by omega⟩ x) := fun x hx ↦ by
      dsimp only [F]; rw [Fin.sum_univ_succ,
        show (⟨s + (0 : Fin (L + 1)).1, by omega⟩ : Fin n) = ⟨s, by omega⟩ from Fin.ext rfl,
        haarMDSystem_diff_on_right a ⟨s, by omega⟩ hi hx,
        show ξ + (-c₀ + ∑ r' : Fin L, (haarMDSystem n a).diff ⟨s + r'.succ.1, by omega⟩ x) =
          (ξ - c₀) + ∑ r' : Fin L, (haarMDSystem n a).diff ⟨s + r'.succ.1, by omega⟩ x by ring]
      congr 2; exact Finset.sum_congr rfl fun r' _ ↦
        congrArg ((haarMDSystem n a).diff · x) (Fin.ext (by simp; omega))
    have hmag_tail : ∀ (r' : Fin L) (x : UnitIco), x ∈ dyadicAtom s i →
        |(haarMDSystem n a).diff ⟨(s + 1) + r'.1, by omega⟩ x| = |v r'.succ| := fun r' x hx ↦ by
      simpa [show (s + 1) + r'.1 = s + r'.succ.1 by simp; omega] using hmag r'.succ x hx
    have hI_left := ih (s + 1) n (by omega) (2 * i) h1 a (fun r' ↦ v r'.succ) (ξ + c₀) φ
      (fun r' x hx ↦ hmag_tail r' x (hsub1 hx))
    have hI_right := ih (s + 1) n (by omega) (2 * i + 1) h2 a (fun r' ↦ v r'.succ) (ξ - c₀) φ
      (fun r' x hx ↦ hmag_tail r' x (hsub2 hx))
    rw [hsplit, setIntegral_congr_fun (measurableSet_dyadicAtom _ _) hF_left,
      setIntegral_congr_fun (measurableSet_dyadicAtom _ _) hF_right, hI_left, hI_right]
    have hc0_abs : |c₀| = |v 0| := by
      rcases dyadicAtom_nonempty hi with ⟨x₀, hx₀⟩
      simpa [c₀] using (abs_haarMDSystem_diff_on_atom a (⟨s, by omega⟩ : Fin n) hi hx₀).symm.trans
        (hmag 0 x₀ hx₀)
    have hsum_rhs : ∑ ε : Fin (L + 1) → Bool, φ (ξ + ∑ r : Fin (L + 1), v r * boolSign (ε r)) =
        (∑ ε' : Fin L → Bool, φ ((ξ + v 0) + ∑ r' : Fin L, v r'.succ * boolSign (ε' r'))) +
          ∑ ε' : Fin L → Bool, φ ((ξ - v 0) + ∑ r' : Fin L, v r'.succ * boolSign (ε' r')) := by
      rw [sum_bool_fin_succ]
      congr 1
      · refine Finset.sum_congr rfl fun ε' _ ↦ by rw [Fin.sum_univ_succ]; simp [add_assoc]
      · refine Finset.sum_congr rfl fun ε' _ ↦ ?_
        rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, boolSign_false, mul_neg_one,
          Fin.cases_succ]; congr 1; ring
    let S (u : ℝ) : ℝ := ∑ ε' : Fin L → Bool, φ (u + ∑ r' : Fin L, v r'.succ * boolSign (ε' r'))
    have hpair : S (ξ + c₀) + S (ξ - c₀) = S (ξ + v 0) + S (ξ - v 0) := by
      rcases abs_eq_abs.mp hc0_abs with h | h
      · rw [h]
      · rw [h, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
    rw [hsum_rhs]; change ((2 : ℝ) ^ (s + 1))⁻¹ * (((2 : ℝ) ^ L)⁻¹ * S (ξ + c₀)) +
      ((2 : ℝ) ^ (s + 1))⁻¹ * (((2 : ℝ) ^ L)⁻¹ * S (ξ - c₀)) =
      ((2 : ℝ) ^ s)⁻¹ * (((2 : ℝ) ^ (L + 1))⁻¹ * (S (ξ + v 0) + S (ξ - v 0)))
    rw [← hpair, pow_succ, pow_succ]; ring

private lemma setIntegral_dyadicAtom_haar_tail_rpow_eq_cube
    (L s n : ℕ) (hsn : s + L = n) (i : ℕ) (hi : i < 2 ^ s) (a : ℕ → ℝ) (v : Fin L → ℝ)
    (p ξ : ℝ)
    (hmag : ∀ (r : Fin L) (x : UnitIco), x ∈ dyadicAtom s i →
      |(haarMDSystem n a).diff ⟨s + r.1, by omega⟩ x| = |v r|) :
    ∫ x in dyadicAtom s i,
        |ξ + ∑ r : Fin L, (haarMDSystem n a).diff ⟨s + r.1, by omega⟩ x| ^ p ∂unitIcoMeasure =
      ((2 : ℝ) ^ s)⁻¹ * rademacherCubeMomentPow p ξ v := by
  rw [rademacherCubeMomentPow_def]
  exact setIntegral_dyadicAtom_haar_tail_eq_cube L s n hsn i hi a v ξ (fun u ↦ |u| ^ p) hmag

private lemma haarMDSystem_eCwwSquareFn_eq (n : ℕ) (a : ℕ → ℝ) (x : UnitIco) :
    (haarMDSystem n a).eCwwSquareFn x =
      ENNReal.ofReal (Real.sqrt (∑ k : Fin n, ((haarMDSystem n a).diff k x) ^ 2)) := by
  rw [DiscreteMDSystem.eCwwSquareFn_def, Real.sqrt_eq_rpow]
  have hterm : ∀ k : Fin n,
      ((haarMDSystem n a).eStepMax k x) ^ 2 =
        ENNReal.ofReal (((haarMDSystem n a).diff k x) ^ 2) := by
    intro k
    rw [(haarMDSystem n a).eStepMax_eq_abs_diff_of_dyadic (haarMDSystem_isDyadic n a) k x,
      sq, ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul_abs_self, sq]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (by norm_num)]

private lemma not_nontrivial_zero_length {X : Type u} [MeasurableSpace X] {μ : Measure X}
    (d : DiscreteMDSystem μ 0) : ¬ d.Nontrivial := by
  rw [DiscreteMDSystem.nontrivial_iff, DiscreteMDSystem.eSquareFnSup_def]
  have hfn : d.eCwwSquareFn = fun _ ↦ 0 := by
    funext x; rw [DiscreteMDSystem.eCwwSquareFn_def]; simp
  have h0 : essSup d.eCwwSquareFn μ = 0 := by
    rw [hfn]
    exact le_antisymm (essSup_le_of_ae_le _ (Filter.Eventually.of_forall (fun _ ↦ le_rfl))) zero_le
  rw [h0]; simp

private lemma essSup_le_of_const_on_pos_measure {f : UnitIco → ℝ≥0∞} {S : Set UnitIco} {c : ℝ≥0∞}
    (hpos : 0 < unitIcoMeasure S) (hconst : ∀ x ∈ S, f x = c) :
    c ≤ essSup f unitIcoMeasure := by
  refine le_of_forall_lt_imp_le_of_dense (fun b hb ↦ ?_)
  by_contra hlt
  push Not at hlt
  have hzero : unitIcoMeasure {x | ¬ f x ≤ essSup f unitIcoMeasure} = 0 :=
    ae_le_essSup (f := f) (μ := unitIcoMeasure)
  have hsub : S ⊆ {x | ¬ f x ≤ essSup f unitIcoMeasure} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, hconst x hx, not_le]
    exact lt_trans hlt hb
  exact hpos.not_ge (hzero ▸ measure_mono hsub)

public section

/-! ### 1. Lemma 3.3 (`L6`) on `[0, 1)` with Rademacher Functions -/

/-- Lemma 3.3 (`L6`) on `[0, 1)`: for `p > 3`, `ξ ∈ ℝ`, `r ≥ 0`, `n > 0`, and
`∑_{k=1}^n a_k^2 = r^2`, the `L^p` norm `‖ξ + ∑ a_k r_k‖_p` is bounded above by the equal-weight
case `a_k = r / √n`. -/
theorem lemma_L6_rademacher_le {p ξ r : ℝ} (hp : 3 < p) (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∑ k : Fin n, a k ^ 2 = r ^ 2) :
    (eLpNorm (fun x : UnitIco ↦ ξ + ∑ k : Fin n, a k * rademacherFun (k.1 + 1) x.1)
      (ENNReal.ofReal p) unitIcoMeasure).toReal ≤
    (eLpNorm (fun x : UnitIco ↦ ξ + ∑ k : Fin n, (r / Real.sqrt n) * rademacherFun (k.1 + 1) x.1)
      (ENNReal.ofReal p) unitIcoMeasure).toReal := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_rademacher_shift_toReal hp0 ξ a,
    eLpNorm_rademacher_shift_toReal hp0 ξ (fun _ : Fin n ↦ r / Real.sqrt n)]
  exact Real.rpow_le_rpow (rademacherCubeMomentPow_nonneg p ξ a)
    (lemma_L6_cube_le hp hr hn a ha) (one_div_nonneg.mpr hp0.le)

/-- Equality characterization in Lemma 3.3 (`L6`) on `[0, 1)`: for `p > 3`, `ξ ∈ ℝ`, `r ≥ 0`,
`n > 0`, and `∑_{k=1}^n a_k^2 = r^2`, the maximum of `‖ξ + ∑ a_k r_k‖_p` is attained iff
`|a_k| = r / √n` for every `k`. -/
theorem lemma_L6_rademacher_eq_iff {p ξ r : ℝ} (hp : 3 < p) (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∑ k : Fin n, a k ^ 2 = r ^ 2) :
    (eLpNorm (fun x : UnitIco ↦ ξ + ∑ k : Fin n, a k * rademacherFun (k.1 + 1) x.1)
      (ENNReal.ofReal p) unitIcoMeasure).toReal =
    (eLpNorm (fun x : UnitIco ↦ ξ + ∑ k : Fin n, (r / Real.sqrt n) * rademacherFun (k.1 + 1) x.1)
      (ENNReal.ofReal p) unitIcoMeasure).toReal ↔
      ∀ k : Fin n, |a k| = r / Real.sqrt n := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_rademacher_shift_toReal hp0 ξ a,
    eLpNorm_rademacher_shift_toReal hp0 ξ (fun _ : Fin n ↦ r / Real.sqrt n)]
  have hiff : (rademacherCubeMomentPow p ξ a) ^ (1 / p) =
      (rademacherCubeMomentPow p ξ (fun _ : Fin n ↦ r / Real.sqrt n)) ^ (1 / p) ↔
      rademacherCubeMomentPow p ξ a =
        rademacherCubeMomentPow p ξ (fun _ : Fin n ↦ r / Real.sqrt n) := by
    constructor
    · intro h
      have hpow := congrArg (fun z : ℝ ↦ z ^ p) h
      rwa [one_div, Real.rpow_inv_rpow (rademacherCubeMomentPow_nonneg p ξ a) hp0.ne',
        Real.rpow_inv_rpow (rademacherCubeMomentPow_nonneg p ξ _) hp0.ne'] at hpow
    · intro h; rw [h]
  exact hiff.trans (lemma_L6_cube_eq_iff hp hr hn a ha)

/-! ### 2. `m`-Rademacher Dyadic MD-Systems -/

/-- A discrete MD-system `d` of length `n` is `m`-Rademacher if its filtration is dyadic and on
every atom `V` at level `m - 1`, all tail differences `d_k` (`k ≥ m - 1`) have the same constant
absolute value on `V`. -/
def DiscreteMDSystem.IsMRademacher {X : Type u} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (d : DiscreteMDSystem μ n) (m : ℕ) : Prop :=
  d.filt.IsDyadic ∧ ∀ (hm : m - 1 ≤ n) (V : Set X),
    V ∈ d.filt.atoms ⟨m - 1, Nat.lt_succ_of_le hm⟩ →
    ∃ c : ℝ, ∀ k : Fin n, m - 1 ≤ k.1 → ∀ x ∈ V, |d.diff k x| = c

/-- Characterization of `DiscreteMDSystem.IsMRademacher`. -/
lemma DiscreteMDSystem.isMRademacher_iff {X : Type u} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (d : DiscreteMDSystem μ n) (m : ℕ) :
    d.IsMRademacher m ↔
      d.filt.IsDyadic ∧ ∀ (hm : m - 1 ≤ n) (V : Set X),
        V ∈ d.filt.atoms ⟨m - 1, Nat.lt_succ_of_le hm⟩ →
        ∃ c : ℝ, ∀ k : Fin n, m - 1 ≤ k.1 → ∀ x ∈ V, |d.diff k x| = c := Iff.rfl

/-- Every dyadic discrete MD-system of length `n` is `n`-Rademacher. -/
theorem DiscreteMDSystem.isMRademacher_self_of_dyadic {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {n : ℕ} (d : DiscreteMDSystem μ n)
    (hdyad : d.filt.IsDyadic) :
    d.IsMRademacher n := by
  refine ⟨hdyad, fun hm V hV ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun k ↦ Fin.elim0 k⟩
  · rcases d.filt.nonempty ⟨n - 1, Nat.lt_succ_of_le hm⟩ V hV with ⟨x₀, hx₀⟩
    let klast : Fin n := ⟨n - 1, by omega⟩
    refine ⟨|d.diff klast x₀|, fun k hk x hx ↦ ?_⟩
    have hkeq : k = klast := Fin.ext (by dsimp [klast]; omega)
    subst hkeq
    have hVcast : V ∈ d.filt.atoms klast.castSucc := by
      rwa [show klast.castSucc = ⟨n - 1, Nat.lt_succ_of_le hm⟩ from Fin.ext rfl]
    have h1 := d.eStepMax_eq_abs_diff_of_dyadic hdyad klast x
    have h2 := d.eStepMax_eq_abs_diff_of_dyadic hdyad klast x₀
    have h3 : d.eStepMax klast x = d.eStepMax klast x₀ := by
      rw [d.eStepMax_eq_of_mem klast hVcast hx, d.eStepMax_eq_of_mem klast hVcast hx₀]
    rw [h1, h2] at h3
    exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (abs_nonneg _)).mp h3

private lemma integrable_finset_sum_fun {ι : Type*} {ν : Measure UnitIco} (s : Finset ι)
    {f : ι → UnitIco → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ν := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_fun {ι : Type*} {ν : Measure UnitIco} (s : Finset ι)
    {f : ι → UnitIco → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ x, (∑ i ∈ s, f i x) ∂ν = ∑ i ∈ s, ∫ x, f i x ∂ν := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    have hrest : ∀ i ∈ s, Integrable (f i) ν := fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    simp only [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a s)) (integrable_finset_sum_fun s hrest),
      ih hrest]

private lemma haarMDSystem_isMRademacher_abs_eq {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {a : ℕ → ℝ} (hm : (haarMDSystem n a).IsMRademacher m)
    {q : ℕ} (hq : q < 2 ^ (m - 1)) (k : Fin n) (hk : m - 1 ≤ k.1)
    {x : UnitIco} (hx : x ∈ dyadicAtom (m - 1) q) :
    |(haarMDSystem n a).diff k x| = |a (2 ^ (m - 1) + q + 1)| := by
  have hm_lt : m - 1 < n := lt_of_lt_of_le (Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one hm1)
    Nat.zero_lt_one) hmn
  have hm_le : m - 1 ≤ n := le_of_lt hm_lt
  have hmem : dyadicAtom (m - 1) q ∈
      (haarMDSystem n a).filt.atoms ⟨m - 1, Nat.lt_succ_of_le hm_le⟩ := by
    rw [haarMDSystem_filt, mem_dyadicPartitionFiltration_atoms]
    exact ⟨q, hq, rfl⟩
  rcases hm.2 hm_le (dyadicAtom (m - 1) q) hmem with ⟨c, hc⟩
  have h1 := hc k hk x hx
  have h2 := hc ⟨m - 1, hm_lt⟩ le_rfl x hx
  have h3 := abs_haarMDSystem_diff_on_atom a (⟨m - 1, hm_lt⟩ : Fin n) hq hx
  rw [h1, ← h2, h3]

/-! ### 3. Procedure 1 and Procedure 2 on Haar MD-Systems -/

private noncomputable def proc1Max (s : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  max |a (2 ^ (s + 1) + 2 * i + 1)| |a (2 ^ (s + 1) + (2 * i + 1) + 1)|

private lemma proc1Max_nonneg (s : ℕ) (a : ℕ → ℝ) (i : ℕ) : 0 ≤ proc1Max s a i :=
  le_trans (abs_nonneg _) (le_max_left _ _)

private lemma abs_le_proc1Max (s : ℕ) (a : ℕ → ℝ) (q : ℕ) :
    |a (2 ^ (s + 1) + q + 1)| ≤ proc1Max s a (q / 2) := by
  dsimp only [proc1Max]
  rcases Nat.even_or_odd' q with ⟨r, rfl | rfl⟩
  · rw [show 2 * r / 2 = r by omega]; exact le_max_left _ _
  · rw [show (2 * r + 1) / 2 = r by omega]; exact le_max_right _ _

private noncomputable def proc1Coeff (n s : ℕ) (a : ℕ → ℝ) (idx : ℕ) : ℝ :=
  if 2 ≤ idx then
    let k := Nat.log 2 (idx - 1)
    let j := idx - 1 - 2 ^ k
    if s + 1 ≤ k ∧ k < n then
      let q := j / 2 ^ (k - (s + 1))
      let cChild := |a (2 ^ (s + 1) + q + 1)|
      if cChild = 0 then proc1Max s a (q / 2) else (proc1Max s a (q / 2) / cChild) * a idx
    else a idx
  else a idx

private lemma proc1Coeff_eval_lt {n s : ℕ} (a : ℕ → ℝ) (k : Fin n) {j : ℕ} (hj : j < 2 ^ k.1)
    (hk : k.1 < s + 1) : proc1Coeff n s a (2 ^ k.1 + j + 1) = a (2 ^ k.1 + j + 1) := by
  have hge : 2 ≤ 2 ^ k.1 + j + 1 := by have := Nat.one_le_two_pow (n := k.1); omega
  have hlog : Nat.log 2 (2 ^ k.1 + j + 1 - 1) = k.1 := by
    simp only [Nat.add_sub_cancel]; exact nat_log_two_pow_add' hj
  dsimp only [proc1Coeff]
  simp only [hge, ↓reduceIte, hlog, show ¬ (s + 1 ≤ k.1 ∧ k.1 < n) by omega]

private lemma proc1Coeff_eval_ge {n s : ℕ} (a : ℕ → ℝ) (k : Fin n) {j : ℕ} (hj : j < 2 ^ k.1)
    (hk : s + 1 ≤ k.1) :
    proc1Coeff n s a (2 ^ k.1 + j + 1) =
      let q := j / 2 ^ (k.1 - (s + 1))
      let cChild := |a (2 ^ (s + 1) + q + 1)|
      if cChild = 0 then proc1Max s a (q / 2)
      else (proc1Max s a (q / 2) / cChild) * a (2 ^ k.1 + j + 1) := by
  have hge : 2 ≤ 2 ^ k.1 + j + 1 := by have := Nat.one_le_two_pow (n := k.1); omega
  have hlog : Nat.log 2 (2 ^ k.1 + j + 1 - 1) = k.1 := by
    simp only [Nat.add_sub_cancel]; exact nat_log_two_pow_add' hj
  have hj_eq : 2 ^ k.1 + j + 1 - 1 - 2 ^ k.1 = j := by omega
  dsimp only [proc1Coeff]
  simp only [hge, ↓reduceIte, hlog, hj_eq, hk, k.2, and_self]

private lemma proc1_diff_lt {n s : ℕ} (a : ℕ → ℝ) (k : Fin n) (hk : k.1 < s + 1) :
    (haarMDSystem n (proc1Coeff n s a)).diff k = (haarMDSystem n a).diff k := by
  funext x
  simp only [haarMDSystem_diff]
  exact Finset.sum_congr rfl (fun j hj ↦ by rw [proc1Coeff_eval_lt a k (Finset.mem_range.mp hj) hk])

private lemma proc1_tail_mag {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) {a : ℕ → ℝ}
    (hm : (haarMDSystem n a).IsMRademacher m) {i : ℕ} (k : Fin n) (hk : m - 1 ≤ k.1)
    {x : UnitIco} (hx : x ∈ dyadicAtom (m - 2) i) :
    |(haarMDSystem n (proc1Coeff n (m - 2) a)).diff k x| = proc1Max (m - 2) a i := by
  set s := m - 2
  have hs1 : s + 1 = m - 1 := by omega
  have hks : s + 1 ≤ k.1 := hs1.symm ▸ hk
  set j := ⌊(2 : ℝ) ^ k.1 * x.1⌋₊
  have hj : j < 2 ^ k.1 := floor_two_pow_mul_lt k.1 x
  set q := j / 2 ^ (k.1 - (s + 1))
  have hq_lt : q < 2 ^ (s + 1) := by
    have hpow : 2 ^ k.1 = 2 ^ (s + 1) * 2 ^ (k.1 - (s + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' hks]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; omega
  have hxj : x ∈ dyadicAtom k.1 j := mem_dyadicAtom_iff_floor.mpr rfl
  have hxq : x ∈ dyadicAtom (s + 1) q := dyadicAtom_subset_ancestor hks j hxj
  have hq2 : q / 2 = i := by
    have hxi' : x ∈ dyadicAtom s (q / 2) := dyadicAtom_succ_subset s q hxq
    by_contra hne
    exact Set.disjoint_left.mp (dyadicAtom_disjoint hne) hxi' hx
  have hchild_abs : |a (2 ^ k.1 + j + 1)| = |a (2 ^ (s + 1) + q + 1)| := by
    have h1 := abs_haarMDSystem_diff_on_atom a k hj hxj
    have h2 := haarMDSystem_isMRademacher_abs_eq (by omega) hmn hm
      (hs1 ▸ hq_lt) k hk (hs1 ▸ hxq)
    rw [← h1, h2, ← hs1]
  rw [abs_haarMDSystem_diff_eq_floor, proc1Coeff_eval_ge a k hj hks]
  dsimp only
  rw [show j / 2 ^ (k.1 - (s + 1)) = q from rfl, hq2]
  by_cases h0 : |a (2 ^ (s + 1) + q + 1)| = 0
  · simp only [h0, ↓reduceIte, abs_of_nonneg (proc1Max_nonneg s a i)]
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < |a (2 ^ (s + 1) + q + 1)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    rw [abs_mul, abs_of_nonneg (div_nonneg (proc1Max_nonneg s a i) hpos.le), hchild_abs,
      div_mul_cancel₀ _ hpos.ne']

private lemma proc1_eSquareFnSup {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) {a : ℕ → ℝ}
    (hm : (haarMDSystem n a).IsMRademacher m) :
    (haarMDSystem n (proc1Coeff n (m - 2) a)).eSquareFnSup = (haarMDSystem n a).eSquareFnSup := by
  set s := m - 2
  have hs1 : s + 1 = m - 1 := by omega
  have hle1 : (haarMDSystem n a).eSquareFnSup ≤
      (haarMDSystem n (proc1Coeff n s a)).eSquareFnSup := by
    rw [DiscreteMDSystem.eSquareFnSup_def, DiscreteMDSystem.eSquareFnSup_def]
    refine essSup_mono_ae (Filter.Eventually.of_forall (fun x ↦ ?_))
    set i := ⌊(2 : ℝ) ^ s * x.1⌋₊
    have hxi : x ∈ dyadicAtom s i := mem_dyadicAtom_iff_floor.mpr rfl
    set q := ⌊(2 : ℝ) ^ (s + 1) * x.1⌋₊
    have hq : q < 2 ^ (s + 1) := floor_two_pow_mul_lt (s + 1) x
    have hxq : x ∈ dyadicAtom (s + 1) q := mem_dyadicAtom_iff_floor.mpr rfl
    have hq2 : q / 2 = i := by
      have hxi' : x ∈ dyadicAtom s (q / 2) := dyadicAtom_succ_subset s q hxq
      by_contra hne
      exact Set.disjoint_left.mp (dyadicAtom_disjoint hne) hxi' hxi
    rw [haarMDSystem_eCwwSquareFn_eq, haarMDSystem_eCwwSquareFn_eq]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (Finset.sum_le_sum (fun k _ ↦ ?_)))
    by_cases hk : k.1 < s + 1
    · rw [proc1_diff_lt a k hk]
    · push Not at hk
      rw [← sq_abs, ← sq_abs ((haarMDSystem n (proc1Coeff n s a)).diff k x)]
      have h1 := haarMDSystem_isMRademacher_abs_eq (by omega) hmn hm
        (hs1 ▸ hq) k (hs1 ▸ hk) (hs1 ▸ hxq)
      rw [h1, ← hs1, proc1_tail_mag hm2 hmn hm k (hs1 ▸ hk) hxi]
      exact pow_le_pow_left₀ (abs_nonneg _) (hq2 ▸ abs_le_proc1Max s a q) 2
  have hle2 : (haarMDSystem n (proc1Coeff n s a)).eSquareFnSup ≤
      (haarMDSystem n a).eSquareFnSup := by
    rw [DiscreteMDSystem.eSquareFnSup_def, DiscreteMDSystem.eSquareFnSup_def]
    refine essSup_le_of_ae_le _ (Filter.Eventually.of_forall (fun x ↦ ?_))
    set i := ⌊(2 : ℝ) ^ s * x.1⌋₊
    have hi : i < 2 ^ s := floor_two_pow_mul_lt s x
    have hxi : x ∈ dyadicAtom s i := mem_dyadicAtom_iff_floor.mpr rfl
    have hchild_eq : ∃ q₀ : ℕ, q₀ < 2 ^ (s + 1) ∧ q₀ / 2 = i ∧
        |a (2 ^ (s + 1) + q₀ + 1)| = proc1Max s a i := by
      dsimp only [proc1Max]
      rcases le_total |a (2 ^ (s + 1) + 2 * i + 1)| |a (2 ^ (s + 1) + (2 * i + 1) + 1)| with h | h
      · exact ⟨2 * i + 1, by rw [pow_succ]; omega, by omega, (max_eq_right h).symm⟩
      · exact ⟨2 * i, by rw [pow_succ]; omega, by omega, (max_eq_left h).symm⟩
    rcases hchild_eq with ⟨q₀, hq₀_lt, hq₀_div, hq₀_eq⟩
    have hpos : 0 < unitIcoMeasure (dyadicAtom (s + 1) q₀) := by
      rw [unitIcoMeasure_dyadicAtom hq₀_lt]
      exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
    refine essSup_le_of_const_on_pos_measure hpos (fun y hy ↦ ?_)
    have hyi : y ∈ dyadicAtom s i := by
      have hsub := dyadicAtom_succ_subset s q₀ hy
      rwa [hq₀_div] at hsub
    rw [haarMDSystem_eCwwSquareFn_eq, haarMDSystem_eCwwSquareFn_eq]
    congr 2
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [← sq_abs, ← sq_abs ((haarMDSystem n (proc1Coeff n s a)).diff k x)]
    congr 1
    by_cases hk : k.1 < s + 1
    · rw [proc1_diff_lt a k hk]
      have hki : k.1 ≤ s := by omega
      have hqx : ⌊(2 : ℝ) ^ k.1 * x.1⌋₊ = i / 2 ^ (s - k.1) :=
        mem_dyadicAtom_iff_floor.mp (dyadicAtom_subset_ancestor hki i hxi)
      have hqy : ⌊(2 : ℝ) ^ k.1 * y.1⌋₊ = i / 2 ^ (s - k.1) :=
        mem_dyadicAtom_iff_floor.mp (dyadicAtom_subset_ancestor hki i hyi)
      rw [abs_haarMDSystem_diff_eq_floor, abs_haarMDSystem_diff_eq_floor, hqx, hqy]
    · push Not at hk
      have h1 := haarMDSystem_isMRademacher_abs_eq (by omega) hmn hm
        (hs1 ▸ hq₀_lt) k (hs1 ▸ hk) (hs1 ▸ hy)
      rw [h1, ← hs1, hq₀_eq, proc1_tail_mag hm2 hmn hm k (hs1 ▸ hk) hxi]
  exact le_antisymm hle2 hle1

private lemma proc1_atom_integral_le {p : ℝ} (hp : 1 ≤ p) {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {a : ℕ → ℝ} (hm : (haarMDSystem n a).IsMRademacher m)
    {q : ℕ} (hq : q < 2 ^ (m - 2 + 1)) :
    ∫ x in dyadicAtom (m - 2 + 1) q, |(haarMDSystem n a).sumDiff x| ^ p ∂unitIcoMeasure ≤
      ∫ x in dyadicAtom (m - 2 + 1) q,
        |(haarMDSystem n (proc1Coeff n (m - 2) a)).sumDiff x| ^ p ∂unitIcoMeasure := by
  set s := m - 2
  have hs1 : s + 1 = m - 1 := by omega
  set a₁ := proc1Coeff n s a
  set V := dyadicAtom (s + 1) q
  let ν : Measure UnitIco := ((2 : ℝ≥0∞) ^ (s + 1)) • unitIcoMeasure.restrict V
  have hprob_ν : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      unitIcoMeasure_dyadicAtom hq, V]
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_pow]
  have hscale_int : ∀ f : UnitIco → ℝ,
      ∫ x, f x ∂ν = (2 : ℝ) ^ (s + 1) * ∫ x in V, f x ∂unitIcoMeasure := fun f ↦ by
    simp only [ν, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (s + 1) := by positivity
  suffices hν_le : ∫ x, |(haarMDSystem n a).sumDiff x| ^ p ∂ν ≤
      ∫ x, |(haarMDSystem n a₁).sumDiff x| ^ p ∂ν by
    rw [hscale_int, hscale_int] at hν_le
    exact le_of_mul_le_mul_left hν_le h2pos
  have hae_V : ∀ᵐ x ∂ν, x ∈ V := by
    rw [ae_iff, smul_apply, smul_eq_mul,
      Measure.restrict_apply' (measurableSet_dyadicAtom _ _)]
    have hempty : {x : UnitIco | x ∉ V} ∩ V = ∅ := by ext x; simp
    rw [hempty, measure_empty, mul_zero]
  rcases haarMDSystem_prefix_const_on_atom a hq with ⟨ξ, hξ⟩
  let g_a : UnitIco → ℝ := fun x ↦ ∑ k : Fin n with s + 1 ≤ k.1, (haarMDSystem n a).diff k x
  let g_a1 : UnitIco → ℝ := fun x ↦ ∑ k : Fin n with s + 1 ≤ k.1, (haarMDSystem n a₁).diff k x
  have hsum_split : ∀ (b : ℕ → ℝ) (x : UnitIco),
      (haarMDSystem n b).sumDiff x =
        (∑ k : Fin n with k.1 < s + 1, (haarMDSystem n b).diff k x) +
          ∑ k : Fin n with s + 1 ≤ k.1, (haarMDSystem n b).diff k x := by
    intro b x
    rw [DiscreteMDSystem.sumDiff_apply,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 < s + 1)]
    congr 2; ext k; simp
  have hmean_zero : ∀ b : ℕ → ℝ,
      ∫ x, (∑ k : Fin n with s + 1 ≤ k.1, (haarMDSystem n b).diff k x) ∂ν = 0 := by
    intro b
    rw [hscale_int,
      integral_finset_sum_fun _ (fun k _ ↦ ((haarMDSystem n b).integrable k).integrableOn)]
    have hzero : ∀ k ∈ Finset.univ.filter (fun k : Fin n ↦ s + 1 ≤ k.1),
        ∫ x in V, (haarMDSystem n b).diff k x ∂unitIcoMeasure = 0 := by
      intro k hk
      have hks : s + 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
      have hVmeas : MeasurableSet[(haarMDSystem n b).filt.toFiltration ⟨s + 1, by omega⟩] V := by
        rw [DiscretePartitionFiltration.measurableSet_toFiltration_iff_sUnion, haarMDSystem_filt]
        exact ⟨{V}, Set.singleton_subset_iff.mpr
          ((mem_dyadicPartitionFiltration_atoms n ⟨s + 1, by omega⟩ V).mpr ⟨q, hq, rfl⟩),
          (Set.sUnion_singleton V).symm⟩
      exact (haarMDSystem n b).setIntegral_diff_eq_zero_of_le (i := ⟨s + 1, by omega⟩) hks hVmeas
    rw [Finset.sum_eq_zero hzero, mul_zero]
  have hmem_ga : MemLp g_a (ENNReal.ofReal p) ν :=
    memLp_of_const_on_dyadicAtom (haarMDSystem_comp_const_on_leaf a
      (fun w ↦ ∑ k : Fin n with s + 1 ≤ k.1, w k))
  have hmem_ga1 : MemLp g_a1 (ENNReal.ofReal p) ν :=
    memLp_of_const_on_dyadicAtom (haarMDSystem_comp_const_on_leaf a₁
      (fun w ↦ ∑ k : Fin n with s + 1 ≤ k.1, w k))
  have hpref_a1 : ∀ x ∈ V,
      ∑ k : Fin n with k.1 < s + 1, (haarMDSystem n a₁).diff k x = ξ := by
    intro x hx
    have heq : ∑ k : Fin n with k.1 < s + 1, (haarMDSystem n a₁).diff k x =
        ∑ k : Fin n with k.1 < s + 1, (haarMDSystem n a).diff k x :=
      Finset.sum_congr rfl (fun k hk ↦ by rw [proc1_diff_lt a k (Finset.mem_filter.mp hk).2])
    rw [heq, hξ x hx]
  set cChild := |a (2 ^ (s + 1) + q + 1)|
  have hc_le : cChild ≤ proc1Max s a (q / 2) := abs_le_proc1Max s a q
  by_cases h0 : cChild = 0
  · have hga_zero : ∀ x ∈ V, g_a x = 0 := by
      intro x hx
      refine Finset.sum_eq_zero (fun k hk ↦ ?_)
      have hks : s + 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
      have hx' : x ∈ dyadicAtom (m - 1) q := by
        have hxV : x ∈ dyadicAtom (s + 1) q := hx
        rwa [hs1] at hxV
      have habs := haarMDSystem_isMRademacher_abs_eq (by omega) hmn hm
        (hs1 ▸ hq) k (hs1 ▸ hks) hx'
      rw [← hs1] at habs
      exact abs_eq_zero.mp (habs.trans h0)
    have hLHS : ∫ x, |(haarMDSystem n a).sumDiff x| ^ p ∂ν =
        ∫ x, |ξ + 0 * g_a1 x| ^ p ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hae_V] with x hx
      rw [hsum_split a x, hξ x hx,
        show (∑ k : Fin n with s + 1 ≤ k.1, (haarMDSystem n a).diff k x) = g_a x from rfl,
        hga_zero x hx, zero_mul]
    have hRHS : ∫ x, |(haarMDSystem n a₁).sumDiff x| ^ p ∂ν =
        ∫ x, |ξ + 1 * g_a1 x| ^ p ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hae_V] with x hx
      rw [hsum_split a₁ x, hpref_a1 x hx, one_mul]
    rw [hLHS, hRHS]
    exact lemma_L8_integral_monoOn hp ξ hmem_ga1 (hmean_zero a₁) le_rfl zero_le_one zero_le_one
  · have hpos_c : 0 < cChild := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    set r := proc1Max s a (q / 2) / cChild
    have hr1 : 1 ≤ r := (one_le_div hpos_c).mpr hc_le
    have hga1_scale : ∀ x ∈ V, g_a1 x = r * g_a x := by
      intro x hx
      dsimp only [g_a1, g_a]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk ↦ ?_)
      have hks : s + 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
      set j := ⌊(2 : ℝ) ^ k.1 * x.1⌋₊
      have hj : j < 2 ^ k.1 := floor_two_pow_mul_lt k.1 x
      have hxj : x ∈ dyadicAtom k.1 j := mem_dyadicAtom_iff_floor.mpr rfl
      have hq_eq : j / 2 ^ (k.1 - (s + 1)) = q := floor_div_eq_of_mem_dyadicAtom hks hx
      have ha_scale : a₁ (2 ^ k.1 + j + 1) = r * a (2 ^ k.1 + j + 1) := by
        rw [show a₁ = proc1Coeff n s a from rfl, proc1Coeff_eval_ge a k hj hks]
        dsimp only
        simp only [hq_eq, h0, ↓reduceIte, r, cChild]
      rw [dyadicAtom_split k.1 j] at hxj
      rcases hxj with hxL | hxR
      · rw [haarMDSystem_diff_on_left a₁ k hj hxL, haarMDSystem_diff_on_left a k hj hxL, ha_scale]
      · rw [haarMDSystem_diff_on_right a₁ k hj hxR, haarMDSystem_diff_on_right a k hj hxR,
          ha_scale, mul_neg]
    have hLHS : ∫ x, |(haarMDSystem n a).sumDiff x| ^ p ∂ν =
        ∫ x, |ξ + 1 * g_a x| ^ p ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hae_V] with x hx
      rw [hsum_split a x, hξ x hx, one_mul]
    have hRHS : ∫ x, |(haarMDSystem n a₁).sumDiff x| ^ p ∂ν =
        ∫ x, |ξ + r * g_a x| ^ p ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hae_V] with x hx
      rw [hsum_split a₁ x, hpref_a1 x hx,
        show (∑ k : Fin n with s + 1 ≤ k.1, (haarMDSystem n a₁).diff k x) = g_a1 x from rfl,
        hga1_scale x hx]
    rw [hLHS, hRHS]
    exact lemma_L8_integral_monoOn hp ξ hmem_ga (hmean_zero a) zero_le_one
      (le_trans zero_le_one hr1) hr1

/-- **Procedure 1** on Haar MD-systems: given an `m`-Rademacher Haar system (`2 ≤ m ≤ n`),
scaling each smaller sibling tail on `dyadicAtom (m - 1) (2 * i)` / `(2 * i + 1)` up to the
maximum of the two sibling tail magnitudes preserves `eSquareFnSup`, does not decrease `lpNorm p`
for any `p ≥ 1`, and makes all tail magnitudes `k ≥ m - 1` constant on every parent atom
`dyadicAtom (m - 2) i`. -/
theorem procedure1_haar {p : ℝ} (hp : 1 ≤ p) {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    (a : ℕ → ℝ) (hm : (haarMDSystem n a).IsMRademacher m) :
    ∃ a₁ : ℕ → ℝ,
      (∀ i < 2 ^ (m - 2), ∀ k : Fin n, m - 1 ≤ k.1 → ∀ x ∈ dyadicAtom (m - 2) i,
        |(haarMDSystem n a₁).diff k x| =
          max |a (2 ^ (m - 1) + 2 * i + 1)| |a (2 ^ (m - 1) + (2 * i + 1) + 1)|) ∧
      (haarMDSystem n a₁).eSquareFnSup = (haarMDSystem n a).eSquareFnSup ∧
      (haarMDSystem n a).lpNorm p ≤ (haarMDSystem n a₁).lpNorm p := by
  refine ⟨proc1Coeff n (m - 2) a, ?_, proc1_eSquareFnSup hm2 hmn hm, ?_⟩
  · intro i _ k hk x hx
    have hs1 : m - 2 + 1 = m - 1 := by omega
    simpa [proc1Max, hs1] using proc1_tail_mag hm2 hmn hm k hk hx
  · have hp0 : 0 < p := by linarith
    rw [haarMDSystem_lpNorm_eq_integral_rpow hp0, haarMDSystem_lpNorm_eq_integral_rpow hp0]
    refine Real.rpow_le_rpow
      (integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)) ?_ (one_div_nonneg.mpr hp0.le)
    rw [integral_eq_sum_dyadicAtom (m - 2 + 1) (integrable_abs_sumDiff_rpow p n a),
      integral_eq_sum_dyadicAtom (m - 2 + 1)
        (integrable_abs_sumDiff_rpow p n (proc1Coeff n (m - 2) a))]
    exact Finset.sum_le_sum
      (fun q hq ↦ proc1_atom_integral_le hp hm2 hmn hm (Finset.mem_range.mp hq))

private noncomputable def proc2Rad (n s : ℕ) (a₁ c : ℕ → ℝ) (i : ℕ) : ℝ :=
  Real.sqrt (|a₁ (2 ^ s + i + 1)| ^ 2 + ((n - s - 1 : ℕ) : ℝ) * c i ^ 2)

private noncomputable def proc2Bar (n s : ℕ) (a₁ c : ℕ → ℝ) (i : ℕ) : ℝ :=
  proc2Rad n s a₁ c i / Real.sqrt ((n - s : ℕ) : ℝ)

private noncomputable def proc2Coeff (n s : ℕ) (a₁ c : ℕ → ℝ) (idx : ℕ) : ℝ :=
  if 2 ≤ idx then
    let k := Nat.log 2 (idx - 1)
    let j := idx - 1 - 2 ^ k
    if s ≤ k ∧ k < n then proc2Bar n s a₁ c (j / 2 ^ (k - s)) else a₁ idx
  else a₁ idx

private lemma proc2Coeff_eval_lt {n s : ℕ} (a₁ c : ℕ → ℝ) (k : Fin n) {j : ℕ} (hj : j < 2 ^ k.1)
    (hk : k.1 < s) : proc2Coeff n s a₁ c (2 ^ k.1 + j + 1) = a₁ (2 ^ k.1 + j + 1) := by
  have hge : 2 ≤ 2 ^ k.1 + j + 1 := by have := Nat.one_le_two_pow (n := k.1); omega
  have hlog : Nat.log 2 (2 ^ k.1 + j + 1 - 1) = k.1 := by
    simp only [Nat.add_sub_cancel]; exact nat_log_two_pow_add' hj
  dsimp only [proc2Coeff]
  simp only [hge, ↓reduceIte, hlog, show ¬ (s ≤ k.1 ∧ k.1 < n) by omega]

private lemma proc2Coeff_eval_ge {n s : ℕ} (a₁ c : ℕ → ℝ) (k : Fin n) {j : ℕ} (hj : j < 2 ^ k.1)
    (hk : s ≤ k.1) :
    proc2Coeff n s a₁ c (2 ^ k.1 + j + 1) = proc2Bar n s a₁ c (j / 2 ^ (k.1 - s)) := by
  have hge : 2 ≤ 2 ^ k.1 + j + 1 := by have := Nat.one_le_two_pow (n := k.1); omega
  have hlog : Nat.log 2 (2 ^ k.1 + j + 1 - 1) = k.1 := by
    simp only [Nat.add_sub_cancel]; exact nat_log_two_pow_add' hj
  have hj_eq : 2 ^ k.1 + j + 1 - 1 - 2 ^ k.1 = j := by omega
  dsimp only [proc2Coeff]
  simp only [hge, ↓reduceIte, hlog, hj_eq, hk, k.2, and_self]

private lemma proc2_diff_lt {n s : ℕ} (a₁ c : ℕ → ℝ) (k : Fin n) (hk : k.1 < s) :
    (haarMDSystem n (proc2Coeff n s a₁ c)).diff k = (haarMDSystem n a₁).diff k := by
  funext x
  simp only [haarMDSystem_diff]
  exact Finset.sum_congr rfl
    (fun j hj ↦ by rw [proc2Coeff_eval_lt a₁ c k (Finset.mem_range.mp hj) hk])

private lemma proc2_mag {n s : ℕ} (a₁ c : ℕ → ℝ) {i : ℕ} (k : Fin n) (hk : s ≤ k.1)
    {x : UnitIco} (hx : x ∈ dyadicAtom s i) :
    |(haarMDSystem n (proc2Coeff n s a₁ c)).diff k x| = proc2Bar n s a₁ c i := by
  have hnn : 0 ≤ proc2Bar n s a₁ c i := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [abs_haarMDSystem_diff_eq_floor, proc2Coeff_eval_ge a₁ c k (floor_two_pow_mul_lt k.1 x) hk,
    floor_div_eq_of_mem_dyadicAtom hk hx, abs_of_nonneg hnn]

private lemma card_filter_ge_fin {n s : ℕ} (hs : s ≤ n) :
    (Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < s)).card = n - s := by
  have hbij : (Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < s)).card =
      (Finset.univ : Finset (Fin (n - s))).card := by
    refine Finset.card_bij
      (fun k hk ↦ ⟨k.1 - s, by have := not_lt.mp (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : s ≤ k₁.1 := not_lt.mp (Finset.mem_filter.mp hk₁).2
      have h2 : s ≤ k₂.1 := not_lt.mp (Finset.mem_filter.mp hk₂).2
      have hv : k₁.1 - s = k₂.1 - s := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro r _
      refine ⟨⟨s + r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        Fin.ext (by simp)⟩
  simpa using hbij

private lemma proc2_eSquareFnSup {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {a₁ c : ℕ → ℝ}
    (htail : ∀ i < 2 ^ (m - 2), ∀ k : Fin n, m - 1 ≤ k.1 → ∀ x ∈ dyadicAtom (m - 2) i,
      |(haarMDSystem n a₁).diff k x| = c i) :
    (haarMDSystem n (proc2Coeff n (m - 2) a₁ c)).eSquareFnSup =
      (haarMDSystem n a₁).eSquareFnSup := by
  set s := m - 2
  set L := n - s
  have hL_pos : 0 < L := by omega
  rw [DiscreteMDSystem.eSquareFnSup_def, DiscreteMDSystem.eSquareFnSup_def]
  congr 1; funext x
  rw [haarMDSystem_eCwwSquareFn_eq, haarMDSystem_eCwwSquareFn_eq]
  congr 2
  set i := ⌊(2 : ℝ) ^ s * x.1⌋₊
  have hi : i < 2 ^ s := floor_two_pow_mul_lt s x
  have hxi : x ∈ dyadicAtom s i := mem_dyadicAtom_iff_floor.mpr rfl
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 < s),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 < s)]
  have hpref : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < s),
        ((haarMDSystem n (proc2Coeff n s a₁ c)).diff k x) ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < s),
        ((haarMDSystem n a₁).diff k x) ^ 2 :=
    Finset.sum_congr rfl (fun k hk ↦ by rw [proc2_diff_lt a₁ c k (Finset.mem_filter.mp hk).2])
  rw [hpref]; congr 1
  have hR_sq : proc2Rad n s a₁ c i ^ 2 =
      |a₁ (2 ^ s + i + 1)| ^ 2 + ((L - 1 : ℕ) : ℝ) * c i ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hcBar_sq : (L : ℝ) * proc2Bar n s a₁ c i ^ 2 = proc2Rad n s a₁ c i ^ 2 := by
    dsimp only [proc2Bar]
    have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    rw [div_pow, Real.sq_sqrt hLposR.le, mul_div_cancel₀ _ hLposR.ne']
  have hcard := card_filter_ge_fin (n := n) (s := s) (by omega)
  have htail_a2 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < s),
      ((haarMDSystem n (proc2Coeff n s a₁ c)).diff k x) ^ 2 = proc2Rad n s a₁ c i ^ 2 := by
    have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < s),
        ((haarMDSystem n (proc2Coeff n s a₁ c)).diff k x) ^ 2 = proc2Bar n s a₁ c i ^ 2 := by
      intro k hk
      rw [← sq_abs, proc2_mag a₁ c k (not_lt.mp (Finset.mem_filter.mp hk).2) hxi]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul, hcBar_sq]
  have htail_a1 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < s),
      ((haarMDSystem n a₁).diff k x) ^ 2 = proc2Rad n s a₁ c i ^ 2 := by
    let ks : Fin n := ⟨s, by omega⟩
    have hks_mem : ks ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ks]⟩
    rw [← Finset.add_sum_erase _ _ hks_mem]
    have hks_val : ((haarMDSystem n a₁).diff ks x) ^ 2 = |a₁ (2 ^ s + i + 1)| ^ 2 := by
      rw [← sq_abs, abs_haarMDSystem_diff_on_atom a₁ ks hi hxi]
    have hrest : ∀ k ∈ (Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < s)).erase ks,
        ((haarMDSystem n a₁).diff k x) ^ 2 = c i ^ 2 := by
      intro k hk
      have hne : k ≠ ks := (Finset.mem_erase.mp hk).1
      have hge : s ≤ k.1 := not_lt.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
      have hge1 : m - 1 ≤ k.1 := by
        have : k.1 ≠ s := fun heq ↦ hne (Fin.ext heq)
        omega
      rw [← sq_abs, htail i hi k hge1 x hxi]
    rw [hks_val, Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem hks_mem, hcard, nsmul_eq_mul, hR_sq]
  rw [htail_a2, htail_a1]

private lemma proc2_atom_integral_le {p : ℝ} (hp : 3 ≤ p) {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {a₁ c : ℕ → ℝ} (hc_nn : ∀ i < 2 ^ (m - 2), 0 ≤ c i)
    (htail : ∀ i < 2 ^ (m - 2), ∀ k : Fin n, m - 1 ≤ k.1 → ∀ x ∈ dyadicAtom (m - 2) i,
      |(haarMDSystem n a₁).diff k x| = c i)
    {i : ℕ} (hi : i < 2 ^ (m - 2)) :
    ∫ x in dyadicAtom (m - 2) i, |(haarMDSystem n a₁).sumDiff x| ^ p ∂unitIcoMeasure ≤
      ∫ x in dyadicAtom (m - 2) i,
        |(haarMDSystem n (proc2Coeff n (m - 2) a₁ c)).sumDiff x| ^ p ∂unitIcoMeasure := by
  set s := m - 2
  set L := n - s
  have hsn : s + L = n := by omega
  have hL_pos : 0 < L := by omega
  set a₂ := proc2Coeff n s a₁ c
  rcases haarMDSystem_prefix_const_on_atom a₁ hi with ⟨ξ, hξ⟩
  have hsum_on_W : ∀ (d_coeff : ℕ → ℝ) (hpref : ∀ x ∈ dyadicAtom s i,
      ∑ k : Fin n with k.1 < s, (haarMDSystem n d_coeff).diff k x = ξ),
      ∀ x ∈ dyadicAtom s i,
        |(haarMDSystem n d_coeff).sumDiff x| ^ p =
          |ξ + ∑ r : Fin L, (haarMDSystem n d_coeff).diff ⟨s + r.1, by omega⟩ x| ^ p := by
    intro d_coeff hpref x hx
    congr 2
    rw [DiscreteMDSystem.sumDiff_apply,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 < s), hpref x hx]
    congr 1
    refine Finset.sum_bij (fun k hk ↦ ⟨k.1 - s, by omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : s ≤ k₁.1 := not_lt.mp (Finset.mem_filter.mp hk₁).2
      have h2 : s ≤ k₂.1 := not_lt.mp (Finset.mem_filter.mp hk₂).2
      have hv : k₁.1 - s = k₂.1 - s := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro r _
      refine ⟨⟨s + r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        Fin.ext (by simp)⟩
    · intro k hk
      have hge : s ≤ k.1 := not_lt.mp (Finset.mem_filter.mp hk).2
      congr 1; exact Fin.ext (by simp; omega)
  have hpref2 : ∀ x ∈ dyadicAtom s i,
      ∑ k : Fin n with k.1 < s, (haarMDSystem n a₂).diff k x = ξ := by
    intro x hx
    have heq : ∑ k : Fin n with k.1 < s, (haarMDSystem n a₂).diff k x =
        ∑ k : Fin n with k.1 < s, (haarMDSystem n a₁).diff k x :=
      Finset.sum_congr rfl (fun k hk ↦ by rw [proc2_diff_lt a₁ c k (Finset.mem_filter.mp hk).2])
    rw [heq, hξ x hx]
  let v₁ : Fin L → ℝ := fun r ↦ if r.1 = 0 then |a₁ (2 ^ s + i + 1)| else c i
  let v₂ : Fin L → ℝ := fun _ ↦ proc2Rad n s a₁ c i / Real.sqrt L
  have hv₁_mag : ∀ (r : Fin L) (x : UnitIco), x ∈ dyadicAtom s i →
      |(haarMDSystem n a₁).diff ⟨s + r.1, by omega⟩ x| = |v₁ r| := by
    intro r x hx
    by_cases hr0 : r.1 = 0
    · simp only [v₁, hr0, ↓reduceIte, add_zero, abs_abs]
      exact abs_haarMDSystem_diff_on_atom a₁ ⟨s, by omega⟩ hi hx
    · simp only [v₁, hr0, ↓reduceIte, abs_of_nonneg (hc_nn i hi)]
      exact htail i hi ⟨s + r.1, by omega⟩ (show m - 1 ≤ s + r.1 by omega) x hx
  have hv₂_mag : ∀ (r : Fin L) (x : UnitIco), x ∈ dyadicAtom s i →
      |(haarMDSystem n a₂).diff ⟨s + r.1, by omega⟩ x| = |v₂ r| := by
    intro r x hx
    have hnn : 0 ≤ proc2Bar n s a₁ c i := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    simp only [v₂, show proc2Rad n s a₁ c i / Real.sqrt L = proc2Bar n s a₁ c i from rfl,
      abs_of_nonneg hnn]
    exact proc2_mag a₁ c (⟨s + r.1, by omega⟩ : Fin n) (show s ≤ s + r.1 by omega) hx
  have hv₁_sq : ∑ r : Fin L, v₁ r ^ 2 = proc2Rad n s a₁ c i ^ 2 := by
    let r0 : Fin L := ⟨0, hL_pos⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
    have h0 : v₁ r0 ^ 2 = |a₁ (2 ^ s + i + 1)| ^ 2 := by simp [v₁, r0]
    have hrest : ∀ r ∈ Finset.univ.erase r0, v₁ r ^ 2 = c i ^ 2 := by
      intro r hr
      have hne : r.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
      simp [v₁, hne]
    have hR_sq : proc2Rad n s a₁ c i ^ 2 =
        |a₁ (2 ^ s + i + 1)| ^ 2 + ((L - 1 : ℕ) : ℝ) * c i ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [h0, Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hR_sq]
  rw [setIntegral_congr_fun (measurableSet_dyadicAtom s i) (hsum_on_W a₁ hξ),
    setIntegral_congr_fun (measurableSet_dyadicAtom s i) (hsum_on_W a₂ hpref2),
    setIntegral_dyadicAtom_haar_tail_rpow_eq_cube L s n hsn i hi a₁ v₁ p ξ hv₁_mag,
    setIntegral_dyadicAtom_haar_tail_rpow_eq_cube L s n hsn i hi a₂ v₂ p ξ hv₂_mag]
  exact mul_le_mul_of_nonneg_left
    (lemma_L6_cube_le_of_three_le hp (Real.sqrt_nonneg _) hL_pos v₁ hv₁_sq) (by positivity)

/-- **Procedure 2** on Haar MD-systems: given `p ≥ 3`, `2 ≤ m ≤ n`, and a Haar system whose tail
differences `k ≥ m - 1` have constant magnitude `c_i ≥ 0` on each atom `dyadicAtom (m - 2) i`,
equalizing the `n - (m - 2)` tail magnitudes `k ≥ m - 2` on each `dyadicAtom (m - 2) i` yields an
`(m - 1)`-Rademacher Haar system with identical `eSquareFnSup` and no smaller `lpNorm p`. -/
theorem procedure2_haar {p : ℝ} (hp : 3 ≤ p) {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    (a₁ : ℕ → ℝ) (c : ℕ → ℝ) (hc_nn : ∀ i < 2 ^ (m - 2), 0 ≤ c i)
    (htail : ∀ i < 2 ^ (m - 2), ∀ k : Fin n, m - 1 ≤ k.1 → ∀ x ∈ dyadicAtom (m - 2) i,
      |(haarMDSystem n a₁).diff k x| = c i) :
    ∃ a₂ : ℕ → ℝ,
      (haarMDSystem n a₂).IsMRademacher (m - 1) ∧
      (haarMDSystem n a₂).eSquareFnSup = (haarMDSystem n a₁).eSquareFnSup ∧
      (haarMDSystem n a₁).lpNorm p ≤ (haarMDSystem n a₂).lpNorm p := by
  refine ⟨proc2Coeff n (m - 2) a₁ c, ?_, proc2_eSquareFnSup hm2 hmn htail, ?_⟩
  · refine ⟨haarMDSystem_isDyadic n (proc2Coeff n (m - 2) a₁ c), fun _ V hV ↦ ?_⟩
    rw [haarMDSystem_filt, mem_dyadicPartitionFiltration_atoms] at hV
    rcases hV with ⟨i, hi, rfl⟩
    have hs_eq : (m - 1) - 1 = m - 2 := by omega
    simp only [hs_eq] at hi ⊢
    exact ⟨proc2Bar n (m - 2) a₁ c i, fun k hk x hx ↦ proc2_mag a₁ c k hk hx⟩
  · have hp0 : 0 < p := by linarith
    rw [haarMDSystem_lpNorm_eq_integral_rpow hp0, haarMDSystem_lpNorm_eq_integral_rpow hp0]
    refine Real.rpow_le_rpow
      (integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)) ?_ (one_div_nonneg.mpr hp0.le)
    rw [integral_eq_sum_dyadicAtom (m - 2) (integrable_abs_sumDiff_rpow p n a₁),
      integral_eq_sum_dyadicAtom (m - 2)
        (integrable_abs_sumDiff_rpow p n (proc2Coeff n (m - 2) a₁ c))]
    exact Finset.sum_le_sum
      (fun i hi ↦ proc2_atom_integral_le hp hm2 hmn hc_nn htail (Finset.mem_range.mp hi))

/-- Combined `m → m - 1` reduction step on Haar MD-systems for `p ≥ 3` and `2 ≤ m ≤ n`. -/
theorem haar_mRademacher_step {p : ℝ} (hp : 3 ≤ p) {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    (a : ℕ → ℝ) (hm : (haarMDSystem n a).IsMRademacher m) :
    ∃ a' : ℕ → ℝ,
      (haarMDSystem n a').IsMRademacher (m - 1) ∧
      (haarMDSystem n a').eSquareFnSup = (haarMDSystem n a).eSquareFnSup ∧
      (haarMDSystem n a).lpNorm p ≤ (haarMDSystem n a').lpNorm p := by
  obtain ⟨a₁, htail, hsup1, hlp1⟩ := procedure1_haar (by linarith) hm2 hmn a hm
  let c (i : ℕ) : ℝ :=
    max |a (2 ^ (m - 1) + 2 * i + 1)| |a (2 ^ (m - 1) + (2 * i + 1) + 1)|
  obtain ⟨a₂, hm₂, hsup2, hlp2⟩ := procedure2_haar hp hm2 hmn a₁ c
    (fun i _ ↦ le_trans (abs_nonneg _) (le_max_left _ _)) htail
  exact ⟨a₂, hm₂, hsup2.trans hsup1, hlp1.trans hlp2⟩

/-! ### 4. Base Case `m = 1` and Main Results of Theorem 2 -/

/-- Every nontrivial `1`-Rademacher Haar MD-system has Khintchine ratio exactly equal to
`rademacherUnitNorm p n`. -/
theorem haarMDSystem_ratio_eq_of_isOneRademacher {p : ℝ} (hp : 0 < p) {n : ℕ} (a : ℕ → ℝ)
    (h1 : (haarMDSystem n a).IsMRademacher 1) (hnt : (haarMDSystem n a).Nontrivial) :
    (haarMDSystem n a).ratio p = rademacherUnitNorm p n := by
  have hn : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    exact not_nontrivial_zero_length (haarMDSystem 0 a) hnt
  have hmag : ∀ (k : Fin n) (x : UnitIco), |(haarMDSystem n a).diff k x| = |a 2| := by
    intro k x
    have hx0 : x ∈ dyadicAtom (1 - 1) 0 := by
      rw [show 1 - 1 = 0 by rfl, dyadicAtom_zero_zero]; trivial
    have h := haarMDSystem_isMRademacher_abs_eq le_rfl hn h1 (q := 0) (by norm_num) k
      (Nat.zero_le _) hx0
    simpa using h
  set c := |a 2|
  have hc_nn : 0 ≤ c := abs_nonneg _
  have hsup_eq : (haarMDSystem n a).eSquareFnSup = ENNReal.ofReal (c * Real.sqrt n) := by
    rw [DiscreteMDSystem.eSquareFnSup_def]
    have hfn : (haarMDSystem n a).eCwwSquareFn = fun _ ↦ ENNReal.ofReal (c * Real.sqrt n) := by
      funext x
      rw [haarMDSystem_eCwwSquareFn_eq]
      have hsum : ∑ k : Fin n, ((haarMDSystem n a).diff k x) ^ 2 = (n : ℝ) * c ^ 2 := by
        have hterm : ∀ k : Fin n, ((haarMDSystem n a).diff k x) ^ 2 = c ^ 2 := fun k ↦ by
          rw [← sq_abs, hmag k x]
        simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hc_nn, mul_comm]
    rw [hfn, essSup_const _ (IsProbabilityMeasure.ne_zero unitIcoMeasure)]
  have hsq_eq : (haarMDSystem n a).squareFnSup = c * Real.sqrt n := by
    rw [DiscreteMDSystem.squareFnSup_def, hsup_eq,
      ENNReal.toReal_ofReal (mul_nonneg hc_nn (Real.sqrt_nonneg _))]
  have hsq_pos : 0 < c * Real.sqrt n := hsq_eq ▸ hnt.squareFnSup_pos
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hlp_eq : (haarMDSystem n a).lpNorm p = (c * Real.sqrt n) * rademacherUnitNorm p n := by
    rw [haarMDSystem_lpNorm_eq_integral_rpow hp, rademacherUnitNorm_eq_cubeMomentPow hp n]
    have hint_eq : ∫ x : UnitIco, |(haarMDSystem n a).sumDiff x| ^ p ∂unitIcoMeasure =
        rademacherCubeMomentPow p 0 (fun _ : Fin n ↦ c) := by
      have h0 := setIntegral_dyadicAtom_haar_tail_eq_cube n 0 n (zero_add n) 0 (by norm_num) a
        (fun _ : Fin n ↦ c) 0 (fun u ↦ |u| ^ p) (fun r x _ ↦ by
          have : (⟨0 + r.1, by omega⟩ : Fin n) = r := Fin.ext (zero_add r.1)
          rw [this, hmag r x, abs_of_nonneg hc_nn])
      simp only [dyadicAtom_zero_zero, setIntegral_univ, zero_add, pow_zero, inv_one,
        one_mul] at h0
      have hsum : (fun x : UnitIco ↦ |(haarMDSystem n a).sumDiff x| ^ p) =
          fun x : UnitIco ↦ |∑ r : Fin n, (haarMDSystem n a).diff ⟨r.1, r.2⟩ x| ^ p := by
        funext x; rw [DiscreteMDSystem.sumDiff_apply]
      rw [hsum, h0, rademacherCubeMomentPow_def]
      simp only [zero_add]
    have hcoeff : (fun _ : Fin n ↦ c) = fun _ : Fin n ↦ (c * Real.sqrt n) * (Real.sqrt n)⁻¹ := by
      funext _; rw [mul_inv_cancel_right₀ hsqrt_pos.ne']
    rw [hint_eq, hcoeff, rademacherCubeMomentPow_zero_scale hsq_pos.le,
      Real.mul_rpow (Real.rpow_nonneg hsq_pos.le p) (rademacherCubeMomentPow_nonneg p 0 _),
      one_div, Real.rpow_rpow_inv hsq_pos.le hp.ne']
  rw [DiscreteMDSystem.ratio_def, hlp_eq, hsq_eq, mul_div_cancel_left₀ _ hsq_pos.ne']

/-- Downward induction on `m` (`1 ≤ m ≤ n`): every `m`-Rademacher Haar system reduces to a
`1`-Rademacher Haar system with the same `eSquareFnSup` and no smaller `lpNorm p` (`p ≥ 3`). -/
private lemma haar_reduce_to_oneRademacher {p : ℝ} (hp : 3 ≤ p) {n : ℕ} :
    ∀ (m : ℕ), 1 ≤ m → m ≤ n → ∀ a : ℕ → ℝ, (haarMDSystem n a).IsMRademacher m →
      ∃ a' : ℕ → ℝ,
        (haarMDSystem n a').IsMRademacher 1 ∧
        (haarMDSystem n a').eSquareFnSup = (haarMDSystem n a).eSquareFnSup ∧
        (haarMDSystem n a).lpNorm p ≤ (haarMDSystem n a').lpNorm p := by
  intro m
  induction m with
  | zero => intro hm1; omega
  | succ k ih =>
    intro _ hk a ha
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨a, ha, rfl, le_rfl⟩
    · obtain ⟨a₁, ha₁, hsup1, hlp1⟩ := haar_mRademacher_step hp (by omega) hk a ha
      obtain ⟨a', ha', hsup2, hlp2⟩ := ih hk_pos (by omega) a₁ (by simpa using ha₁)
      exact ⟨a', ha', hsup2.trans hsup1, hlp1.trans hlp2⟩

/-- For `p ≥ 3`, every nontrivial Haar MD-system of length `n` satisfies
`U(d) ≤ ‖n^{-1/2} ∑_{k=1}^n r_k‖_p`. -/
theorem haarMDSystem_ratio_le_rademacherUnitNorm {p : ℝ} (hp : 3 ≤ p) {n : ℕ} (a : ℕ → ℝ)
    (hnt : (haarMDSystem n a).Nontrivial) :
    (haarMDSystem n a).ratio p ≤ rademacherUnitNorm p n := by
  have hn : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    exact not_nontrivial_zero_length (haarMDSystem 0 a) hnt
  have hmn : (haarMDSystem n a).IsMRademacher n :=
    (haarMDSystem n a).isMRademacher_self_of_dyadic (haarMDSystem_isDyadic n a)
  obtain ⟨a', h1, hsup, hlp⟩ := haar_reduce_to_oneRademacher hp n hn le_rfl a hmn
  have hnt' : (haarMDSystem n a').Nontrivial := by
    rw [DiscreteMDSystem.nontrivial_iff, hsup]
    exact (DiscreteMDSystem.nontrivial_iff _).mp hnt
  have hratio_le : (haarMDSystem n a).ratio p ≤ (haarMDSystem n a').ratio p := by
    rw [DiscreteMDSystem.ratio_def, DiscreteMDSystem.ratio_def,
      DiscreteMDSystem.squareFnSup_def, DiscreteMDSystem.squareFnSup_def, hsup]
    exact div_le_div_of_nonneg_right hlp ENNReal.toReal_nonneg
  rw [haarMDSystem_ratio_eq_of_isOneRademacher (by linarith) a' h1 hnt'] at hratio_le
  exact hratio_le

/-- **Theorem 2 (Haar case)**: for `p ≥ 3` and all `n : ℕ`,
`A_{p,n}(Haar) = ‖n^{-1/2} ∑_{k=1}^n r_k‖_p`. -/
theorem A_haar_eq_rademacherUnitNorm {p : ℝ} (hp : 3 ≤ p) (n : ℕ) :
    A_haar p n = rademacherUnitNorm p n := by
  have hp0 : 0 < p := by linarith
  apply le_antisymm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hset : {r : ℝ | ∃ a : ℕ → ℝ,
          (haarMDSystem 0 a).Nontrivial ∧ r = (haarMDSystem 0 a).ratio p} = ∅ := by
        ext r; simp [not_nontrivial_zero_length]
      have hrad : rademacherUnitNorm p 0 = 0 := by rw [rademacherUnitNorm_def]; simp
      rw [A_haar_def, hset, Real.sSup_empty, hrad]
    · rw [A_haar_def]
      have hne : {r : ℝ | ∃ a : ℕ → ℝ,
          (haarMDSystem n a).Nontrivial ∧ r = (haarMDSystem n a).ratio p}.Nonempty := by
        let b : Fin n → ℝ := fun _ ↦ 1
        let a : ℕ → ℝ := fun m ↦ if h : 2 ≤ m ∧ Nat.log 2 (m - 1) < n
          then b ⟨Nat.log 2 (m - 1), h.2⟩ else 0
        refine ⟨(haarMDSystem n a).ratio p, a, ?_, rfl⟩
        rw [← rademacherMDSystem_eq_haarMDSystem n b]
        exact (rademacherMDSystem_nontrivial_iff n b).mpr ⟨⟨0, hn⟩, one_ne_zero⟩
      refine csSup_le hne ?_
      rintro r ⟨a, hnt, rfl⟩
      exact haarMDSystem_ratio_le_rademacherUnitNorm hp a hnt
  · exact (rademacherUnitNorm_le_A_rademacher hp0 n).trans (A_rademacher_le_A_haar hp0 n)

/-- **Theorem 2 (Rademacher case)**: for `p ≥ 3` and all `n : ℕ`,
`A_{p,n}(Rademacher) = ‖n^{-1/2} ∑_{k=1}^n r_k‖_p`. -/
theorem A_rademacher_eq_rademacherUnitNorm {p : ℝ} (hp : 3 ≤ p) (n : ℕ) :
    A_rademacher p n = rademacherUnitNorm p n := by
  have hp0 : 0 < p := by linarith
  exact le_antisymm
    ((A_rademacher_le_A_haar hp0 n).trans (A_haar_eq_rademacherUnitNorm hp n).le)
    (rademacherUnitNorm_le_A_rademacher hp0 n)

/-- **Theorem 2 (general dyadic MD-systems)**: for `p ≥ 3`, every nontrivial dyadic discrete
MD-system `d` on an arbitrary probability space `(X, μ)` satisfies
`U(d) ≤ ‖n^{-1/2} ∑_{k=1}^n r_k‖_p`. -/
theorem dyadic_ratio_le_rademacherUnitNorm {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 3 ≤ p) {n : ℕ} (d : DiscreteMDSystem μ n)
    (hdyad : d.filt.IsDyadic) (hnt : d.Nontrivial) :
    d.ratio p ≤ rademacherUnitNorm p n := by
  have hp0 : 0 < p := by linarith
  obtain ⟨a, _, _, hnt_iff, hratio⟩ := exists_haarMDSystem_of_isDyadic d hdyad
  rw [← hratio p hp0]
  exact haarMDSystem_ratio_le_rademacherUnitNorm hp a (hnt_iff.mpr hnt)

private lemma exists_ulift_unitRademacher (n : ℕ) (hn : 0 < n) (p : ℝ) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (d : DiscreteMDSystem μ n),
      (∀ m : ℕ, d.IsMRademacher m) ∧ d.Nontrivial ∧ d.ratio p = rademacherUnitNorm p n := by
  let b : Fin n → ℝ := fun _ ↦ 1
  let d := rademacherMDSystem n b
  let mX : MeasurableSpace (ULift.{u} UnitIco) := MeasurableSpace.comap ULift.down inferInstance
  have hm_down : Measurable (ULift.down : ULift.{u} UnitIco → UnitIco) := comap_measurable _
  have hm_up : Measurable (ULift.up : UnitIco → ULift.{u} UnitIco) := fun _ ⟨_, ht, h⟩ ↦ h ▸ ht
  let e : ULift.{u} UnitIco ≃ᵐ UnitIco :=
    ⟨⟨ULift.down, ULift.up, fun _ ↦ rfl, fun _ ↦ rfl⟩, hm_down, hm_up⟩
  let μ' : Measure (ULift.{u} UnitIco) := unitIcoMeasure.map ULift.up
  have hprob : IsProbabilityMeasure μ' :=
    ⟨by rw [Measure.map_apply hm_up MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmp_down : MeasurePreserving ULift.down μ' unitIcoMeasure :=
    ⟨hm_down, by rw [Measure.map_map hm_down hm_up]; exact Measure.map_id⟩
  have hmp_up : MeasurePreserving ULift.up unitIcoMeasure μ' := ⟨hm_up, rfl⟩
  let d' : DiscreteMDSystem μ' n :=
    { filt :=
        { atoms := fun k ↦ (fun A ↦ ULift.down ⁻¹' A) '' d.filt.atoms k
          atoms_zero := by rw [d.filt.atoms_zero, Set.image_singleton]; rfl
          countable := fun k ↦ (d.filt.countable k).image _
          nonempty := fun k _ ⟨A, hA, h⟩ ↦
            let ⟨x, hx⟩ := d.filt.nonempty k A hA; ⟨ULift.up x, h ▸ hx⟩
          measurable := fun k _ ⟨A, hA, h⟩ ↦ h ▸ (d.filt.measurable k A hA).preimage hm_down
          pairwiseDisjoint := fun k _ ⟨A, hA, hA'⟩ _ ⟨B, hB, hB'⟩ hne ↦
            hA' ▸ hB' ▸ (d.filt.pairwiseDisjoint k hA hB
              (fun h ↦ hne (hA' ▸ hB' ▸ h ▸ rfl))).preimage ULift.down
          sUnion_eq_univ := fun k ↦ Set.eq_univ_of_forall fun x ↦ by
            rcases Set.mem_sUnion.mp (by rw [d.filt.sUnion_eq_univ k]; trivial : x.down ∈ _) with
              ⟨A, hA, hxA⟩
            exact ⟨ULift.down ⁻¹' A, ⟨A, hA, rfl⟩, hxA⟩
          refines := fun k _ ⟨B, hB, hB'⟩ ↦
            let ⟨A, hA, hBA⟩ := d.filt.refines k B hB
            ⟨ULift.down ⁻¹' A, ⟨A, hA, rfl⟩, hB' ▸ Set.preimage_mono hBA⟩ }
      diff := fun k x ↦ d.diff k x.down
      const_on_atom := by
        rintro k _ ⟨B, hB, rfl⟩
        obtain ⟨c, hc⟩ := d.const_on_atom k B hB; exact ⟨c, fun x hx ↦ hc x.down hx⟩
      integrable := fun k ↦ hmp_down.integrable_comp_of_integrable (d.integrable k)
      integral_zero := by
        rintro k _ ⟨V, hV, rfl⟩
        rw [← integral_indicator ((d.filt.measurable k.castSucc V hV).preimage hm_down)]
        change ∫ x, (ULift.down ⁻¹' V).indicator (fun y : ULift.{u} UnitIco ↦ d.diff k y.down) x
            ∂(unitIcoMeasure.map e.symm) = 0
        rw [e.symm.measurableEmbedding.integral_map]
        have hcomp : (fun x : UnitIco ↦ (ULift.down ⁻¹' V).indicator
            (fun y : ULift.{u} UnitIco ↦ d.diff k y.down) (e.symm x)) =
            V.indicator (d.diff k) := by
          ext x; by_cases hx : x ∈ V <;> simp [hx, e]
        rw [hcomp, integral_indicator (d.filt.measurable k.castSucc V hV)]
        exact d.integral_zero k V hV }
  have hdyad' : d'.filt.IsDyadic := by
    rw [DiscretePartitionFiltration.isDyadic_iff, DiscretePartitionFiltration.isKDyadic_iff]
    rintro k hk _ ⟨V, hV, rfl⟩
    have hd_dyad : d.filt.IsDyadic := by
      dsimp only [d]; rw [rademacherMDSystem_filt]; exact dyadicPartitionFiltration_isDyadic n
    rcases (d.filt.isKDyadic_iff n).mp (d.filt.isDyadic_iff.mp hd_dyad) k hk V hV with
      ⟨V₁, V₂, hV₁, hV₂, hdisj, hunion, hμ₁, hμ₂⟩
    have hmeas_eq : ∀ {A : Set UnitIco}, MeasurableSet A →
        μ' (ULift.down ⁻¹' A) = unitIcoMeasure A :=
      fun hA ↦ Measure.map_apply hm_up (hA.preimage hm_down)
    refine ⟨ULift.down ⁻¹' V₁, ULift.down ⁻¹' V₂, ⟨V₁, hV₁, rfl⟩, ⟨V₂, hV₂, rfl⟩,
      hdisj.preimage ULift.down, by rw [← Set.preimage_union, hunion], ?_, ?_⟩
    · rw [hmeas_eq (d.filt.measurable k.succ V₁ hV₁), hmeas_eq (d.filt.measurable k.castSucc V hV),
        hμ₁]
    · rw [hmeas_eq (d.filt.measurable k.succ V₂ hV₂), hmeas_eq (d.filt.measurable k.castSucc V hV),
        hμ₂]
  have hmrad' : ∀ m : ℕ, d'.IsMRademacher m := fun _ ↦
    ⟨hdyad', fun _ _ _ ↦ ⟨1, fun k _ x _ ↦ by
      dsimp only [d', d]; rw [rademacherMDSystem_diff, show b k = 1 from rfl, one_mul,
        abs_rademacherFun_eq_one k.1 x.down.2]⟩⟩
  have hlp : d'.lpNorm p = d.lpNorm p := by
    have hsum : d'.sumDiff = d.sumDiff ∘ ULift.down := by
      funext x; simp [DiscreteMDSystem.sumDiff_apply, d']
    rw [DiscreteMDSystem.lpNorm_def, DiscreteMDSystem.lpNorm_def, hsum,
      eLpNorm_comp_measurePreserving d.measurable_sumDiff.aestronglyMeasurable hmp_down]
  have hsup : d'.eSquareFnSup = d.eSquareFnSup := by
    have hstep : ∀ (k : Fin n) (x : ULift.{u} UnitIco),
        d'.eStepMax k x = d.eStepMax k x.down := fun k x ↦ by
      have hatom : d'.filt.atomAt k.castSucc x = ULift.down ⁻¹' d.filt.atomAt k.castSucc x.down :=
        d'.filt.atomAt_eq_of_mem k.castSucc
          ⟨d.filt.atomAt k.castSucc x.down, d.filt.atomAt_mem k.castSucc x.down, rfl⟩
          (d.filt.mem_atomAt k.castSucc x.down)
      rw [DiscreteMDSystem.eStepMax_def, DiscreteMDSystem.eStepMax_def, hatom]
      have hcomp : (ULift.down ⁻¹' d.filt.atomAt k.castSucc x.down).indicator (d'.diff k) =
          ((d.filt.atomAt k.castSucc x.down).indicator (d.diff k)) ∘ ULift.down := by
        funext y; by_cases hy : y.down ∈ d.filt.atomAt k.castSucc x.down <;> simp [hy, d']
      rw [hcomp]
      exact eLpNorm_comp_measurePreserving
        ((d.stronglyMeasurable_diff k).indicator
          (d.filt.measurable k.castSucc _
            (d.filt.atomAt_mem k.castSucc x.down))).aestronglyMeasurable hmp_down
    have hcww : d'.eCwwSquareFn = d.eCwwSquareFn ∘ ULift.down := by
      funext x; simp only [DiscreteMDSystem.eCwwSquareFn_def, Function.comp_apply, hstep]
    rw [DiscreteMDSystem.eSquareFnSup_def, DiscreteMDSystem.eSquareFnSup_def, hcww]
    exact le_antisymm
      (essSup_le_of_ae_le _ (hmp_down.quasiMeasurePreserving.ae (ae_le_essSup)))
      (essSup_le_of_ae_le _ (hmp_up.quasiMeasurePreserving.ae
        (ae_le_essSup (f := d.eCwwSquareFn ∘ ULift.down))))
  have hd_nt : d.Nontrivial := (rademacherMDSystem_nontrivial_iff n b).mpr ⟨⟨0, hn⟩, one_ne_zero⟩
  have hsq : d.squareFnSup = Real.sqrt n := by rw [rademacherMDSystem_squareFnSup]; simp [b]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hd_ratio : d.ratio p = rademacherUnitNorm p n := by
    rw [DiscreteMDSystem.ratio_def, DiscreteMDSystem.lpNorm_def, hsq, rademacherUnitNorm_def]
    have hscale : (fun x : UnitIco ↦ (Real.sqrt n)⁻¹ * ∑ k : Fin n, rademacherFun (k.1 + 1) x.1) =
        (Real.sqrt n)⁻¹ • d.sumDiff := by funext x; simp [DiscreteMDSystem.sumDiff_apply, d, b]
    rw [hscale, eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hsqrt_pos.le),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hsqrt_pos.le), div_eq_inv_mul]
  refine ⟨ULift.{u} UnitIco, mX, μ', hprob, d', hmrad', ?_, ?_⟩
  · rw [DiscreteMDSystem.nontrivial_iff, hsup]
    exact (DiscreteMDSystem.nontrivial_iff d).mp hd_nt
  · rw [DiscreteMDSystem.ratio_def, DiscreteMDSystem.squareFnSup_def, hsup, hlp,
      ← DiscreteMDSystem.squareFnSup_def, ← DiscreteMDSystem.ratio_def, hd_ratio]

private lemma A_const_prop_eq_rademacherUnitNorm_of_bounds {p : ℝ} (hp : 3 ≤ p) (n : ℕ)
    (P : ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X}, DiscreteMDSystem μ n → Prop)
    (hdyad : ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
      (d : DiscreteMDSystem μ n), P d → d.filt.IsDyadic)
    (hwit : ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
      (d : DiscreteMDSystem μ n), (∀ m : ℕ, d.IsMRademacher m) → P d) :
    A_const_prop.{u} n P p = rademacherUnitNorm p n := by
  have hp0 : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hset : {r : ℝ | ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
        (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ 0),
        P d ∧ d.Nontrivial ∧ r = d.ratio p} = ∅ := by
      ext r; simp [not_nontrivial_zero_length]
    rw [A_const_prop_def, hset, Real.sSup_empty, rademacherUnitNorm_def]; simp
  · obtain ⟨X, mX, μ, hμ, d, hmrad, hnt, hratio⟩ := exists_ulift_unitRademacher.{u} n hn p
    rw [A_const_prop_def]
    apply le_antisymm
    · refine csSup_le ⟨d.ratio p, X, mX, μ, hμ, d, hwit d hmrad, hnt, rfl⟩ ?_
      rintro r ⟨_, _, _, _, d', hP', hnt', rfl⟩
      exact dyadic_ratio_le_rademacherUnitNorm hp d' (hdyad d' hP') hnt'
    · rw [← hratio]
      exact le_csSup (bddAbove_ratios_prop.{u} n P hp0)
        ⟨X, mX, μ, hμ, d, hwit d hmrad, hnt, rfl⟩

/-- **Theorem 2 (`A_const_prop` over dyadic MD-systems)**: for `p ≥ 3` and all `n : ℕ`,
`A_{p,n}(dyadic) = ‖n^{-1/2} ∑_{k=1}^n r_k‖_p`. -/
theorem A_const_dyadic_eq_rademacherUnitNorm {p : ℝ} (hp : 3 ≤ p) (n : ℕ) :
    A_const_prop.{u} n (fun d ↦ d.filt.IsDyadic) p = rademacherUnitNorm p n :=
  A_const_prop_eq_rademacherUnitNorm_of_bounds.{u} hp n _ (fun _ h ↦ h) (fun _ h ↦ (h 1).1)

/-- **Theorem 2 (`A_const_prop` over `m`-Rademacher MD-systems)**: for `p ≥ 3` and all `n, m : ℕ`,
`A_{p,n}(m-Rademacher) = ‖n^{-1/2} ∑_{k=1}^n r_k‖_p`. -/
theorem A_const_mRademacher_eq_rademacherUnitNorm {p : ℝ} (hp : 3 ≤ p) (n m : ℕ) :
    A_const_prop.{u} n (fun d ↦ d.IsMRademacher m) p = rademacherUnitNorm p n :=
  A_const_prop_eq_rademacherUnitNorm_of_bounds.{u} hp n _ (fun _ h ↦ h.1) (fun _ h ↦ h m)

/-- Equality `A_{p,n}(m-Rademacher) = A_{p,n}((m - 1)-Rademacher)` for `p ≥ 3` and all `n, m`. -/
theorem A_const_mRademacher_eq_pred {p : ℝ} (hp : 3 ≤ p) (n m : ℕ) :
    A_const_prop.{u} n (fun d ↦ d.IsMRademacher m) p =
      A_const_prop.{u} n (fun d ↦ d.IsMRademacher (m - 1)) p := by
  rw [A_const_mRademacher_eq_rademacherUnitNorm.{u} hp n m,
    A_const_mRademacher_eq_rademacherUnitNorm.{u} hp n (m - 1)]

end

end Papers.arxiv_2401_16153

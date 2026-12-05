module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Frank Redig and Berend van Tol,
"Non-equilibrium steady states with a spatial Markov structure", arXiv:2411.11425 (v1),
https://arxiv.org/abs/2411.11425. Original paper copyright (c) 2025 Frank Redig and
Berend van Tol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2411_11425/README.md.
-/

public import Papers.arxiv_2411_11425.ProductForm
public import Papers.arxiv_2411_11425.TransitionOperators

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Support of Densities and Symmetry Propagation

This module formalizes Subsection 2.2 (Proposition 2.7) and Section 3 (Proposition 3.2 and
Remark 3.3) of Frank Redig and Berend van Tol, *"Non-equilibrium steady states with a spatial
Markov structure"* (`arXiv:2411.11425v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_11425.orderedSimplex_nonempty`: nonemptiness of `orderedSimplex n a b`.
* `Papers.arxiv_2411_11425.IsTwoSidedMarkov.support_siteMarginal_first_eq_uIoo`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.support_siteMarginal_first_eq_uIoo_of_one`,
  `Papers.arxiv_2411_11425.IsTwoSidedMarkov.support_siteMarginal_eq_uIoo`,
  `Papers.arxiv_2411_11425.IsTwoSidedMarkov.siteMarginal_pos_of_mem_uIoo`,
  `Papers.arxiv_2411_11425.IsTwoSidedMarkov.condDensity_eq_of_mem_uIoo`: full support
  `Set.uIoo a b`, marginal positivity, and conditional-density factorization.
* `Papers.arxiv_2411_11425.IsTwoSidedMarkov.support_eq_orderedSimplex`,
  `Papers.arxiv_2411_11425.IsTwoSidedMarkov.apply_pos_of_mem_orderedSimplex`,
  `Papers.arxiv_2411_11425.IsTwoSidedMarkov.apply_eq_zero_of_notMem_orderedSimplex`: support
  characterization $\mathrm{supp}(\Lambda^n_{a,b}) = \Delta^n_{a,b}$.
* `Papers.arxiv_2411_11425.IsTwoSidedMarkov.siteMarginal_first_div_last_eq`,
  `Papers.arxiv_2411_11425.IsTwoSidedMarkov.isSymmetricFamily_of_one`,
  `Papers.arxiv_2411_11425.IsTwoSidedMarkov.isSymmetricFamily_of_eq_one`: endpoint separability
  and symmetry propagation from $\Lambda^1_{a,b} = \Lambda^1_{b,a}$.

## Source correspondence & notes

* Section 3, Prop. 3.2 (`\label{prop:supp_lambdas}`, lines 548–623),
  Remark 3.3 (lines 625–635); Subsec. 2.2, Prop. 2.7 (`\label{prop:propagation_sym}`, 416–465).
* Source notes: None.
-/

public section

namespace Papers.arxiv_2411_11425

open MeasureTheory

private lemma pos_of_mem_uIoo' {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Set.uIoo a b) :
    0 < x := lt_trans (lt_min ha hb) hx.1
private lemma ne_left_of_mem_uIoo' {a b x : ℝ} (hx : x ∈ Set.uIoo a b) : a ≠ x :=
  fun h ↦ Set.left_notMem_uIoo (h ▸ hx)
private lemma ne_right_of_mem_uIoo' {a b x : ℝ} (hx : x ∈ Set.uIoo a b) : x ≠ b :=
  fun h ↦ Set.right_notMem_uIoo (h ▸ hx)
private lemma midpoint_mem_uIoo {a b : ℝ} (hab : a ≠ b) : (a + b) / 2 ∈ Set.uIoo a b := by
  rcases lt_or_gt_of_ne hab with h | h <;> [rw [Set.uIoo_of_lt h]; rw [Set.uIoo_of_gt h]] <;>
    constructor <;> linarith
private lemma uIoo_left_subset' {a b x : ℝ} (hx : x ∈ Set.uIoo a b) : Set.uIoo a x ⊆ Set.uIoo a b :=
  Set.Ioo_subset_Ioo (le_inf inf_le_left hx.1.le) (sup_le le_sup_left hx.2.le)
private lemma uIoo_right_subset' {a b x : ℝ} (hx : x ∈ Set.uIoo a b) :
    Set.uIoo x b ⊆ Set.uIoo a b :=
  Set.Ioo_subset_Ioo (le_inf hx.1.le inf_le_right) (sup_le hx.2.le le_sup_right)
private lemma mem_uIoo_right_of_mem_uIoo_left {a b x y : ℝ}
    (hy : y ∈ Set.uIoo a b) (hx : x ∈ Set.uIoo a y) : y ∈ Set.uIoo x b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Set.uIoo_of_lt hab] at hy; rw [Set.uIoo_of_lt hy.1] at hx
    rw [Set.uIoo_of_lt (lt_trans hx.2 hy.2)]; exact ⟨hx.2, hy.2⟩
  · simp at hy
  · rw [Set.uIoo_of_gt hba] at hy; rw [Set.uIoo_of_gt hy.2] at hx
    rw [Set.uIoo_of_gt (lt_trans hy.1 hx.1)]; exact ⟨hy.1, hx.1⟩
private lemma neg_mem_orderedSimplex {n : ℕ} {a b : ℝ} {θ : Fin n → ℝ} :
    (fun i ↦ -θ i) ∈ orderedSimplex n (-a) (-b) ↔ θ ∈ orderedSimplex n a b := by
  have aux {u v : ℝ} (h : u < v) {φ : Fin n → ℝ} :
      (fun i ↦ -φ i) ∈ orderedSimplex n (-u) (-v) ↔ φ ∈ orderedSimplex n u v := by
    rw [mem_orderedSimplex_of_lt h, mem_orderedSimplex_of_gt (neg_lt_neg h)]
    exact and_congr (forall_congr' fun _ ↦ ⟨fun p ↦ ⟨by linarith [p.2], by linarith [p.1]⟩,
      fun p ↦ ⟨by linarith [p.2], by linarith [p.1]⟩⟩)
      ⟨fun p _ _ hij ↦ by linarith [p hij], fun p _ _ hij ↦ by linarith [p hij]⟩
  rcases lt_trichotomy a b with h | rfl | h
  · exact aux h
  · simp
  · simpa using (aux (neg_lt_neg h) (φ := fun i ↦ -θ i)).symm

/-- For any `n : ℕ` and distinct boundary parameters `a ≠ b`, `orderedSimplex n a b` is nonempty. -/
theorem orderedSimplex_nonempty (n : ℕ) {a b : ℝ} (hab : a ≠ b) :
    (orderedSimplex n a b).Nonempty := by
  have hlt_ne : ∀ {u v : ℝ}, u < v → (orderedSimplex n u v).Nonempty := fun {u v} huv ↦ by
    refine ⟨fun i : Fin n ↦ u + (((i.val : ℝ) + 1) / ((n : ℝ) + 1)) * (v - u), ?_⟩
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [mem_orderedSimplex_of_lt huv]; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have ht1 : 0 < ((i.val : ℝ) + 1) / ((n : ℝ) + 1) := by positivity
      have ht2 : ((i.val : ℝ) + 1) / ((n : ℝ) + 1) < 1 :=
        (div_lt_one hn).mpr (by exact_mod_cast Nat.add_lt_add_right i.isLt 1)
      exact ⟨by linarith [mul_pos ht1 (sub_pos.mpr huv)], by nlinarith⟩
    · linarith [mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (show (i.val : ℝ) + 1 <
        (j.val : ℝ) + 1 by exact_mod_cast Nat.add_lt_add_right hij 1) hn) (sub_pos.mpr huv)]
  rcases lt_or_gt_of_ne hab with h | h
  · exact hlt_ne h
  · obtain ⟨φ, hφ⟩ := hlt_ne (neg_lt_neg h)
    exact ⟨fun i ↦ -φ i, neg_mem_orderedSimplex.mp (by simpa using hφ)⟩

section SupportAndSymmetry
variable {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}

private lemma exists_uIoo_left_pos_measure {a b : ℝ} (hab : a ≠ b) {S : Set ℝ}
    (hS : S ⊆ Set.uIoo a b) (hpos : 0 < volume S) :
    ∃ z₁ ∈ Set.uIoo a b, 0 < volume (S ∩ Set.uIoo a z₁) := by
  let u : ℕ → ℝ := fun r ↦ b + (a - b) / ((r : ℝ) + 2)
  have hu_mem : ∀ r : ℕ, u r ∈ Set.uIoo a b := fun r ↦ by
    have hrpos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
    rcases lt_or_gt_of_ne hab with h | h <;> [rw [Set.uIoo_of_lt h]; rw [Set.uIoo_of_gt h]] <;>
      constructor <;> simp only [u] <;> nlinarith [div_mul_cancel₀ (a - b) hrpos.ne']
  have hcov : S ⊆ ⋃ r : ℕ, S ∩ Set.uIoo a (u r) := fun z hz ↦ by
    have hzI := hS hz; obtain ⟨r, hr⟩ := exists_nat_gt (|b - a| / |b - z|)
    have hrpos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
    refine Set.mem_iUnion.mpr ⟨r, hz, ?_⟩
    rcases lt_or_gt_of_ne hab with h | h
    · rw [Set.uIoo_of_lt h] at hzI
      rw [abs_of_pos (sub_pos.mpr h), abs_of_pos (sub_pos.mpr hzI.2)] at hr
      have hlt' : (b - a) / ((r : ℝ) + 2) < b - z := (div_lt_iff₀ hrpos).mpr <| by
        linarith [(div_lt_iff₀ (sub_pos.mpr hzI.2)).mp (hr.trans (lt_add_of_pos_right _ two_pos))]
      rw [Set.uIoo_of_lt (by have := hu_mem r; rw [Set.uIoo_of_lt h] at this; exact this.1)]
      exact ⟨hzI.1, by simp only [u]; linarith [show (a - b) / ((r : ℝ) + 2) =
        -((b - a) / ((r : ℝ) + 2)) by ring]⟩
    · rw [Set.uIoo_of_gt h] at hzI
      rw [abs_of_neg (sub_neg.mpr h), abs_of_neg (sub_neg.mpr hzI.1), neg_sub, neg_sub] at hr
      have hlt' : (a - b) / ((r : ℝ) + 2) < z - b := (div_lt_iff₀ hrpos).mpr <| by
        linarith [(div_lt_iff₀ (sub_pos.mpr hzI.1)).mp (hr.trans (lt_add_of_pos_right _ two_pos))]
      rw [Set.uIoo_of_gt (by have := hu_mem r; rw [Set.uIoo_of_gt h] at this; exact this.2)]
      exact ⟨by simp only [u]; linarith, hzI.2⟩
  by_contra! hzero; exact hpos.ne' (measure_mono_null hcov
    (measure_iUnion_null fun r ↦ nonpos_iff_eq_zero.mp (hzero (u r) (hu_mem r))))
private lemma exists_closer_uIoo {a b x₀ z₁ : ℝ} (hab : a ≠ b)
    (hx₀ : x₀ ∈ Set.uIoo a b) (hz₁ : z₁ ∈ Set.uIoo a b) :
    ∃ w ∈ Set.uIoo a b, Set.uIoo w b ⊆ Set.uIoo x₀ b ∧
      ∀ y ∈ Set.uIoo w b, x₀ ∈ Set.uIoo a y ∧ z₁ ∈ Set.uIoo a y := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [Set.uIoo_of_lt hlt] at hx₀ hz₁
    refine ⟨max x₀ z₁, by rw [Set.uIoo_of_lt hlt]; exact ⟨lt_of_lt_of_le hx₀.1 (le_max_left _ _),
      max_lt hx₀.2 hz₁.2⟩, ?_, fun y hy ↦ ?_⟩
    · rw [Set.uIoo_of_lt (max_lt hx₀.2 hz₁.2), Set.uIoo_of_lt hx₀.2]
      exact Set.Ioo_subset_Ioo_left (le_max_left _ _)
    · rw [Set.uIoo_of_lt (max_lt hx₀.2 hz₁.2)] at hy
      rw [Set.uIoo_of_lt (lt_trans hx₀.1 (lt_of_le_of_lt (le_max_left _ _) hy.1))]
      exact ⟨⟨hx₀.1, lt_of_le_of_lt (le_max_left _ _) hy.1⟩,
        ⟨hz₁.1, lt_of_le_of_lt (le_max_right _ _) hy.1⟩⟩
  · rw [Set.uIoo_of_gt hgt] at hx₀ hz₁
    refine ⟨min x₀ z₁, by rw [Set.uIoo_of_gt hgt]; exact ⟨lt_min hx₀.1 hz₁.1,
      lt_of_le_of_lt (min_le_left _ _) hx₀.2⟩, ?_, fun y hy ↦ ?_⟩
    · rw [Set.uIoo_of_gt (lt_min hx₀.1 hz₁.1), Set.uIoo_of_gt hx₀.1]
      exact Set.Ioo_subset_Ioo_right (min_le_left _ _)
    · rw [Set.uIoo_of_gt (lt_min hx₀.1 hz₁.1)] at hy
      rw [Set.uIoo_of_gt (lt_trans (lt_of_lt_of_le hy.2 (min_le_left _ _)) hx₀.2)]
      exact ⟨⟨lt_of_lt_of_le hy.2 (min_le_left _ _), hx₀.2⟩,
        ⟨lt_of_lt_of_le hy.2 (min_le_right _ _), hz₁.2⟩⟩
private lemma raising_integrand_nonneg (hΛ : IsSiteDensityFamily Λ) {n : ℕ} (i : Fin n)
    (hi : i.val + 1 < n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (x y : ℝ) :
    0 ≤ siteMarginal Λ n i a b y * siteMarginal Λ (n - 1 - i.val) ⟨0, by omega⟩ y b x := by
  by_cases hy : y ∈ Set.uIoo a b
  · exact mul_nonneg (hΛ.siteMarginal_nonneg i ha hb hab y) (hΛ.siteMarginal_nonneg ⟨0, by omega⟩
      (pos_of_mem_uIoo' ha hb hy) hb (ne_right_of_mem_uIoo' hy) x)
  · rw [hΛ.siteMarginal_eq_zero_of_notMem_uIoo i ha hb hab hy, zero_mul]
private lemma lowering_integrand_nonneg (hΛ : IsSiteDensityFamily Λ) {n : ℕ} (i : Fin n)
    (hi : 1 ≤ i.val) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (x y : ℝ) :
    0 ≤ siteMarginal Λ n i a b y * siteMarginal Λ i.val ⟨i.val - 1, by omega⟩ a y x := by
  by_cases hy : y ∈ Set.uIoo a b
  · exact mul_nonneg (hΛ.siteMarginal_nonneg i ha hb hab y) (hΛ.siteMarginal_nonneg
      ⟨i.val - 1, by omega⟩ ha (pos_of_mem_uIoo' ha hb hy) (ne_left_of_mem_uIoo' hy) x)
  · rw [hΛ.siteMarginal_eq_zero_of_notMem_uIoo i ha hb hab hy, zero_mul]

/-- For a two-sided Markov family `Λ`, the support of `siteMarginal Λ n 0 a b` equals
`Set.uIoo a b` for every `n ≥ 1` and distinct `a, b > 0`. -/
theorem IsTwoSidedMarkov.support_siteMarginal_first_eq_uIoo (hM : IsTwoSidedMarkov Λ)
    {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Function.support (siteMarginal Λ n ⟨0, hn⟩ a b) = Set.uIoo a b := by
  induction n generalizing a b with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · exact hM.support_siteMarginal_one_eq_uIoo ha hb hab
    · have hΛ := hM.isSiteDensityFamily; have hEq := hM.hasTwoSidedMarkovEq
      have hi0 : (⟨0, hn⟩ : Fin (m + 2)).val + 1 < m + 2 := by simp
      have hi1 : 1 ≤ (⟨1, by omega⟩ : Fin (m + 2)).val := le_rfl
      have hsub : Function.support (siteMarginal Λ (m + 2) ⟨0, hn⟩ a b) ⊆ Set.uIoo a b :=
        fun x hx ↦ by_contra fun h ↦ hx (hΛ.siteMarginal_eq_zero_of_notMem_uIoo ⟨0, hn⟩ ha hb hab h)
      refine Set.Subset.antisymm hsub fun x₀ hx₀ ↦ ?_
      have hf_pos : 0 < volume (Function.support (siteMarginal Λ (m + 2) ⟨0, hn⟩ a b)) :=
        (integral_pos_iff_support_of_nonneg (hΛ.siteMarginal_nonneg ⟨0, hn⟩ ha hb hab)
          (hΛ.integrable_siteMarginal ⟨0, hn⟩ ha hb hab)).mp
          (by rw [hΛ.integral_siteMarginal_eq_one ⟨0, hn⟩ ha hb hab]; exact zero_lt_one)
      by_contra hfx₀_mem
      have hf_eq_low : ∫ y : ℝ, siteMarginal Λ (m + 2) ⟨1, by omega⟩ a b y *
          siteMarginal Λ 1 ⟨0, by omega⟩ a y x₀ = 0 := by
        have htr := hΛ.siteMarginal_pred_eq_loweringOp hEq ⟨1, by omega⟩ hi1 ha hb hab x₀
        rw [loweringOp_def] at htr; exact htr.symm.trans (Function.notMem_support.mp hfx₀_mem)
      have hlow_null := ae_iff.mp ((integral_eq_zero_iff_of_nonneg
        (lowering_integrand_nonneg hΛ ⟨1, by omega⟩ hi1 ha hb hab x₀)
        (hΛ.integrable_lowering_integrand hEq ⟨1, by omega⟩ hi1 ha hb hab x₀)).mp hf_eq_low)
      have hg_tail_null : volume (Function.support (siteMarginal Λ (m + 2) ⟨1, by omega⟩ a b) ∩
          Set.uIoo x₀ b) = 0 := measure_mono_null (fun y ⟨hyg, hyI⟩ ↦ by
        have hy_ab := uIoo_right_subset' hx₀ hyI
        have hx₀_ay : x₀ ∈ Set.uIoo a y := by
          rw [Set.uIoo_comm]
          exact mem_uIoo_right_of_mem_uIoo_left (by rwa [Set.uIoo_comm]) (by rwa [Set.uIoo_comm])
        have hx₀_supp : x₀ ∈ Function.support (siteMarginal Λ 1 0 a y) := by
          rw [hM.support_siteMarginal_one_eq_uIoo ha (pos_of_mem_uIoo' ha hb hy_ab)
            (ne_left_of_mem_uIoo' hy_ab)]; exact hx₀_ay
        exact mul_ne_zero hyg hx₀_supp) hlow_null
      obtain ⟨z₁, hz₁I, hz₁_pos⟩ := exists_uIoo_left_pos_measure hab hsub hf_pos
      obtain ⟨w, hwI, hw_sub1, hw_sub2⟩ := exists_closer_uIoo hab hx₀ hz₁I
      have hIoo_sub : Set.uIoo w b ⊆
          Function.support (siteMarginal Λ (m + 2) ⟨1, by omega⟩ a b) ∩ Set.uIoo x₀ b :=
        fun y hyw ↦ ⟨Function.mem_support.mpr (ne_of_gt (by
          rw [hΛ.siteMarginal_succ_eq_raisingOp hEq ⟨0, hn⟩ hi0 ha hb hab y, raisingOp_def]
          refine (integral_pos_iff_support_of_nonneg
            (raising_integrand_nonneg hΛ ⟨0, hn⟩ hi0 ha hb hab y)
            (hΛ.integrable_raising_integrand hEq ⟨0, hn⟩ hi0 ha hb hab y)).mpr
            (lt_of_lt_of_le hz₁_pos (measure_mono fun z ⟨hzf, hzI⟩ ↦ ?_))
          have hy_ab := uIoo_right_subset' hwI hyw
          have hz_ab := uIoo_left_subset' hy_ab (uIoo_left_subset' (hw_sub2 y hyw).2 hzI)
          have hy_supp : y ∈ Function.support (siteMarginal Λ (m + 1) ⟨0, by omega⟩ z b) := by
            rw [ih (by omega) (pos_of_mem_uIoo' ha hb hz_ab) hb (ne_right_of_mem_uIoo' hz_ab)]
            exact mem_uIoo_right_of_mem_uIoo_left hy_ab (uIoo_left_subset' (hw_sub2 y hyw).2 hzI)
          exact mul_ne_zero hzf hy_supp)), hw_sub1 hyw⟩
      have hw_null : volume (Set.uIoo w b) = 0 := measure_mono_null hIoo_sub hg_tail_null
      rw [Set.uIoo, Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hw_null
      exact not_lt_of_ge hw_null (min_lt_max.mpr (ne_right_of_mem_uIoo' hwI))
/-- If `Λ` satisfies the two-sided Markov equation and `Λ 1 a b` has support `Set.uIoo a b`, then
every first marginal `siteMarginal Λ n 0 a b` has support `Set.uIoo a b`. -/
theorem IsSiteDensityFamily.support_siteMarginal_first_eq_uIoo_of_one
    (hΛ : IsSiteDensityFamily Λ) (hEq : HasTwoSidedMarkovEq Λ)
    (h1 : ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
      Function.support (fun x ↦ Λ 1 a b (fun _ ↦ x)) = Set.uIoo a b)
    {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Function.support (siteMarginal Λ n ⟨0, hn⟩ a b) = Set.uIoo a b :=
  (isTwoSidedMarkov_iff.mpr ⟨hΛ, hEq, h1⟩).support_siteMarginal_first_eq_uIoo hn ha hb hab
/-- Every site marginal `siteMarginal Λ n j a b` of a two-sided Markov family has support
`Set.uIoo a b` for distinct `a, b > 0`. -/
theorem IsTwoSidedMarkov.support_siteMarginal_eq_uIoo (hM : IsTwoSidedMarkov Λ)
    {n : ℕ} (j : Fin n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Function.support (siteMarginal Λ n j a b) = Set.uIoo a b := by
  have hΛ := hM.isSiteDensityFamily; have hEq := hM.hasTwoSidedMarkovEq
  rcases j with ⟨d, hd⟩; induction d with
  | zero => exact hM.support_siteMarginal_first_eq_uIoo (by omega) ha hb hab
  | succ d ih =>
    refine Set.Subset.antisymm (fun x hx ↦ by_contra fun h ↦
      hx (hΛ.siteMarginal_eq_zero_of_notMem_uIoo ⟨d + 1, hd⟩ ha hb hab h))
      fun x hx ↦ Function.mem_support.mpr (ne_of_gt ?_)
    rw [hΛ.siteMarginal_succ_eq_raisingOp hEq ⟨d, by omega⟩ hd ha hb hab x, raisingOp_def]
    refine (integral_pos_iff_support_of_nonneg (raising_integrand_nonneg hΛ ⟨d, by omega⟩ hd ha hb
      hab x) (hΛ.integrable_raising_integrand hEq ⟨d, by omega⟩ hd ha hb hab x)).mpr ?_
    have hvol : 0 < volume (Set.uIoo a x) := by
      rw [Set.uIoo, Real.volume_Ioo, ENNReal.ofReal_pos, sub_pos]
      exact min_lt_max.mpr (ne_left_of_mem_uIoo' hx)
    refine lt_of_lt_of_le hvol (measure_mono fun y hy ↦ ?_)
    have hy_ab := uIoo_left_subset' hx hy
    have hy1 : y ∈ Function.support (siteMarginal Λ n ⟨d, by omega⟩ a b) :=
      (ih (by omega)).symm ▸ hy_ab
    have hx2 : x ∈ Function.support (siteMarginal Λ (n - 1 - d) ⟨0, by omega⟩ y b) := by
      rw [hM.support_siteMarginal_first_eq_uIoo (by omega) (pos_of_mem_uIoo' ha hb hy_ab) hb
        (ne_right_of_mem_uIoo' hy_ab)]; exact mem_uIoo_right_of_mem_uIoo_left hx hy
    exact mul_ne_zero hy1 hx2
/-- Strict positivity of `siteMarginal Λ n j a b x` for `x ∈ Set.uIoo a b`. -/
theorem IsTwoSidedMarkov.siteMarginal_pos_of_mem_uIoo (hM : IsTwoSidedMarkov Λ)
    {n : ℕ} (j : Fin n) {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hx : x ∈ Set.uIoo a b) : 0 < siteMarginal Λ n j a b x :=
  lt_of_le_of_ne (hM.isSiteDensityFamily.siteMarginal_nonneg j ha hb hab x)
    (Function.mem_support.mp ((hM.support_siteMarginal_eq_uIoo j ha hb hab).symm ▸ hx)).symm
/-- Conditional-density factorization on `(Set.uIoo a b)^n`. -/
theorem IsTwoSidedMarkov.condDensity_eq_of_mem_uIoo (hM : IsTwoSidedMarkov Λ)
    {n : ℕ} (j : Fin n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {θ : Fin n → ℝ} (hθ : ∀ i, θ i ∈ Set.uIoo a b) :
    condDensity Λ n j a b θ =
      Λ j.val a (θ j) (prefixTuple j θ) * Λ (n - 1 - j.val) (θ j) b (suffixTuple j θ) :=
  hM.hasTwoSidedMarkovEq.condDensity_eq j ha hb hab hθ
    ((hM.support_siteMarginal_eq_uIoo j ha hb hab).symm ▸ hθ j)
private lemma mem_orderedSimplex_succ_iff {k : ℕ} {a b : ℝ} (hab : a ≠ b) (θ : Fin (k + 1) → ℝ) :
    θ ∈ orderedSimplex (k + 1) a b ↔ θ ⟨0, Nat.succ_pos k⟩ ∈ Set.uIoo a b ∧
      suffixTuple ⟨0, Nat.succ_pos k⟩ θ ∈ orderedSimplex k (θ ⟨0, Nat.succ_pos k⟩) b := by
  let j0 : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  have hlt_case : ∀ {u v : ℝ} (huv : u < v) (φ : Fin (k + 1) → ℝ),
      φ ∈ orderedSimplex (k + 1) u v ↔
        φ j0 ∈ Set.Ioo u v ∧ suffixTuple j0 φ ∈ orderedSimplex k (φ j0) v := fun {u v} huv φ ↦ by
    have hs : ∀ r : Fin k, suffixTuple j0 φ r = φ r.succ := fun r ↦ by
      simp only [suffixTuple_apply, j0]; congr 1; ext; simp [Nat.add_comm]
    rw [mem_orderedSimplex_of_lt huv]; refine ⟨fun ⟨hI, hm⟩ ↦ ?_, fun ⟨h0I, hsuf⟩ ↦ ?_⟩
    · rw [mem_orderedSimplex_of_lt (hI j0).2]
      exact ⟨hI j0, fun r ↦ by rw [hs r]; exact ⟨hm (Fin.mk_lt_mk.mpr (by omega)), (hI r.succ).2⟩,
        fun r₁ r₂ hr ↦ by rw [hs r₁, hs r₂]; exact hm (Fin.succ_lt_succ_iff.mpr hr)⟩
    · rw [mem_orderedSimplex_of_lt h0I.2] at hsuf; rcases hsuf with ⟨hsI, hsm⟩
      refine ⟨fun i ↦ Fin.cases h0I (fun r ↦ ⟨lt_trans h0I.1 (by rw [← hs]; exact (hsI r).1),
        by rw [← hs]; exact (hsI r).2⟩) i, fun i j hij ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨r₁, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨r₂, rfl⟩
      · exact absurd hij (lt_irrefl _)
      · have hr := hsI r₂; rw [hs r₂] at hr; exact hr.1
      · exact absurd hij (Nat.not_lt_zero _)
      · have hm := hsm (Fin.succ_lt_succ_iff.mp hij); rwa [hs r₁, hs r₂] at hm
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [Set.uIoo_of_lt hlt]; exact hlt_case hlt θ
  · rw [← neg_mem_orderedSimplex, hlt_case (neg_lt_neg hgt) (fun i ↦ -θ i), Set.uIoo_of_gt hgt]
    refine and_congr ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩ ?_
    have hsuf : suffixTuple j0 (fun i ↦ -θ i) = fun r : Fin k ↦ -(suffixTuple j0 θ r) := by
      ext r; rw [suffixTuple_apply, suffixTuple_apply]
    exact (congrArg (· ∈ orderedSimplex k (-θ j0) (-b)) hsuf).to_iff.trans neg_mem_orderedSimplex
/-- For a two-sided Markov family `Λ`, `1 ≤ n`, and distinct `a, b > 0`, the support of `Λ n a b`
is `orderedSimplex n a b`. -/
theorem IsTwoSidedMarkov.support_eq_orderedSimplex (hM : IsTwoSidedMarkov Λ)
    {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Function.support (Λ n a b) = orderedSimplex n a b := by
  have hΛ := hM.isSiteDensityFamily; have hEq := hM.hasTwoSidedMarkovEq
  induction n generalizing a b with
  | zero => omega
  | succ m ih =>
    rcases m with _ | k
    · ext θ; have huniq : ∀ i : Fin (0 + 1), i = 0 := fun i ↦ Fin.ext (by omega)
      have hsupp1 := Set.ext_iff.mp (hM.support_one_eq_uIoo ha hb hab) (θ 0)
      simp only [Function.mem_support] at hsupp1 ⊢
      rw [show θ = fun _ ↦ θ 0 from funext fun i ↦ congrArg θ (huniq i)]
      change Λ 1 a b (fun _ ↦ θ 0) ≠ 0 ↔ _; rw [hsupp1, mem_orderedSimplex]
      exact ⟨fun h0 ↦ ⟨fun i ↦ by simpa [huniq i] using h0, (lt_or_gt_of_ne hab).imp
        (fun hlt ↦ ⟨hlt, fun i j hij ↦ absurd ((huniq i).trans (huniq j).symm) hij.ne⟩)
        (fun hgt ↦ ⟨hgt, fun i j hij ↦ absurd ((huniq i).trans (huniq j).symm) hij.ne⟩)⟩,
        fun h ↦ h.1 0⟩
    · ext θ; rw [mem_orderedSimplex_succ_iff hab θ, Function.mem_support]
      have hmark := hΛ.markov_eq_all hEq ⟨0, Nat.succ_pos (k + 1)⟩ ha hb hab θ
      rw [hΛ.zero_apply, mul_one] at hmark; rw [hmark, mul_ne_zero_iff]
      rw [show (siteMarginal Λ (k + 1 + 1) ⟨0, Nat.succ_pos (k + 1)⟩ a b
          (θ ⟨0, Nat.succ_pos (k + 1)⟩) ≠ 0 ↔ θ ⟨0, Nat.succ_pos (k + 1)⟩ ∈ Set.uIoo a b) by
        rw [← Function.mem_support,
          hM.support_siteMarginal_first_eq_uIoo (Nat.succ_pos (k + 1)) ha hb hab]]
      refine and_congr_right fun hθ0 ↦ ?_; change Λ (k + 1) _ _ _ ≠ 0 ↔ _
      rw [← Function.mem_support,
        ih (Nat.succ_pos k) (pos_of_mem_uIoo' ha hb hθ0) hb (ne_right_of_mem_uIoo' hθ0)]

/-- Strict positivity of `Λ n a b θ` for every `θ ∈ orderedSimplex n a b`. -/
theorem IsTwoSidedMarkov.apply_pos_of_mem_orderedSimplex (hM : IsTwoSidedMarkov Λ)
    {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {θ : Fin n → ℝ} (hθ : θ ∈ orderedSimplex n a b) : 0 < Λ n a b θ :=
  lt_of_le_of_ne (hM.isSiteDensityFamily.apply_nonneg ha hb hab θ)
    (Function.mem_support.mp ((hM.support_eq_orderedSimplex hn ha hb hab).symm ▸ hθ)).symm

/-- `Λ n a b θ = 0` outside `orderedSimplex n a b`. -/
theorem IsTwoSidedMarkov.apply_eq_zero_of_notMem_orderedSimplex (hM : IsTwoSidedMarkov Λ)
    {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {θ : Fin n → ℝ} (hθ : θ ∉ orderedSimplex n a b) : Λ n a b θ = 0 :=
  Function.notMem_support.mp ((hM.support_eq_orderedSimplex hn ha hb hab).symm ▸ hθ)

private lemma symm_level_all (hΛ : IsSiteDensityFamily Λ) {k : ℕ}
    (hk_sym : ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin k → ℝ,
      (∀ i, θ i ∈ Set.uIoo a b) → Λ k a b θ = Λ k b a (θ ∘ Fin.rev))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (θ : Fin k → ℝ) :
    Λ k a b θ = Λ k b a (θ ∘ Fin.rev) := by
  by_cases hθ : ∀ i, θ i ∈ Set.uIoo a b
  · exact hk_sym ha hb hab θ hθ
  · push Not at hθ; obtain ⟨i, hi⟩ := hθ
    rw [hΛ.apply_eq_zero_of_notMem_uIoo ha hb hab ⟨i, hi⟩,
      hΛ.apply_eq_zero_of_notMem_uIoo hb ha hab.symm ⟨i.rev, by simpa [Set.uIoo_comm b a] using hi⟩]
private lemma siteMarginal_rev_of_level_symm (hΛ : IsSiteDensityFamily Λ) {k : ℕ}
    (hk_sym : ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin k → ℝ,
      (∀ i, θ i ∈ Set.uIoo a b) → Λ k a b θ = Λ k b a (θ ∘ Fin.rev))
    (j : Fin k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (x : ℝ) :
    siteMarginal Λ k j a b x = siteMarginal Λ k j.rev b a x := by
  rw [siteMarginal_def, siteMarginal_def, ← integral_updateCoord_comp_rev j x (Λ k b a)]
  simp_rw [symm_level_all hΛ hk_sym ha hb hab (updateCoord j x _)]
private lemma apply_eq_one_of_zero (hΛ : IsSiteDensityFamily Λ) {m : ℕ} (hm : m = 0)
    (a b : ℝ) (θ : Fin m → ℝ) : Λ m a b θ = 1 := by subst hm; exact hΛ.zero_apply a b θ

private lemma siteMarginal_first_mul_eq (hM : IsTwoSidedMarkov Λ)
    {k : ℕ} (hk : 1 ≤ k) {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hy : y ∈ Set.uIoo a b) (hx : x ∈ Set.uIoo a y) :
    siteMarginal Λ (k + 1) ⟨0, by omega⟩ a b x * siteMarginal Λ k ⟨k - 1, by omega⟩ x b y =
      siteMarginal Λ (k + 1) ⟨k, by omega⟩ a b y * siteMarginal Λ k ⟨0, hk⟩ a y x := by
  have hΛ := hM.isSiteDensityFamily; have hEq := hM.hasTwoSidedMarkovEq
  have hx_ab := uIoo_left_subset' hy hx
  have hy_pos := pos_of_mem_uIoo' ha hb hy; have hx_pos := pos_of_mem_uIoo' ha hb hx_ab
  have hay := ne_left_of_mem_uIoo' hy; have hxb := ne_right_of_mem_uIoo' hx_ab
  have hxy := ne_right_of_mem_uIoo' hx; obtain ⟨mid, hmid⟩ := orderedSimplex_nonempty (k - 1) hxy
  let θ : Fin (k + 1) → ℝ := fun i ↦ if h0 : i.val = 0 then x else if hk' : i.val = k then y
    else mid ⟨i.val - 1, by have := i.isLt; omega⟩
  have hθ_uIoo : ∀ i, θ i ∈ Set.uIoo a b := fun i ↦ by
    dsimp [θ]; split_ifs
    · exact hx_ab
    · exact hy
    · exact uIoo_left_subset' hy (uIoo_right_subset' hx ((mem_orderedSimplex.mp hmid).1 _))
  have hθ0 : θ ⟨0, Nat.succ_pos k⟩ = x := by simp [θ]
  have hθk : θ ⟨k, Nat.lt_succ_self k⟩ = y := by
    change (if h0 : k = 0 then x else if hk' : k = k then y else _) = y; simp [show k ≠ 0 by omega]
  have hmid_eq : prefixTuple (⟨k - 1, by omega⟩ : Fin k) (suffixTuple ⟨0, Nat.succ_pos k⟩ θ) =
      mid := funext fun r ↦ by
    rw [prefixTuple_apply, suffixTuple_apply]; dsimp [θ]
    split_ifs <;> [omega; (have := r.isLt; omega); (congr 1; ext; dsimp; omega)]
  have hmid_eq2 : suffixTuple (⟨0, hk⟩ : Fin k) (prefixTuple ⟨k, Nat.lt_succ_self k⟩ θ) = mid :=
    (by ext r; rw [suffixTuple_apply, prefixTuple_apply, prefixTuple_apply, suffixTuple_apply] :
      suffixTuple (⟨0, hk⟩ : Fin k) (prefixTuple ⟨k, Nat.lt_succ_self k⟩ θ) =
        prefixTuple (⟨k - 1, by omega⟩ : Fin k) (suffixTuple ⟨0, Nat.succ_pos k⟩ θ)).trans hmid_eq
  have hf1 : Λ (k + 1) a b θ = siteMarginal Λ (k + 1) ⟨0, Nat.succ_pos k⟩ a b x *
      (siteMarginal Λ k ⟨k - 1, by omega⟩ x b y * Λ (k - 1) x y mid) := by
    have hm1 := hEq.apply ⟨0, Nat.succ_pos k⟩ ha hb hab hθ_uIoo
    rw [hθ0, hΛ.zero_apply, mul_one] at hm1
    let s1 : Fin k → ℝ := suffixTuple ⟨0, Nat.succ_pos k⟩ θ
    have hm2 := hΛ.markov_eq_all hEq (⟨k - 1, by omega⟩ : Fin k) hx_pos hb hxb s1
    have hs1_k : s1 ⟨k - 1, by omega⟩ = y := by
      simp only [s1, suffixTuple_apply]; rw [show (⟨0 + 1 + (k - 1), by omega⟩ : Fin (k + 1)) =
        ⟨k, Nat.lt_succ_self k⟩ by ext; dsimp; omega, hθk]
    rw [apply_eq_one_of_zero hΛ (m := k - 1 - (⟨k - 1, by omega⟩ : Fin k).val) (by dsimp; omega),
      mul_one, hs1_k, hmid_eq] at hm2
    exact hm1.trans (congrArg (siteMarginal Λ (k + 1) ⟨0, Nat.succ_pos k⟩ a b x * ·) hm2)
  have hf2 : Λ (k + 1) a b θ = siteMarginal Λ (k + 1) ⟨k, Nat.lt_succ_self k⟩ a b y *
      (siteMarginal Λ k ⟨0, hk⟩ a y x * Λ (k - 1) x y mid) := by
    have hm1 := hEq.apply ⟨k, Nat.lt_succ_self k⟩ ha hb hab hθ_uIoo
    rw [apply_eq_one_of_zero hΛ (m := k + 1 - 1 - (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).val)
      (by dsimp; omega), mul_one, hθk] at hm1
    have hm2 := hΛ.markov_eq_all hEq (⟨0, hk⟩ : Fin k) ha hy_pos hay
      (prefixTuple ⟨k, Nat.lt_succ_self k⟩ θ)
    rw [hΛ.zero_apply, mul_one, (prefixTuple_apply _ _ _).trans hθ0, hmid_eq2] at hm2
    exact hm1.trans (congrArg (siteMarginal Λ (k + 1) ⟨k, Nat.lt_succ_self k⟩ a b y * ·) hm2)
  have hmid_ne : Λ (k - 1) x y mid ≠ 0 := by
    rcases Nat.eq_zero_or_pos (k - 1) with hz | hpos
    · rw [apply_eq_one_of_zero hΛ hz]; exact one_ne_zero
    · exact (hM.apply_pos_of_mem_orderedSimplex hpos hx_pos hy_pos hxy hmid).ne'
  exact mul_right_cancel₀ hmid_ne (by linarith [hf1, hf2])

/-- Endpoint marginal separability identity for two-sided Markov families. -/
theorem IsTwoSidedMarkov.siteMarginal_first_div_last_eq (hM : IsTwoSidedMarkov Λ)
    {k : ℕ} (hk : 1 ≤ k) {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hy : y ∈ Set.uIoo a b) (hx : x ∈ Set.uIoo a y) :
    siteMarginal Λ (k + 1) ⟨0, by omega⟩ a b x / siteMarginal Λ (k + 1) ⟨k, by omega⟩ a b y =
      siteMarginal Λ k ⟨0, hk⟩ a y x / siteMarginal Λ k ⟨k - 1, by omega⟩ x b y := by
  have hx_ab := uIoo_left_subset' hy hx
  rw [div_eq_div_iff
    (hM.siteMarginal_pos_of_mem_uIoo (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ha hb hab hy).ne'
    (hM.siteMarginal_pos_of_mem_uIoo (⟨k - 1, by omega⟩ : Fin k) (pos_of_mem_uIoo' ha hb hx_ab)
      hb (ne_right_of_mem_uIoo' hx_ab) (mem_uIoo_right_of_mem_uIoo_left hy hx)).ne']
  linarith [siteMarginal_first_mul_eq hM hk ha hb hab hy hx]

private lemma cross_mul_cancel {A B C D P Q : ℝ} (hP : P ≠ 0)
    (h1 : A * P = B * Q) (h2 : C * Q = D * P) : A * C = B * D :=
  mul_right_cancel₀ hP (by linear_combination C * h1 + B * h2)
private lemma ratio_mul_cancel {a₁ a₂ b₁ b₂ c d : ℝ} (hc : c ≠ 0)
    (h1 : a₁ * c = d * b₁) (h2 : a₂ * c = d * b₂) : a₁ * b₂ = b₁ * a₂ :=
  mul_right_cancel₀ hc (by linear_combination b₂ * h1 - b₁ * h2)

/-- If `Λ` is two-sided Markov and `Λ 1 a b = Λ 1 b a` on `Set.uIoo a b`, then `Λ` is symmetric. -/
theorem IsTwoSidedMarkov.isSymmetricFamily_of_one (hM : IsTwoSidedMarkov Λ)
    (h1 : ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ x ∈ Set.uIoo a b,
      Λ 1 a b (fun _ ↦ x) = Λ 1 b a (fun _ ↦ x)) : IsSymmetricFamily Λ := by
  have hΛ := hM.isSiteDensityFamily; have hEq := hM.hasTwoSidedMarkovEq
  rw [isSymmetricFamily_iff]; intro n hn; induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · intro a b ha hb hab θ hθ
      have huniq : ∀ i : Fin (0 + 1), i = 0 := fun i ↦ Fin.ext (by omega)
      rw [show θ ∘ Fin.rev = fun _ ↦ θ 0 from funext fun i ↦ congrArg θ (huniq i.rev),
        show θ = fun _ ↦ θ 0 from funext fun i ↦ congrArg θ (huniq i)]
      exact h1 ha hb hab (θ 0) (hθ 0)
    · have hk : 1 ≤ m + 1 := Nat.succ_pos m
      have hk_sym : ∀ {a' b' : ℝ}, 0 < a' → 0 < b' → a' ≠ b' → ∀ φ : Fin (m + 1) → ℝ,
          (∀ i, φ i ∈ Set.uIoo a' b') → Λ (m + 1) a' b' φ = Λ (m + 1) b' a' (φ ∘ Fin.rev) :=
        fun ha' hb' hab' φ hφ ↦ ih hk ha' hb' hab' φ hφ
      intro a b ha hb hab
      have hcross : ∀ {x y : ℝ}, y ∈ Set.uIoo a b → x ∈ Set.uIoo a y →
          siteMarginal Λ (m + 2) ⟨0, by omega⟩ a b x * siteMarginal Λ (m + 2) ⟨0, by omega⟩ b a y =
            siteMarginal Λ (m + 2) ⟨m + 1, by omega⟩ a b y *
              siteMarginal Λ (m + 2) ⟨m + 1, by omega⟩ b a x := fun {x y} hy hx ↦ by
        have hx_ab := uIoo_left_subset' hy hx
        have hx_ba : x ∈ Set.uIoo b a := Set.uIoo_comm a b ▸ hx_ab
        have hy_bx : y ∈ Set.uIoo b x := Set.uIoo_comm x b ▸ mem_uIoo_right_of_mem_uIoo_left hy hx
        have hy_pos := pos_of_mem_uIoo' ha hb hy; have hx_pos := pos_of_mem_uIoo' ha hb hx_ab
        have hay := ne_left_of_mem_uIoo' hy; have hxb := ne_right_of_mem_uIoo' hx_ab
        have eq1 := siteMarginal_first_mul_eq hM hk ha hb hab hy hx
        have eq2 := siteMarginal_first_mul_eq hM hk hb ha hab.symm hx_ba hy_bx
        rw [show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ from rfl] at eq1 eq2
        rw [(siteMarginal_rev_of_level_symm hΛ hk_sym ⟨0, hk⟩ ha hy_pos hay x).trans
            (congrArg (fun j : Fin (m + 1) ↦ siteMarginal Λ (m + 1) j y a x)
              (show (⟨0, hk⟩ : Fin (m + 1)).rev = ⟨m, by omega⟩ by ext; simp [Fin.rev])),
          (siteMarginal_rev_of_level_symm hΛ hk_sym ⟨m, by omega⟩ hx_pos hb hxb y).trans
            (congrArg (fun j : Fin (m + 1) ↦ siteMarginal Λ (m + 1) j b x y)
              (show (⟨m, by omega⟩ : Fin (m + 1)).rev = ⟨0, hk⟩ by ext; simp [Fin.rev]))] at eq1
        exact cross_mul_cancel (hM.siteMarginal_pos_of_mem_uIoo
          (⟨0, hk⟩ : Fin (m + 1)) hb hx_pos hxb.symm hy_bx).ne' eq1 eq2
      have hprod_all : ∀ x z : ℝ,
          siteMarginal Λ (m + 2) ⟨0, by omega⟩ a b x *
              siteMarginal Λ (m + 2) ⟨m + 1, by omega⟩ b a z =
            siteMarginal Λ (m + 2) ⟨m + 1, by omega⟩ b a x *
              siteMarginal Λ (m + 2) ⟨0, by omega⟩ a b z := fun x z ↦ by
        by_cases hx : x ∈ Set.uIoo a b
        · by_cases hz : z ∈ Set.uIoo a b
          · obtain ⟨w, hw, _, hwy⟩ := exists_closer_uIoo hab hx hz
            have hy_wb := midpoint_mem_uIoo (ne_right_of_mem_uIoo' hw)
            have hy_ab := uIoo_right_subset' hw hy_wb
            have hy_ba : (w + b) / 2 ∈ Set.uIoo b a := by rwa [Set.uIoo_comm]
            exact ratio_mul_cancel (hM.siteMarginal_pos_of_mem_uIoo
              (⟨0, by omega⟩ : Fin (m + 2)) hb ha hab.symm hy_ba).ne'
              (hcross hy_ab (hwy _ hy_wb).1) (hcross hy_ab (hwy _ hy_wb).2)
          · have hz_ba : z ∉ Set.uIoo b a := by rwa [Set.uIoo_comm]
            rw [hΛ.siteMarginal_eq_zero_of_notMem_uIoo ⟨0, by omega⟩ ha hb hab hz,
              hΛ.siteMarginal_eq_zero_of_notMem_uIoo ⟨m + 1, by omega⟩ hb ha hab.symm hz_ba,
              mul_zero, mul_zero]
        · have hx_ba : x ∉ Set.uIoo b a := by rwa [Set.uIoo_comm]
          rw [hΛ.siteMarginal_eq_zero_of_notMem_uIoo ⟨0, by omega⟩ ha hb hab hx,
            hΛ.siteMarginal_eq_zero_of_notMem_uIoo ⟨m + 1, by omega⟩ hb ha hab.symm hx_ba,
            zero_mul, zero_mul]
      have hmarg_eq : ∀ x : ℝ, siteMarginal Λ (m + 2) ⟨0, by omega⟩ a b x =
          siteMarginal Λ (m + 2) ⟨m + 1, by omega⟩ b a x := fun x ↦ by
        have hint := congrArg (∫ z : ℝ, · z) (funext (hprod_all x)); dsimp only at hint
        rwa [integral_const_mul, integral_const_mul,
          hΛ.integral_siteMarginal_eq_one (⟨m + 1, by omega⟩ : Fin (m + 2)) hb ha hab.symm,
          hΛ.integral_siteMarginal_eq_one (⟨0, by omega⟩ : Fin (m + 2)) ha hb hab,
          mul_one, mul_one] at hint
      intro θ hθ
      have hθ_ba : ∀ i, (θ ∘ Fin.rev) i ∈ Set.uIoo b a := fun i ↦ by
        simpa [Set.uIoo_comm b a] using hθ i.rev
      have hm_lhs := hEq.apply (⟨0, by omega⟩ : Fin (m + 2)) ha hb hab hθ
      rw [hΛ.zero_apply, mul_one] at hm_lhs
      have hm_rhs := hEq.apply (⟨m + 1, by omega⟩ : Fin (m + 2)) hb ha hab.symm hθ_ba
      rw [apply_eq_one_of_zero hΛ
        (m := m + 2 - 1 - (⟨m + 1, by omega⟩ : Fin (m + 2)).val) (by dsimp; omega),
        mul_one] at hm_rhs
      have hrev_k : (θ ∘ Fin.rev) ⟨m + 1, by omega⟩ = θ ⟨0, by omega⟩ :=
        congrArg θ (by ext; simp [Fin.rev])
      have hpre_eq : prefixTuple ⟨m + 1, by omega⟩ (θ ∘ Fin.rev) =
          suffixTuple ⟨0, by omega⟩ θ ∘ Fin.rev := by
        ext r; simp only [prefixTuple_apply, Function.comp_apply, suffixTuple_apply]
        congr 1; ext; simp [Fin.rev]; omega
      have hih_suf := symm_level_all hΛ hk_sym (pos_of_mem_uIoo' ha hb (hθ ⟨0, by omega⟩)) hb
        (ne_right_of_mem_uIoo' (hθ ⟨0, by omega⟩)) (suffixTuple (⟨0, by omega⟩ : Fin (m + 2)) θ)
      change Λ (m + 2) a b θ = Λ (m + 2) b a (θ ∘ Fin.rev)
      rw [hm_lhs, hm_rhs]; dsimp only; rw [hrev_k, hpre_eq, hmarg_eq (θ ⟨0, by omega⟩)]
      exact congrArg (siteMarginal Λ (m + 2) ⟨m + 1, by omega⟩ b a (θ ⟨0, by omega⟩) * ·) hih_suf

/-- Symmetry propagation when `Λ 1 a b = Λ 1 b a` for all distinct `a, b > 0`. -/
theorem IsTwoSidedMarkov.isSymmetricFamily_of_eq_one (hM : IsTwoSidedMarkov Λ)
    (h1 : ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → Λ 1 a b = Λ 1 b a) : IsSymmetricFamily Λ :=
  hM.isSymmetricFamily_of_one fun ha hb hab x _ ↦ congrFun (h1 ha hb hab) (fun _ ↦ x)

end SupportAndSymmetry
end Papers.arxiv_2411_11425
end

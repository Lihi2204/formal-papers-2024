module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Avoidance
   of vincular patterns by Catalan words", arXiv:2405.12435 (v1),
   https://arxiv.org/abs/2405.12435. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2405_12435.SeriesEval

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Analytic Power-Series Majorants and Kernel Iteration for Subsection 3.2

This module formalizes the shared analytic power-series majorants, identity principle, and
bivariate functional-equation engine used in Subsection 3.2 of Toufik Mansour and Mark Shattuck,
*"Avoidance of vincular patterns by Catalan words"* (`arXiv:2405.12435v1`), proved under standard
Lean axioms:

- **Shifted binomial series and iterated linear equations** (`hasSum_choose_shift_pow`,
  `sum_pow_div_one_sub_pow`, `hasSum_iterated_linear_eq`).
- **Majorant series norms and formal-to-analytic identity principle** (`absSeries`, `seriesNorm`,
  `tsum_swap_nonneg`, `absSummableAt_inverse_one_sub`, `eq_of_evalAt_eq_on_Ioo`).
- **Unified bivariate functional-equation engine** (`bivarGF`, `summable_bivarGF`,
  `bivar_func_eq_of_rec`).

## Main declarations

- `Papers.arxiv_2405_12435.hasSum_choose_shift_pow`, `hasSum_iterated_linear_eq`
- `Papers.arxiv_2405_12435.absSeries`, `seriesNorm`, `tsum_swap_nonneg`
- `Papers.arxiv_2405_12435.absSummableAt_inverse_one_sub`, `eq_of_evalAt_eq_on_Ioo`
- `Papers.arxiv_2405_12435.bivarGF`, `summable_bivarGF`, `bivar_func_eq_of_rec`

## Source correspondence

- `main.tex`, Subsection 3.2 (The cases `21-2` and `21-3`):
  analytic generating-function infrastructure for `\label{21-2lem2}`, and `\label{21-3thm}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_12435

open Finset
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Shared analytic series majorants, identity principle, and kernel iteration -/

/-- Shifted binomial power series: for `|t| < 1` and `1 ≤ j`,
`∑_{k ≥ j+1} C(k - 2, j - 1) t^k = t^(j + 1) / (1 - t)^j`. -/
theorem hasSum_choose_shift_pow {t : ℝ} (ht : |t| < 1) {j : ℕ} (hj : 1 ≤ j) :
    HasSum (fun k : ℕ ↦
      (if j + 1 ≤ k then (Nat.choose (k - 2) (j - 1) : ℝ) else 0) * t ^ k)
      (t ^ (j + 1) / (1 - t) ^ j) := by
  rw [← hasSum_nat_add_iff' (j + 1)]
  have hfin : ∑ i ∈ Finset.range (j + 1),
      (if j + 1 ≤ i then (Nat.choose (i - 2) (j - 1) : ℝ) else 0) * t ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul]
  rw [hfin, sub_zero]
  have hgeom := (hasSum_choose_mul_geometric_of_norm_lt_one (j - 1)
    (r := t) (by simpa [Real.norm_eq_abs] using ht)).mul_left (t ^ (j + 1))
  rw [show (j - 1) + 1 = j by omega, mul_one_div] at hgeom
  convert hgeom using 1; ext d
  rw [ite_eq_left_iff.mpr fun h ↦ by omega, show d + (j + 1) - 2 = d + (j - 1) by omega, pow_add]
  ring

/-- Finite geometric sum `∑_{j=1}^m t^(j+1)/(1-t)^j = t^2/(1-2t) * (1 - (t/(1-t))^m)`. -/
theorem sum_pow_div_one_sub_pow {t : ℝ} (ht1 : 1 - t ≠ 0) (ht2 : 1 - 2 * t ≠ 0) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, t ^ (j + 1) / (1 - t) ^ j =
      t ^ 2 / (1 - 2 * t) * (1 - (t / (1 - t)) ^ m) := by
  let q := t / (1 - t)
  have hq_term : ∀ j : ℕ, t ^ (j + 1) / (1 - t) ^ j = t * q ^ j := fun j ↦ by
    dsimp only [q]; rw [div_pow, pow_succ' t j, mul_div_assoc]
  have hq_sum : (1 - q) * ∑ j ∈ Finset.Icc 1 m, q ^ j = q * (1 - q ^ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp), mul_add, ih, pow_succ]; ring
  have h1q : (1 - t) * (1 - q) = 1 - 2 * t := by dsimp only [q]; field_simp [ht1]; ring
  have htq : (1 - t) * (t * q) = t ^ 2 := by dsimp only [q]; field_simp [ht1]
  refine mul_left_cancel₀ ht2 ?_; simp_rw [hq_term, ← Finset.mul_sum]
  calc (1 - 2 * t) * (t * ∑ j ∈ Finset.Icc 1 m, q ^ j)
      = (1 - t) * t * ((1 - q) * ∑ j ∈ Finset.Icc 1 m, q ^ j) := by rw [← h1q]; ring
    _ = ((1 - t) * (t * q)) * (1 - q ^ m) := by rw [hq_sum]; ring
    _ = (1 - 2 * t) * (t ^ 2 / (1 - 2 * t) * (1 - q ^ m)) := by
        rw [htq, ← mul_assoc, mul_div_cancel₀ _ ht2]

/-- General kernel-iteration expansion: if `K j * F j = A j + B j * F (j + 1)` with `1 ≤ K j`,
`|B j| ≤ r < 1`, and `|F j| ≤ C_F`, then `F 0 = ∑' j, A j / K j * ∏ i ∈ range j, (B i / K i)`. -/
theorem hasSum_iterated_linear_eq {K A B F : ℕ → ℝ} {C_F r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ j : ℕ, K j * F j = A j + B j * F (j + 1))
    (hK : ∀ j : ℕ, 1 ≤ K j) (hB : ∀ j : ℕ, |B j| ≤ r) (hF : ∀ j : ℕ, |F j| ≤ C_F) :
    HasSum (fun j : ℕ ↦ A j / K j * ∏ i ∈ Finset.range j, (B i / K i)) (F 0) := by
  let P : ℕ → ℝ := fun j ↦ ∏ i ∈ Finset.range j, (B i / K i)
  have hP_le : ∀ j : ℕ, |P j| ≤ r ^ j := fun j ↦ by
    induction j with
    | zero => simp [P]
    | succ j ih =>
      simp only [P, Finset.prod_range_succ, abs_mul, pow_succ]
      have hKpos : 0 < K j := by linarith [hK j]
      refine mul_le_mul ih ?_ (abs_nonneg _) (pow_nonneg hr0 j)
      rw [abs_div, abs_of_pos hKpos]; exact (div_le_self (abs_nonneg _) (hK j)).trans (hB j)
  let g : ℕ → ℝ := fun j ↦ P j * F j
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (max C_F 0)) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, mul_comm (max C_F 0)]
    exact mul_le_mul (hP_le j) ((hF j).trans (le_max_left C_F 0)) (abs_nonneg _)
      (pow_nonneg hr0 j)
  have hshift : HasSum (fun j : ℕ ↦ g (j + 1)) (∑' j, g j - F 0) := by
    simpa [g, P] using (hasSum_nat_add_iff' 1).mpr hg_sum.hasSum
  have hdiff := hg_sum.hasSum.sub hshift; rw [sub_sub_cancel] at hdiff
  convert hdiff using 1; ext j
  have hKj : K j ≠ 0 := by linarith [hK j]
  have hF_eq : F j = A j / K j + B j / K j * F (j + 1) := by
    field_simp [hKj]; linarith [hstep j]
  simp only [g, P, Finset.prod_range_succ]; rw [hF_eq]; ring

/-- Coefficientwise absolute-value series `∑ |coeff n F| X^n` in `ℚ⟦X⟧`. -/
noncomputable def absSeries (F : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ |PowerSeries.coeff (R := ℚ) n F|

@[simp] theorem coeff_absSeries (F : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (R := ℚ) n (absSeries F) = |PowerSeries.coeff (R := ℚ) n F| :=
  PowerSeries.coeff_mk n _

theorem absSummableAt_absSeries_iff {F : ℚ⟦X⟧} {t : ℝ} :
    AbsSummableAt (absSeries F) |t| ↔ AbsSummableAt F t := by
  simp only [absSummableAt_def, coeff_absSeries, Rat.cast_abs]
  exact summable_congr fun n ↦ by rw [abs_mul, abs_mul, abs_abs, abs_pow, abs_pow, abs_abs]

/-- Absolute series majorant `∑' n, |(coeff n F : ℝ) * t ^ n|` for `F : ℚ⟦X⟧` at `t : ℝ`. -/
noncomputable def seriesNorm (F : ℚ⟦X⟧) (t : ℝ) : ℝ :=
  ∑' n : ℕ, |((PowerSeries.coeff (R := ℚ) n F) : ℝ) * t ^ n|

theorem seriesNorm_def (F : ℚ⟦X⟧) (t : ℝ) :
    seriesNorm F t = ∑' n : ℕ, |((PowerSeries.coeff (R := ℚ) n F) : ℝ) * t ^ n| := by
  unfold seriesNorm; rfl

theorem seriesNorm_eq_evalAt_absSeries (F : ℚ⟦X⟧) (t : ℝ) :
    seriesNorm F t = evalAt (absSeries F) |t| := by
  rw [seriesNorm_def, evalAt_def]; congr 1; ext n
  rw [coeff_absSeries, Rat.cast_abs, abs_mul, abs_pow]

theorem seriesNorm_nonneg (F : ℚ⟦X⟧) (t : ℝ) : 0 ≤ seriesNorm F t :=
  tsum_nonneg fun _ ↦ abs_nonneg _

theorem abs_evalAt_le_seriesNorm {F : ℚ⟦X⟧} {t : ℝ} (hF : AbsSummableAt F t) :
    |evalAt F t| ≤ seriesNorm F t := by
  rw [evalAt_def, seriesNorm_def, ← Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hF.norm

theorem absSummableAt_of_abs_le {F : ℚ⟦X⟧} {t s : ℝ} (hts : |t| ≤ |s|) (hF : AbsSummableAt F s) :
    AbsSummableAt F t ∧ seriesNorm F t ≤ seriesNorm F s := by
  rw [absSummableAt_def] at hF ⊢
  have hle : ∀ n : ℕ, |((PowerSeries.coeff (R := ℚ) n F) : ℝ) * t ^ n| ≤
      |((PowerSeries.coeff (R := ℚ) n F) : ℝ) * s ^ n| := fun n ↦ by
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) hts n) (abs_nonneg _)
  have hFt := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle hF
  exact ⟨hFt, hFt.tsum_le_tsum hle hF⟩

@[simp] theorem seriesNorm_C (q : ℚ) (t : ℝ) : seriesNorm (PowerSeries.C q) t = |(q : ℝ)| := by
  rw [seriesNorm_def, tsum_eq_single 0]; · simp
  intro n hn; simp [PowerSeries.coeff_C, hn]

@[simp] theorem seriesNorm_one (t : ℝ) : seriesNorm 1 t = 1 := by simpa using seriesNorm_C 1 t

@[simp] theorem seriesNorm_X_pow (k : ℕ) (t : ℝ) : seriesNorm (PowerSeries.X ^ k) t = |t| ^ k := by
  rw [seriesNorm_def, tsum_eq_single k]; · simp [PowerSeries.coeff_X_pow, abs_pow]
  intro n hn; simp [PowerSeries.coeff_X_pow, hn]

@[simp] theorem seriesNorm_X (t : ℝ) : seriesNorm PowerSeries.X t = |t| := by
  simpa using seriesNorm_X_pow 1 t

@[simp] theorem seriesNorm_neg (F : ℚ⟦X⟧) (t : ℝ) : seriesNorm (-F) t = seriesNorm F t := by
  simp [seriesNorm_def, neg_mul, abs_neg]

theorem seriesNorm_add_le {F G : ℚ⟦X⟧} {t : ℝ} (hF : AbsSummableAt F t) (hG : AbsSummableAt G t) :
    seriesNorm (F + G) t ≤ seriesNorm F t + seriesNorm G t := by
  have hFG := hF.add hG; rw [absSummableAt_def] at hF hG hFG
  rw [seriesNorm_def, seriesNorm_def, seriesNorm_def, ← hF.tsum_add hG]
  refine hFG.tsum_le_tsum (fun n ↦ ?_) (hF.add hG)
  rw [map_add, Rat.cast_add, add_mul]; exact abs_add_le _ _

theorem seriesNorm_sub_le {F G : ℚ⟦X⟧} {t : ℝ} (hF : AbsSummableAt F t) (hG : AbsSummableAt G t) :
    seriesNorm (F - G) t ≤ seriesNorm F t + seriesNorm G t := by
  rw [sub_eq_add_neg, ← seriesNorm_neg G t]; exact seriesNorm_add_le hF hG.neg

theorem seriesNorm_mul_le {F G : ℚ⟦X⟧} {t : ℝ} (hF : AbsSummableAt F t) (hG : AbsSummableAt G t) :
    seriesNorm (F * G) t ≤ seriesNorm F t * seriesNorm G t := by
  have hF' := absSummableAt_absSeries_iff.mpr hF; have hG' := absSummableAt_absSeries_iff.mpr hG
  have hFG' := absSummableAt_absSeries_iff.mpr (hF.mul hG)
  rw [seriesNorm_eq_evalAt_absSeries, seriesNorm_eq_evalAt_absSeries,
    seriesNorm_eq_evalAt_absSeries, ← evalAt_mul hF' hG', evalAt_def, evalAt_def]
  refine hFG'.summable.tsum_le_tsum (fun n ↦ ?_) (hF'.mul hG').summable
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [coeff_absSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact_mod_cast (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ by
    rw [coeff_absSeries, coeff_absSeries, abs_mul])

theorem seriesNorm_pow_le {F : ℚ⟦X⟧} {t : ℝ} (hF : AbsSummableAt F t) (k : ℕ) :
    seriesNorm (F ^ k) t ≤ seriesNorm F t ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (seriesNorm_mul_le (hF.pow k) hF).trans
      (mul_le_mul_of_nonneg_right ih (seriesNorm_nonneg F t))

theorem seriesNorm_prod_le {ι : Type*} (s : Finset ι) {F : ι → ℚ⟦X⟧} {t : ℝ}
    (hF : ∀ i ∈ s, AbsSummableAt (F i) t) :
    seriesNorm (∏ i ∈ s, F i) t ≤ ∏ i ∈ s, seriesNorm (F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' := hF a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, AbsSummableAt (F i) t := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (seriesNorm_mul_le ha' (absSummableAt_prod s hs')).trans
      (mul_le_mul_of_nonneg_left (ih hs') (seriesNorm_nonneg (F a) t))

/-- Tonelli-style swap for doubly indexed nonnegative real series. -/
theorem tsum_swap_nonneg {v : ℕ → ℕ → ℝ} (hv0 : ∀ k n, 0 ≤ v k n)
    (h1 : ∀ k, Summable fun n ↦ v k n) (h2 : Summable fun k ↦ ∑' n, v k n) :
    (∀ n, Summable fun k ↦ v k n) ∧ (Summable fun n ↦ ∑' k, v k n) ∧
      (∑' n, ∑' k, v k n) = ∑' k, ∑' n, v k n := by
  let u : ℕ × ℕ → ℝ := fun p ↦ v p.1 p.2
  have hu : Summable u := (summable_prod_of_nonneg fun p ↦ hv0 p.1 p.2).mpr ⟨h1, h2⟩
  have hswap := (summable_prod_of_nonneg fun p ↦ hv0 p.2 p.1).mp hu.prod_symm
  refine ⟨hswap.1, hswap.2, ?_⟩
  calc (∑' n, ∑' k, v k n)
      = ∑' p : ℕ × ℕ, u (p.2, p.1) := hu.prod_symm.tsum_prod.symm
    _ = ∑' p : ℕ × ℕ, u p := (Equiv.prodComm ℕ ℕ).tsum_eq u
    _ = ∑' k, ∑' n, v k n := hu.tsum_prod

private lemma absSummableAt_of_mul_one_sub_eq_one {W R : ℚ⟦X⟧} {s : ℝ}
    (h0 : PowerSeries.constantCoeff W = 0) (hmul_R : R * (1 - W) = 1)
    (hW : AbsSummableAt W s) (hnorm : seriesNorm W s < 1) :
    AbsSummableAt R s ∧ seriesNorm R s ≤ (1 - seriesNorm W s)⁻¹ := by
  have hcoeff_zero : ∀ {k n : ℕ}, n < k → PowerSeries.coeff (R := ℚ) n (W ^ k) = 0 := by
    intro k; induction k with
    | zero => intro n hnk; omega
    | succ k ih =>
      intro n hnk; rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_; have hp' := Finset.mem_antidiagonal.mp hp
      rcases eq_zero_or_pos p.2 with hp2 | _
      · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, h0, mul_zero]
      · rw [ih (by omega : p.1 < k), zero_mul]
  have hgeom_fin : ∀ N : ℕ, (1 - W) * (∑ k ∈ Finset.range (N + 1), W ^ k) = 1 - W ^ (N + 1) := by
    intro N; induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hcoeff_inv : ∀ n : ℕ, PowerSeries.coeff (R := ℚ) n R =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (R := ℚ) n (W ^ k) := fun n ↦ by
    have hmul := congr_arg (R * ·) (hgeom_fin n)
    rw [← mul_assoc, hmul_R, one_mul, mul_sub, mul_one] at hmul
    have hrem : PowerSeries.coeff (R := ℚ) n (R * W ^ (n + 1)) = 0 := by
      rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp' := Finset.mem_antidiagonal.mp hp
      rw [hcoeff_zero (by omega : p.2 < n + 1), mul_zero]
    have hc := congr_arg (PowerSeries.coeff (R := ℚ) n) hmul
    rw [map_sum, map_sub, hrem, sub_zero] at hc; exact hc.symm
  have hgeom : Summable fun k : ℕ ↦ seriesNorm W s ^ k :=
    summable_geometric_of_lt_one (seriesNorm_nonneg W s) hnorm
  have hdom : Summable fun k : ℕ ↦ seriesNorm (W ^ k) s :=
    Summable.of_nonneg_of_le (fun _ ↦ seriesNorm_nonneg _ _) (seriesNorm_pow_le hW) hgeom
  obtain ⟨hs1, hs2, htsum_eq⟩ := tsum_swap_nonneg
    (v := fun k n ↦ |((PowerSeries.coeff (R := ℚ) n (W ^ k)) : ℝ) * s ^ n|)
    (fun _ _ ↦ abs_nonneg _) (fun k ↦ (absSummableAt_def _ _).mp (hW.pow k))
    (hdom.congr fun k ↦ seriesNorm_def (W ^ k) s)
  have hterm_le : ∀ n : ℕ, |((PowerSeries.coeff (R := ℚ) n R) : ℝ) * s ^ n| ≤
      ∑' k : ℕ, |((PowerSeries.coeff (R := ℚ) n (W ^ k)) : ℝ) * s ^ n| := fun n ↦ by
    rw [hcoeff_inv n, Rat.cast_sum, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((hs1 n).sum_le_tsum (Finset.range (n + 1)) fun _ _ ↦ abs_nonneg _)
  have hInv_raw := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hs2
  refine ⟨(absSummableAt_def R s).mpr hInv_raw, ?_⟩
  calc seriesNorm R s
      ≤ ∑' n : ℕ, ∑' k : ℕ, |((PowerSeries.coeff (R := ℚ) n (W ^ k)) : ℝ) * s ^ n| := by
        rw [seriesNorm_def]; exact hInv_raw.tsum_le_tsum hterm_le hs2
    _ = ∑' k : ℕ, seriesNorm (W ^ k) s :=
        htsum_eq.trans (tsum_congr fun k ↦ (seriesNorm_def (W ^ k) s).symm)
    _ ≤ ∑' k : ℕ, seriesNorm W s ^ k := hdom.tsum_le_tsum (seriesNorm_pow_le hW) hgeom
    _ = (1 - seriesNorm W s)⁻¹ := tsum_geometric_of_lt_one (seriesNorm_nonneg W s) hnorm

/-- Neumann-series summability and norm bound for `Ring.inverse (1 - W)` when `constantCoeff W = 0`
and `seriesNorm W s < 1`. -/
theorem absSummableAt_inverse_one_sub {W : ℚ⟦X⟧} {s : ℝ}
    (h0 : PowerSeries.constantCoeff W = 0) (hW : AbsSummableAt W s) (hnorm : seriesNorm W s < 1) :
    IsUnit (1 - W) ∧ AbsSummableAt (Ring.inverse (1 - W)) s ∧
      seriesNorm (Ring.inverse (1 - W)) s ≤ (1 - seriesNorm W s)⁻¹ := by
  have hu : IsUnit (1 - W) := PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [map_sub, map_one, h0, sub_zero]; exact isUnit_one)
  exact ⟨hu, absSummableAt_of_mul_one_sub_eq_one h0 (Ring.inverse_mul_cancel _ hu) hW hnorm⟩

/-- Multiplication-inverse identity `Ring.inverse (A * B) = Ring.inverse A * Ring.inverse B` for
units in `ℚ⟦X⟧`. -/
theorem inverse_mul_of_isUnit {A B : ℚ⟦X⟧} (hA : IsUnit A) (hB : IsUnit B) :
    Ring.inverse (A * B) = Ring.inverse A * Ring.inverse B := by
  refine (hA.mul hB).mul_left_cancel ?_
  rw [Ring.mul_inverse_cancel _ (hA.mul hB),
    show A * B * (Ring.inverse A * Ring.inverse B) =
      (A * Ring.inverse A) * (B * Ring.inverse B) by ring,
    Ring.mul_inverse_cancel _ hA, Ring.mul_inverse_cancel _ hB, one_mul]

/-- Power-inverse identity `Ring.inverse (A ^ k) = Ring.inverse A ^ k` for a unit `A : ℚ⟦X⟧`. -/
theorem inverse_pow_of_isUnit {A : ℚ⟦X⟧} (hA : IsUnit A) (k : ℕ) :
    Ring.inverse (A ^ k) = Ring.inverse A ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, inverse_mul_of_isUnit (hA.pow k) hA, ih]

/-- Product-inverse identity `Ring.inverse (∏ i ∈ s, F i) = ∏ i ∈ s, Ring.inverse (F i)` for units
in `ℚ⟦X⟧`. -/
theorem inverse_prod_of_isUnit {ι : Type*} (s : Finset ι) {F : ι → ℚ⟦X⟧}
    (hF : ∀ i ∈ s, IsUnit (F i)) :
    IsUnit (∏ i ∈ s, F i) ∧ Ring.inverse (∏ i ∈ s, F i) = ∏ i ∈ s, Ring.inverse (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' := hF a (Finset.mem_insert_self a s)
    obtain ⟨hprod, hinv⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨ha'.mul hprod, by rw [inverse_mul_of_isUnit ha' hprod, hinv]⟩

/-- Identity principle for convergent `ℚ⟦X⟧` series: if `F` and `G` are absolutely summable at
`s > 0` and agree on `Set.Ioo 0 s`, then `F = G`. -/
theorem eq_of_evalAt_eq_on_Ioo {F G : ℚ⟦X⟧} {s : ℝ} (hs : 0 < s)
    (hF : AbsSummableAt F s) (hG : AbsSummableAt G s)
    (heq : ∀ t ∈ Set.Ioo 0 s, evalAt F t = evalAt G t) : F = G := by
  let shift : ℚ⟦X⟧ → ℕ → ℚ⟦X⟧ := fun H m ↦
    PowerSeries.mk fun n ↦ PowerSeries.coeff (R := ℚ) (n + m) H
  have hshift_abs : ∀ {H : ℚ⟦X⟧}, AbsSummableAt H s → ∀ m : ℕ, AbsSummableAt (shift H m) s := by
    intro H hH m; rw [absSummableAt_def] at hH ⊢
    refine (((summable_nat_add_iff m).mpr hH).mul_left (s ^ m)⁻¹).congr fun n ↦ ?_
    simp only [shift, PowerSeries.coeff_mk, pow_add, abs_mul, abs_of_pos hs, abs_pow]
    have hsm : s ^ m ≠ 0 := pow_ne_zero m hs.ne'
    field_simp [hsm]
  have hshift_eq : ∀ {H : ℚ⟦X⟧} {m : ℕ}, (∀ k < m, PowerSeries.coeff (R := ℚ) k H = 0) →
      H = PowerSeries.X ^ m * shift H m := by
    intro H m h0; ext k; rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hmk
    · simp [shift, Nat.sub_add_cancel hmk]
    · exact h0 k (by omega)
  have hconst_zero : ∀ {K : ℚ⟦X⟧}, AbsSummableAt K s → (∀ t ∈ Set.Ioo 0 s, evalAt K t = 0) →
      PowerSeries.coeff (R := ℚ) 0 K = 0 := by
    intro K hK hz
    let K₀ := K - PowerSeries.C (PowerSeries.coeff (R := ℚ) 0 K)
    have hK₀_eq : K₀ = PowerSeries.X ^ 1 * shift K₀ 1 := hshift_eq fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      dsimp only [K₀]
      rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C, sub_self]
    let K₁ := shift K₀ 1
    have hK_decomp : K = PowerSeries.C (PowerSeries.coeff (R := ℚ) 0 K) + PowerSeries.X * K₁ := by
      have : K₀ = PowerSeries.X * K₁ := by simpa [K₁] using hK₀_eq
      dsimp only [K₀] at this; linear_combination this
    have hK₁_s : AbsSummableAt K₁ s := hshift_abs (hK.sub (absSummableAt_C _ s)) 1
    set M := seriesNorm K₁ s; have hM0 : 0 ≤ M := seriesNorm_nonneg K₁ s
    by_contra hc_ne; set c := |((PowerSeries.coeff (R := ℚ) 0 K) : ℝ)|
    have hc_pos : 0 < c := abs_pos.mpr (Rat.cast_ne_zero.mpr hc_ne)
    let t := min (s / 2) (c / (2 * (M + 1)))
    have ht_pos : 0 < t := lt_min (by linarith) (div_pos hc_pos (by linarith))
    have ht_lt : t < s := (min_le_left _ _).trans_lt (by linarith)
    have ht_le_s : |t| ≤ |s| := by rw [abs_of_pos ht_pos, abs_of_pos hs]; exact ht_lt.le
    obtain ⟨hK₁_t, hnorm_t⟩ := absSummableAt_of_abs_le ht_le_s hK₁_s
    have h0_eval := hz t ⟨ht_pos, ht_lt⟩
    rw [hK_decomp, evalAt_add (absSummableAt_C _ t) ((absSummableAt_X t).mul hK₁_t),
      evalAt_C, evalAt_mul (absSummableAt_X t) hK₁_t, evalAt_X] at h0_eval
    have hc_le : c ≤ t * M := by
      have heq_neg : ((PowerSeries.coeff (R := ℚ) 0 K) : ℝ) = -(t * evalAt K₁ t) := by linarith
      calc c = |-(t * evalAt K₁ t)| := by rw [← heq_neg]
        _ = t * |evalAt K₁ t| := by rw [abs_neg, abs_mul, abs_of_pos ht_pos]
        _ ≤ t * M := mul_le_mul_of_nonneg_left
            ((abs_evalAt_le_seriesNorm hK₁_t).trans hnorm_t) ht_pos.le
    have hstrict := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (M + 1))).mp
      (min_le_right _ _ : t ≤ _)
    nlinarith
  let H := F - G; have hH_s : AbsSummableAt H s := hF.sub hG
  have hH_eval : ∀ t ∈ Set.Ioo 0 s, evalAt H t = 0 := fun t ht ↦ by
    have ht_le : |t| ≤ |s| := by rw [abs_of_pos ht.1, abs_of_pos hs]; exact ht.2.le
    rw [evalAt_sub (absSummableAt_of_abs_le ht_le hF).1 (absSummableAt_of_abs_le ht_le hG).1,
      heq t ht, sub_self]
  have hH_coeff : ∀ m : ℕ, PowerSeries.coeff (R := ℚ) m H = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hHm := hshift_eq ih; have hm_s := hshift_abs hH_s m
      have hm_eval : ∀ t ∈ Set.Ioo 0 s, evalAt (shift H m) t = 0 := fun t ht ↦ by
        have ht_le : |t| ≤ |s| := by rw [abs_of_pos ht.1, abs_of_pos hs]; exact ht.2.le
        have hmt := (absSummableAt_of_abs_le ht_le hm_s).1; have he := hH_eval t ht
        rw [hHm, evalAt_mul (absSummableAt_X_pow m t) hmt, evalAt_X_pow] at he
        exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero m ht.1.ne')
      simpa [shift] using hconst_zero hm_s hm_eval
  ext m; exact sub_eq_zero.mp (by simpa [H] using hH_coeff m)

/-- Shared bivariate generating function `∑_{n ≥ 1} (∑_{a=1}^n f n a · x^{a-1}) t^n`. -/
noncomputable def bivarGF (f : ℕ → ℕ → ℕ) (t x : ℝ) : ℝ :=
  ∑' n : ℕ, (∑ a ∈ Finset.Icc 1 (n + 1), (f (n + 1) a : ℝ) * x ^ (a - 1)) * t ^ (n + 1)

theorem bivarGF_def (f : ℕ → ℕ → ℕ) (t x : ℝ) :
    bivarGF f t x =
      ∑' n : ℕ, (∑ a ∈ Finset.Icc 1 (n + 1), (f (n + 1) a : ℝ) * x ^ (a - 1)) * t ^ (n + 1) := by
  unfold bivarGF; rfl

private lemma row_abs_le_six_pow {f : ℕ → ℕ → ℕ} {n : ℕ}
    (hf_sum : ∑ a ∈ Finset.Icc 1 n, f n a ≤ 4 ^ n) {x : ℝ} (hx : |x| ≤ 3 / 2) :
    ∑ a ∈ Finset.Icc 1 n, |(f n a : ℝ) * x ^ (a - 1)| ≤ 6 ^ n := by
  have h1 : ∑ a ∈ Finset.Icc 1 n, |(f n a : ℝ) * x ^ (a - 1)| ≤
      (∑ a ∈ Finset.Icc 1 n, (f n a : ℝ)) * (3 / 2 : ℝ) ^ n := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [Finset.mem_Icc] at ha; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg x) hx (a - 1)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega : a - 1 ≤ n))) (Nat.cast_nonneg _)
  have hc : ∑ a ∈ Finset.Icc 1 n, (f n a : ℝ) ≤ (4 : ℝ) ^ n := by
    rw [← Nat.cast_sum]; exact_mod_cast hf_sum
  calc ∑ a ∈ Finset.Icc 1 n, |(f n a : ℝ) * x ^ (a - 1)|
      ≤ (4 : ℝ) ^ n * (3 / 2 : ℝ) ^ n := h1.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    _ = 6 ^ n := by rw [← mul_pow]; norm_num

/-- Absolute convergence and geometric majorant for `bivarGF f t x` on `|t| < 1 / 16`,
`|x| ≤ 3 / 2`. -/
theorem summable_bivarGF {f : ℕ → ℕ → ℕ}
    (hf_sum : ∀ {n : ℕ}, 1 ≤ n → ∑ a ∈ Finset.Icc 1 n, f n a ≤ 4 ^ n)
    {t x : ℝ} (ht : |t| < 1 / 16) (hx : |x| ≤ 3 / 2) :
    Summable (fun n : ℕ ↦
      ‖(∑ a ∈ Finset.Icc 1 (n + 1), (f (n + 1) a : ℝ) * x ^ (a - 1)) * t ^ (n + 1)‖) ∧
      |bivarGF f t x| ≤ ∑' n : ℕ, (6 * |t|) ^ (n + 1) := by
  have hgeom : Summable fun n : ℕ ↦ (6 * |t|) ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by positivity) (by linarith))
  have hle : ∀ n : ℕ,
      ‖(∑ a ∈ Finset.Icc 1 (n + 1), (f (n + 1) a : ℝ) * x ^ (a - 1)) * t ^ (n + 1)‖ ≤
        (6 * |t|) ^ (n + 1) := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans (row_abs_le_six_pow (hf_sum (by omega)) hx))
      (by positivity)
  have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hgeom
  refine ⟨hnorm, ?_⟩; rw [bivarGF_def, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hle hgeom)

/-- Unified bivariate functional-equation engine for `21-2` (`δ = 0`) and `21-3` (`δ = 1`). -/
theorem bivar_func_eq_of_rec {f : ℕ → ℕ → ℕ} {δ : ℕ} (hδ : δ ≤ 1)
    (hf_lt : ∀ {n a : ℕ}, n < a → f n a = 0)
    (hf_sum : ∀ {n : ℕ}, 1 ≤ n → ∑ a ∈ Finset.Icc 1 n, f n a ≤ 4 ^ n)
    (hf11 : f 1 1 = 1)
    (hf_one : ∀ {n : ℕ}, 2 ≤ n → f n 1 = ∑ j ∈ Finset.Icc 1 (n - 1), f (n - 1) j)
    (hf_rec : ∀ {n a : ℕ}, 2 ≤ n → 2 ≤ a → a ≤ n →
      (f n a : ℤ) = (∑ j ∈ Finset.Icc (a - 1) (n - 1), (f (n - 1) j : ℤ)) -
        ∑ j ∈ Finset.Icc (1 + δ) (a - 1), ∑ k ∈ Finset.Icc (j + 1) (n - a + δ),
          (Nat.choose (k - 2) (j - 1) : ℤ) * (f (n - k) (a - δ) : ℤ))
    {t x : ℝ} (ht : |t| < 1 / 16) (hx : |x| ≤ 3 / 2) (hx1 : x ≠ 1) :
    let β := x ^ δ * (t / (1 - t)) ^ δ * (t ^ 2 / (1 - 2 * t))
    (1 + x ^ 2 * t / (1 - x) + β) * bivarGF f t x =
      t + t / (1 - x) * bivarGF f t 1 + β * bivarGF f t (x * t / (1 - t)) := by
  intro β
  have ht1 : 1 - t ≠ 0 := by have := abs_lt.mp ht; linarith
  have ht2 : 1 - 2 * t ≠ 0 := by have := abs_lt.mp ht; linarith
  have hx_sub : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1t_pos : 0 < 1 - t := by have := abs_lt.mp ht; linarith
  have hxt_le : |x * t / (1 - t)| ≤ 3 / 2 := by
    have h1t : 15 / 16 ≤ 1 - t := by have := abs_lt.mp ht; linarith
    have hnum : |x| * |t| ≤ (3 / 2) * (1 / 16) :=
      mul_le_mul hx ht.le (abs_nonneg t) (by norm_num)
    rw [abs_div, abs_mul, abs_of_pos h1t_pos, div_le_iff₀ h1t_pos]; linarith
  let row : ℕ → ℝ → ℝ := fun n y ↦ ∑ a ∈ Finset.Icc 1 n, (f n a : ℝ) * y ^ (a - 1)
  have hu_sum := (summable_bivarGF hf_sum ht hx).1.of_norm
  have hu1_sum := (summable_bivarGF hf_sum ht (by norm_num : |(1 : ℝ)| ≤ 3 / 2)).1.of_norm
  have huxt_sum := (summable_bivarGF hf_sum ht hxt_le).1.of_norm
  have hshift_u : HasSum (fun m : ℕ ↦ row (m + 2) x * t ^ (m + 2)) (bivarGF f t x - t) := by
    have hs := (hasSum_nat_add_iff' 1).mpr hu_sum.hasSum; rw [← bivarGF_def] at hs
    convert hs using 2; simp [hf11]
  have hgeom_x : ∀ j : ℕ, 1 ≤ j →
      (1 - x) * (1 + ∑ a ∈ Finset.Icc 2 (j + 1), x ^ (a - 1)) = 1 - x ^ 2 * x ^ (j - 1) := by
    intro j hj; obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
    clear hj; induction d with
    | zero => rw [show Finset.Icc 2 2 = {2} from rfl]; simp; ring
    | succ d ih =>
      have hins : Finset.Icc 2 (d + 3) = insert (d + 3) (Finset.Icc 2 (d + 2)) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp),
        show (1 - x) * (1 + (x ^ (d + 3 - 1) + ∑ a ∈ Finset.Icc 2 (d + 2), x ^ (a - 1))) =
          (1 - x) * (1 + ∑ a ∈ Finset.Icc 2 (d + 2), x ^ (a - 1)) +
            (1 - x) * x ^ (d + 3 - 1) by ring, ih]
      simp only [Nat.add_sub_cancel, show d + 3 - 1 = d + 2 by omega, pow_succ]; ring
  let part1 : ℕ → ℝ := fun m ↦
    ((∑ j ∈ Finset.Icc 1 (m + 1), (f (m + 1) j : ℝ)) +
      ∑ a ∈ Finset.Icc 2 (m + 2),
        (∑ j ∈ Finset.Icc (a - 1) (m + 1), (f (m + 1) j : ℝ)) * x ^ (a - 1)) * t ^ (m + 2)
  have hpart1_eq : ∀ m : ℕ, part1 m =
      t / (1 - x) * (row (m + 1) 1 * t ^ (m + 1) - x ^ 2 * (row (m + 1) x * t ^ (m + 1))) := by
    intro m
    have hswap : ∑ a ∈ Finset.Icc 2 (m + 2),
        (∑ j ∈ Finset.Icc (a - 1) (m + 1), (f (m + 1) j : ℝ)) * x ^ (a - 1) =
        ∑ j ∈ Finset.Icc 1 (m + 1),
          (f (m + 1) j : ℝ) * ∑ a ∈ Finset.Icc 2 (j + 1), x ^ (a - 1) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_sigma (s := Finset.Icc 2 (m + 2))
            (t := fun a ↦ Finset.Icc (a - 1) (m + 1))
            (f := fun p ↦ (f (m + 1) p.2 : ℝ) * x ^ (p.1 - 1)),
          ← Finset.sum_sigma (s := Finset.Icc 1 (m + 1))
            (t := fun j ↦ Finset.Icc 2 (j + 1))
            (f := fun p ↦ (f (m + 1) p.1 : ℝ) * x ^ (p.2 - 1))]
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega)
        (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
        (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢; omega,
          rfl⟩) fun _ _ ↦ rfl
    refine mul_left_cancel₀ hx_sub ?_; dsimp only [part1, row]
    rw [hswap, ← Finset.sum_add_distrib]
    have h1 : (1 - x) * ((∑ j ∈ Finset.Icc 1 (m + 1),
        ((f (m + 1) j : ℝ) + (f (m + 1) j : ℝ) * ∑ a ∈ Finset.Icc 2 (j + 1), x ^ (a - 1))) *
        t ^ (m + 2)) =
        (∑ j ∈ Finset.Icc 1 (m + 1),
          (f (m + 1) j : ℝ) * ((1 - x) * (1 + ∑ a ∈ Finset.Icc 2 (j + 1), x ^ (a - 1)))) *
          t ^ (m + 2) := by
      rw [← mul_assoc, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ∑ j ∈ Finset.Icc 1 (m + 1),
        (f (m + 1) j : ℝ) * ((1 - x) * (1 + ∑ a ∈ Finset.Icc 2 (j + 1), x ^ (a - 1))) =
        (∑ j ∈ Finset.Icc 1 (m + 1), (f (m + 1) j : ℝ)) -
          x ^ 2 * ∑ j ∈ Finset.Icc 1 (m + 1), (f (m + 1) j : ℝ) * x ^ (j - 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hgeom_x j (Finset.mem_Icc.mp hj).1]; ring
    rw [h1, h2]; simp only [one_pow, mul_one, pow_succ t (m + 1)]; field_simp [hx_sub]
  have hpart1_sum : HasSum part1 (t / (1 - x) * (bivarGF f t 1 - x ^ 2 * bivarGF f t x)) := by
    have hs := (hu1_sum.hasSum.sub (hu_sum.hasSum.mul_left (x ^ 2))).mul_left (t / (1 - x))
    rw [← bivarGF_def, ← bivarGF_def] at hs; convert hs using 1; ext m; exact hpart1_eq m
  let subRow : ℕ → ℝ := fun m ↦ x ^ δ *
    (∑ d ∈ Finset.Icc 2 (m + 2 - δ),
      (∑ i ∈ Finset.Icc 1 (d - 1), ∑ k ∈ Finset.Icc (i + δ + 1) (m + 2 - d),
        (Nat.choose (k - 2) (i + δ - 1) : ℝ) * (f (m + 2 - k) d : ℝ)) * x ^ (d - 1)) *
      t ^ (m + 2)
  have hrow_split : ∀ m : ℕ, row (m + 2) x * t ^ (m + 2) = part1 m - subRow m := fun m ↦ by
    have hins : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    dsimp only [row, part1, subRow]; rw [hins, Finset.sum_insert (by simp)]
    have h1 : (f (m + 2) 1 : ℝ) * x ^ (1 - 1) =
        ∑ j ∈ Finset.Icc 1 (m + 1), (f (m + 1) j : ℝ) := by
      simp only [Nat.sub_self, pow_zero, mul_one]; exact_mod_cast hf_one (by omega)
    have ha_rec : ∑ a ∈ Finset.Icc 2 (m + 2), (f (m + 2) a : ℝ) * x ^ (a - 1) =
        (∑ a ∈ Finset.Icc 2 (m + 2),
          (∑ j ∈ Finset.Icc (a - 1) (m + 1), (f (m + 1) j : ℝ)) * x ^ (a - 1)) -
        ∑ a ∈ Finset.Icc 2 (m + 2),
          (∑ j ∈ Finset.Icc (1 + δ) (a - 1), ∑ k ∈ Finset.Icc (j + 1) (m + 2 - a + δ),
            (Nat.choose (k - 2) (j - 1) : ℝ) * (f (m + 2 - k) (a - δ) : ℝ)) * x ^ (a - 1) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_Icc] at ha
      have hrec : (f (m + 2) a : ℝ) =
          (∑ j ∈ Finset.Icc (a - 1) (m + 1), (f (m + 1) j : ℝ)) -
            ∑ j ∈ Finset.Icc (1 + δ) (a - 1), ∑ k ∈ Finset.Icc (j + 1) (m + 2 - a + δ),
              (Nat.choose (k - 2) (j - 1) : ℝ) * (f (m + 2 - k) (a - δ) : ℝ) := by
        exact_mod_cast hf_rec (by omega) ha.1 ha.2
      rw [hrec, sub_mul]
    have hsub_eq : ∑ a ∈ Finset.Icc 2 (m + 2),
        (∑ j ∈ Finset.Icc (1 + δ) (a - 1), ∑ k ∈ Finset.Icc (j + 1) (m + 2 - a + δ),
          (Nat.choose (k - 2) (j - 1) : ℝ) * (f (m + 2 - k) (a - δ) : ℝ)) * x ^ (a - 1) =
        x ^ δ * ∑ d ∈ Finset.Icc 2 (m + 2 - δ),
          (∑ i ∈ Finset.Icc 1 (d - 1), ∑ k ∈ Finset.Icc (i + δ + 1) (m + 2 - d),
            (Nat.choose (k - 2) (i + δ - 1) : ℝ) * (f (m + 2 - k) d : ℝ)) * x ^ (d - 1) := by
      rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl
      · simp
      · have hsub3 : Finset.Icc 3 (m + 2) ⊆ Finset.Icc 2 (m + 2) :=
          Finset.Icc_subset_Icc (by omega) le_rfl
        rw [← Finset.sum_subset hsub3 fun a ha hnot ↦ by
          rw [Finset.mem_Icc] at ha hnot
          have ha2 : a = 2 := by omega
          subst ha2; simp]
        rw [pow_one, Finset.mul_sum]
        refine Finset.sum_bij (fun a _ ↦ a - 1)
          (fun a ha ↦ by rw [Finset.mem_Icc] at ha ⊢; omega)
          (fun a₁ ha₁ a₂ ha₂ h ↦ by rw [Finset.mem_Icc] at ha₁ ha₂; omega)
          (fun d hd ↦ ⟨d + 1, by rw [Finset.mem_Icc] at hd ⊢; omega, by omega⟩) fun a ha ↦ ?_
        rw [Finset.mem_Icc] at ha
        have hpow : x ^ (a - 1) = x * x ^ (a - 1 - 1) := by
          rw [← pow_succ', show a - 1 - 1 + 1 = a - 1 by omega]
        have hj_reindex : ∑ j ∈ Finset.Icc 2 (a - 1),
            ∑ k ∈ Finset.Icc (j + 1) (m + 2 - a + 1),
              (Nat.choose (k - 2) (j - 1) : ℝ) * (f (m + 2 - k) (a - 1) : ℝ) =
            ∑ i ∈ Finset.Icc 1 (a - 1 - 1),
              ∑ k ∈ Finset.Icc (i + 1 + 1) (m + 2 - (a - 1)),
                (Nat.choose (k - 2) (i + 1 - 1) : ℝ) * (f (m + 2 - k) (a - 1) : ℝ) :=
          Finset.sum_bij (fun j _ ↦ j - 1)
            (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
            (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
            (fun i hi ↦ ⟨i + 1, by rw [Finset.mem_Icc] at hi ⊢; omega, by omega⟩) fun j hj ↦ by
              rw [Finset.mem_Icc] at hj
              rw [show j - 1 + 1 = j by omega, show m + 2 - a + 1 = m + 2 - (a - 1) by omega]
        rw [hj_reindex, hpow]; ring
    rw [h1, ha_rec, hsub_eq]; ring
  let g : ℕ × ℕ → ℝ := fun p ↦ x ^ δ *
    (∑ d ∈ Finset.Icc 2 (p.1 + 1), (f (p.1 + 1) d : ℝ) * x ^ (d - 1) *
      ∑ i ∈ Finset.Icc 1 (d - 1),
        if i + δ + 1 ≤ p.2 then (Nat.choose (p.2 - 2) (i + δ - 1) : ℝ) else 0) *
      t ^ (p.1 + 1 + p.2)
  have hg_norm : Summable fun p : ℕ × ℕ ↦ ‖g p‖ := by
    have hA : Summable fun r : ℕ ↦ |x| ^ δ * (12 * |t|) ^ (r + 1) :=
      ((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (by positivity) (by linarith))).mul_left _
    have hB : Summable fun k : ℕ ↦ (2 * |t|) ^ k :=
      summable_geometric_of_lt_one (by positivity) (by linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨r, k⟩ ↦ ?_)
      (hA.mul_of_nonneg hB (fun _ ↦ by positivity) (fun _ ↦ by positivity))
    dsimp only [g]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, pow_add, mul_pow,
      mul_pow]
    have hj_bound : ∀ d ∈ Finset.Icc 2 (r + 1),
        |∑ i ∈ Finset.Icc 1 (d - 1),
          if i + δ + 1 ≤ k then (Nat.choose (k - 2) (i + δ - 1) : ℝ) else 0| ≤
          (2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ k := fun d hd ↦ by
      rw [Finset.mem_Icc] at hd
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)]
      have hterm : ∀ i ∈ Finset.Icc 1 (d - 1),
          (if i + δ + 1 ≤ k then (Nat.choose (k - 2) (i + δ - 1) : ℝ) else 0) ≤ (2 : ℝ) ^ k :=
        fun _ _ ↦ by
          split_ifs
          · exact (Nat.cast_le.mpr (Nat.choose_le_two_pow (k - 2) _)).trans
              (by exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.sub_le k 2))
          · positivity
      calc ∑ i ∈ Finset.Icc 1 (d - 1), _
          ≤ ∑ _i ∈ Finset.Icc 1 (d - 1), (2 : ℝ) ^ k := Finset.sum_le_sum hterm
        _ = ((Finset.Icc 1 (d - 1)).card : ℝ) * (2 : ℝ) ^ k := by simp
        _ ≤ (2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ k := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Nat.card_Icc]; have : r + 1 < 2 ^ (r + 1) := Nat.lt_two_pow_self
            exact_mod_cast (by omega : d - 1 + 1 - 1 ≤ 2 ^ (r + 1))
    have hsum_d : |∑ d ∈ Finset.Icc 2 (r + 1), (f (r + 1) d : ℝ) * x ^ (d - 1) *
        ∑ i ∈ Finset.Icc 1 (d - 1),
          if i + δ + 1 ≤ k then (Nat.choose (k - 2) (i + δ - 1) : ℝ) else 0| ≤
        6 ^ (r + 1) * ((2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ k) := by
      calc |∑ d ∈ Finset.Icc 2 (r + 1), _|
          ≤ ∑ d ∈ Finset.Icc 2 (r + 1),
              |(f (r + 1) d : ℝ) * x ^ (d - 1)| * ((2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ k) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hj_bound d hd) (abs_nonneg _)
        _ ≤ (∑ d ∈ Finset.Icc 1 (r + 1), |(f (r + 1) d : ℝ) * x ^ (d - 1)|) *
              ((2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ k) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
              (fun d hd ↦ by rw [Finset.mem_Icc] at hd ⊢; omega) fun _ _ _ ↦ abs_nonneg _)
              (by positivity)
        _ ≤ 6 ^ (r + 1) * ((2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_right (row_abs_le_six_pow (hf_sum (by omega)) hx) (by positivity)
    calc |x| ^ δ * |∑ d ∈ Finset.Icc 2 (r + 1), _| * (|t| ^ (r + 1) * |t| ^ k)
        ≤ |x| ^ δ * (6 ^ (r + 1) * ((2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ k)) *
            (|t| ^ (r + 1) * |t| ^ k) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_d (by positivity)) (by positivity)
      _ = |x| ^ δ * ((12 : ℝ) ^ (r + 1) * |t| ^ (r + 1)) * (2 ^ k * |t| ^ k) := by
          rw [show (12 : ℝ) = 6 * 2 by norm_num, mul_pow]; ring
  have hg_sum : Summable g := hg_norm.of_norm
  have htsum_rk : ∑' p : ℕ × ℕ, g p =
      β * (bivarGF f t x - bivarGF f t (x * t / (1 - t))) := by
    rw [hg_sum.tsum_prod]
    have hrow_k : ∀ r : ℕ, ∑' k : ℕ, g (r, k) =
        β * (row (r + 1) x * t ^ (r + 1) - row (r + 1) (x * t / (1 - t)) * t ^ (r + 1)) := by
      intro r
      have hk_hasSum : HasSum (fun k : ℕ ↦ g (r, k))
          (x ^ δ * ∑ d ∈ Finset.Icc 2 (r + 1), (f (r + 1) d : ℝ) * x ^ (d - 1) * t ^ (r + 1) *
            ∑ i ∈ Finset.Icc 1 (d - 1), t ^ (i + δ + 1) / (1 - t) ^ (i + δ)) := by
        have hinner : ∀ d ∈ Finset.Icc 2 (r + 1),
            HasSum (fun k : ℕ ↦ (f (r + 1) d : ℝ) * x ^ (d - 1) * t ^ (r + 1) *
              (∑ i ∈ Finset.Icc 1 (d - 1),
                (if i + δ + 1 ≤ k then (Nat.choose (k - 2) (i + δ - 1) : ℝ) else 0) * t ^ k))
              ((f (r + 1) d : ℝ) * x ^ (d - 1) * t ^ (r + 1) *
                ∑ i ∈ Finset.Icc 1 (d - 1), t ^ (i + δ + 1) / (1 - t) ^ (i + δ)) := fun _ _ ↦
          (hasSum_sum fun i hi ↦ hasSum_choose_shift_pow (by linarith) (j := i + δ)
            (by have := (Finset.mem_Icc.mp hi).1; omega)).mul_left _
        have htot := (hasSum_sum hinner).mul_left (x ^ δ)
        convert htot using 1; ext k; dsimp only [g]; rw [pow_add, mul_assoc, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [← Finset.sum_mul]; ring
      rw [hk_hasSum.tsum_eq]
      have hins : Finset.Icc 1 (r + 1) = insert 1 (Finset.Icc 2 (r + 1)) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hdiff_row : row (r + 1) x * t ^ (r + 1) -
          row (r + 1) (x * t / (1 - t)) * t ^ (r + 1) =
          ∑ d ∈ Finset.Icc 2 (r + 1), (f (r + 1) d : ℝ) *
            (x ^ (d - 1) - (x * t / (1 - t)) ^ (d - 1)) * t ^ (r + 1) := by
        dsimp only [row]; rw [hins, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [Nat.sub_self, pow_zero, mul_one, add_mul]
        have hsub_eq : ∑ d ∈ Finset.Icc 2 (r + 1), (f (r + 1) d : ℝ) *
            (x ^ (d - 1) - (x * t / (1 - t)) ^ (d - 1)) * t ^ (r + 1) =
            (∑ d ∈ Finset.Icc 2 (r + 1), (f (r + 1) d : ℝ) * x ^ (d - 1)) * t ^ (r + 1) -
              (∑ d ∈ Finset.Icc 2 (r + 1),
                (f (r + 1) d : ℝ) * (x * t / (1 - t)) ^ (d - 1)) * t ^ (r + 1) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsub_eq]; ring
      rw [hdiff_row, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hshift_i : ∑ i ∈ Finset.Icc 1 (d - 1), t ^ (i + δ + 1) / (1 - t) ^ (i + δ) =
          (t / (1 - t)) ^ δ * ∑ i ∈ Finset.Icc 1 (d - 1), t ^ (i + 1) / (1 - t) ^ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [div_pow, show i + δ + 1 = δ + (i + 1) by omega, pow_add, add_comm i δ,
          pow_add (1 - t)]; ring
      rw [hshift_i, sum_pow_div_one_sub_pow ht1 ht2 (d - 1),
        show x * t / (1 - t) = x * (t / (1 - t)) by ring, mul_pow]
      dsimp only [β]; ring
    simp_rw [hrow_k]
    have hs := (hu_sum.hasSum.sub huxt_sum.hasSum).mul_left β
    rw [← bivarGF_def, ← bivarGF_def] at hs; exact hs.tsum_eq
  let e : (Σ M : ℕ, {p : ℕ × ℕ // p ∈ Finset.antidiagonal M}) ≃ ℕ × ℕ :=
    { toFun := fun p ↦ p.2.1
      invFun := fun rk ↦ ⟨rk.1 + rk.2, ⟨rk, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨M, ⟨rk, hrk⟩⟩ ↦ by
        have hM : rk.1 + rk.2 = M := Finset.mem_antidiagonal.mp hrk; subst hM; rfl
      right_inv := fun _ ↦ rfl }
  have hsig : Summable (fun q : Σ M : ℕ, {p : ℕ × ℕ // p ∈ Finset.antidiagonal M} ↦ g q.2.1) :=
    e.summable_iff.mpr hg_sum
  have hanti_eq : ∀ m : ℕ, ∑ p ∈ Finset.antidiagonal (m + 1), g p = subRow m := fun m ↦ by
    dsimp only [g, subRow]
    have h1 : ∑ p ∈ Finset.antidiagonal (m + 1),
        x ^ δ * (∑ d ∈ Finset.Icc 2 (p.1 + 1), (f (p.1 + 1) d : ℝ) * x ^ (d - 1) *
          ∑ i ∈ Finset.Icc 1 (d - 1),
            if i + δ + 1 ≤ p.2 then (Nat.choose (p.2 - 2) (i + δ - 1) : ℝ) else 0) *
          t ^ (p.1 + 1 + p.2) =
        x ^ δ * (∑ k ∈ Finset.Icc 0 (m + 1),
          ∑ d ∈ Finset.Icc 2 (m + 2 - δ), (f (m + 2 - k) d : ℝ) * x ^ (d - 1) *
            ∑ i ∈ Finset.Icc 1 (d - 1),
              if i + δ + 1 ≤ k then (Nat.choose (k - 2) (i + δ - 1) : ℝ) else 0) *
          t ^ (m + 2) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_bij (fun p _ ↦ p.2)
        (fun p hp ↦ by have := Finset.mem_antidiagonal.mp hp; rw [Finset.mem_Icc]; omega)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          have h1 := Finset.mem_antidiagonal.mp hp₁
          have h2 := Finset.mem_antidiagonal.mp hp₂; ext <;> omega)
        (fun k hk ↦ ⟨(m + 1 - k, k), Finset.mem_antidiagonal.mpr
          (by rw [Finset.mem_Icc] at hk; omega), rfl⟩) fun p hp ↦ ?_
      have hp_eq := Finset.mem_antidiagonal.mp hp
      rw [show p.1 + 1 + p.2 = m + 2 by omega, show p.1 + 1 = m + 2 - p.2 by omega, mul_assoc,
        mul_assoc]; congr 1; congr 1
      rcases eq_zero_or_pos p.2 with hp2 | hp2
      · simp [hp2]
      · refine Finset.sum_subset (fun d hd ↦ by rw [Finset.mem_Icc] at hd ⊢; omega)
          fun d hd hnot ↦ ?_
        rw [Finset.mem_Icc] at hd hnot; rw [hf_lt (by omega : m + 2 - p.2 < d)]; simp
    rw [h1, mul_assoc, mul_assoc]; congr 1; congr 1
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd; rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi; rw [Finset.sum_mul]
    refine (Finset.sum_subset (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      fun k hk hnot ↦ ?_).symm.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
    · rw [Finset.mem_Icc] at hk hnot
      by_cases hik : i + δ + 1 ≤ k
      · rw [hf_lt (by omega : m + 2 - k < d)]; simp
      · simp [hik]
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_Icc.mp hk).1).elim]; ring
  have htsum_sub : ∑' p : ℕ × ℕ, g p = ∑' m : ℕ, subRow m := by
    rw [← e.tsum_eq]
    change (∑' q : Σ M : ℕ, {p : ℕ × ℕ // p ∈ Finset.antidiagonal M}, g q.2.1) = _
    have hs := hsig.sigma; have h0 : ∑ p ∈ Finset.antidiagonal 0, g p = 0 := by simp [g]
    have hseq : ∀ M : ℕ, (∑' q : {p : ℕ × ℕ // p ∈ Finset.antidiagonal M}, g q.1) =
        ∑ p ∈ Finset.antidiagonal M, g p := fun M ↦ by
      rw [tsum_fintype, Finset.sum_coe_sort (Finset.antidiagonal M) g]
    rw [hsig.tsum_sigma]; simp_rw [hseq]
    have hs' : Summable fun M : ℕ ↦ ∑ p ∈ Finset.antidiagonal M, g p := hs.congr hseq
    have hshift0 := (hasSum_nat_add_iff' 1).mpr hs'.hasSum
    rw [Finset.sum_range_one, h0, sub_zero] at hshift0
    rw [← hshift0.tsum_eq]; congr 1; ext m; exact hanti_eq m
  have hsub_sum : Summable subRow :=
    (hpart1_sum.summable.sub hshift_u.summable).congr fun m ↦ by linarith [hrow_split m]
  have hsub_val : ∑' m : ℕ, subRow m =
      β * (bivarGF f t x - bivarGF f t (x * t / (1 - t))) :=
    htsum_sub.symm.trans htsum_rk
  have heq_main : bivarGF f t x - t =
      t / (1 - x) * (bivarGF f t 1 - x ^ 2 * bivarGF f t x) -
        β * (bivarGF f t x - bivarGF f t (x * t / (1 - t))) := by
    have hdiff := hpart1_sum.sub (hsub_val ▸ hsub_sum.hasSum)
    have hcongr : HasSum (fun m ↦ row (m + 2) x * t ^ (m + 2))
        (t / (1 - x) * (bivarGF f t 1 - x ^ 2 * bivarGF f t x) -
          β * (bivarGF f t x - bivarGF f t (x * t / (1 - t)))) := by
      convert hdiff using 1; ext m; exact hrow_split m
    exact hshift_u.unique hcongr
  linear_combination heq_main


end Papers.arxiv_2405_12435

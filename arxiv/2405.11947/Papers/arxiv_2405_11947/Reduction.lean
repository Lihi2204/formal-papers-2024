module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub Aliyev, "The extremal values of the
   ratio of differences of power mean, arithmetic mean, and geometric mean", arXiv:2405.11947,
   https://arxiv.org/abs/2405.11947, DOI: https://doi.org/10.1007/s00009-025-02937-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11947.Lemmas
public import Papers.arxiv_2405_11947.ThreeVarOpt

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.Monoid

/-!
# Reduction of the Extremal Problem to the Two-Value Family (`arXiv:2405.11947`)

Formalizes Section 3 (`impan-article-2020Train.tex`, lines
278–290, 484–486) of *The extremal values of the ratio of differences of power mean, arithmetic
mean, and geometric mean* (`arXiv:2405.11947`): simplex compactness, continuity of `qFun` and
`fCurve`, permutation invariance, unboundedness below for `α < 0`, strict two-value reduction for
interior positive points (`2 < n`), boundary (`x₁ = 0`) bounds for `r > 0`, and global reduction
theorems on `Optimization.unitSimplex (Fin n)`.

## Formalization Notes

None.
-/

public section

open Filter Finset PaperLib Set
open scoped Topology

namespace Papers.arxiv_2405_11947

private lemma cast_sub_one_pos {n : ℕ} (hn : 1 < n) : (0 : ℝ) < (n : ℝ) - 1 := by
  have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn; linarith

private lemma geomMean_eq_zero_of_exists_zero {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    {i₀ : Fin n} (hi₀ : x i₀ = 0) : geomMean hn x = 0 := by
  rw [geomMean_eq_prod_rpow, Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀,
    Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))]

private lemma geomMean_lt_inv {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : x ∈ Optimization.unitSimplex (Fin n)) (hx_ne : ∃ i j, x i ≠ x j) :
    geomMean hn x < (n : ℝ)⁻¹ := by
  rw [← arithMean_of_mem_unitSimplex hn hx, geomMean_apply, arithMean_apply]
  exact powerMean_lt_of_nonneg_of_pos_right zero_lt_one zero_lt_one hn
    (Optimization.mem_unitSimplex_iff.mp hx).1 hx_ne

private lemma inv_lt_powerMean_of_pos_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {n : ℕ}
    (hn : 0 < n) {x : Fin n → ℝ} (hx : x ∈ Optimization.unitSimplex (Fin n))
    (hx_ne : ∃ i j, x i ≠ x j) :
    (n : ℝ)⁻¹ < Real.powerMean ((1 / r : ℝ) : EReal) hn x := by
  have h1r : 1 < (1 / r : ℝ) := (one_lt_div hr0).mpr hr1
  rw [← arithMean_of_mem_unitSimplex hn hx, arithMean_apply]
  exact powerMean_lt_of_nonneg_of_pos_right h1r (zero_lt_one.trans h1r) hn
    (Optimization.mem_unitSimplex_iff.mp hx).1 hx_ne

private lemma powerMean_lt_inv_of_gt_one_or_neg {r : ℝ} (hr : r < 0 ∨ 1 < r) {n : ℕ}
    (hn : 0 < n) {x : Fin n → ℝ} (hx : x ∈ Optimization.unitSimplex (Fin n))
    (hx_ne : ∃ i j, x i ≠ x j) :
    Real.powerMean ((1 / r : ℝ) : EReal) hn x < (n : ℝ)⁻¹ := by
  have h1r : (1 / r : ℝ) < 1 := hr.elim (fun h ↦ (one_div_neg.mpr h).trans zero_lt_one)
    fun h ↦ (div_lt_one (zero_lt_one.trans h)).mpr h
  rw [← arithMean_of_mem_unitSimplex hn hx, arithMean_apply]
  exact powerMean_lt_of_nonneg_of_pos_right h1r zero_lt_one hn
    (Optimization.mem_unitSimplex_iff.mp hx).1 hx_ne

/-! ### 1. Simplex continuity of `qFun` and `fCurve` -/

private lemma not_forall_const_inv_iff_exists_ne {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : x ∈ Optimization.unitSimplex (Fin n)) :
    (¬ ∀ i, x i = (n : ℝ)⁻¹) ↔ ∃ i j, x i ≠ x j := by
  refine ⟨fun hnc ↦ by_contra fun hcon ↦ hnc ?_, fun ⟨i, j, hij⟩ h ↦ hij ((h i).trans (h j).symm)⟩
  push Not at hcon
  have hc : ∑ _i : Fin n, x ⟨0, hn⟩ = 1 :=
    (Optimization.mem_unitSimplex_iff.mp hx).2 ▸ Finset.sum_congr rfl fun i _ ↦ hcon ⟨0, hn⟩ i
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hc
  exact fun i ↦ (hcon i ⟨0, hn⟩).trans (eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hc))

/-- Continuity of `geomMean hn` on `Optimization.unitSimplex (Fin n)`. -/
theorem continuousOn_geomMean_unitSimplex {n : ℕ} (hn : 0 < n) :
    ContinuousOn (geomMean hn) (Optimization.unitSimplex (Fin n)) := by
  rw [show geomMean hn = fun x : Fin n → ℝ ↦ (∏ i : Fin n, x i) ^ (1 / (n : ℝ)) from
    funext (geomMean_eq_prod_rpow hn)]
  exact ((continuous_finsetProd Finset.univ fun i _ ↦ continuous_apply i).rpow_const
    fun _ ↦ Or.inr (one_div_nonneg.mpr (Nat.cast_nonneg n))).continuousOn

/-- Continuity of `Real.powerMean ((1 / r : ℝ) : EReal) hn` on `Optimization.unitSimplex (Fin n)`
for `r ≠ 0`. -/
theorem continuousOn_powerMean_unitSimplex {r : ℝ} (hr0 : r ≠ 0) {n : ℕ} (hn : 0 < n) :
    ContinuousOn (Real.powerMean ((1 / r : ℝ) : EReal) hn) (Optimization.unitSimplex (Fin n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
  · intro x hx
    by_cases hpos : ∀ i, 0 < x i
    · have hU : (Set.pi Set.univ fun _ : Fin n ↦ Set.Ioi (0 : ℝ)) ∈ 𝓝 x :=
        (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi).mem_nhds fun i _ ↦ hpos i
      have hev : Real.powerMean ((1 / r : ℝ) : EReal) hn =ᶠ[𝓝 x]
          fun y ↦ ((1 / (n : ℝ)) * ∑ i : Fin n, (y i) ^ (1 / r)) ^ r := by
        filter_upwards [hU] with y hy
        rw [Real.powerMean_coe_of_pos (one_div_ne_zero hr0) hn fun i ↦ hy i (Set.mem_univ i),
          one_div_one_div]
      have hc : ContinuousAt (fun y : Fin n → ℝ ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
          (y i) ^ (1 / r)) x := continuousAt_const.mul (tendsto_finsetSum Finset.univ fun i _ ↦
            ((continuous_apply i).continuousAt.rpow_const (Or.inl (hpos i).ne')))
      have hne : (1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ (1 / r) ≠ 0 := (mul_pos
        (one_div_pos.mpr hn_pos) (Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hpos i) _)
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩)).ne'
      exact ((hc.rpow_const (Or.inl hne)).congr_of_eventuallyEq hev).continuousWithinAt
    · push Not at hpos; obtain ⟨i₀, hi₀⟩ := hpos
      have h1r_neg : (1 / r : ℝ) < 0 := one_div_neg.mpr hr_neg
      have hval_x : Real.powerMean ((1 / r : ℝ) : EReal) hn x = 0 := by
        rw [Real.powerMean_coe_ne_zero h1r_neg.ne hn x]
        exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1r_neg, i₀, hi₀⟩ h
      change Tendsto (Real.powerMean ((1 / r : ℝ) : EReal) hn)
        (𝓝[Optimization.unitSimplex (Fin n)] x)
        (𝓝 (Real.powerMean ((1 / r : ℝ) : EReal) hn x))
      rw [hval_x]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun y : Fin n → ℝ ↦ (n : ℝ) ^ (-r) * y i₀) ?_
        (eventually_mem_nhdsWithin.mono fun _ hy ↦ Real.powerMean_nonneg _ hn
          (Optimization.mem_unitSimplex_iff.mp hy).1) ?_
      · have ht : Tendsto (fun y : Fin n → ℝ ↦ (n : ℝ) ^ (-r) * y i₀) (𝓝 x)
            (𝓝 ((n : ℝ) ^ (-r) * x i₀)) :=
          (continuous_apply i₀).continuousAt.tendsto.const_mul _
        rw [le_antisymm hi₀ ((Optimization.mem_unitSimplex_iff.mp hx).1 i₀), mul_zero] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      · filter_upwards [eventually_mem_nhdsWithin] with y hy
        have hy_nn := (Optimization.mem_unitSimplex_iff.mp hy).1
        rw [Real.powerMean_coe_ne_zero h1r_neg.ne hn y]
        split_ifs with h
        · exact mul_nonneg (Real.rpow_nonneg hn_pos.le _) (hy_nn i₀)
        · have hle := Real.rpow_le_rpow_of_nonpos (mul_pos (one_div_pos.mpr hn_pos)
            (Real.rpow_pos_of_pos (lt_of_not_ge fun hi ↦ h ⟨h1r_neg, i₀, hi⟩) (1 / r)))
            (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ ↦
              Real.rpow_nonneg (hy_nn i) (1 / r)) (Finset.mem_univ i₀))
              (one_div_nonneg.mpr hn_pos.le)) hr_neg.le
          rw [one_div_one_div]; refine hle.trans_eq ?_
          rw [Real.mul_rpow (one_div_nonneg.mpr hn_pos.le) (Real.rpow_nonneg (hy_nn i₀) _),
            one_div, Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le,
            ← Real.rpow_mul (hy_nn i₀), one_div_mul_cancel hr0, Real.rpow_one]
  · rw [show Real.powerMean ((1 / r : ℝ) : EReal) hn =
        fun x : Fin n → ℝ ↦ ((1 / (n : ℝ)) * ∑ i : Fin n, x i ^ (1 / r)) ^ r from funext fun x ↦ by
      rw [Real.powerMean_coe_of_pos_order (one_div_pos.mpr hr_pos) hn x, one_div_one_div]]
    exact ((continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hr_pos.le))).rpow_const
      fun _ ↦ Or.inr hr_pos.le).continuousOn

/-- Continuity of `qFun r (Nat.zero_lt_of_lt hn)` on `Optimization.unitSimplex (Fin n)`
for `r ≠ 0, 1`, `1 < n`. -/
theorem continuousOn_qFun {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) {n : ℕ} (hn : 1 < n) :
    ContinuousOn (qFun r (Nat.zero_lt_of_lt hn)) (Optimization.unitSimplex (Fin n)) := by
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn; let x₀ : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
  intro x hx
  by_cases hconst : ∀ i, x i = (n : ℝ)⁻¹
  · have hx_eq : x = x₀ := funext hconst; subst hx_eq
    change Tendsto (qFun r hn₀) (𝓝[Optimization.unitSimplex (Fin n)] x₀) (𝓝 (qFun r hn₀ x₀))
    rw [qFun_const_inv, Metric.tendsto_nhdsWithin_nhds]
    have hlim := tendsto_geom_sub_arith_div_power_sub_arith hr0 hr1 hn
      (inv_pos.mpr (Nat.cast_pos.mpr hn₀))
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    intro ε hε; obtain ⟨δ, hδ, hball⟩ := hlim ε hε
    refine ⟨δ, hδ, fun y hy_mem hy_dist ↦ ?_⟩
    by_cases hy0 : y = x₀
    · subst hy0; rw [qFun_const_inv, dist_self]; exact hε
    · have hy_nc : ¬ ∀ i, y i = (n : ℝ)⁻¹ := fun h ↦ hy0 (funext h)
      rw [qFun_of_ne_const_inv r hn₀ hy_nc, ← arithMean_of_mem_unitSimplex hn₀ hy_mem]
      exact hball ((not_forall_const_inv_iff_exists_ne hn₀ hy_mem).mp hy_nc) hy_dist
  · have hx_ne : ∃ i j, x i ≠ x j := (not_forall_const_inv_iff_exists_ne hn₀ hx).mp hconst
    have hev : qFun r hn₀ =ᶠ[𝓝[Optimization.unitSimplex (Fin n)] x] fun y ↦
        (geomMean hn₀ y - (n : ℝ)⁻¹) /
          (Real.powerMean ((1 / r : ℝ) : EReal) hn₀ y - (n : ℝ)⁻¹) := by
      filter_upwards [nhdsWithin_le_nhds (isClosed_singleton.isOpen_compl.mem_nhds fun h ↦
        hconst fun i ↦ congrFun h i)] with y hy
      exact qFun_of_ne_const_inv r hn₀ fun h ↦ hy (funext h)
    have hP_ne : Real.powerMean ((1 / r : ℝ) : EReal) hn₀ x ≠ (n : ℝ)⁻¹ := by
      rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
      · exact (powerMean_lt_inv_of_gt_one_or_neg (Or.inl hr_neg) hn₀ hx hx_ne).ne
      · rcases lt_or_gt_of_ne hr1 with hr_lt1 | hr_gt1
        · exact (inv_lt_powerMean_of_pos_lt_one hr_pos hr_lt1 hn₀ hx hx_ne).ne'
        · exact (powerMean_lt_inv_of_gt_one_or_neg (Or.inr hr_gt1) hn₀ hx hx_ne).ne
    exact (((continuousOn_geomMean_unitSimplex hn₀ x hx).sub continuousWithinAt_const).div
      ((continuousOn_powerMean_unitSimplex hr0 hn₀ x hx).sub continuousWithinAt_const)
      (sub_ne_zero.mpr hP_ne)).congr_of_eventuallyEq hev (qFun_of_ne_const_inv r hn₀ hconst)

/-- Continuity of `twoPointTuple n : ℝ → Fin n → ℝ`. -/
theorem continuous_twoPointTuple (n : ℕ) : Continuous (twoPointTuple n) := by
  refine continuous_pi fun i ↦ ?_
  rw [show (fun t : ℝ ↦ twoPointTuple n t i) =
      if (i : ℕ) + 1 = n then fun t ↦ 1 - ((n : ℝ) - 1) * t else fun t ↦ t by
    ext t; rw [twoPointTuple_apply]; split_ifs <;> rfl]
  split_ifs
  · exact continuous_const.sub (continuous_const.mul continuous_id)
  · exact continuous_id

/-- Continuity of `fCurve n r` on `[0, (n - 1)⁻¹]` for `r ≠ 0, 1`, `1 < n`. -/
theorem continuousOn_fCurve {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) {n : ℕ} (hn : 1 < n) :
    ContinuousOn (fCurve n r) (Set.Icc 0 ((n : ℝ) - 1)⁻¹) := by
  rw [show fCurve n r = fun t ↦ qFun r (Nat.zero_lt_of_lt hn) (twoPointTuple n t) from
    (funext (qFun_twoPointTuple_eq_fCurve hn hr0)).symm]
  exact (continuousOn_qFun hr0 hr1 hn).comp (continuous_twoPointTuple n).continuousOn
    fun _ ht ↦ twoPointTuple_mem_unitSimplex hn ht.1 ht.2

/-! ### 2. Permutation invariance and sorting -/

/-- Permutation invariance of `Real.powerMean r hn`. -/
theorem powerMean_comp_perm (r : EReal) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    Real.powerMean r hn (x ∘ σ) = Real.powerMean r hn x := by
  cases r with
  | bot =>
    rw [Real.powerMean_bot, Real.powerMean_bot]; exact le_antisymm
      (Finset.le_inf' _ _ fun i _ ↦ by simpa using Finset.inf'_le (x ∘ σ) (Finset.mem_univ (σ⁻¹ i)))
      (Finset.le_inf' _ _ fun i _ ↦ Finset.inf'_le x (Finset.mem_univ (σ i)))
  | top =>
    rw [Real.powerMean_top, Real.powerMean_top]; exact le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' x (Finset.mem_univ (σ i)))
      (Finset.sup'_le _ _ fun i _ ↦ by simpa using Finset.le_sup' (x ∘ σ) (Finset.mem_univ (σ⁻¹ i)))
  | coe p =>
    by_cases hp : p = 0
    · subst hp; rw [EReal.coe_zero, Real.powerMean_zero, Real.powerMean_zero]
      dsimp only [Function.comp_apply]; rw [Equiv.prod_comp σ x]
    · rw [Real.powerMean_coe_ne_zero hp hn, Real.powerMean_coe_ne_zero hp hn]
      simp only [show (∃ i, (x ∘ σ) i ≤ 0) ↔ ∃ i, x i ≤ 0 from
        ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ⁻¹ i, by simp [hi]⟩⟩]
      split_ifs
      · rfl
      · dsimp only [Function.comp_apply]; rw [Equiv.sum_comp σ (fun i ↦ (x i) ^ p)]

/-- Permutation invariance of `arithMean hn`. -/
theorem arithMean_comp_perm {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    arithMean hn (x ∘ σ) = arithMean hn x := by
  rw [arithMean_apply, arithMean_apply, powerMean_comp_perm 1 hn x σ]

/-- Permutation invariance of `geomMean hn`. -/
theorem geomMean_comp_perm {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    geomMean hn (x ∘ σ) = geomMean hn x := by
  rw [geomMean_apply, geomMean_apply, powerMean_comp_perm 0 hn x σ]

/-- Permutation invariance of membership in `Optimization.unitSimplex (Fin n)`. -/
theorem mem_unitSimplex_comp_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (x ∘ σ) ∈ Optimization.unitSimplex (Fin n) ↔ x ∈ Optimization.unitSimplex (Fin n) := by
  have hfa : (∀ i, 0 ≤ x (σ i)) ↔ ∀ i, 0 ≤ x i :=
    ⟨fun h i ↦ by simpa using h (σ⁻¹ i), fun h i ↦ h (σ i)⟩
  simp only [Optimization.mem_unitSimplex_iff, Function.comp_apply, hfa, Equiv.sum_comp σ x]

/-- Permutation invariance of `qFun r hn`. -/
theorem qFun_comp_perm (r : ℝ) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    qFun r hn (x ∘ σ) = qFun r hn x := by
  have hconst : (∀ i, (x ∘ σ) i = (n : ℝ)⁻¹) ↔ ∀ i, x i = (n : ℝ)⁻¹ :=
    ⟨fun h i ↦ by simpa using h (σ⁻¹ i), fun h i ↦ h (σ i)⟩
  rw [qFun_def]; simp only [hconst, geomMean_comp_perm hn x σ, powerMean_comp_perm _ hn x σ]

/-! ### 3. Properties of `qFun` on the unit simplex and unboundedness for `α < 0` -/

/-- For `r < 0` and `x : Fin n → ℝ` (`1 < n`) with some zero entry, `qFun r hn x = 1`. -/
theorem qFun_eq_one_of_exists_zero {r : ℝ} (hr : r < 0) {n : ℕ} (hn : 1 < n) {x : Fin n → ℝ}
    (hx0 : ∃ i, x i = 0) :
    qFun r (Nat.zero_lt_of_lt hn) x = 1 := by
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  obtain ⟨i₀, hi₀⟩ := hx0; have h1r_neg : (1 / r : ℝ) < 0 := one_div_neg.mpr hr
  have hP : Real.powerMean ((1 / r : ℝ) : EReal) hn₀ x = 0 := by
    rw [Real.powerMean_coe_ne_zero h1r_neg.ne hn₀ x]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1r_neg, i₀, hi₀.le⟩ h
  rw [qFun_of_ne_const_inv r hn₀ fun h ↦ (inv_pos.mpr hn_pos).ne (hi₀.symm.trans (h i₀)),
    geomMean_eq_zero_of_exists_zero hn₀ hi₀, hP, zero_sub]
  exact div_self (neg_ne_zero.mpr (inv_pos.mpr hn_pos).ne')

/-- For `r < 0` and strictly positive `x ∈ Optimization.unitSimplex (Fin n)` (`1 < n`),
`0 < qFun r hn x < 1`. -/
theorem qFun_lt_one_of_pos {r : ℝ} (hr : r < 0) {n : ℕ} (hn : 1 < n) {x : Fin n → ℝ}
    (hx : x ∈ Optimization.unitSimplex (Fin n)) (hx_pos : ∀ i, 0 < x i) :
    0 < qFun r (Nat.zero_lt_of_lt hn) x ∧ qFun r (Nat.zero_lt_of_lt hn) x < 1 := by
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  by_cases hconst : ∀ i, x i = (n : ℝ)⁻¹
  · rw [show x = fun _ ↦ (n : ℝ)⁻¹ from funext hconst, qFun_const_inv]
    exact ⟨div_pos_of_neg_of_neg hr (by linarith),
      (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
  · have hx_ne := (not_forall_const_inv_iff_exists_ne hn₀ hx).mp hconst
    have hPG : Real.powerMean ((1 / r : ℝ) : EReal) hn₀ x < geomMean hn₀ x := by
      rw [geomMean_apply]
      exact Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr (one_div_neg.mpr hr)) hn₀ hx_pos hx_ne
    have hGA := geomMean_lt_inv hn₀ hx hx_ne
    rw [qFun_of_ne_const_inv r hn₀ hconst, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact ⟨div_pos (sub_pos.mpr hGA) (sub_pos.mpr (hPG.trans hGA)),
      (div_lt_one (sub_pos.mpr (hPG.trans hGA))).mpr (sub_lt_sub_left hPG _)⟩

/-- For `0 < r < 1` and `x ∈ Optimization.unitSimplex (Fin n)` (`1 < n`), `qFun r hn x < 0`. -/
theorem qFun_neg_of_pos_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {n : ℕ} (hn : 1 < n)
    {x : Fin n → ℝ} (hx : x ∈ Optimization.unitSimplex (Fin n)) :
    qFun r (Nat.zero_lt_of_lt hn) x < 0 := by
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  by_cases hconst : ∀ i, x i = (n : ℝ)⁻¹
  · rw [show x = fun _ ↦ (n : ℝ)⁻¹ from funext hconst, qFun_const_inv]
    exact div_neg_of_pos_of_neg hr0 (sub_neg.mpr hr1)
  · have hx_ne := (not_forall_const_inv_iff_exists_ne hn₀ hx).mp hconst
    rw [qFun_of_ne_const_inv r hn₀ hconst]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (geomMean_lt_inv hn₀ hx hx_ne))
      (sub_pos.mpr (inv_lt_powerMean_of_pos_lt_one hr0 hr1 hn₀ hx hx_ne))

/-- For `1 < r` and `x ∈ Optimization.unitSimplex (Fin n)` (`1 < n`), `1 < qFun r hn x`. -/
theorem one_lt_qFun_of_one_lt {r : ℝ} (hr1 : 1 < r) {n : ℕ} (hn : 1 < n) {x : Fin n → ℝ}
    (hx : x ∈ Optimization.unitSimplex (Fin n)) : 1 < qFun r (Nat.zero_lt_of_lt hn) x := by
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  by_cases hconst : ∀ i, x i = (n : ℝ)⁻¹
  · rw [show x = fun _ ↦ (n : ℝ)⁻¹ from funext hconst, qFun_const_inv,
      one_lt_div (sub_pos.mpr hr1)]; linarith
  · have hx_ne := (not_forall_const_inv_iff_exists_ne hn₀ hx).mp hconst
    have hGP : geomMean hn₀ x < Real.powerMean ((1 / r : ℝ) : EReal) hn₀ x := by
      rw [geomMean_apply]
      exact powerMean_lt_of_nonneg_of_pos_right (one_div_pos.mpr (zero_lt_one.trans hr1))
        (one_div_pos.mpr (zero_lt_one.trans hr1)) hn₀
        (Optimization.mem_unitSimplex_iff.mp hx).1 hx_ne
    rw [qFun_of_ne_const_inv r hn₀ hconst, ← neg_div_neg_eq, neg_sub, neg_sub,
      one_lt_div (sub_pos.mpr (powerMean_lt_inv_of_gt_one_or_neg (Or.inr hr1) hn₀ hx hx_ne))]
    exact sub_lt_sub_left hGP _

/-- For `r < 0` and `1 < n`, `qFun r hn` attains a global minimum on
`Optimization.unitSimplex (Fin n)` at an interior positive point. -/
theorem exists_isMinOn_qFun_pos {r : ℝ} (hr : r < 0) {n : ℕ} (hn : 1 < n) :
    ∃ x₀ ∈ Optimization.unitSimplex (Fin n),
      (∀ i, 0 < x₀ i) ∧
        IsMinOn (qFun r (Nat.zero_lt_of_lt hn)) (Optimization.unitSimplex (Fin n)) x₀ := by
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn₀
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (Optimization.isCompact_unitSimplex (Fin n)).exists_isMinOn
    (Optimization.unitSimplex_nonempty (Fin n)) (continuousOn_qFun hr.ne (by linarith) hn)
  have hle_const : qFun r hn₀ x₀ ≤ r / (r - 1) := by
    have h := hx₀_min (by simpa only [Fintype.card_fin] using
      (Optimization.const_inv_card_mem_unitSimplex (ι := Fin n)))
    change qFun r hn₀ x₀ ≤ qFun r hn₀ (fun _ ↦ (n : ℝ)⁻¹) at h; rwa [qFun_const_inv] at h
  have hlt1 : qFun r hn₀ x₀ < 1 :=
    hle_const.trans_lt (by rw [div_lt_one_of_neg (by linarith)]; linarith)
  refine ⟨x₀, hx₀_mem, fun i ↦ lt_of_le_of_ne ((Optimization.mem_unitSimplex_iff.mp hx₀_mem).1 i)
    fun hi0 ↦ hlt1.ne (qFun_eq_one_of_exists_zero hr hn ⟨i, hi0.symm⟩), hx₀_min⟩

/-- For `α < 0` and `1 < n`, `meanRatio α hn (twoPointTuple n t) → -∞` as `t → 0⁺`. -/
theorem tendsto_meanRatio_at_zero_bot {α : ℝ} (hα : α < 0) {n : ℕ} (hn : 1 < n) :
    Tendsto (fun t : ℝ ↦ meanRatio α (Nat.zero_lt_of_lt hn) (twoPointTuple n t))
      (𝓝[>] (0 : ℝ)) atBot := by
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := cast_sub_one_pos hn
  let r : ℝ := 1 / α; have hr_neg : r < 0 := one_div_neg.mpr hα
  have hr0 : r ≠ 0 := hr_neg.ne; have hr1 : r ≠ 1 := by linarith
  have hinv_lt : (n : ℝ)⁻¹ < ((n : ℝ) - 1)⁻¹ := (inv_lt_inv₀ hn_pos hn1_pos).mpr (by linarith)
  have hmem_Ioo : Set.Ioo (0 : ℝ) (n : ℝ)⁻¹ ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem eventually_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (inv_pos.mpr hn_pos)))
  have hev_eq : (fun t : ℝ ↦ meanRatio α hn₀ (twoPointTuple n t)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ fCurve n r t * (fCurve n r t - 1)⁻¹ := by
    filter_upwards [hmem_Ioo] with t ht
    have ht1 := ht.2.trans hinv_lt; have hmem := twoPointTuple_mem_unitSimplex hn ht.1.le ht1.le
    have hne := (not_forall_const_inv_iff_exists_ne hn₀ hmem).mp
      (by rw [twoPointTuple_eq_const_iff hn t]; exact ht.2.ne)
    have hPG : Real.powerMean ((1 / r : ℝ) : EReal) hn₀ (twoPointTuple n t) ≠
        geomMean hn₀ (twoPointTuple n t) := by
      rw [geomMean_apply, one_div_one_div]
      exact (Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr hα) hn₀
        (twoPointTuple_pos hn ht.1 ht1) hne).ne
    have hmr := (meanRatio_eq_qFun hr0 hr1 hn₀ hmem hne hPG).2.2
    rwa [one_div_one_div, qFun_twoPointTuple_eq_fCurve hn hr0 t, div_eq_mul_inv] at hmr
  have hf_lim : Tendsto (fCurve n r) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← show fCurve n r 0 = 1 by simp [fCurve_zero hn hr0, hr_neg.not_gt]]
    exact (continuousOn_fCurve hr0 hr1 hn 0 ⟨le_rfl, (inv_pos.mpr hn1_pos).le⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset hmem_Ioo
        fun _ ht ↦ ⟨ht.1.le, (ht.2.trans hinv_lt).le⟩))
  have hsub_lim : Tendsto (fun t ↦ fCurve n r t - 1) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hf_lim.sub_const 1)
      (by filter_upwards [hmem_Ioo] with t ht
          have ht1 := ht.2.trans hinv_lt
          have hlt := (qFun_lt_one_of_pos hr_neg hn (twoPointTuple_mem_unitSimplex hn ht.1.le
            ht1.le) (twoPointTuple_pos hn ht.1 ht1)).2
          rw [qFun_twoPointTuple_eq_fCurve hn hr0 t] at hlt; exact sub_neg.mpr hlt)
  exact (hf_lim.pos_mul_atBot one_pos (tendsto_inv_nhdsLT_zero.comp hsub_lim)).congr'
    (hev_eq.mono fun _ h ↦ h.symm)

/-- For `α < 0` and `1 < n`, `meanRatio α hn` is unbounded below on positive tuples in
`Optimization.unitSimplex (Fin n)`. -/
theorem exists_meanRatio_lt {α : ℝ} (hα : α < 0) {n : ℕ} (hn : 1 < n) (M : ℝ) :
    ∃ x ∈ Optimization.unitSimplex (Fin n),
      (∀ i, 0 < x i) ∧ meanRatio α (Nat.zero_lt_of_lt hn) x < M := by
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) ((n : ℝ) - 1)⁻¹ :=
    eventually_mem_set.mpr (inter_mem eventually_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (inv_pos.mpr (cast_sub_one_pos hn)))))
  obtain ⟨t, ht_mem, ht_lt⟩ :=
    (hmem.and ((tendsto_meanRatio_at_zero_bot hα hn).eventually (eventually_lt_atBot M))).exists
  exact ⟨twoPointTuple n t, twoPointTuple_mem_unitSimplex hn ht_mem.1.le ht_mem.2.le,
    twoPointTuple_pos hn ht_mem.1 ht_mem.2, ht_lt⟩

/-! ### 4. Strict two-value reduction for interior positive points (`2 < n`) -/

private noncomputable def replaceThree {n : ℕ} (y : Fin n → ℝ) (a b c : Fin n)
    (u v w : ℝ) : Fin n → ℝ :=
  fun i ↦ if i = a then u else if i = b then v else if i = c then w else y i

private lemma replaceThree_props {n : ℕ} {y : Fin n → ℝ} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hy_mem : y ∈ Optimization.unitSimplex (Fin n)) (hy_pos : ∀ i, 0 < y i)
    {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hprod : u * v * w = y a * y b * y c) (hsum : u + v + w = y a + y b + y c)
    (hne : u ≠ w) (p : ℝ) :
    let z := replaceThree y a b c u v w
    z ∈ Optimization.unitSimplex (Fin n) ∧ (∀ i, 0 < z i) ∧ (∃ i j, z i ≠ z j) ∧
      geomMean (by omega : 0 < n) z = geomMean (by omega : 0 < n) y ∧
      ∑ i : Fin n, (z i) ^ p - ∑ i : Fin n, (y i) ^ p =
        (u ^ p + v ^ p + w ^ p) - (y a ^ p + y b ^ p + y c ^ p) := by
  intro z
  let R : Finset (Fin n) := ((Finset.univ.erase a).erase b).erase c
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hc : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
  have hza : z a = u := by simp [z, replaceThree]
  have hzb : z b = v := by simp [z, replaceThree, hab.symm]
  have hzc : z c = w := by simp [z, replaceThree, hac.symm, hbc.symm]
  have hrest : ∀ i ∈ R, z i = y i := fun i hi ↦ by
    simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hi
    simp [z, replaceThree, hi.2.2, hi.2.1, hi.1]
  have hsp : ∀ f : ℝ → ℝ, ∑ i : Fin n, f (z i) - ∑ i : Fin n, f (y i) =
      (f u + f v + f w) - (f (y a) + f (y b) + f (y c)) := fun f ↦ by
    have sp : ∀ g : Fin n → ℝ, ∑ i : Fin n, g i = g a + g b + g c + ∑ i ∈ R, g i := fun g ↦ by
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ a),
        ← Finset.add_sum_erase _ g hb, ← Finset.add_sum_erase _ g hc]; ring
    rw [sp (fun i ↦ f (z i)), sp (fun i ↦ f (y i)), hza, hzb, hzc,
      Finset.sum_congr rfl fun i hi ↦ by rw [hrest i hi]]; ring
  have hz_pos : ∀ i, 0 < z i := fun i ↦ by
    dsimp only [z, replaceThree]; split_ifs; exacts [hu, hv, hw, hy_pos i]
  refine ⟨Optimization.mem_unitSimplex_iff.mpr ⟨fun i ↦ (hz_pos i).le,
    by have hid := hsp id; dsimp only [id_eq] at hid
       linarith [(Optimization.mem_unitSimplex_iff.mp hy_mem).2]⟩, hz_pos,
    ⟨a, c, by simpa [hza, hzc] using hne⟩, ?_, hsp (· ^ p)⟩
  have psp : ∀ g : Fin n → ℝ, ∏ i : Fin n, g i = g a * g b * g c * ∏ i ∈ R, g i := fun g ↦ by
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ g hb, ← Finset.mul_prod_erase _ g hc]; ring
  rw [geomMean_eq_prod_rpow, geomMean_eq_prod_rpow, psp z, psp y, hza, hzb, hzc,
    Finset.prod_congr rfl hrest, hprod]

private lemma am_gm_strict_three {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hne : x ≠ z) : 27 * (x * y * z) < (x + y + z) ^ 3 := by
  let v : Fin 3 → ℝ := ![x, y, z]
  have hlt : Real.powerMean 0 (by decide : 0 < 3) v < Real.powerMean 1 (by decide) v :=
    Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr zero_lt_one) (by decide)
      (fun i ↦ by fin_cases i <;> assumption) ⟨0, 2, by simpa [v] using hne⟩
  rw [Real.powerMean_zero, Real.powerMean_one, Fin.prod_univ_three, Fin.sum_univ_three] at hlt
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hlt; norm_num at hlt
  have hc := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (mul_pos (mul_pos hx hy) hz).le _)
    (by decide : 3 ≠ 0)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos (mul_pos hx hy) hz).le,
    show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one,
    show (1 / (3 : ℝ) * (x + y + z)) ^ 3 = (x + y + z) ^ 3 / 27 by ring,
    lt_div_iff₀ (by norm_num : (0 : ℝ) < 27)] at hc
  linarith

private lemma qFun_lt_of_powSum {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) {n : ℕ} (hn : 1 < n)
    {a b : Fin n → ℝ} (ha_mem : a ∈ Optimization.unitSimplex (Fin n))
    (hb_mem : b ∈ Optimization.unitSimplex (Fin n))
    (ha_pos : ∀ i, 0 < a i) (hb_pos : ∀ i, 0 < b i)
    (ha_ne : ∃ i j, a i ≠ a j) (hb_ne : ∃ i j, b i ≠ b j)
    (hG : geomMean (Nat.zero_lt_of_lt hn) b = geomMean (Nat.zero_lt_of_lt hn) a)
    (hsum_lt : ∑ i : Fin n, (a i) ^ (1 / r) < ∑ i : Fin n, (b i) ^ (1 / r)) :
    (0 < r → qFun r (Nat.zero_lt_of_lt hn) a < qFun r (Nat.zero_lt_of_lt hn) b) ∧
      (r < 0 → qFun r (Nat.zero_lt_of_lt hn) b < qFun r (Nat.zero_lt_of_lt hn) a) := by
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have hGA := geomMean_lt_inv hn₀ ha_mem ha_ne
  have hP_eq : ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → Real.powerMean ((1 / r : ℝ) : EReal) hn₀ w =
      ((1 / (n : ℝ)) * ∑ i : Fin n, (w i) ^ (1 / r)) ^ r := fun w hw ↦ by
    rw [Real.powerMean_coe_of_pos (one_div_ne_zero hr0) hn₀ hw, one_div_one_div]
  have hSa_pos : 0 < (1 / (n : ℝ)) * ∑ i : Fin n, (a i) ^ (1 / r) := mul_pos
    (one_div_pos.mpr hn_pos) (Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (ha_pos i) _)
      ⟨⟨0, hn₀⟩, Finset.mem_univ _⟩)
  have hS_lt := mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hn_pos)
  have h_flip : ∀ u, (geomMean hn₀ a - (n : ℝ)⁻¹) / (u - (n : ℝ)⁻¹) =
      ((n : ℝ)⁻¹ - geomMean hn₀ a) / ((n : ℝ)⁻¹ - u) := fun u ↦ by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  rw [qFun_of_ne_const_inv r hn₀ ((not_forall_const_inv_iff_exists_ne hn₀ ha_mem).mpr ha_ne),
    qFun_of_ne_const_inv r hn₀ ((not_forall_const_inv_iff_exists_ne hn₀ hb_mem).mpr hb_ne), hG]
  refine ⟨fun hr_pos ↦ ?_, fun hr_neg ↦ ?_⟩
  · have hP_lt : Real.powerMean ((1 / r : ℝ) : EReal) hn₀ a <
        Real.powerMean ((1 / r : ℝ) : EReal) hn₀ b := by
      rw [hP_eq a ha_pos, hP_eq b hb_pos]; exact Real.rpow_lt_rpow hSa_pos.le hS_lt hr_pos
    rcases lt_or_gt_of_ne hr1 with hr_lt1 | hr_gt1
    · have h_neg : ∀ u, (geomMean hn₀ a - (n : ℝ)⁻¹) / (u - (n : ℝ)⁻¹) =
          -(((n : ℝ)⁻¹ - geomMean hn₀ a) / (u - (n : ℝ)⁻¹)) := fun u ↦ by rw [← neg_div, neg_sub]
      rw [h_neg, h_neg, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left (sub_pos.mpr hGA) (sub_pos.mpr
        (inv_lt_powerMean_of_pos_lt_one hr_pos hr_lt1 hn₀ ha_mem ha_ne)) (sub_lt_sub_right hP_lt _)
    · rw [h_flip, h_flip]; exact div_lt_div_of_pos_left (sub_pos.mpr hGA) (sub_pos.mpr
        (powerMean_lt_inv_of_gt_one_or_neg (Or.inr hr_gt1) hn₀ hb_mem hb_ne))
        (sub_lt_sub_left hP_lt _)
  · have hP_lt : Real.powerMean ((1 / r : ℝ) : EReal) hn₀ b <
        Real.powerMean ((1 / r : ℝ) : EReal) hn₀ a := by
      rw [hP_eq a ha_pos, hP_eq b hb_pos]; exact Real.rpow_lt_rpow_of_neg hSa_pos hS_lt hr_neg
    rw [h_flip, h_flip]; exact div_lt_div_of_pos_left (sub_pos.mpr hGA)
      (sub_pos.mpr (powerMean_lt_inv_of_gt_one_or_neg (Or.inl hr_neg) hn₀ ha_mem ha_ne))
      (sub_lt_sub_left hP_lt _)

private lemma qFun_straddle_dispatch {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) {n : ℕ} (hn : 1 < n)
    {y z : Fin n → ℝ} (hy_mem : y ∈ Optimization.unitSimplex (Fin n))
    (hz_mem : z ∈ Optimization.unitSimplex (Fin n))
    (hy_pos : ∀ i, 0 < y i) (hz_pos : ∀ i, 0 < z i)
    (hy_ne : ∃ i j, y i ≠ y j) (hz_ne : ∃ i j, z i ≠ z j)
    (hG : geomMean (Nat.zero_lt_of_lt hn) z = geomMean (Nat.zero_lt_of_lt hn) y)
    (h_neg : (1 / r : ℝ) < 0 → ∑ i : Fin n, (z i) ^ (1 / r) < ∑ i : Fin n, (y i) ^ (1 / r))
    (h_gt1 : 1 < (1 / r : ℝ) → ∑ i : Fin n, (y i) ^ (1 / r) < ∑ i : Fin n, (z i) ^ (1 / r))
    (h_oo : 0 < (1 / r : ℝ) ∧ (1 / r : ℝ) < 1 →
      ∑ i : Fin n, (z i) ^ (1 / r) < ∑ i : Fin n, (y i) ^ (1 / r)) :
    (r < 1 → qFun r (Nat.zero_lt_of_lt hn) y < qFun r (Nat.zero_lt_of_lt hn) z) ∧
      (1 < r → qFun r (Nat.zero_lt_of_lt hn) z < qFun r (Nat.zero_lt_of_lt hn) y) :=
  ⟨fun hr_lt1 ↦ (lt_or_gt_of_ne hr0).elim
    (fun h ↦ (qFun_lt_of_powSum hr0 hr1 hn hz_mem hy_mem hz_pos hy_pos hz_ne hy_ne hG.symm
      (h_neg (one_div_neg.mpr h))).2 h)
    fun h ↦ (qFun_lt_of_powSum hr0 hr1 hn hy_mem hz_mem hy_pos hz_pos hy_ne hz_ne hG
      (h_gt1 ((one_lt_div h).mpr hr_lt1))).1 h,
   fun hr_gt1 ↦ have hr_pos := zero_lt_one.trans hr_gt1
    (qFun_lt_of_powSum hr0 hr1 hn hz_mem hy_mem hz_pos hy_pos hz_ne hy_ne hG.symm
      (h_oo ⟨one_div_pos.mpr hr_pos, (div_lt_one hr_pos).mpr hr_gt1⟩)).1 hr_pos⟩

private lemma root_eq_endpoints {a b c w : ℝ} (hb : 0 < b)
    (hp : b * b * w = a * b * c) (hs : b + b + w = a + b + c) : b = a ∨ b = c := by
  have hac : a * c = b * w := mul_left_cancel₀ hb.ne'
    (by calc b * (a * c) = a * b * c := by ring
      _ = b * b * w := hp.symm
      _ = b * (b * w) := by ring)
  have hprod : (b - a) * (b - c) = 0 := by
    have hsum : a + c = b + w := by linarith
    rw [show (b - a) * (b - c) = b ^ 2 - (a + c) * b + a * c by ring, hsum, hac]; ring
  rcases mul_eq_zero.mp hprod with h | h <;> [left; right] <;> linarith

private lemma exists_straddle_side {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) {n : ℕ} (hn : 1 < n)
    {y : Fin n → ℝ} (hy_mem : y ∈ Optimization.unitSimplex (Fin n)) (hy_pos : ∀ i, 0 < y i)
    (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hyab : y a ≤ y b) (hybc : y b ≤ y c) :
    (y a < y b → ∃ z ∈ Optimization.unitSimplex (Fin n), (∀ i, 0 < z i) ∧
      (r < 1 → qFun r (Nat.zero_lt_of_lt hn) y < qFun r (Nat.zero_lt_of_lt hn) z) ∧
      (1 < r → qFun r (Nat.zero_lt_of_lt hn) z < qFun r (Nat.zero_lt_of_lt hn) y)) ∧
    (y b < y c → ∃ z ∈ Optimization.unitSimplex (Fin n), (∀ i, 0 < z i) ∧
      (r < 1 → qFun r (Nat.zero_lt_of_lt hn) z < qFun r (Nat.zero_lt_of_lt hn) y) ∧
      (1 < r → qFun r (Nat.zero_lt_of_lt hn) y < qFun r (Nat.zero_lt_of_lt hn) z)) := by
  by_cases hac_lt : y a < y c
  swap; · exact ⟨fun h ↦ absurd (h.trans_le hybc) hac_lt, fun h ↦ absurd (hyab.trans_lt h) hac_lt⟩
  obtain ⟨t₁, z₁, x₂, t₂, ht₁, htz₁, hp₁, hs₁, hx₂, hxt₂, hp₂, hs₂, h_ext⟩ :=
    threeVar_powSum_extrema (r := 1 / r) (mul_pos (mul_pos (hy_pos a) (hy_pos b)) (hy_pos c))
      (add_pos (add_pos (hy_pos a) (hy_pos b)) (hy_pos c))
      (am_gm_strict_three (hy_pos a) (hy_pos b) (hy_pos c) hac_lt.ne)
  obtain ⟨ht₁_le, hle_t₂, hgt1, hlt1⟩ := h_ext (y a) (y b) (y c) (hy_pos a) hyab hybc rfl rfl
  refine ⟨fun hlt_ab ↦ ?_, fun hlt_bc ↦ ?_⟩
  · have ht₁_lt : t₁ < y b := lt_of_le_of_ne ht₁_le fun heq ↦ by
      rcases root_eq_endpoints (hy_pos b) (by calc y b * y b * z₁ = t₁ * t₁ * z₁ := by rw [heq]
        _ = y a * y b * y c := hp₁) (by linarith [hs₁, heq]) with h | h <;> linarith
    obtain ⟨hz_m, hz_p, hz_n, hz_G, hz_pw⟩ :=
      replaceThree_props hab hbc hac hy_mem hy_pos ht₁ ht₁ (ht₁.trans htz₁) hp₁ hs₁ htz₁.ne (1 / r)
    have hd := qFun_straddle_dispatch hr0 hr1 hn hy_mem hz_m hy_pos hz_p ⟨a, b, hlt_ab.ne⟩ hz_n
      hz_G (fun h ↦ by linarith [(hlt1 (Or.inl h)).2.1 ht₁_lt])
      (fun h ↦ by linarith [(hgt1 h).2.1 ht₁_lt])
      (fun h ↦ by linarith [(hlt1 (Or.inr h)).2.1 ht₁_lt])
    exact ⟨replaceThree y a b c t₁ t₁ z₁, hz_m, hz_p, hd.1, hd.2⟩
  · have hlt_t₂ : y b < t₂ := lt_of_le_of_ne hle_t₂ fun heq ↦ by
      rcases root_eq_endpoints (hy_pos b)
        (by calc y b * y b * x₂ = x₂ * t₂ * t₂ := by rw [heq]; ring
          _ = y a * y b * y c := hp₂) (by linarith [hs₂, heq]) with h | h <;> linarith
    obtain ⟨hz_m, hz_p, hz_n, hz_G, hz_pw⟩ := replaceThree_props hab hbc hac hy_mem hy_pos hx₂
      (hx₂.trans hxt₂) (hx₂.trans hxt₂) hp₂ hs₂ hxt₂.ne (1 / r)
    have hd := qFun_straddle_dispatch hr0 hr1 hn hz_m hy_mem hz_p hy_pos hz_n ⟨b, c, hlt_bc.ne⟩
      hz_G.symm (fun h ↦ by linarith [(hlt1 (Or.inl h)).2.2.2 hlt_t₂])
      (fun h ↦ by linarith [(hgt1 h).2.2.2 hlt_t₂])
      (fun h ↦ by linarith [(hlt1 (Or.inr h)).2.2.2 hlt_t₂])
    exact ⟨replaceThree y a b c x₂ t₂ t₂, hz_m, hz_p, hd.1, hd.2⟩

/-- Strict two-value reduction straddle lemma (`2 < n`): if a sorted positive tuple
`y ∈ Optimization.unitSimplex (Fin n)` is neither constant nor of two-value type `(x, ..., x, z)`
or `(x, z, ..., z)`, then there exist positive tuples `z₁, z₂ ∈ Optimization.unitSimplex (Fin n)`
with `qFun r hn z₁ < qFun r hn y < qFun r hn z₂`. -/
theorem strict_two_var_straddle {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) {n : ℕ} (hn : 2 < n)
    {y : Fin n → ℝ} (hy_mem : y ∈ Optimization.unitSimplex (Fin n)) (hy_pos : ∀ i, 0 < y i)
    (hy_mono : Monotone y)
    (hy_n1 : ¬ ∀ i : Fin n, (i : ℕ) < n - 1 → y i = y ⟨0, Nat.zero_lt_of_lt hn⟩)
    (hy_n2 : ¬ ∀ i : Fin n, 0 < (i : ℕ) → y i = y ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn)
      zero_lt_one⟩) :
    ∃ z₁ z₂ : Fin n → ℝ,
      z₁ ∈ Optimization.unitSimplex (Fin n) ∧ z₂ ∈ Optimization.unitSimplex (Fin n) ∧
      (∀ i, 0 < z₁ i) ∧ (∀ i, 0 < z₂ i) ∧
      qFun r (Nat.zero_lt_of_lt hn) z₁ < qFun r (Nat.zero_lt_of_lt hn) y ∧
      qFun r (Nat.zero_lt_of_lt hn) y < qFun r (Nat.zero_lt_of_lt hn) z₂ := by
  have hn1 : 1 < n := lt_trans one_lt_two hn; have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  let i0 : Fin n := ⟨0, hn₀⟩; let i1 : Fin n := ⟨1, hn1⟩
  let im2 : Fin n := ⟨n - 2, by omega⟩; let im1 : Fin n := ⟨n - 1, Nat.sub_lt hn₀ zero_lt_one⟩
  have h0_lt_m2 : y i0 < y im2 := lt_of_le_of_ne (hy_mono (Fin.mk_le_mk.mpr (by omega))) fun h ↦
    hy_n1 fun i hi ↦ le_antisymm ((hy_mono (Fin.mk_le_mk.mpr (by omega))).trans_eq h.symm)
      (hy_mono (Fin.mk_le_mk.mpr (by omega)))
  have h1_lt_m1 : y i1 < y im1 := lt_of_le_of_ne (hy_mono (Fin.mk_le_mk.mpr (by omega))) fun h ↦
    hy_n2 fun i hi ↦ le_antisymm (hy_mono (Fin.mk_le_mk.mpr (by omega)))
      (h.symm.trans_le (hy_mono (Fin.mk_le_mk.mpr (by omega))))
  obtain ⟨z_d, hzd_m, hzd_p, hzd_l, hzd_g⟩ := (exists_straddle_side hr0 hr1 hn1 hy_mem hy_pos
    i0 im2 im1 (Fin.ne_of_val_ne (by dsimp [i0, im2]; omega))
    (Fin.ne_of_val_ne (by dsimp [im2, im1]; omega)) (Fin.ne_of_val_ne (by dsimp [i0, im1]; omega))
    (hy_mono (Fin.mk_le_mk.mpr (by omega))) (hy_mono (Fin.mk_le_mk.mpr (by omega)))).1 h0_lt_m2
  obtain ⟨z_u, hzu_m, hzu_p, hzu_l, hzu_g⟩ := (exists_straddle_side hr0 hr1 hn1 hy_mem hy_pos
    i0 i1 im1 (Fin.ne_of_val_ne (by dsimp [i0, i1]; omega))
    (Fin.ne_of_val_ne (by dsimp [i1, im1]; omega)) (Fin.ne_of_val_ne (by dsimp [i0, im1]; omega))
    (hy_mono (Fin.mk_le_mk.mpr (by omega))) (hy_mono (Fin.mk_le_mk.mpr (by omega)))).2 h1_lt_m1
  rcases lt_or_gt_of_ne hr1 with hr_lt1 | hr_gt1
  · exact ⟨z_u, z_d, hzu_m, hzd_m, hzu_p, hzd_p, hzu_l hr_lt1, hzd_l hr_lt1⟩
  · exact ⟨z_d, z_u, hzd_m, hzu_m, hzd_p, hzu_p, hzd_g hr_gt1, hzu_g hr_gt1⟩

private lemma fCurve_of_const_erase {r : ℝ} (hr0 : r ≠ 0) {n : ℕ} (hn : 1 < n)
    {y : Fin n → ℝ} (hy_mem : y ∈ Optimization.unitSimplex (Fin n)) (hy_pos : ∀ i, 0 < y i)
    (j : Fin n) {t : ℝ} (h_erase : ∀ i : Fin n, i ≠ j → y i = t) :
    t ∈ Set.Ioo (0 : ℝ) ((n : ℝ) - 1)⁻¹ ∧ qFun r (Nat.zero_lt_of_lt hn) y = fCurve n r t := by
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn₀ zero_lt_one⟩
  have hsplit := (Finset.add_sum_erase Finset.univ y (Finset.mem_univ j)).symm
  have hrest : ∑ i ∈ Finset.univ.erase j, y i = ((n : ℝ) - 1) * t := by
    rw [Finset.sum_congr rfl fun i hi ↦ h_erase i (Finset.mem_erase.mp hi).1, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, nsmul_eq_mul,
      Nat.cast_sub hn₀]; simp
  have hj_eq : y j = 1 - ((n : ℝ) - 1) * t := by
    linarith [(Optimization.mem_unitSimplex_iff.mp hy_mem).2]
  let k₀ : Fin n := ⟨if (j : ℕ) = 0 then 1 else 0, by split_ifs <;> omega⟩
  have ht_pos : 0 < t := h_erase k₀ (Fin.ne_of_val_ne (by dsimp [k₀]; split_ifs <;> omega)) ▸
    hy_pos k₀
  have ht_lt : t < ((n : ℝ) - 1)⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ (cast_sub_one_pos hn)]; linarith [hj_eq ▸ hy_pos j]
  let τ : Equiv.Perm (Fin n) := Equiv.swap j i_last
  have hy_eq : y = twoPointTuple n t ∘ τ := by
    ext i; dsimp only [Function.comp_apply]; rw [twoPointTuple_apply]
    by_cases hij : i = j
    · subst hij; rw [Equiv.swap_apply_left, ite_eq_left_iff.mpr fun h ↦
        absurd (by dsimp [i_last]; omega : (i_last : ℕ) + 1 = n) h, hj_eq]
    · have hne : τ i ≠ i_last := fun h ↦
        hij (τ.injective (h.trans (Equiv.swap_apply_left j _).symm))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp [i_last]; omega)) hne,
        h_erase i hij]
  exact ⟨⟨ht_pos, ht_lt⟩, by rw [hy_eq, qFun_comp_perm, qFun_twoPointTuple_eq_fCurve hn hr0 t]⟩

/-- Every interior positive minimizer or maximizer of `qFun r hn` on
`Optimization.unitSimplex (Fin n)` (`2 < n`) has value `fCurve n r t` for some
`t ∈ (0, (n - 1)⁻¹)`. -/
theorem pos_extremizer_eq_fCurve {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) {n : ℕ} (hn : 2 < n)
    {x : Fin n → ℝ} (hx_mem : x ∈ Optimization.unitSimplex (Fin n)) (hx_pos : ∀ i, 0 < x i)
    (h_ext : IsMinOn (qFun r (Nat.zero_lt_of_lt hn))
        {z ∈ Optimization.unitSimplex (Fin n) | ∀ i, 0 < z i} x ∨
      IsMaxOn (qFun r (Nat.zero_lt_of_lt hn))
        {z ∈ Optimization.unitSimplex (Fin n) | ∀ i, 0 < z i} x) :
    ∃ t ∈ Set.Ioo (0 : ℝ) ((n : ℝ) - 1)⁻¹,
      qFun r (Nat.zero_lt_of_lt hn) x = fCurve n r t := by
  have hn1 : 1 < n := lt_trans one_lt_two hn; have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  let σ : Equiv.Perm (Fin n) := Tuple.sort x; let y : Fin n → ℝ := x ∘ σ
  have hy_mem : y ∈ Optimization.unitSimplex (Fin n) :=
    (mem_unitSimplex_comp_perm x σ).mpr hx_mem
  have hy_pos : ∀ i, 0 < y i := fun i ↦ hx_pos (σ i)
  have hq_eq : qFun r hn₀ y = qFun r hn₀ x := qFun_comp_perm r hn₀ x σ
  let i_first : Fin n := ⟨0, hn₀⟩; let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn₀ zero_lt_one⟩
  by_cases hconst : ∀ i j, y i = y j
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hy_const : y = fun _ ↦ (n : ℝ)⁻¹ := funext fun i ↦ by_contra fun hne ↦ by
      rcases (not_forall_const_inv_iff_exists_ne hn₀ hy_mem).mp fun h ↦ hne (h i) with
        ⟨a, b, hab⟩
      exact hab (hconst a b)
    exact ⟨(n : ℝ)⁻¹, ⟨inv_pos.mpr hn_pos,
      (inv_lt_inv₀ hn_pos (cast_sub_one_pos hn1)).mpr (by linarith)⟩,
      by rw [← hq_eq, hy_const, qFun_const_inv, fCurve_inv]⟩
  · by_cases hy_n1 : ∀ i : Fin n, (i : ℕ) < n - 1 → y i = y i_first
    · obtain ⟨ht, heq⟩ := fCurve_of_const_erase hr0 hn1 hy_mem hy_pos i_last fun i hi ↦
        hy_n1 i (by have := Fin.val_ne_of_ne hi; dsimp [i_last] at this; omega)
      exact ⟨y i_first, ht, hq_eq.symm.trans heq⟩
    · have hy_n2 : ∀ i : Fin n, 0 < (i : ℕ) → y i = y i_last := by_contra fun hy_n2 ↦ by
        obtain ⟨z₁, z₂, hz₁_m, hz₂_m, hz₁_p, hz₂_p, hlt1, hlt2⟩ := strict_two_var_straddle hr0
          hr1 hn hy_mem hy_pos (Tuple.monotone_sort x) hy_n1 hy_n2
        rw [hq_eq] at hlt1 hlt2
        exact h_ext.elim (fun hm ↦ hlt1.not_ge (hm ⟨hz₁_m, hz₁_p⟩))
          fun hM ↦ hlt2.not_ge (hM ⟨hz₂_m, hz₂_p⟩)
      obtain ⟨ht, heq⟩ := fCurve_of_const_erase hr0 hn1 hy_mem hy_pos i_first fun i hi ↦
        hy_n2 i (by have := Fin.val_ne_of_ne hi; dsimp [i_first] at this; omega)
      exact ⟨y i_last, ht, hq_eq.symm.trans heq⟩

/-! ### 5. Boundary case `x₁ = 0` (`r > 0`) and global reduction theorems -/

private lemma powerMean_bounds_of_exists_zero_of_pos {r : ℝ} (hr0 : 0 < r) {n : ℕ} (hn : 1 < n)
    {x : Fin n → ℝ} (hx_mem : x ∈ Optimization.unitSimplex (Fin n)) (hx0 : ∃ i₀, x i₀ = 0) :
    (r < 1 → ((n : ℝ) - 1) ^ (r - 1) / (n : ℝ) ^ r ≤
        Real.powerMean ((1 / r : ℝ) : EReal) (Nat.zero_lt_of_lt hn) x ∧
        Real.powerMean ((1 / r : ℝ) : EReal) (Nat.zero_lt_of_lt hn) x ≤ (n : ℝ) ^ (-r)) ∧
      (1 < r → (n : ℝ) ^ (-r) ≤
        Real.powerMean ((1 / r : ℝ) : EReal) (Nat.zero_lt_of_lt hn) x ∧
        Real.powerMean ((1 / r : ℝ) : EReal) (Nat.zero_lt_of_lt hn) x ≤
          ((n : ℝ) - 1) ^ (r - 1) / (n : ℝ) ^ r) := by
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := cast_sub_one_pos hn; obtain ⟨i₀, hi₀⟩ := hx0
  have hx_nn := (Optimization.mem_unitSimplex_iff.mp hx_mem).1
  have hx_sum := (Optimization.mem_unitSimplex_iff.mp hx_mem).2
  have hx_le1 : ∀ i, x i ≤ 1 := fun i ↦
    hx_sum ▸ Finset.single_le_sum (fun j _ ↦ hx_nn j) (Finset.mem_univ i)
  let m : ℕ := n - 1; have hm_pos : 0 < m := Nat.sub_pos_of_lt hn
  have hm_real : (m : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn₀, Nat.cast_one]
  let e : Fin (m + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn₀)
  let j₀ : Fin (m + 1) := e.symm i₀; let z : Fin m → ℝ := fun k ↦ x (e (j₀.succAbove k))
  have sum_drop : ∀ f : ℝ → ℝ, f 0 = 0 → ∑ i : Fin n, f (x i) = ∑ k : Fin m, f (z k) :=
    fun f hf0 ↦ by
      have hs := Fin.sum_univ_succAbove (fun j : Fin (m + 1) ↦ f (x (e j))) j₀
      rwa [e.sum_comp (fun i ↦ f (x i)), show f (x (e j₀)) = 0 by simp [j₀, hi₀, hf0],
        zero_add] at hs
  have h1r_pos : 0 < (1 / r : ℝ) := one_div_pos.mpr hr0
  have hz_sum : ∑ k : Fin m, z k = 1 := (sum_drop id rfl).symm.trans hx_sum
  have hP_eq : Real.powerMean ((1 / r : ℝ) : EReal) hn₀ x =
      ((1 / (n : ℝ)) * ∑ k : Fin m, (z k) ^ (1 / r)) ^ r := by
    rw [Real.powerMean_coe_of_pos_order h1r_pos hn₀ x,
      sum_drop (· ^ (1 / r)) (Real.zero_rpow h1r_pos.ne'), one_div_one_div]
  have hP_fac : Real.powerMean ((1 / r : ℝ) : EReal) hn₀ x =
      (((n : ℝ) - 1) / (n : ℝ)) ^ r * Real.powerMean ((1 / r : ℝ) : EReal) hm_pos z := by
    rw [hP_eq, Real.powerMean_coe_of_pos_order h1r_pos hm_pos z, one_div_one_div, ← Real.mul_rpow
      (div_nonneg hn1_pos.le hn_pos.le) (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg m))
        (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hx_nn _) _)), ← mul_assoc]
    congr 1; refine congrArg (· * ∑ k : Fin m, (z k) ^ (1 / r)) ?_
    rw [hm_real]; field_simp [hn_pos.ne', hn1_pos.ne']
  have hcoeff : (((n : ℝ) - 1) / (n : ℝ)) ^ r * Real.powerMean 1 hm_pos z =
      ((n : ℝ) - 1) ^ (r - 1) / (n : ℝ) ^ r := by
    rw [Real.powerMean_one hm_pos z, hz_sum, mul_one, hm_real, Real.div_rpow hn1_pos.le hn_pos.le,
      one_div, div_mul_eq_mul_div, ← Real.rpow_neg_one ((n : ℝ) - 1), ← Real.rpow_add hn1_pos,
      show r + -1 = r - 1 by ring]
  have hnr_eq : (n : ℝ) ^ (-r) = (1 / (n : ℝ)) ^ r := by
    rw [Real.rpow_neg hn_pos.le, ← Real.inv_rpow hn_pos.le, ← one_div]
  refine ⟨fun hr_lt1 ↦ ⟨?_, ?_⟩, fun hr_gt1 ↦ ⟨?_, ?_⟩⟩
  · rw [hP_fac, ← hcoeff]; exact mul_le_mul_of_nonneg_left (Real.powerMean_le_powerMean_of_nonneg
      (EReal.coe_le_coe_iff.mpr ((one_lt_div hr0).mpr hr_lt1).le) hm_pos fun _ ↦ hx_nn _)
      (Real.rpow_nonneg (div_nonneg hn1_pos.le hn_pos.le) _)
  · rw [hP_eq, hnr_eq]; exact Real.rpow_le_rpow (mul_nonneg (one_div_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hx_nn _) _)) ((mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun _ _ ↦ Real.rpow_le_self_of_le_one (hx_nn _) (hx_le1 _)
        ((one_lt_div hr0).mpr hr_lt1).le).trans_eq hz_sum) (one_div_nonneg.mpr hn_pos.le)).trans_eq
      (mul_one _)) hr0.le
  · rw [hP_eq, hnr_eq]; exact Real.rpow_le_rpow (one_div_nonneg.mpr hn_pos.le)
      ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left (hz_sum.symm.trans_le
        (Finset.sum_le_sum fun _ _ ↦ Real.self_le_rpow_of_le_one (hx_nn _) (hx_le1 _)
          ((div_lt_one hr0).mpr hr_gt1).le)) (one_div_nonneg.mpr hn_pos.le))) hr0.le
  · rw [hP_fac, ← hcoeff]; exact mul_le_mul_of_nonneg_left (Real.powerMean_le_powerMean_of_nonneg
      (EReal.coe_le_coe_iff.mpr ((div_lt_one hr0).mpr hr_gt1).le) hm_pos fun _ ↦ hx_nn _)
      (Real.rpow_nonneg (div_nonneg hn1_pos.le hn_pos.le) _)

/-- Sharp boundary bounds on `qFun r hn x` when `0 < r`, `x ∈ Optimization.unitSimplex (Fin n)`,
and `∃ i₀, x i₀ = 0`. -/
theorem qFun_bounds_of_exists_zero_of_pos {r : ℝ} (hr0 : 0 < r) {n : ℕ}
    (hn : 1 < n) {x : Fin n → ℝ} (hx_mem : x ∈ Optimization.unitSimplex (Fin n))
    (hx0 : ∃ i₀, x i₀ = 0) :
    (r < 1 → fCurve n r ((n : ℝ) - 1)⁻¹ ≤ qFun r (Nat.zero_lt_of_lt hn) x ∧
        qFun r (Nat.zero_lt_of_lt hn) x ≤ fCurve n r 0) ∧
      (1 < r → fCurve n r 0 ≤ qFun r (Nat.zero_lt_of_lt hn) x ∧
        qFun r (Nat.zero_lt_of_lt hn) x ≤ fCurve n r ((n : ℝ) - 1)⁻¹) := by
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := cast_sub_one_pos hn; obtain ⟨i₀, hi₀⟩ := hx0
  have hq_eq : qFun r hn₀ x =
      (-(n : ℝ)⁻¹) / (Real.powerMean ((1 / r : ℝ) : EReal) hn₀ x - (n : ℝ)⁻¹) := by
    rw [qFun_of_ne_const_inv r hn₀ fun h ↦ (inv_pos.mpr hn_pos).ne (hi₀.symm.trans (h i₀)),
      geomMean_eq_zero_of_exists_zero hn₀ hi₀, zero_sub]
  have hf0_eq : fCurve n r 0 = (-(n : ℝ)⁻¹) / ((n : ℝ) ^ (-r) - (n : ℝ)⁻¹) := by
    rw [fCurve_of_ne_inv r (inv_pos.mpr hn_pos).ne, gCurve_zero hn, pCurve_zero hn hr0.ne',
      ite_eq_left_iff.mpr fun h ↦ absurd hr0 h, zero_sub]
  have hf1_eq : fCurve n r ((n : ℝ) - 1)⁻¹ =
      (-(n : ℝ)⁻¹) / (((n : ℝ) - 1) ^ (r - 1) / (n : ℝ) ^ r - (n : ℝ)⁻¹) := by
    rw [fCurve_of_ne_inv r ((inv_lt_inv₀ hn_pos hn1_pos).mpr (by linarith)).ne',
      gCurve_inv_sub_one hn, pCurve_inv_sub_one hn hr0.ne',
      ite_eq_left_iff.mpr fun h ↦ absurd hr0 h, zero_sub]
  have hrat : 0 < ((n : ℝ) - 1) / n ∧ ((n : ℝ) - 1) / n < 1 :=
    ⟨div_pos hn1_pos hn_pos, (div_lt_one hn_pos).mpr (by linarith)⟩
  have heq_fac : ((n : ℝ) - 1) ^ (r - 1) / (n : ℝ) ^ r =
      (((n : ℝ) - 1) / (n : ℝ)) ^ (r - 1) * (n : ℝ)⁻¹ := by
    rw [Real.div_rpow hn1_pos.le hn_pos.le, Real.rpow_sub hn_pos, Real.rpow_one]
    field_simp [hn_pos.ne']
  have hdiv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : (n : ℝ)⁻¹ / b ≤ (n : ℝ)⁻¹ / a :=
    div_le_div_of_nonneg_left (inv_nonneg.mpr hn_pos.le) ha hab
  obtain ⟨hP_lt1, hP_gt1⟩ := powerMean_bounds_of_exists_zero_of_pos hr0 hn hx_mem ⟨i₀, hi₀⟩
  refine ⟨fun hr_lt1 ↦ ?_, fun hr_gt1 ↦ ?_⟩
  · obtain ⟨hlow, hhigh⟩ := hP_lt1 hr_lt1
    have hpow_gt1 := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hrat.1 hrat.2 (sub_neg.mpr hr_lt1)
    have hbound1_gt : (n : ℝ)⁻¹ < ((n : ℝ) - 1) ^ (r - 1) / (n : ℝ) ^ r := by
      rw [heq_fac]; nlinarith [inv_pos.mpr hn_pos]
    rw [hq_eq, hf1_eq, hf0_eq, neg_div, neg_div, neg_div]
    exact ⟨neg_le_neg (hdiv (sub_pos.mpr hbound1_gt) (sub_le_sub_right hlow _)),
      neg_le_neg (hdiv (sub_pos.mpr (hbound1_gt.trans_le hlow)) (sub_le_sub_right hhigh _))⟩
  · obtain ⟨hlow, hhigh⟩ := hP_gt1 hr_gt1
    have hpow_lt1 := Real.rpow_lt_one hrat.1.le hrat.2 (sub_pos.mpr hr_gt1)
    have hbound1_lt : ((n : ℝ) - 1) ^ (r - 1) / (n : ℝ) ^ r < (n : ℝ)⁻¹ := by
      rw [heq_fac]; nlinarith [inv_pos.mpr hn_pos]
    have hflip (u : ℝ) : (-(n : ℝ)⁻¹) / (u - (n : ℝ)⁻¹) = (n : ℝ)⁻¹ / ((n : ℝ)⁻¹ - u) := by
      rw [← neg_div_neg_eq, neg_sub, neg_neg]
    rw [hq_eq, hf0_eq, hf1_eq, hflip, hflip, hflip]
    exact ⟨hdiv (sub_pos.mpr (hhigh.trans_lt hbound1_lt)) (sub_le_sub_left hlow _),
      hdiv (sub_pos.mpr hbound1_lt) (sub_le_sub_left hhigh _)⟩

/-- Sharp boundary bounds on `meanRatio (1 / r) hn x` when `0 < r`,
`x ∈ Optimization.unitSimplex (Fin n)`, and `∃ i₀, x i₀ = 0`. -/
theorem meanRatio_le_of_exists_zero_of_pos {r : ℝ} (hr0 : 0 < r) {n : ℕ}
    (hn : 1 < n) {x : Fin n → ℝ} (hx_mem : x ∈ Optimization.unitSimplex (Fin n))
    (hx0 : ∃ i₀, x i₀ = 0) :
    (r < 1 → (n : ℝ) ^ (r - 1) ≤ meanRatio (1 / r) (Nat.zero_lt_of_lt hn) x ∧
        meanRatio (1 / r) (Nat.zero_lt_of_lt hn) x ≤ ((n : ℝ) / ((n : ℝ) - 1)) ^ (r - 1)) ∧
      (1 < r → ((n : ℝ) / ((n : ℝ) - 1)) ^ (r - 1) ≤ meanRatio (1 / r) (Nat.zero_lt_of_lt hn) x ∧
        meanRatio (1 / r) (Nat.zero_lt_of_lt hn) x ≤ (n : ℝ) ^ (r - 1)) := by
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := cast_sub_one_pos hn; obtain ⟨i₀, hi₀⟩ := hx0
  have hmr_eq : meanRatio (1 / r) hn₀ x =
      (n : ℝ)⁻¹ / Real.powerMean ((1 / r : ℝ) : EReal) hn₀ x := by
    rw [meanRatio_apply, arithMean_of_mem_unitSimplex hn₀ hx_mem,
      geomMean_eq_zero_of_exists_zero hn₀ hi₀, sub_zero, sub_zero]
  have heq1 : (n : ℝ)⁻¹ / (n : ℝ) ^ (-r) = (n : ℝ) ^ (r - 1) := by
    rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_sub hn_pos, show (-1 : ℝ) - -r = r - 1 by ring]
  have heq2 : (n : ℝ)⁻¹ / (((n : ℝ) - 1) ^ (r - 1) / (n : ℝ) ^ r) =
      ((n : ℝ) / ((n : ℝ) - 1)) ^ (r - 1) := by
    rw [Real.div_rpow hn_pos.le hn1_pos.le, Real.rpow_sub hn_pos, Real.rpow_one]
    field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn1_pos _).ne']
  have hdiv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : (n : ℝ)⁻¹ / b ≤ (n : ℝ)⁻¹ / a :=
    div_le_div_of_nonneg_left (inv_nonneg.mpr hn_pos.le) ha hab
  obtain ⟨hP_lt1, hP_gt1⟩ := powerMean_bounds_of_exists_zero_of_pos hr0 hn hx_mem ⟨i₀, hi₀⟩
  refine ⟨fun hr_lt1 ↦ ?_, fun hr_gt1 ↦ ?_⟩
  · obtain ⟨hlow, hhigh⟩ := hP_lt1 hr_lt1
    have hp := div_pos (Real.rpow_pos_of_pos hn1_pos (r - 1)) (Real.rpow_pos_of_pos hn_pos r)
    rw [hmr_eq]; exact ⟨heq1 ▸ hdiv (hp.trans_le hlow) hhigh, heq2 ▸ hdiv hp hlow⟩
  · obtain ⟨hlow, hhigh⟩ := hP_gt1 hr_gt1
    have hp := Real.rpow_pos_of_pos hn_pos (-r)
    rw [hmr_eq]; exact ⟨heq2 ▸ hdiv (hp.trans_le hlow) hhigh, heq1 ▸ hdiv hp hlow⟩

/-- Global reduction theorem for `r < 0` (`2 < n`): the minimum of `qFun r hn` on
`Optimization.unitSimplex (Fin n)` is attained at some `t₀ ∈ (0, (n - 1)⁻¹)` by
`fCurve n r t₀ < 1`. -/
theorem qFun_min_on_unitSimplex_attained_by_fCurve_neg {r : ℝ} (hr : r < 0) {n : ℕ}
    (hn : 2 < n) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) ((n : ℝ) - 1)⁻¹,
      fCurve n r t₀ < 1 ∧
      ∀ x ∈ Optimization.unitSimplex (Fin n), fCurve n r t₀ ≤ qFun r (Nat.zero_lt_of_lt hn) x := by
  have hn1 : 1 < n := lt_trans one_lt_two hn
  obtain ⟨x₀, hx₀_mem, hx₀_pos, hx₀_min⟩ := exists_isMinOn_qFun_pos hr hn1
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := pos_extremizer_eq_fCurve hr.ne (by linarith) hn hx₀_mem
    hx₀_pos (Or.inl fun z hz ↦ hx₀_min hz.1)
  exact ⟨t₀, ht₀_mem, ht₀_eq ▸ (qFun_lt_one_of_pos hr hn1 hx₀_mem hx₀_pos).2,
    fun x hx ↦ ht₀_eq ▸ hx₀_min hx⟩

private lemma attain_extremum_by_fCurve_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) {n : ℕ}
    (hn : 2 < n) {x : Fin n → ℝ} (hx_mem : x ∈ Optimization.unitSimplex (Fin n))
    (h_ext : IsMinOn (qFun r (Nat.zero_lt_of_lt hn)) (Optimization.unitSimplex (Fin n)) x ∨
      IsMaxOn (qFun r (Nat.zero_lt_of_lt hn)) (Optimization.unitSimplex (Fin n)) x) :
    ∃ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1)⁻¹,
      qFun r (Nat.zero_lt_of_lt hn) x = fCurve n r t := by
  have hn1 : 1 < n := lt_trans one_lt_two hn
  have hinv_nn : (0 : ℝ) ≤ ((n : ℝ) - 1)⁻¹ := (inv_pos.mpr (cast_sub_one_pos hn1)).le
  by_cases hpos : ∀ i, 0 < x i
  · obtain ⟨t, ht, heq⟩ := pos_extremizer_eq_fCurve hr0.ne' hr1 hn hx_mem hpos
      (h_ext.imp (fun h _ hz ↦ h hz.1) (fun h _ hz ↦ h hz.1))
    exact ⟨t, Set.Ioo_subset_Icc_self ht, heq⟩
  · push Not at hpos; obtain ⟨i₀, hi₀⟩ := hpos
    obtain ⟨hlt1, hgt1⟩ := qFun_bounds_of_exists_zero_of_pos hr0 hn1 hx_mem
      ⟨i₀, le_antisymm hi₀ ((Optimization.mem_unitSimplex_iff.mp hx_mem).1 i₀)⟩
    have hmem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ ((n : ℝ) - 1)⁻¹) :
        twoPointTuple n t ∈ Optimization.unitSimplex (Fin n) :=
      twoPointTuple_mem_unitSimplex hn1 ht0 ht1
    rcases h_ext with hmin | hmax <;> rcases lt_or_gt_of_ne hr1 with hr_lt1 | hr_gt1
    · exact ⟨((n : ℝ) - 1)⁻¹, ⟨hinv_nn, le_rfl⟩, le_antisymm
        (qFun_twoPointTuple_eq_fCurve hn1 hr0.ne' _ ▸ hmin (hmem hinv_nn le_rfl)) (hlt1 hr_lt1).1⟩
    · exact ⟨0, ⟨le_rfl, hinv_nn⟩, le_antisymm
        (qFun_twoPointTuple_eq_fCurve hn1 hr0.ne' _ ▸ hmin (hmem le_rfl hinv_nn)) (hgt1 hr_gt1).1⟩
    · exact ⟨0, ⟨le_rfl, hinv_nn⟩, le_antisymm (hlt1 hr_lt1).2
        (qFun_twoPointTuple_eq_fCurve hn1 hr0.ne' _ ▸ hmax (hmem le_rfl hinv_nn))⟩
    · exact ⟨((n : ℝ) - 1)⁻¹, ⟨hinv_nn, le_rfl⟩, le_antisymm (hgt1 hr_gt1).2
        (qFun_twoPointTuple_eq_fCurve hn1 hr0.ne' _ ▸ hmax (hmem hinv_nn le_rfl))⟩

/-- Global reduction theorem for `r > 0`, `r ≠ 1` (`2 < n`): both the minimum and maximum of
`qFun r hn` on `Optimization.unitSimplex (Fin n)` are attained by `fCurve n r` on
`[0, (n - 1)⁻¹]`. -/
theorem qFun_bounds_on_unitSimplex_by_fCurve_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) {n : ℕ}
    (hn : 2 < n) :
    ∃ t_min ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1)⁻¹,
      ∃ t_max ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1)⁻¹,
        ∀ x ∈ Optimization.unitSimplex (Fin n),
          fCurve n r t_min ≤ qFun r (Nat.zero_lt_of_lt hn) x ∧
            qFun r (Nat.zero_lt_of_lt hn) x ≤ fCurve n r t_max := by
  have hn1 : 1 < n := lt_trans one_lt_two hn; have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn₀
  obtain ⟨x_min, hmin_mem, hmin_on⟩ := (Optimization.isCompact_unitSimplex (Fin n)).exists_isMinOn
    (Optimization.unitSimplex_nonempty (Fin n)) (continuousOn_qFun hr0.ne' hr1 hn1)
  obtain ⟨x_max, hmax_mem, hmax_on⟩ := (Optimization.isCompact_unitSimplex (Fin n)).exists_isMaxOn
    (Optimization.unitSimplex_nonempty (Fin n)) (continuousOn_qFun hr0.ne' hr1 hn1)
  obtain ⟨t_min, ht_min, heq_min⟩ :=
    attain_extremum_by_fCurve_pos hr0 hr1 hn hmin_mem (.inl hmin_on)
  obtain ⟨t_max, ht_max, heq_max⟩ :=
    attain_extremum_by_fCurve_pos hr0 hr1 hn hmax_mem (.inr hmax_on)
  exact ⟨t_min, ht_min, t_max, ht_max, fun x hx ↦ ⟨heq_min ▸ hmin_on hx, heq_max ▸ hmax_on hx⟩⟩

end Papers.arxiv_2405_11947

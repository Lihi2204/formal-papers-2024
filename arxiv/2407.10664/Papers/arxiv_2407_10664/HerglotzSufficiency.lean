module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Cruz-Zamorano,
   "Characterization of finite shift via Herglotz's representation", arXiv:2407.10664 (v1),
   https://arxiv.org/abs/2407.10664, DOI: https://doi.org/10.1016/j.jmaa.2024.128883. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10664.ParabolicDynamics
public import TauCeti.Analysis.Normed.Group.LocallyBounded

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Sufficiency of Herglotz Regimes, Angular Regularity Remarks, and Cesàro Convergence

Formalizes Subsections 3.2, 3.3, and 3.4 of Francisco J. Cruz-Zamorano, *Characterization of
finite shift via Herglotz's representation* (`arXiv:2407.10664v1`,
`main.tex`), together with a non-degenerate two-sided rational
Herglotz family (`μ = δ_{-1} + δ_1`), all proved under standard Lean axioms.

## Main declarations

- Sufficiency of the Herglotz regimes (`FiniteShiftHerglotzCaseI` / `FiniteShiftHerglotzCaseII`):
  `isFiniteShiftUHP_of_caseI`, `isFiniteShiftUHP_of_caseII`, `isFiniteShiftUHP_of_herglotz_cases`.
- First-moment equivalence and angular-regularity remarks (`C_A^1(τ)` and `C_A^2(τ)`):
  `isPositiveHyperbolicStepUHP_iff_isFiniteShiftUHP_of_integrable_abs`,
  `isAngularClassAt_one_of_nonEllipticDisc`, `isAngularClassAt_one_of_isParabolicDiscAt`,
  `isFiniteShiftDiscAt_of_isPositiveHyperbolicStepDiscAt_of_isAngularClassAt_two`,
  `isAngularClassAt_two_uhpToDiscConj_of_integrable_abs`,
  `isAngularClassAt_two_of_cayley_conj_integrable_abs`,
  `exists_isAngularClassAt_two_not_integrable_abs`.
- Quarter-plane Cesàro limit and locally uniform convergence on `ℍ`:
  `exists_quarterPlane_tendsto_iterate_div_of_caseI`, `isLocallyBoundedOn_iterate_div`,
  `tendstoLocallyUniformlyOn_iterate_div_of_cases`.
- Two-sided Dirac Herglotz witness family (`μ = δ_{-1} + δ_1`):
  `twoSidedDiracMap`, `isParabolicAtInf_twoSidedDiracMap`,
  `uhpHerglotzShift_twoSidedDiracMap`, `uhpHerglotzMeasure_twoSidedDiracMap`,
  `herglotzDrift_twoSidedDiracMap`, `finiteShiftHerglotzCaseI_twoSidedDiracMap_of_pos`,
  `finiteShiftHerglotzCaseII_twoSidedDiracMap_of_neg`,
  `integrable_and_not_cases_twoSidedDiracMap_zero`.

## Source correspondence

In `main.tex` (`arXiv:2407.10664v1`):

- `\label{thm:shift}` sufficiency & `\label{subsec:characterization}` (lines 99–104, 239–246):
  `isFiniteShiftUHP_of_caseI`, `isFiniteShiftUHP_of_caseII`, `isFiniteShiftUHP_of_herglotz_cases`,
  `isPositiveHyperbolicStepUHP_iff_isFiniteShiftUHP_of_integrable_abs`.
- `\label{subsec:remarks}` (lines 248–270):
  `isAngularClassAt_one_of_nonEllipticDisc`, `isAngularClassAt_one_of_isParabolicDiscAt`,
  `isFiniteShiftDiscAt_of_isPositiveHyperbolicStepDiscAt_of_isAngularClassAt_two`,
  `isAngularClassAt_two_uhpToDiscConj_of_integrable_abs`,
  `isAngularClassAt_two_of_cayley_conj_integrable_abs`,
  `exists_isAngularClassAt_two_not_integrable_abs`.
- `\label{cor:convergence}` proof in Subsection 3.4 (lines 109–114, 271–284):
  `exists_quarterPlane_tendsto_iterate_div_of_caseI`, `isLocallyBoundedOn_iterate_div`,
  `tendstoLocallyUniformlyOn_iterate_div_of_cases`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_10664

open Complex Filter MeasureTheory Metric Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate

/-! ### Subsection 3.2: Sufficiency of the Two Herglotz Regimes for Finite Shift -/

private lemma quarterPlane_orbit_step_caseI {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    (hmom : Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f)) {A b : ℝ}
    (hb : 0 < b) {c : ℝ} (hc : c = herglotzDrift f / 2) (hc_pos : 0 < c)
    (hA : ∀ z : ℂ, A ≤ z.re → b ≤ z.im → ‖herglotzTail f z‖ < c)
    {z : ℂ} (hzre : A ≤ z.re) (hzim : b ≤ z.im) :
    ∀ n : ℕ, z.re + (n : ℝ) * c ≤ (f^[n] z).re ∧ (f^[n] z).re + c ≤ (f^[n + 1] z).re ∧
      b ≤ (f^[n] z).im ∧ (f^[n] z).im ≤ (f^[n + 1] z).im := by
  have step_of : ∀ w : ℂ, A ≤ w.re → b ≤ w.im → w.re + c ≤ (f w).re ∧ w.im ≤ (f w).im := by
    intro w hwre hwim
    have hw_uhp : w ∈ upperHalfPlaneSet := lt_of_lt_of_le hb hwim
    have hfw := eq_add_herglotzDrift_add_herglotzTail hf hmom hw_uhp
    have hre_abs : |(herglotzTail f w).re| < c :=
      (Complex.abs_re_le_norm _).trans_lt (hA w hwre hwim)
    have hre_eq : (f w).re = w.re + herglotzDrift f + (herglotzTail f w).re := by rw [hfw]; simp
    exact ⟨by linarith [(abs_lt.mp hre_abs).1], hf.im_le_im hw_uhp⟩
  intro n
  induction n with
  | zero => obtain ⟨h1, h2⟩ := step_of z hzre hzim; simpa using ⟨h1, hzim, h2⟩
  | succ n ih =>
    obtain ⟨hn_re, hn_step, hn_im, hn_im_step⟩ := ih
    have hre1 : z.re + ((n + 1 : ℕ) : ℝ) * c ≤ (f^[n + 1] z).re := by push_cast; linarith
    have him1 : b ≤ (f^[n + 1] z).im := hn_im.trans hn_im_step
    have hA1 : A ≤ (f^[n + 1] z).re := by
      have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * c := by positivity
      linarith
    obtain ⟨hs_re, hs_im⟩ := step_of (f^[n + 1] z) hA1 him1
    rw [← Function.iterate_succ_apply' f (n + 1) z] at hs_re hs_im
    exact ⟨hre1, hs_re, him1, hs_im⟩

private lemma orbit_re_sub_ge_mul_caseI {x : ℕ → ℝ} {c : ℝ}
    (hstep : ∀ n : ℕ, x n + c ≤ x (n + 1)) {m n : ℕ} (hmn : m ≤ n) :
    x m + ((n - m : ℕ) : ℝ) * c ≤ x n := by
  have hadd : ∀ k : ℕ, x m + (k : ℝ) * c ≤ x (m + k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [← Nat.add_assoc]; have hs := hstep (m + k); push_cast; linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  simpa [Nat.add_sub_cancel_left] using hadd k

private lemma sum_inv_sq_neg_le {u c : ℝ} (hu : 1 ≤ u) (hc : 0 < c) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / (u + (n : ℝ) * c) ^ 2 ≤ 1 / u ^ 2 + 1 / (c * u) := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  rcases N with _ | M
  · simp only [Finset.range_zero, Finset.sum_empty]; positivity
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ k : ℕ, 1 / (u + ((k + 1 : ℕ) : ℝ) * c) ^ 2 ≤
        (1 / c) * (1 / (u + (k : ℝ) * c) - 1 / (u + ((k + 1 : ℕ) : ℝ) * c)) := fun k ↦ by
      have hk0 : 0 < u + (k : ℝ) * c := by positivity
      have hk1 : 0 < u + ((k + 1 : ℕ) : ℝ) * c := by positivity
      have hle : u + (k : ℝ) * c ≤ u + ((k + 1 : ℕ) : ℝ) * c := by push_cast; linarith
      have hdiff : (1 / c) * (1 / (u + (k : ℝ) * c) - 1 / (u + ((k + 1 : ℕ) : ℝ) * c)) =
          1 / ((u + (k : ℝ) * c) * (u + ((k + 1 : ℕ) : ℝ) * c)) := by
        field_simp [hc.ne', hk0.ne', hk1.ne']; push_cast; ring
      rw [hdiff]; exact one_div_le_one_div_of_le (mul_pos hk0 hk1) (by nlinarith)
    have hsum_le : ∑ k ∈ Finset.range M, 1 / (u + ((k + 1 : ℕ) : ℝ) * c) ^ 2 ≤
        (1 / c) * (1 / u - 1 / (u + (M : ℝ) * c)) := by
      have htele : ∑ k ∈ Finset.range M,
          (1 / (u + (k : ℝ) * c) - 1 / (u + ((k + 1 : ℕ) : ℝ) * c)) =
          1 / u - 1 / (u + (M : ℝ) * c) := by
        simpa using Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (u + (k : ℝ) * c)) M
      rw [← htele, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hterm k
    have hnonneg : 0 ≤ 1 / (u + (M : ℝ) * c) := by positivity
    have hbound : (1 / c) * (1 / u - 1 / (u + (M : ℝ) * c)) ≤ 1 / (c * u) :=
      (mul_le_mul_of_nonneg_left (by linarith : 1 / u - 1 / (u + (M : ℝ) * c) ≤ 1 / u)
        (by positivity)).trans_eq (by ring)
    linarith

private lemma summable_inv_one_add_mul_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ ↦ 1 / (1 + c ^ 2 * (k : ℝ) ^ 2)) := by
  rw [← summable_nat_add_iff 1]
  have hp : Summable (fun k : ℕ ↦ (c ^ 2)⁻¹ * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left (c ^ 2)⁻¹
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hp
  have hk : 0 < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
  calc 1 / (1 + c ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2)
      ≤ 1 / (c ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hc) hk) (by linarith)
    _ = (c ^ 2)⁻¹ * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp [hc.ne', hk.ne']

private lemma sum_inv_one_add_sub_sq_le {x : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hstep : ∀ n : ℕ, x n + c ≤ x (n + 1)) (t : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / (1 + (t - x n) ^ 2) ≤
      2 * ∑' k : ℕ, 1 / (1 + c ^ 2 * (k : ℝ) ^ 2) := by
  classical
  let g : ℕ → ℝ := fun k ↦ 1 / (1 + c ^ 2 * (k : ℝ) ^ 2)
  have hg_sum : Summable g := summable_inv_one_add_mul_sq hc
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦ by dsimp only [g]; positivity
  have htsum_nonneg : 0 ≤ ∑' k : ℕ, g k := tsum_nonneg hg_nonneg
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n : ℕ ↦ x n ≤ t)]
  let S₁ := (Finset.range N).filter (fun n : ℕ ↦ x n ≤ t)
  let S₂ := (Finset.range N).filter (fun n : ℕ ↦ ¬ x n ≤ t)
  have hS₁ : ∑ n ∈ S₁, 1 / (1 + (t - x n) ^ 2) ≤ ∑' k : ℕ, g k := by
    rcases S₁.eq_empty_or_nonempty with h_emp | h_ne
    · rw [h_emp, Finset.sum_empty]; exact htsum_nonneg
    · let n_neg := S₁.max' h_ne
      have hn_le_t : x n_neg ≤ t := (Finset.mem_filter.mp (S₁.max'_mem h_ne)).2
      have hterm : ∀ n ∈ S₁, 1 / (1 + (t - x n) ^ 2) ≤ g (n_neg - n) := fun n hn ↦ by
        have hgap := orbit_re_sub_ge_mul_caseI hstep (Finset.le_max' S₁ n hn)
        have hdiff_ge : ((n_neg - n : ℕ) : ℝ) * c ≤ t - x n := by linarith
        have hnn : 0 ≤ ((n_neg - n : ℕ) : ℝ) * c := by positivity
        have hsq : c ^ 2 * ((n_neg - n : ℕ) : ℝ) ^ 2 ≤ (t - x n) ^ 2 := by nlinarith
        dsimp only [g]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hinj : Set.InjOn (fun n : ℕ ↦ n_neg - n) (S₁ : Set ℕ) :=
        fun n₁ hn₁ n₂ hn₂ (heq : n_neg - n₁ = n_neg - n₂) ↦ by
          have := Finset.le_max' S₁ n₁ hn₁; have := Finset.le_max' S₁ n₂ hn₂; omega
      calc ∑ n ∈ S₁, 1 / (1 + (t - x n) ^ 2)
          ≤ ∑ n ∈ S₁, g (n_neg - n) := Finset.sum_le_sum hterm
        _ = ∑ k ∈ S₁.image (fun n ↦ n_neg - n), g k := (Finset.sum_image hinj).symm
        _ ≤ ∑' k : ℕ, g k := hg_sum.sum_le_tsum _ fun k _ ↦ hg_nonneg k
  have hS₂ : ∑ n ∈ S₂, 1 / (1 + (t - x n) ^ 2) ≤ ∑' k : ℕ, g k := by
    rcases S₂.eq_empty_or_nonempty with h_emp | h_ne
    · rw [h_emp, Finset.sum_empty]; exact htsum_nonneg
    · let n_pos := S₂.min' h_ne
      have hn_gt_t : t < x n_pos := not_le.mp (Finset.mem_filter.mp (S₂.min'_mem h_ne)).2
      have hterm : ∀ n ∈ S₂, 1 / (1 + (t - x n) ^ 2) ≤ g (n - n_pos) := fun n hn ↦ by
        have hgap := orbit_re_sub_ge_mul_caseI hstep (Finset.min'_le S₂ n hn)
        have hdiff_ge : ((n - n_pos : ℕ) : ℝ) * c ≤ x n - t := by linarith
        have hnn : 0 ≤ ((n - n_pos : ℕ) : ℝ) * c := by positivity
        have hsq : c ^ 2 * ((n - n_pos : ℕ) : ℝ) ^ 2 ≤ (t - x n) ^ 2 := by nlinarith
        dsimp only [g]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hinj : Set.InjOn (fun n : ℕ ↦ n - n_pos) (S₂ : Set ℕ) :=
        fun n₁ hn₁ n₂ hn₂ (heq : n₁ - n_pos = n₂ - n_pos) ↦ by
          have := Finset.min'_le S₂ n₁ hn₁; have := Finset.min'_le S₂ n₂ hn₂; omega
      calc ∑ n ∈ S₂, 1 / (1 + (t - x n) ^ 2)
          ≤ ∑ n ∈ S₂, g (n - n_pos) := Finset.sum_le_sum hterm
        _ = ∑ k ∈ S₂.image (fun n ↦ n - n_pos), g k := (Finset.sum_image hinj).symm
        _ ≤ ∑' k : ℕ, g k := hg_sum.sum_le_tsum _ fun k _ ↦ hg_nonneg k
  change ∑ n ∈ S₁, _ + ∑ n ∈ S₂, _ ≤ 2 * ∑' k : ℕ, g k
  linarith

private lemma integrable_and_integral_sum_range {μ : Measure ℝ} {k : ℕ → ℝ → ℝ}
    (hk : ∀ n : ℕ, Integrable (k n) μ) (N : ℕ) :
    Integrable (fun t ↦ ∑ n ∈ Finset.range N, k n t) μ ∧
      ∫ t : ℝ, (∑ n ∈ Finset.range N, k n t) ∂μ = ∑ n ∈ Finset.range N, ∫ t : ℝ, k n t ∂μ := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact ⟨ih.1.add (hk n), (integral_add ih.1 (hk n)).trans (by rw [ih.2])⟩

/-- If `f` is parabolic at `∞` and its Herglotz parameters satisfy `∫_{(-∞,0)} |t| dμ < +∞`,
`∫_{(0,+∞)} t^2 dμ < +∞`, and `β > ∫_ℝ t dμ`, then `f` has finite shift on `ℍ`. -/
theorem isFiniteShiftUHP_of_caseI {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    (hI : FiniteShiftHerglotzCaseI f) : IsFiniteShiftUHP f := by
  obtain ⟨hneg, hpos_sq, _⟩ := finiteShiftHerglotzCaseI_iff.mp hI
  obtain ⟨hmom, hd⟩ := integrable_abs_of_caseI hI
  let μ := uhpHerglotzMeasure f
  let c : ℝ := herglotzDrift f / 2
  have hc_pos : 0 < c := half_pos hd
  obtain ⟨A, _, hA⟩ := exists_quarterPlane_norm_herglotzTail_lt hneg hpos_sq zero_lt_one hc_pos
  let a : ℝ := max A 1
  have ha1 : 1 ≤ a := le_max_right A 1
  let z₀ : ℂ := (a : ℂ) + I
  have hz₀_re : z₀.re = a := by simp [z₀]
  have hz₀_im : z₀.im = 1 := by simp [z₀]
  have hz₀ : z₀ ∈ upperHalfPlaneSet := by change 0 < z₀.im; simp [hz₀_im]
  have horb := quarterPlane_orbit_step_caseI hf hmom zero_lt_one rfl hc_pos hA
    (hz₀_re.symm ▸ le_max_left A 1) hz₀_im.symm.le
  let x : ℕ → ℝ := fun n ↦ (f^[n] z₀).re
  let y : ℕ → ℝ := fun n ↦ (f^[n] z₀).im
  have hx_ge : ∀ n : ℕ, 1 + (n : ℝ) * c ≤ x n := fun n ↦ by
    have h := (horb n).1; rw [hz₀_re] at h; dsimp only [x, c]; linarith
  have hx_step : ∀ n : ℕ, x n + c ≤ x (n + 1) := fun n ↦ (horb n).2.1
  have hy_ge : ∀ n : ℕ, 1 ≤ y n := fun n ↦ (horb n).2.2.1
  have hy_pos : ∀ n : ℕ, 0 < y n := fun n ↦ lt_of_lt_of_le zero_lt_one (hy_ge n)
  let k : ℕ → ℝ → ℝ := fun n t ↦ (1 + t ^ 2) / ((t - x n) ^ 2 + y n ^ 2)
  have hk_int : ∀ n : ℕ, Integrable (k n) μ := fun n ↦ by
    have hzn : f^[n] z₀ ∈ upperHalfPlaneSet := hf.1.2.1.iterate n hz₀
    have him_int : Integrable (fun t : ℝ ↦ (TauCeti.nevanlinnaKernel (f^[n] z₀) t).im) μ :=
      Complex.imCLM.integrable_comp (TauCeti.integrable_nevanlinnaKernel hzn μ)
    refine (him_int.const_mul (y n)⁻¹).congr (ae_of_all _ fun t ↦ ?_)
    dsimp only [k, x, y]; rw [TauCeti.nevanlinnaKernel_im, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, zero_sub, mul_neg, neg_mul, neg_neg]
    have hyn_ne : (f^[n] z₀).im ≠ 0 := (hy_pos n).ne'
    field_simp [hyn_ne]
  have hy_quot_eq : ∀ n : ℕ, (y (n + 1) - y n) / y n = ∫ t : ℝ, k n t ∂μ := fun n ↦ by
    have hzn : f^[n] z₀ ∈ upperHalfPlaneSet := hf.1.2.1.iterate n hz₀
    have hfn := hf.eq_add_uhpHerglotz hzn
    rw [← Function.iterate_succ_apply' f n z₀] at hfn
    have him := congrArg Complex.im hfn; simp only [add_im, ofReal_im, add_zero] at him
    rw [Complex.im_integral_nevanlinnaKernel μ hzn] at him
    have hdiff : y (n + 1) - y n =
        ∫ t : ℝ, y n * (1 + t ^ 2) / Complex.normSq ((t : ℂ) - f^[n] z₀) ∂μ := by
      dsimp only [y]; linarith
    rw [hdiff, div_eq_inv_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only [k, x, y]; rw [Complex.normSq_apply]
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, zero_sub, mul_neg, neg_mul, neg_neg]
    have hyn_ne : (f^[n] z₀).im ≠ 0 := (hy_pos n).ne'
    field_simp [hyn_ne]
  let S_c : ℝ := ∑' m : ℕ, 1 / (1 + c ^ 2 * (m : ℝ) ^ 2)
  let B : ℝ → ℝ := (Iic (0 : ℝ)).indicator (fun t ↦ 1 + (1 + |t|) / c) +
    (Ioi (0 : ℝ)).indicator (fun t ↦ 2 * S_c * (1 + t ^ 2))
  have hB_int : Integrable B μ := by
    have hzero : IntegrableOn (fun t : ℝ ↦ |t|) ({0} : Set ℝ) μ :=
      (integrableOn_const (C := (0 : ℝ)) (by simp)).congr_fun
        (fun t ht ↦ by simp [mem_singleton_iff.mp ht]) (measurableSet_singleton 0)
    have habs_iic : IntegrableOn (fun t : ℝ ↦ |t|) (Iic 0) μ :=
      (Iio_union_right (a := (0 : ℝ))).symm ▸ hneg.union hzero
    have hB1 : IntegrableOn (fun t : ℝ ↦ 1 + (1 + |t|) / c) (Iic 0) μ :=
      (integrableOn_const (by simp)).add
        (((integrableOn_const (by simp)).add habs_iic).div_const c)
    have hB2 : IntegrableOn (fun t : ℝ ↦ 2 * S_c * (1 + t ^ 2)) (Ioi 0) μ :=
      ((integrableOn_const (by simp)).add hpos_sq).const_mul (2 * S_c)
    exact ((integrable_indicator_iff measurableSet_Iic).mpr hB1).add
      ((integrable_indicator_iff measurableSet_Ioi).mpr hB2)
  have hsum_le_B : ∀ (N : ℕ) (t : ℝ), ∑ n ∈ Finset.range N, k n t ≤ B t := fun N t ↦ by
    have h1t : 0 ≤ 1 + t ^ 2 := by positivity
    rcases le_or_gt t 0 with ht | ht
    · change ∑ n ∈ Finset.range N, k n t ≤
        (Iic (0 : ℝ)).indicator (fun t ↦ 1 + (1 + |t|) / c) t +
          (Ioi (0 : ℝ)).indicator (fun t ↦ 2 * S_c * (1 + t ^ 2)) t
      rw [indicator_of_mem ht, indicator_of_notMem (not_lt.mpr ht : t ∉ Ioi (0 : ℝ)), add_zero]
      let u : ℝ := 1 + |t|
      have hu1 : 1 ≤ u := by dsimp only [u]; linarith [abs_nonneg t]
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
      have hterm : ∀ n : ℕ, k n t ≤ (1 + t ^ 2) * (1 / (u + (n : ℝ) * c) ^ 2) := fun n ↦ by
        have hxn := hx_ge n; have habs : |t| = -t := abs_of_nonpos ht
        have hgap : u + (n : ℝ) * c ≤ x n - t := by dsimp only [u]; linarith
        have hu_c_pos : 0 < u + (n : ℝ) * c := by positivity
        dsimp only [k]; rw [mul_one_div]
        exact div_le_div_of_nonneg_left h1t (sq_pos_of_pos hu_c_pos)
          (by nlinarith [sq_nonneg (y n)])
      have hsum1 : ∑ n ∈ Finset.range N, k n t ≤
          (1 + t ^ 2) * ∑ n ∈ Finset.range N, 1 / (u + (n : ℝ) * c) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ ↦ hterm n
      have hsum2 := mul_le_mul_of_nonneg_left (sum_inv_sq_neg_le hu1 hc_pos N) h1t
      have h1t_le : 1 + t ^ 2 ≤ u ^ 2 := by dsimp only [u]; nlinarith [abs_nonneg t, sq_abs t]
      have halg : (1 + t ^ 2) * (1 / u ^ 2 + 1 / (c * u)) ≤ 1 + u / c := by
        have h_first : (1 + t ^ 2) * (1 / u ^ 2) ≤ 1 := by
          rw [mul_one_div, div_le_one (sq_pos_of_pos hu_pos)]; exact h1t_le
        have h_second : (1 + t ^ 2) * (1 / (c * u)) ≤ u / c := by
          rw [mul_one_div, div_le_div_iff₀ (mul_pos hc_pos hu_pos) hc_pos]; nlinarith
        linarith
      exact hsum1.trans (hsum2.trans halg)
    · change ∑ n ∈ Finset.range N, k n t ≤
        (Iic (0 : ℝ)).indicator (fun t ↦ 1 + (1 + |t|) / c) t +
          (Ioi (0 : ℝ)).indicator (fun t ↦ 2 * S_c * (1 + t ^ 2)) t
      rw [indicator_of_notMem (not_le.mpr ht : t ∉ Iic (0 : ℝ)), indicator_of_mem ht, zero_add]
      have hterm : ∀ n : ℕ, k n t ≤ (1 + t ^ 2) * (1 / (1 + (t - x n) ^ 2)) := fun n ↦ by
        have hy1 : 1 ≤ y n ^ 2 := by nlinarith [hy_ge n]
        dsimp only [k]; rw [mul_one_div]
        exact div_le_div_of_nonneg_left h1t (by positivity) (by linarith)
      calc ∑ n ∈ Finset.range N, k n t
          ≤ ∑ n ∈ Finset.range N, (1 + t ^ 2) * (1 / (1 + (t - x n) ^ 2)) :=
            Finset.sum_le_sum fun n _ ↦ hterm n
        _ = (1 + t ^ 2) * ∑ n ∈ Finset.range N, 1 / (1 + (t - x n) ^ 2) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 + t ^ 2) * (2 * S_c) :=
            mul_le_mul_of_nonneg_left (sum_inv_one_add_sub_sq_le hc_pos hx_step t N) h1t
        _ = 2 * S_c * (1 + t ^ 2) := by ring
  refine isFiniteShiftUHP_iff.mpr ⟨hf, z₀, hz₀, Real.exp (∫ t : ℝ, B t ∂μ), ?_⟩
  rintro _ ⟨N, rfl⟩
  have hlog_step : ∀ n : ℕ, Real.log (y (n + 1)) - Real.log (y n) ≤ (y (n + 1) - y n) / y n :=
    fun n ↦ by
      rw [← Real.log_div (hy_pos (n + 1)).ne' (hy_pos n).ne']
      exact (Real.log_le_sub_one_of_pos (div_pos (hy_pos (n + 1)) (hy_pos n))).trans_eq
        (by field_simp [(hy_pos n).ne'])
  have hlog_N : Real.log (y N) ≤ ∑ n ∈ Finset.range N, (y (n + 1) - y n) / y n := by
    have htele := Finset.sum_range_sub (fun n : ℕ ↦ Real.log (y n)) N
    have hy0 : Real.log (y 0) = 0 := by simp [y, hz₀_im]
    rw [hy0, sub_zero] at htele; rw [← htele]
    exact Finset.sum_le_sum fun n _ ↦ hlog_step n
  obtain ⟨hsum_intble, hsum_int_eq⟩ := integrable_and_integral_sum_range hk_int N
  have hsum_int : ∑ n ∈ Finset.range N, (y (n + 1) - y n) / y n =
      ∫ t : ℝ, (∑ n ∈ Finset.range N, k n t) ∂μ := by
    simp_rw [hy_quot_eq]; exact hsum_int_eq.symm
  have hint_le : ∫ t : ℝ, (∑ n ∈ Finset.range N, k n t) ∂μ ≤ ∫ t : ℝ, B t ∂μ :=
    integral_mono hsum_intble hB_int (hsum_le_B N)
  calc (f^[N] z₀).im = Real.exp (Real.log (y N)) := (Real.exp_log (hy_pos N)).symm
    _ ≤ Real.exp (∫ t : ℝ, B t ∂μ) := Real.exp_le_exp.mpr (by linarith)

/-- If `f` is parabolic at `∞` and its Herglotz parameters satisfy `∫_{(-∞,0)} t^2 dμ < +∞`,
`∫_{(0,+∞)} |t| dμ < +∞`, and `β < ∫_ℝ t dμ`, then `f` has finite shift on `ℍ`. -/
theorem isFiniteShiftUHP_of_caseII {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    (hII : FiniteShiftHerglotzCaseII f) : IsFiniteShiftUHP f :=
  (isFiniteShiftUHP_uhpReflect_iff hf).mp <|
    isFiniteShiftUHP_of_caseI hf.uhpReflect.1
      ((finiteShiftHerglotzCaseI_uhpReflect_iff hf).mpr hII)

/-- Either Herglotz regime `FiniteShiftHerglotzCaseI f` or `FiniteShiftHerglotzCaseII f` implies
`IsFiniteShiftUHP f` for any parabolic self-map `f` of `ℍ` at `∞`. -/
theorem isFiniteShiftUHP_of_herglotz_cases {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    (h : FiniteShiftHerglotzCaseI f ∨ FiniteShiftHerglotzCaseII f) : IsFiniteShiftUHP f :=
  h.elim (isFiniteShiftUHP_of_caseI hf) (isFiniteShiftUHP_of_caseII hf)

/-! ### Subsections 3.2 & 3.3: First-Moment Equivalence and Angular-Regularity Remarks -/

/-- When `∫_ℝ |t| dμ(t) < +∞`, a parabolic self-map `f` of `ℍ` at `∞` has positive hyperbolic
step if and only if it has finite shift. -/
theorem isPositiveHyperbolicStepUHP_iff_isFiniteShiftUHP_of_integrable_abs {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) (hmom : Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f)) :
    IsPositiveHyperbolicStepUHP f ↔ IsFiniteShiftUHP f :=
  ⟨fun hphs ↦ hf.isFiniteShiftUHP_of_isPositiveHyperbolicStepUHP_of_integrable_abs hphs hmom,
    fun hfs ↦ hfs.isPositiveHyperbolicStepUHP⟩

/-- By the Julia–Wolff–Carathéodory theorem, every holomorphic self-map `g` of the unit disc
without interior fixed points has a unique boundary Denjoy–Wolff point `τ ∈ ∂𝔻` and belongs to
the first-order angular regularity class `C_A^1(τ)`. -/
theorem isAngularClassAt_one_of_nonEllipticDisc {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    (hnofix : ∀ w ∈ ball (0 : ℂ) 1, g w ≠ w) :
    ∃! τ ∈ sphere (0 : ℂ) 1,
      TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ τ) atTop (ball 0 1) ∧
      IsAngularClassAt 1 g τ ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ HasAngularDerivAt g τ τ (δ : ℂ) :=
  Complex.isAngularClassAt_one_of_no_fixedPt hg hmaps hnofix

/-- Every parabolic self-map `g` of the unit disc with Denjoy–Wolff point `τ ∈ ∂𝔻` belongs to
`C_A^1(τ)` with angular derivative `1`. -/
theorem isAngularClassAt_one_of_isParabolicDiscAt {g : ℂ → ℂ} {τ : ℂ}
    (hg : IsParabolicDiscAt g τ) :
    IsAngularClassAt 1 g τ ∧
      ∃ γ : ℂ → ℂ, DifferentiableOn ℂ γ (ball 0 1) ∧
        (∀ w ∈ ball (0 : ℂ) 1, g w = τ + (1 : ℂ) * (w - τ) + γ w) ∧
        HasNontangentialLimit (fun w ↦ γ w / (w - τ)) τ 0 :=
  hg.isAngularClassAt_one

/-- Sufficiency half of the angular-class characterization of finite shift on `𝔻`: a parabolic
disc self-map of positive hyperbolic step at `τ ∈ ∂𝔻` belonging to `C_A^2(τ)` has finite shift. -/
theorem isFiniteShiftDiscAt_of_isPositiveHyperbolicStepDiscAt_of_isAngularClassAt_two
    {g : ℂ → ℂ} {τ : ℂ} (hg_phs : IsPositiveHyperbolicStepDiscAt g τ)
    (hg_ca2 : IsAngularClassAt 2 g τ) : IsFiniteShiftDiscAt g τ :=
  hg_phs.isFiniteShiftDiscAt_of_isAngularClassAt_two hg_ca2

/-- If `f` is parabolic on `ℍ` at `∞` with `∫_ℝ |t| dμ(t) < +∞`, then its Cayley conjugate
`uhpToDiscConj τ f` on `𝔻` with Denjoy–Wolff point `τ ∈ ∂𝔻` (`‖τ‖ = 1`) belongs to `C_A^2(τ)`. -/
theorem isAngularClassAt_two_uhpToDiscConj_of_integrable_abs {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) (hmom : Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f))
    {τ : ℂ} (hτ : ‖τ‖ = 1) :
    IsAngularClassAt 2 (uhpToDiscConj τ f) τ :=
  (hf.isAngularClassAt_two_uhpToDiscConj hmom hτ).1

/-- Any holomorphic disc self-map `ϕ : 𝔻 → 𝔻` conjugated via `cayleyToUHP τ` (`‖τ‖ = 1`) to a
parabolic half-plane map `f` at `∞` with `∫_ℝ |t| dμ(t) < +∞` belongs to `C_A^2(τ)`. -/
theorem isAngularClassAt_two_of_cayley_conj_integrable_abs {f ϕ : ℂ → ℂ} {τ : ℂ}
    (hτ : ‖τ‖ = 1) (hϕ_diff : DifferentiableOn ℂ ϕ (ball 0 1))
    (hϕ_maps : MapsTo ϕ (ball 0 1) (ball 0 1)) (hf : IsParabolicAtInf f)
    (hmom : Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f))
    (hconj : ∀ w ∈ ball (0 : ℂ) 1, cayleyToUHP τ (ϕ w) = f (cayleyToUHP τ w)) :
    IsAngularClassAt 2 ϕ τ := by
  have hτ_ne : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  have heq : EqOn ϕ (uhpToDiscConj τ f) (ball 0 1) := by
    intro w hw
    have hϕw_ball : ϕ w ∈ ball (0 : ℂ) 1 := hϕ_maps hw
    have hϕw_ne : ϕ w ≠ τ := by
      intro h
      have hlt : ‖ϕ w‖ < 1 := mem_ball_zero_iff.mp hϕw_ball
      rw [h, hτ] at hlt
      exact lt_irrefl 1 hlt
    rw [uhpToDiscConj_def, ← hconj w hw, uhpToDisc_cayleyToUHP hτ_ne hϕw_ne]
  have hca2 := isAngularClassAt_two_uhpToDiscConj_of_integrable_abs hf hmom hτ
  obtain ⟨_, _, hlim, c, γ, hγ_diff, hrep, hγ_lim⟩ := isAngularClassAt_iff.mp hca2
  refine isAngularClassAt_iff.mpr ⟨hτ, hϕ_diff, ?_, c, γ, hγ_diff, fun w hw ↦ ?_, hγ_lim⟩
  · refine hasNontangentialLimit_iff.mpr fun M hM ↦ ?_
    refine (hasNontangentialLimit_iff.mp hlim M hM).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (heq (stolzRegion_subset_ball τ M hw)).symm
  · rw [heq hw, hrep w hw]

/-- Counterexample to the converse of `isAngularClassAt_two_uhpToDiscConj_of_integrable_abs`:
`f(z) = z + i` is parabolic at `∞` and its disc conjugate belongs to `C_A^2(1)`, yet
`∫_ℝ |t| dμ(t) = +∞`. -/
theorem exists_isAngularClassAt_two_not_integrable_abs :
    ∃ f : ℂ → ℂ, IsParabolicAtInf f ∧ IsAngularClassAt 2 (uhpToDiscConj 1 f) 1 ∧
      ¬ Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f) :=
  ⟨fun z ↦ z + I, Complex.uhpHerglotz_add_I.1, Complex.isAngularClassAt_two_uhpToDiscConj_add_I,
    Complex.not_integrable_abs_uhpHerglotzMeasure_add_I⟩

/-! ### Subsection 3.4: Quarter-Plane Cesàro Limit and Normal-Family Convergence on `ℍ` -/

/-- **Quarter-plane Cesàro limit in Case (i)**: if `f` has finite shift and satisfies
`FiniteShiftHerglotzCaseI f`, then there exist `a, b > 0` such that for every `z ∈ ℂ` with
`z.re > a` and `z.im > b`, `herglotzTail f (f^[n] z) → 0`,
`(f^[n + 1] z).re - (f^[n] z).re → herglotzDrift f`, and `f^[n] z / n → herglotzDrift f`. -/
theorem exists_quarterPlane_tendsto_iterate_div_of_caseI {f : ℂ → ℂ}
    (hf : IsFiniteShiftUHP f) (hI : FiniteShiftHerglotzCaseI f) :
    ∃ a > 0, ∃ b > 0, ∀ z : ℂ, a < z.re → b < z.im →
      Tendsto (fun n : ℕ ↦ herglotzTail f (f^[n] z)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (f^[n + 1] z).re - (f^[n] z).re) atTop (𝓝 (herglotzDrift f)) ∧
      Tendsto (fun n : ℕ ↦ f^[n] z / (n : ℝ)) atTop (𝓝 (herglotzDrift f : ℂ)) := by
  have hf_par : IsParabolicAtInf f := (isFiniteShiftUHP_iff.mp hf).1
  obtain ⟨hneg, hpos_sq, _⟩ := finiteShiftHerglotzCaseI_iff.mp hI
  obtain ⟨hmom, hd⟩ := integrable_abs_of_caseI hI
  let c : ℝ := herglotzDrift f / 2
  have hc_pos : 0 < c := half_pos hd
  obtain ⟨A, hA_pos, hA⟩ := exists_quarterPlane_norm_herglotzTail_lt hneg hpos_sq zero_lt_one hc_pos
  refine ⟨A, hA_pos, 1, zero_lt_one, fun z hzre hzim ↦ ?_⟩
  have hz_uhp : z ∈ upperHalfPlaneSet := lt_trans zero_lt_one hzim
  have horb := quarterPlane_orbit_step_caseI hf_par hmom zero_lt_one rfl hc_pos hA hzre.le hzim.le
  have hre_top : Tendsto (fun n : ℕ ↦ (f^[n] z).re) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (horb n).1)
      (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hc_pos))
  have hfilt : Tendsto (fun n : ℕ ↦ f^[n] z) atTop
      (comap Complex.re atTop ⊓ 𝓟 {w : ℂ | 1 ≤ w.im}) :=
    tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hre_top,
      tendsto_principal.mpr (Eventually.of_forall fun n ↦ (horb n).2.2.1)⟩
  have htail : Tendsto (fun n : ℕ ↦ herglotzTail f (f^[n] z)) atTop (𝓝 0) :=
    (tendsto_herglotzTail_quarterPlane hneg hpos_sq zero_lt_one).comp hfilt
  have hstep_re : Tendsto (fun n : ℕ ↦ (f^[n + 1] z).re - (f^[n] z).re) atTop
      (𝓝 (herglotzDrift f)) := by
    have h0 : Tendsto (fun n : ℕ ↦ herglotzDrift f + (herglotzTail f (f^[n] z)).re) atTop
        (𝓝 (herglotzDrift f + 0)) :=
      tendsto_const_nhds.add ((Complex.continuous_re.tendsto 0).comp htail)
    rw [add_zero] at h0
    refine h0.congr fun n ↦ ?_
    have hfn := eq_add_herglotzDrift_add_herglotzTail hf_par hmom (hf_par.1.2.1.iterate n hz_uhp)
    rw [← Function.iterate_succ_apply' f n z] at hfn
    have hre := congrArg Complex.re hfn; simp only [add_re, ofReal_re] at hre; linarith
  have hre_div : Tendsto (fun n : ℕ ↦ (f^[n] z).re / (n : ℝ)) atTop (𝓝 (herglotzDrift f)) := by
    have hsum := hstep_re.cesaro.add (tendsto_const_nhds (x := z.re).div_atTop
      tendsto_natCast_atTop_atTop)
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htele := Finset.sum_range_sub (fun k : ℕ ↦ (f^[k] z).re) n
    simp only [Function.iterate_zero_apply] at htele
    rw [htele]; field_simp [hn_ne]; ring
  obtain ⟨Y, _, _, hY_bd⟩ := hf.tendsto_im_iterate hz_uhp
  have him_div : Tendsto (fun n : ℕ ↦ (f^[n] z).im / (n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n ↦ by
        have him_pos : 0 < (f^[n] z).im := hf_par.1.2.1.iterate n hz_uhp; positivity)
      (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right (hY_bd n) (Nat.cast_nonneg n))
      (tendsto_const_nhds (x := Y).div_atTop tendsto_natCast_atTop_atTop)
  have hdiv : Tendsto (fun n : ℕ ↦ f^[n] z / (n : ℝ)) atTop (𝓝 (herglotzDrift f : ℂ)) := by
    have hcomb : Tendsto (fun n : ℕ ↦ (((f^[n] z).re / (n : ℝ) : ℝ) : ℂ) +
        (((f^[n] z).im / (n : ℝ) : ℝ) : ℂ) * I) atTop (𝓝 ((herglotzDrift f : ℂ) + (0 : ℂ) * I)) :=
      ((Complex.continuous_ofReal.tendsto _).comp hre_div).add
        (((Complex.continuous_ofReal.tendsto _).comp him_div).mul tendsto_const_nhds)
    simp only [zero_mul, add_zero] at hcomb
    exact hcomb.congr fun n ↦ by apply Complex.ext <;> simp
  exact ⟨htail, hstep_re, hdiv⟩

private lemma uhpPoincareDist_iterate_le {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hf_maps : MapsTo f upperHalfPlaneSet upperHalfPlaneSet)
    {z w : ℂ} (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (n : ℕ) :
    uhpPoincareDist (f^[n] z) (f^[n] w) ≤ uhpPoincareDist z w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (uhpPoincareDist_map_le hf_diff hf_maps
      (hf_maps.iterate n hz) (hf_maps.iterate n hw)).trans ih

/-- If `f` has finite shift on `ℍ` and `‖f^[n] z₀ / n‖` is bounded at one basepoint `z₀ ∈ ℍ`,
then the sequence `fun n z ↦ f^[n] z / n` is locally bounded on `ℍ`. -/
theorem isLocallyBoundedOn_iterate_div {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f)
    (hbd : ∃ z₀ ∈ upperHalfPlaneSet, BddAbove (Set.range fun n : ℕ ↦ ‖f^[n] z₀ / (n : ℝ)‖)) :
    TauCeti.IsLocallyBoundedOn (fun (n : ℕ) (z : ℂ) ↦ f^[n] z / (n : ℝ)) upperHalfPlaneSet := by
  have hf_par : IsParabolicAtInf f := (isFiniteShiftUHP_iff.mp hf).1
  obtain ⟨z₀, hz₀, M₀, hM₀⟩ := hbd
  have hz₀_im : 0 < z₀.im := hz₀
  obtain ⟨Y, hY_pos, _, hY_bd⟩ := hf.tendsto_im_iterate hz₀
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K hK_sub hK_cpt
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, fun _ _ hz ↦ False.elim hz⟩
  · obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
      hK_cpt.exists_isMinOn hK_ne Complex.continuous_im.continuousOn
    obtain ⟨z_max, _, hz_max⟩ := hK_cpt.exists_isMaxOn hK_ne
      (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
    let m : ℝ := z_min.im
    have hm_pos : 0 < m := hK_sub hz_min_mem
    let R : ℝ := ‖z_max - z₀‖
    let D : ℝ := R / Real.sqrt (m * z₀.im)
    refine ⟨max 0 (2 * Y * Real.exp (2 * D) + M₀), fun n z hzK ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn_ne
    · simp only [Nat.cast_zero, ofReal_zero, div_zero, norm_zero]; exact le_max_left _ _
    · have hz : z ∈ upperHalfPlaneSet := hK_sub hzK
      have hz_im : 0 < z.im := hz
      have hd0_le : uhpPoincareDist z z₀ ≤ D := by
        have hd_nn : 0 ≤ uhpPoincareDist z z₀ := uhpPoincareDist_nonneg z z₀
        have h2sinh : uhpPoincareDist z z₀ ≤ 2 * Real.sinh (uhpPoincareDist z z₀) := by
          rw [Real.sinh_eq]
          linarith [Real.add_one_le_exp (uhpPoincareDist z z₀),
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd_nn)]
        have h2sinh_eq : 2 * Real.sinh (uhpPoincareDist z z₀) =
            ‖z - z₀‖ / Real.sqrt (z.im * z₀.im) := by
          rw [sinh_uhpPoincareDist hz_im hz₀_im]; ring
        have hsqrt_pos : 0 < Real.sqrt (m * z₀.im) := Real.sqrt_pos.mpr (mul_pos hm_pos hz₀_im)
        calc uhpPoincareDist z z₀
            ≤ ‖z - z₀‖ / Real.sqrt (z.im * z₀.im) := h2sinh.trans_eq h2sinh_eq
          _ ≤ R / Real.sqrt (z.im * z₀.im) :=
              div_le_div_of_nonneg_right (hz_max hzK) (Real.sqrt_nonneg _)
          _ ≤ R / Real.sqrt (m * z₀.im) := div_le_div_of_nonneg_left (norm_nonneg _) hsqrt_pos
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hz_min hzK) hz₀_im.le))
      have hfnz : f^[n] z ∈ upperHalfPlaneSet := hf_par.1.2.1.iterate n hz
      have hfnz₀ : f^[n] z₀ ∈ upperHalfPlaneSet := hf_par.1.2.1.iterate n hz₀
      let dn : ℝ := uhpPoincareDist (f^[n] z) (f^[n] z₀)
      have hdn_nn : 0 ≤ dn := uhpPoincareDist_nonneg _ _
      have hdn_le : dn ≤ D :=
        (uhpPoincareDist_iterate_le hf_par.1.1 hf_par.1.2.1 hz hz₀ n).trans hd0_le
      have him_fnz : (f^[n] z).im ≤ Y * Real.exp (2 * D) := by
        have h1 := im_le_im_mul_exp_two_mul_uhpPoincareDist hfnz₀ hfnz
        rw [uhpPoincareDist_comm] at h1
        exact h1.trans (mul_le_mul (hY_bd n) (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_nonneg _) hY_pos.le)
      have hsqrt_fn : Real.sqrt ((f^[n] z).im * (f^[n] z₀).im) ≤ Y * Real.exp D := by
        have hexp_sq : Real.exp D ^ 2 = Real.exp (2 * D) := by rw [sq, ← Real.exp_add]; ring_nf
        have hprod : (f^[n] z).im * (f^[n] z₀).im ≤ (Y * Real.exp D) ^ 2 :=
          calc (f^[n] z).im * (f^[n] z₀).im
              ≤ (Y * Real.exp (2 * D)) * Y :=
                mul_le_mul him_fnz (hY_bd n) (le_of_lt hfnz₀) (by positivity)
            _ = (Y * Real.exp D) ^ 2 := by rw [← hexp_sq]; ring
        exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
      have hsinh_dn : Real.sinh dn ≤ Real.exp D := by
        rw [Real.sinh_eq]
        linarith [Real.exp_pos (-dn), Real.exp_le_exp.mpr hdn_le, Real.exp_pos D]
      have hdiff_norm : ‖f^[n] z - f^[n] z₀‖ ≤ 2 * Y * Real.exp (2 * D) := by
        have hsqrt_pos : 0 < 2 * Real.sqrt ((f^[n] z).im * (f^[n] z₀).im) :=
          mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hfnz hfnz₀))
        have heq_norm : ‖f^[n] z - f^[n] z₀‖ =
            2 * Real.sqrt ((f^[n] z).im * (f^[n] z₀).im) * Real.sinh dn := by
          have h := (div_eq_iff hsqrt_pos.ne').mp (sinh_uhpPoincareDist hfnz hfnz₀).symm; linarith
        have hexp_add : Real.exp D * Real.exp D = Real.exp (2 * D) := by
          rw [← Real.exp_add]; ring_nf
        rw [heq_norm]
        calc 2 * Real.sqrt ((f^[n] z).im * (f^[n] z₀).im) * Real.sinh dn
            ≤ (2 * (Y * Real.exp D)) * Real.exp D :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_fn zero_le_two) hsinh_dn
                (Real.sinh_nonneg_iff.mpr hdn_nn) (by positivity)
          _ = 2 * Y * Real.exp (2 * D) := by rw [← hexp_add]; ring
      have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn_ne
      have hquot_diff : ‖(f^[n] z - f^[n] z₀) / (n : ℝ)‖ ≤ 2 * Y * Real.exp (2 * D) := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact (div_le_self (norm_nonneg _) hn_ge_one).trans hdiff_norm
      have htri : ‖f^[n] z / (n : ℝ)‖ ≤
          ‖(f^[n] z - f^[n] z₀) / (n : ℝ)‖ + ‖f^[n] z₀ / (n : ℝ)‖ := by
        have hsplit : f^[n] z / (n : ℝ) =
            (f^[n] z - f^[n] z₀) / (n : ℝ) + f^[n] z₀ / (n : ℝ) := by ring
        rw [hsplit]; exact norm_add_le _ _
      exact (htri.trans (add_le_add hquot_diff (hM₀ ⟨n, rfl⟩))).trans (le_max_right _ _)

private lemma differentiableOn_iterate_uhp {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hf_maps : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) (n : ℕ) :
    DifferentiableOn ℂ (f^[n]) upperHalfPlaneSet := by
  induction n with
  | zero => exact differentiableOn_id
  | succ n ih => rw [Function.iterate_succ']; exact hf_diff.comp ih (hf_maps.iterate n)

private lemma tendstoLocallyUniformlyOn_iterate_div_of_caseI {f : ℂ → ℂ}
    (hf : IsFiniteShiftUHP f) (hI : FiniteShiftHerglotzCaseI f) :
    TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ f^[n] z / (n : ℝ))
      (fun _ ↦ (herglotzDrift f : ℂ)) atTop upperHalfPlaneSet := by
  have hf_par : IsParabolicAtInf f := (isFiniteShiftUHP_iff.mp hf).1
  obtain ⟨a, _, b, hb_pos, hqp⟩ := exists_quarterPlane_tendsto_iterate_div_of_caseI hf hI
  let A : Set ℂ := {z : ℂ | a < z.re ∧ b < z.im}
  have hA_open : IsOpen A := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hA_sub : A ⊆ upperHalfPlaneSet := fun z hz ↦ lt_trans hb_pos hz.2
  let z₀ : ℂ := ((a + 1 : ℝ) : ℂ) + ((b + 1 : ℝ) : ℂ) * I
  have hz₀A : z₀ ∈ A := by refine ⟨?_, ?_⟩ <;> simp [z₀]
  have hz₀_uhp : z₀ ∈ upperHalfPlaneSet := hA_sub hz₀A
  have hz₀_conv : Tendsto (fun n : ℕ ↦ f^[n] z₀ / (n : ℝ)) atTop (𝓝 (herglotzDrift f : ℂ)) :=
    (hqp z₀ hz₀A.1 hz₀A.2).2.2
  have hloc_bd := isLocallyBoundedOn_iterate_div hf ⟨z₀, hz₀_uhp, hz₀_conv.norm.bddAbove_range⟩
  have hdiff_F : ∀ n : ℕ,
      DifferentiableOn ℂ (fun z : ℂ ↦ f^[n] z / (n : ℝ)) upperHalfPlaneSet := fun n ↦
    (differentiableOn_iterate_uhp hf_par.1.1 hf_par.1.2.1 n).div_const ((n : ℝ) : ℂ)
  have hpreconn : IsPreconnected upperHalfPlaneSet := (convex_halfSpace_im_gt 0).isPreconnected
  have hacc : AccPt z₀ (𝓟 A) := accPt_iff_frequently_nhdsNE.mpr
    (Filter.Eventually.frequently (nhdsWithin_le_nhds (hA_open.mem_nhds hz₀A)))
  obtain ⟨q, hq_diff, hq_eqA, hq_conv⟩ :=
    TauCeti.vitali_of_tendsto isOpen_upperHalfPlaneSet hpreconn hdiff_F hloc_bd hA_sub hz₀_uhp
      hacc (g := fun _ ↦ (herglotzDrift f : ℂ)) (fun z hz ↦ (hqp z hz.1 hz.2).2.2)
  have hev_eq : q =ᶠ[𝓝 z₀] (fun _ : ℂ ↦ (herglotzDrift f : ℂ)) :=
    Filter.eventuallyEq_of_mem (hA_open.mem_nhds hz₀A) fun _ hz ↦ hq_eqA hz
  exact hq_conv.congr_right
    ((hq_diff.analyticOnNhd isOpen_upperHalfPlaneSet).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hpreconn hz₀_uhp hev_eq)

/-- If `f` has finite shift on `ℍ` and satisfies either `FiniteShiftHerglotzCaseI f` or
`FiniteShiftHerglotzCaseII f`, then `f^[n] z / n → herglotzDrift f` locally uniformly on `ℍ`. -/
theorem tendstoLocallyUniformlyOn_iterate_div_of_cases {f : ℂ → ℂ}
    (hf : IsFiniteShiftUHP f)
    (hcases : FiniteShiftHerglotzCaseI f ∨ FiniteShiftHerglotzCaseII f) :
    TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ f^[n] z / (n : ℝ))
      (fun _ ↦ (herglotzDrift f : ℂ)) atTop upperHalfPlaneSet := by
  rcases hcases with hI | hII
  · exact tendstoLocallyUniformlyOn_iterate_div_of_caseI hf hI
  · have hf_par : IsParabolicAtInf f := (isFiniteShiftUHP_iff.mp hf).1
    have hconv_g := tendstoLocallyUniformlyOn_iterate_div_of_caseI
      ((isFiniteShiftUHP_uhpReflect_iff hf_par).mpr hf)
      ((finiteShiftHerglotzCaseI_uhpReflect_iff hf_par).mpr hII)
    let φ : ℂ → ℂ := fun z ↦ -starRingEnd ℂ z
    have hφ_uc : UniformContinuous φ :=
      uniformContinuous_neg.comp Complex.conjCLE.toContinuousLinearMap.uniformContinuous
    have hφ_maps : MapsTo φ upperHalfPlaneSet upperHalfPlaneSet := fun z hz ↦ by
      change 0 < (-starRingEnd ℂ z).im; simpa using hz
    have hcomp := hφ_uc.comp_tendstoLocallyUniformlyOn
      (hconv_g.comp φ hφ_maps hφ_uc.continuous.continuousOn)
    have hlim_eq : φ ∘ ((fun _ : ℂ ↦ (herglotzDrift (Complex.uhpReflect f) : ℂ)) ∘ φ) =
        fun _ : ℂ ↦ (herglotzDrift f : ℂ) := by
      ext z; dsimp only [Function.comp_apply, φ]; rw [herglotzDrift_uhpReflect hf_par]; simp
    rw [hlim_eq] at hcomp
    refine hcomp.congr fun n z _ ↦ ?_
    dsimp only [Function.comp_apply, φ]
    rw [uhpReflect_iterate f n z, map_div₀, map_neg, Complex.conj_conj, Complex.conj_ofReal,
      neg_div, neg_neg]

/-! ### Non-Degenerate Two-Sided Dirac Herglotz Family (`μ = δ_{-1} + δ_1`) -/

/-- Rational parabolic self-map of `ℍ` with Herglotz shift `β` and two-sided measure
`δ_{-1} + δ_1`. -/
noncomputable def twoSidedDiracMap (β : ℝ) (z : ℂ) : ℂ :=
  z + (β : ℂ) +
    ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂(Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ))

/-- Definitional formula for `twoSidedDiracMap`. -/
theorem twoSidedDiracMap_def (β : ℝ) : twoSidedDiracMap β = fun z ↦ z + (β : ℂ) +
    ∫ t : ℝ, TauCeti.nevanlinnaKernel z t
      ∂(Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ)) := by rfl

@[simp] theorem twoSidedDiracMap_apply (β : ℝ) (z : ℂ) : twoSidedDiracMap β z = z + (β : ℂ) +
    ∫ t : ℝ, TauCeti.nevanlinnaKernel z t
      ∂(Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ)) := by rfl

private lemma twoSidedDiracMeasure_ne_zero :
    (Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ)) ≠ 0 := by
  intro h; have huniv := congrArg (fun ν : Measure ℝ ↦ ν univ) h; simp at huniv

/-- For every `β : ℝ`, `twoSidedDiracMap β` is a parabolic self-map of `ℍ` with Denjoy–Wolff
point at `∞`. -/
theorem isParabolicAtInf_twoSidedDiracMap (β : ℝ) : IsParabolicAtInf (twoSidedDiracMap β) :=
  parabolic_at_inf_iff_herglotz.mpr
    ⟨β, Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ), inferInstance,
      Or.inr twoSidedDiracMeasure_ne_zero, fun _ _ ↦ rfl⟩

/-- The Herglotz shift of `twoSidedDiracMap β` equals `β`. -/
theorem uhpHerglotzShift_twoSidedDiracMap (β : ℝ) :
    uhpHerglotzShift (twoSidedDiracMap β) = β :=
  ((isParabolicAtInf_twoSidedDiracMap β).eq_uhpHerglotzShift_and_uhpHerglotzMeasure
    (fun _ _ ↦ rfl)).1.symm

/-- The Herglotz measure of `twoSidedDiracMap β` equals `δ_{-1} + δ_1`. -/
theorem uhpHerglotzMeasure_twoSidedDiracMap (β : ℝ) :
    uhpHerglotzMeasure (twoSidedDiracMap β) = Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ) :=
  ((isParabolicAtInf_twoSidedDiracMap β).eq_uhpHerglotzShift_and_uhpHerglotzMeasure
    (fun _ _ ↦ rfl)).2.symm

/-- `uhpHerglotzMeasure (twoSidedDiracMap β)` charges `(-∞, 0)` non-trivially. -/
theorem uhpHerglotzMeasure_twoSidedDiracMap_Iio_ne_zero (β : ℝ) :
    (uhpHerglotzMeasure (twoSidedDiracMap β)) (Iio 0) ≠ 0 := by
  rw [uhpHerglotzMeasure_twoSidedDiracMap]; simp [Measure.dirac_apply' _ measurableSet_Iio]

/-- `uhpHerglotzMeasure (twoSidedDiracMap β)` charges `(0, +∞)` non-trivially. -/
theorem uhpHerglotzMeasure_twoSidedDiracMap_Ioi_ne_zero (β : ℝ) :
    (uhpHerglotzMeasure (twoSidedDiracMap β)) (Ioi 0) ≠ 0 := by
  rw [uhpHerglotzMeasure_twoSidedDiracMap]; simp [Measure.dirac_apply' _ measurableSet_Ioi]

private lemma integrable_twoSidedDirac (g : ℝ → ℝ) :
    Integrable g (Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ)) :=
  (integrable_dirac (by simp : ‖g (-1)‖ₑ < ⊤)).add_measure
    (integrable_dirac (by simp : ‖g 1‖ₑ < ⊤))

private lemma integral_id_twoSidedDirac :
    ∫ t : ℝ, t ∂(Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ)) = 0 := by
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  ring

/-- The horizontal Herglotz drift of `twoSidedDiracMap β` equals `β`. -/
theorem herglotzDrift_twoSidedDiracMap (β : ℝ) :
    herglotzDrift (twoSidedDiracMap β) = β := by
  rw [herglotzDrift_def, uhpHerglotzShift_twoSidedDiracMap, uhpHerglotzMeasure_twoSidedDiracMap,
    integral_id_twoSidedDirac, sub_zero]

/-- For `β > 0`, `twoSidedDiracMap β` satisfies `FiniteShiftHerglotzCaseI`. -/
theorem finiteShiftHerglotzCaseI_twoSidedDiracMap_of_pos {β : ℝ} (hβ : 0 < β) :
    FiniteShiftHerglotzCaseI (twoSidedDiracMap β) := by
  rw [finiteShiftHerglotzCaseI_iff, uhpHerglotzShift_twoSidedDiracMap,
    uhpHerglotzMeasure_twoSidedDiracMap, integral_id_twoSidedDirac]
  exact ⟨(integrable_twoSidedDirac _).integrableOn, (integrable_twoSidedDirac _).integrableOn, hβ⟩

/-- For `β > 0`, `twoSidedDiracMap β` has finite shift on `ℍ`. -/
theorem isFiniteShiftUHP_twoSidedDiracMap_of_pos {β : ℝ} (hβ : 0 < β) :
    IsFiniteShiftUHP (twoSidedDiracMap β) :=
  isFiniteShiftUHP_of_caseI (isParabolicAtInf_twoSidedDiracMap β)
    (finiteShiftHerglotzCaseI_twoSidedDiracMap_of_pos hβ)

/-- For `β < 0`, `twoSidedDiracMap β` satisfies `FiniteShiftHerglotzCaseII`. -/
theorem finiteShiftHerglotzCaseII_twoSidedDiracMap_of_neg {β : ℝ} (hβ : β < 0) :
    FiniteShiftHerglotzCaseII (twoSidedDiracMap β) := by
  rw [finiteShiftHerglotzCaseII_iff, uhpHerglotzShift_twoSidedDiracMap,
    uhpHerglotzMeasure_twoSidedDiracMap, integral_id_twoSidedDirac]
  exact ⟨(integrable_twoSidedDirac _).integrableOn, (integrable_twoSidedDirac _).integrableOn, hβ⟩

/-- For `β < 0`, `twoSidedDiracMap β` has finite shift on `ℍ`. -/
theorem isFiniteShiftUHP_twoSidedDiracMap_of_neg {β : ℝ} (hβ : β < 0) :
    IsFiniteShiftUHP (twoSidedDiracMap β) :=
  isFiniteShiftUHP_of_caseII (isParabolicAtInf_twoSidedDiracMap β)
    (finiteShiftHerglotzCaseII_twoSidedDiracMap_of_neg hβ)

/-- At `β = 0`, `twoSidedDiracMap 0` has finite first and second moments (`μ = δ_{-1} + δ_1`),
yet satisfies neither `FiniteShiftHerglotzCaseI` nor `FiniteShiftHerglotzCaseII` because its
drift `β - ∫_ℝ t dμ(t)` vanishes. -/
theorem integrable_and_not_cases_twoSidedDiracMap_zero :
    Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure (twoSidedDiracMap 0)) ∧
      Integrable (fun t : ℝ ↦ t ^ 2) (uhpHerglotzMeasure (twoSidedDiracMap 0)) ∧
      ¬ FiniteShiftHerglotzCaseI (twoSidedDiracMap 0) ∧
      ¬ FiniteShiftHerglotzCaseII (twoSidedDiracMap 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [uhpHerglotzMeasure_twoSidedDiracMap]; exact integrable_twoSidedDirac _
  · rw [uhpHerglotzMeasure_twoSidedDiracMap]; exact integrable_twoSidedDirac _
  · rw [finiteShiftHerglotzCaseI_iff, uhpHerglotzShift_twoSidedDiracMap,
      uhpHerglotzMeasure_twoSidedDiracMap, integral_id_twoSidedDirac]
    rintro ⟨_, _, hlt⟩; exact lt_irrefl 0 hlt
  · rw [finiteShiftHerglotzCaseII_iff, uhpHerglotzShift_twoSidedDiracMap,
      uhpHerglotzMeasure_twoSidedDiracMap, integral_id_twoSidedDirac]
    rintro ⟨_, _, hlt⟩; exact lt_irrefl 0 hlt

end Papers.arxiv_2407_10664

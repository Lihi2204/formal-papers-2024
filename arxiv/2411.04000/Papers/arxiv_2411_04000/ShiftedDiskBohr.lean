module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, "The
   Bohr radius for operator valued functions on simply connected domain", arXiv:2411.04000 (v1),
   https://arxiv.org/abs/2411.04000v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04000.Foundations
public import Papers.arxiv_2411_04000.OperatorCoefficientBounds
public import Papers.arxiv_2411_04000.WeightSequences

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Refined Weighted Bohr Inequalities on Shifted Disks

This module formalizes in Lean under standard Lean axioms the zero-factoring lemma and refined
weighted Bohr inequalities on shifted disks `Ω_γ` (Theorem 3.1) from Section 3 of Ahammed and
Ahamed (`arXiv:2411.04000v1`, `arXiv:2411.04000`). Concrete weight-sequence applications
(Subsection 3.1 Applications (i)–(iii)) and subdisk-area polynomial Bohr inequalities (Lemma 3.1
and Theorem 3.2) are formalized in `Papers.arxiv_2411_04000.ShiftedDiskApplications` and
`Papers.arxiv_2411_04000.ShiftedDiskAreaBohr`.

1. **Zero-factoring and leading-coefficient bound on `shiftedDisk γ`**:
   Banach-valued `m`-fold origin quotient factoring on `shiftedDisk γ` and the sharp leading
   coefficient bound `‖maclaurinCoeff f m‖ ≤ (1 / (1 + γ)) ^ m`.
2. **Refined weighted Bohr inequality on `shiftedDisk γ` (Theorem 3.1)**:
   The sharp `μ`-bounded refined weighted Bohr inequality on `shiftedDisk γ` (pointwise and
   minimal-root forms), an explicit counterexample when `μ` is unconstrained, sharpness of the root
   radius when `m = 0` or `γ = 0`, and strict non-sharpness of the printed root radius when `m ≥ 1`
   and `γ > 0`.

## Main declarations

* `Papers.arxiv_2411_04000.exists_unitBallHolomorphicOn_pow_smul_shiftedDisk`,
  `Papers.arxiv_2411_04000.norm_maclaurinCoeff_le_inv_one_add_pow_shiftedDisk`:
  zero-factoring and sharp leading-coefficient bound on `shiftedDisk γ`.
* `Papers.arxiv_2411_04000.refined_weighted_bohr_shiftedDisk_le`,
  `Papers.arxiv_2411_04000.refined_weighted_bohr_shiftedDisk_le_of_root`,
  `Papers.arxiv_2411_04000.exists_counterexample_thm31_unconstrained_mu`,
  `Papers.arxiv_2411_04000.exists_refined_weighted_bohr_shiftedDisk_gt`,
  `Papers.arxiv_2411_04000.refined_bohr_shiftedDisk_holds_above_root_m_one`.

## Source correspondence

Corresponds to Section 3 (`main.tex` lines 903–927, 1003–1057) of Ahammed and Ahamed
(`arXiv:2411.04000v1`): Question 3.1 and Theorem 3.1 (`\label{BS-thm-3.1}`,
equations `\label{Eq-BS-3.4}`).

## Formalization Notes

* **Theorem 3.1 (`\label{BS-thm-3.1}`, `main.tex` lines 909–927, 1014–1056)**:
  1. In the proof (`main.tex` lines 1017–1020), non-positivity of `H_{γ,μ}(a, p, m)` is checked
     only in the limit `a → 1⁻`; when `a = ‖A_m‖ < 1` (for instance `A_m = 0` and `A_{m+1} ≠ 0`),
     an arbitrarily large continuous `μ : [0, 1] → [0, ∞)` makes `M_f^μ > φ_m(r)` strictly inside
     `(0, R_{Ω_γ}(p, m))` (`exists_counterexample_thm31_unconstrained_mu`). Imposing the explicit
     `μ`-bound yields `refined_weighted_bohr_shiftedDisk_le`.
  2. In the sharpness proof (`main.tex` lines 1025–1031), `F_{a,m}(z) = z^m h_a(z)` does not
     satisfy `‖F_{a,m}‖_{Ω_γ} ≤ 1` when `m ≥ 1` and `γ > 0`, since `|z|` approaches
     `(1 + γ) / (1 - γ) > 1` on `Ω_γ`. By Schwarz's lemma via the conformal map `B(0, 1) → Ω_γ`,
     every unit-ball holomorphic `f` on `Ω_γ` vanishing to order `m` at `0` satisfies
     `‖A_m‖ ≤ (1 / (1 + γ)) ^ m` (`norm_maclaurinCoeff_le_inv_one_add_pow_shiftedDisk`), and at
     `m = 1, p = 1, γ = 1 / 2, μ = 0, φ_n(r) = r^n` the inequality holds for all valid functions at
     `r = 4 / 9 > 3 / 7 = R_{Ω_{1/2}}(1, 1)` (`refined_bohr_shiftedDisk_holds_above_root_m_one`).
     For `m = 0` (covering all of Applications (i)–(iii)) and for `γ = 0` (all `m`), the root
     `R_{Ω_γ}(p, m)` is sharp (`exists_refined_weighted_bohr_shiftedDisk_gt`).
-/

public section

namespace Papers.arxiv_2411_04000

open Filter Finset Metric Set Topology
open scoped BigOperators ComplexConjugate InnerProductSpace Real

/-! ### Section 1: Zero-Factoring and Refined Weighted Bohr Inequality on `shiftedDisk γ` -/

section Theorem31

private noncomputable def originQuotientVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ℕ → (ℂ → E) → ℂ → E
  | 0, f => f
  | k + 1, f => dslope (originQuotientVec k f) 0

private lemma differentiableOn_originQuotientVec {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {f : ℂ → E} (hf : DifferentiableOn ℂ f Ω) (k : ℕ) :
    DifferentiableOn ℂ (originQuotientVec k f) Ω := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    exact (Complex.differentiableOn_dslope (hΩ.mem_nhds h0)).mpr ih

private lemma eq_pow_smul_originQuotientVec {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hball : ball (0 : ℂ) 1 ⊆ Ω) {f : ℂ → E} (hf : DifferentiableOn ℂ f Ω) {m : ℕ}
    (hvan : ∀ j < m, iteratedDeriv j f 0 = 0) :
    ∀ k ≤ m, ∀ z : ℂ, f z = z ^ k • originQuotientVec k f z := by
  have h0 : (0 : ℂ) ∈ Ω := hball (mem_ball_self zero_lt_one)
  intro k hk
  induction k with
  | zero => intro z; simp [originQuotientVec]
  | succ k ih =>
    have ihk := ih (Nat.le_of_succ_le hk)
    have hdiff_k : DifferentiableOn ℂ (originQuotientVec k f) (ball 0 1) :=
      (differentiableOn_originQuotientVec hΩ h0 hf k).mono hball
    have hzero_k : originQuotientVec k f 0 = 0 := by
      have hm_eq := maclaurinCoeff_pow_smul hdiff_k k k
      have hfk : maclaurinCoeff f k = 0 := by
        rw [maclaurinCoeff_def, hvan k (Nat.lt_of_succ_le hk), smul_zero]
      have hcongr : maclaurinCoeff f k =
          maclaurinCoeff (fun z ↦ z ^ k • originQuotientVec k f z) k :=
        maclaurinCoeff_congr (fun z _ ↦ ihk z) k
      rw [hfk, hm_eq, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.sub_self,
        maclaurinCoeff_zero] at hcongr
      exact hcongr.symm
    intro z
    have hd : z • originQuotientVec (k + 1) f z = originQuotientVec k f z := by
      simpa [originQuotientVec, hzero_k] using sub_smul_dslope (originQuotientVec k f) 0 z
    rw [pow_succ, mul_smul, hd, ihk z]

private noncomputable def diskToShiftedDisk (γ : ℝ) (w : ℂ) : ℂ :=
  ((1 + γ : ℝ) : ℂ) * w / (1 + (γ : ℂ) * w)

private noncomputable def shiftedDiskToDisk (γ : ℝ) (z : ℂ) : ℂ :=
  z / (((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z)

private lemma one_add_gamma_mul_ne_zero {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : 1 + (γ : ℂ) * w ≠ 0 := by
  intro h0
  have hnorm : ‖(γ : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hγ0]
    exact (mul_le_of_le_one_right hγ0 (mem_ball_zero_iff.mp hw).le).trans_lt hγ1
  have h1 : ‖(1 : ℂ) + (γ : ℂ) * w - 1‖ = 1 := by rw [h0, zero_sub, norm_neg, norm_one]
  rw [add_sub_cancel_left] at h1
  linarith

private lemma mapsTo_diskToShiftedDisk {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    MapsTo (diskToShiftedDisk γ) (ball 0 1) (shiftedDisk γ) := by
  intro w hw
  rw [mem_shiftedDisk_iff_norm_affine_lt_one hγ1]
  have hden : 1 + (γ : ℂ) * w ≠ 0 := one_add_gamma_mul_ne_zero hγ0 hγ1 hw
  have hid : ((1 - γ : ℝ) : ℂ) * diskToShiftedDisk γ w + (γ : ℂ) =
      (w + (γ : ℂ)) / (1 + (γ : ℂ) * w) := by
    dsimp [diskToShiftedDisk]; push_cast; field_simp [hden]; ring
  rw [hid, norm_div, div_lt_one (norm_pos_iff.mpr hden),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  have hw2 : Complex.normSq w < 1 := by
    rw [← Complex.sq_norm]
    exact pow_lt_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw) two_ne_zero
  have hdiff : Complex.normSq (1 + (γ : ℂ) * w) - Complex.normSq (w + (γ : ℂ)) =
      (1 - γ ^ 2) * (1 - Complex.normSq w) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  linarith [mul_pos (by nlinarith : 0 < 1 - γ ^ 2) (sub_pos.mpr hw2)]

private lemma differentiableOn_diskToShiftedDisk {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    DifferentiableOn ℂ (diskToShiftedDisk γ) (ball 0 1) :=
  (differentiableOn_id.const_mul _).div
    ((differentiableOn_const (1 : ℂ)).add (differentiableOn_id.const_mul _))
    fun _ hw ↦ one_add_gamma_mul_ne_zero hγ0 hγ1 hw

private lemma mapsTo_and_rightInv_shiftedDiskToDisk {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {z : ℂ} (hz : z ∈ shiftedDisk γ) :
    shiftedDiskToDisk γ z ∈ ball (0 : ℂ) 1 ∧
      diskToShiftedDisk γ (shiftedDiskToDisk γ z) = z := by
  let u : ℂ := ((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)
  have hu : ‖u‖ < 1 := (mem_shiftedDisk_iff_norm_affine_lt_one hγ1).mp hz
  have h1γ_ne : ((1 - γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hz_eq : z = (u - (γ : ℂ)) / ((1 - γ : ℝ) : ℂ) := by
    dsimp [u]; field_simp [h1γ_ne]; ring
  have h1gu_ne : 1 - (γ : ℂ) * u ≠ 0 := by
    have hmu : -u ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_neg]; exact hu
    simpa [sub_eq_add_neg, mul_neg] using one_add_gamma_mul_ne_zero hγ0 hγ1 hmu
  have hden_eq : ((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z =
      (1 - (γ : ℂ) * u) / ((1 - γ : ℝ) : ℂ) := by
    rw [hz_eq]; field_simp [h1γ_ne]; push_cast; ring
  have hden_ne : ((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z ≠ 0 := by
    rw [hden_eq]; exact div_ne_zero h1gu_ne h1γ_ne
  have hφ_eq : shiftedDiskToDisk γ z = (u - (γ : ℂ)) / (1 - (γ : ℂ) * u) := by
    dsimp [shiftedDiskToDisk]; rw [hden_eq, hz_eq, div_div_div_cancel_right₀ h1γ_ne]
  have hmem : shiftedDiskToDisk γ z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hφ_eq, norm_div, div_lt_one (norm_pos_iff.mpr h1gu_ne),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    have hu2 : Complex.normSq u < 1 := by
      rw [← Complex.sq_norm]; exact pow_lt_one₀ (norm_nonneg u) hu two_ne_zero
    have hdiff : Complex.normSq (1 - (γ : ℂ) * u) - Complex.normSq (u - (γ : ℂ)) =
        (1 - γ ^ 2) * (1 - Complex.normSq u) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    linarith [mul_pos (by nlinarith : 0 < 1 - γ ^ 2) (sub_pos.mpr hu2)]
  refine ⟨hmem, ?_⟩
  have h1gw_ne : 1 + (γ : ℂ) * shiftedDiskToDisk γ z ≠ 0 :=
    one_add_gamma_mul_ne_zero hγ0 hγ1 hmem
  have hden_ne' : (1 : ℂ) + (γ : ℂ) - (γ : ℂ) * z ≠ 0 := by push_cast at hden_ne; exact hden_ne
  have h1gw_ne' : 1 + (γ : ℂ) * (z / ((1 : ℂ) + (γ : ℂ) - (γ : ℂ) * z)) ≠ 0 := by
    dsimp [shiftedDiskToDisk] at h1gw_ne; push_cast at h1gw_ne; exact h1gw_ne
  have h1γc_ne : (1 : ℂ) + (γ : ℂ) ≠ 0 := by
    have : ((1 + γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    push_cast at this; exact this
  dsimp [diskToShiftedDisk, shiftedDiskToDisk]
  push_cast
  field_simp [hden_ne', h1gw_ne', h1γc_ne]
  ring

/-- **Zero-factoring on `shiftedDisk γ`**: if `f : ℂ → E` is unit-ball holomorphic on
`shiftedDisk γ` (`0 ≤ γ < 1`) and `iteratedDeriv j f 0 = 0` for all `j < m`, then there exists a
unit-ball holomorphic map `h : ℂ → E` on `shiftedDisk γ` such that `f z = z ^ m • h z` for all
`z : ℂ`, `maclaurinCoeff f (m + n) = maclaurinCoeff h n` for all `n : ℕ`, and
`‖h 0‖ ≤ (1 / (1 + γ)) ^ m`. -/
theorem exists_unitBallHolomorphicOn_pow_smul_shiftedDisk {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → E} (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f) {m : ℕ}
    (hvan : ∀ j < m, iteratedDeriv j f 0 = 0) :
    ∃ h : ℂ → E, IsUnitBallHolomorphicOn (shiftedDisk γ) h ∧
      (∀ z : ℂ, f z = z ^ m • h z) ∧
      (∀ n : ℕ, maclaurinCoeff f (m + n) = maclaurinCoeff h n) ∧
      ‖h 0‖ ≤ (1 / (1 + γ)) ^ m := by
  have hball := ball_zero_one_subset_shiftedDisk hγ0 hγ1
  have h0 : (0 : ℂ) ∈ shiftedDisk γ := zero_mem_shiftedDisk hγ0 hγ1
  let h : ℂ → E := originQuotientVec m f
  have hh_diff : DifferentiableOn ℂ h (shiftedDisk γ) :=
    differentiableOn_originQuotientVec (isOpen_shiftedDisk γ) h0 hf.1 m
  have hfac : ∀ z : ℂ, f z = z ^ m • h z :=
    eq_pow_smul_originQuotientVec (isOpen_shiftedDisk γ) hball hf.1 hvan m le_rfl
  have hmac : ∀ n : ℕ, maclaurinCoeff f (m + n) = maclaurinCoeff h n := fun n ↦ by
    rw [maclaurinCoeff_congr (fun z _ ↦ hfac z) (m + n),
      maclaurinCoeff_pow_smul (hh_diff.mono hball) m (m + n),
      ite_eq_left_iff.mpr (fun hn ↦ absurd (Nat.le_add_right m n) hn), Nat.add_sub_cancel_left]
  let K : ℂ → E := fun w ↦
    (((1 + γ : ℝ) : ℂ) / (1 + (γ : ℂ) * w)) ^ m • h (diskToShiftedDisk γ w)
  have hK_diff : DifferentiableOn ℂ K (ball 0 1) := by
    have hrat : DifferentiableOn ℂ (fun w : ℂ ↦ (((1 + γ : ℝ) : ℂ) / (1 + (γ : ℂ) * w)) ^ m)
        (ball 0 1) :=
      ((differentiableOn_const (((1 + γ : ℝ) : ℂ))).div
        ((differentiableOn_const (1 : ℂ)).add (differentiableOn_id.const_mul _))
        fun _ hw ↦ one_add_gamma_mul_ne_zero hγ0 hγ1 hw).pow m
    exact hrat.smul (hh_diff.comp (differentiableOn_diskToShiftedDisk hγ0 hγ1)
      (mapsTo_diskToShiftedDisk hγ0 hγ1))
  have hwK : ∀ w : ℂ, w ^ m • K w = f (diskToShiftedDisk γ w) := fun w ↦ by
    dsimp [K, diskToShiftedDisk]
    rw [smul_smul, ← mul_pow, mul_div_assoc', mul_comm w, ← hfac]
  have hK_le_one : ∀ w₀ ∈ ball (0 : ℂ) 1, ‖K w₀‖ ≤ 1 := by
    intro w₀ hw₀
    have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀
    have hr_bound : ∀ r ∈ Set.Ioo ‖w₀‖ 1, ‖K w₀‖ ≤ (1 / r) ^ m := by
      rintro r ⟨hr_lo, hr_hi⟩
      have hr_pos : 0 < r := (norm_nonneg w₀).trans_lt hr_lo
      have hdc : DiffContOnCl ℂ K (ball 0 r) :=
        hK_diff.diffContOnCl_ball (closedBall_subset_ball hr_hi)
      have hfront : ∀ w ∈ frontier (ball (0 : ℂ) r), ‖K w‖ ≤ (1 / r) ^ m := by
        rw [frontier_ball (0 : ℂ) hr_pos.ne']
        intro w hw_sp
        have hwr : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw_sp
        have hw_ball : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hwr]; exact hr_hi
        have hfw : ‖f (diskToShiftedDisk γ w)‖ ≤ 1 :=
          hf.2 _ (mapsTo_diskToShiftedDisk hγ0 hγ1 hw_ball)
        rw [← hwK w, norm_smul, norm_pow, hwr] at hfw
        rw [div_pow, one_pow, le_div_iff₀ (pow_pos hr_pos m)]
        linarith
      have hw₀_cl : w₀ ∈ closure (ball (0 : ℂ) r) :=
        ball_subset_closedBall (mem_ball_zero_iff.mpr hr_lo) |>
          (closure_ball (0 : ℂ) hr_pos.ne').symm.subset
      exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc hfront hw₀_cl
    have htend : Tendsto (fun r : ℝ ↦ (1 / r) ^ m) (𝓝[<] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun r : ℝ ↦ (1 / r) ^ m) 1 :=
        ((continuousAt_const.div continuousAt_id one_ne_zero).pow m)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend
      (eventually_of_mem (Ioo_mem_nhdsLT hw₀_lt) fun r hr ↦ hr_bound r hr)
  have hh0_le : ‖h 0‖ ≤ (1 / (1 + γ)) ^ m := by
    have hK0 := hK_le_one 0 (mem_ball_self zero_lt_one)
    have h1γ_pos : 0 < 1 + γ := by linarith
    have hK0_eq : K 0 = ((1 + γ : ℝ) : ℂ) ^ m • h 0 := by
      have hd0 : diskToShiftedDisk γ 0 = 0 := by dsimp [diskToShiftedDisk]; simp
      dsimp [K]
      rw [hd0, mul_zero, add_zero, div_one]
    rw [hK0_eq, norm_smul, norm_pow, Complex.norm_of_nonneg h1γ_pos.le] at hK0
    rw [div_pow, one_pow, le_div_iff₀ (pow_pos h1γ_pos m)]
    linarith
  have hh_le_one : ∀ z ∈ shiftedDisk γ, ‖h z‖ ≤ 1 := by
    intro z hz
    obtain ⟨hw_mem, hw_inv⟩ := mapsTo_and_rightInv_shiftedDiskToDisk hγ0 hγ1 hz
    let w := shiftedDiskToDisk γ z
    have hKw := hK_le_one w hw_mem
    have h1γ_pos : 0 < 1 + γ := by linarith
    have h1γc_ne : ((1 + γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1γ_pos.ne'
    have h1gw_ne : 1 + (γ : ℂ) * w ≠ 0 := one_add_gamma_mul_ne_zero hγ0 hγ1 hw_mem
    have hhz_eq : h z = ((1 + (γ : ℂ) * w) / ((1 + γ : ℝ) : ℂ)) ^ m • K w := by
      dsimp [K]
      have hmul1 : (1 + (γ : ℂ) * w) / ((1 + γ : ℝ) : ℂ) *
          (((1 + γ : ℝ) : ℂ) / (1 + (γ : ℂ) * w)) = 1 := by
        field_simp [h1gw_ne, h1γc_ne]
      rw [hw_inv, smul_smul, ← mul_pow, hmul1, one_pow, one_smul]
    have hrat_le : ‖(1 + (γ : ℂ) * w) / ((1 + γ : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_of_nonneg h1γ_pos.le, div_le_one h1γ_pos]
      calc ‖(1 : ℂ) + (γ : ℂ) * w‖ ≤ ‖(1 : ℂ)‖ + ‖(γ : ℂ) * w‖ := norm_add_le _ _
        _ = 1 + γ * ‖w‖ := by rw [norm_one, norm_mul, Complex.norm_of_nonneg hγ0]
        _ ≤ 1 + γ * 1 := by nlinarith [(mem_ball_zero_iff.mp hw_mem).le]
        _ = 1 + γ := by ring
    rw [hhz_eq, norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hrat_le)).trans hKw
  exact ⟨h, ⟨hh_diff, hh_le_one⟩, hfac, hmac, hh0_le⟩

/-- **Leading Maclaurin coefficient bound on `shiftedDisk γ`**: if `f : ℂ → E` is unit-ball
holomorphic on `shiftedDisk γ` (`0 ≤ γ < 1`) and `iteratedDeriv j f 0 = 0` for all `j < m`, then
`‖maclaurinCoeff f m‖ ≤ (1 / (1 + γ)) ^ m`. -/
theorem norm_maclaurinCoeff_le_inv_one_add_pow_shiftedDisk {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → E} (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f) {m : ℕ}
    (hvan : ∀ j < m, iteratedDeriv j f 0 = 0) :
    ‖maclaurinCoeff f m‖ ≤ (1 / (1 + γ)) ^ m := by
  obtain ⟨h, _, _, hmac, hh0⟩ := exists_unitBallHolomorphicOn_pow_smul_shiftedDisk hγ0 hγ1 hf hvan
  have hm0 := hmac 0
  rw [add_zero, maclaurinCoeff_zero] at hm0
  rwa [hm0]

/-- **Sharp `μ`-bounded refined weighted Bohr inequality on `shiftedDisk γ`** (pointwise form):
for `0 ≤ γ < 1`, `p ∈ (0, 2]`, `φ ∈ ℱ`, unit-ball holomorphic `f : ℂ → H →L[ℂ] H` on
`shiftedDisk γ` vanishing to order `m` at `0` with scalar `m`-th coefficient
`maclaurinCoeff f m = a_m • 1`, and `r ∈ [0, 1)` satisfying
`(2 / (p * (1 + γ))) * weightTailSum φ (m + 1) r ≤ φ m r` together with the `μ`-bound, we have
`φ m r * ‖maclaurinCoeff f m‖ ^ p + ∑' k, ‖maclaurinCoeff f (m + 1 + k)‖ * φ (m + 1 + k) r +
  μ r * refinedBohrTerm f m φ r ≤ φ m r`. -/
theorem refined_weighted_bohr_shiftedDisk_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) {m : ℕ} {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f)
    (hvan : ∀ j < m, iteratedDeriv j f 0 = 0) {a_m : ℂ}
    (ham : maclaurinCoeff f m = a_m • (1 : H →L[ℂ] H)) {μ : ℝ → ℝ} {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (hμ_nn : 0 ≤ μ r)
    (hr_cond : (2 / (p * (1 + γ))) * weightTailSum φ (m + 1) r ≤ φ m r)
    (hμ_cond : μ r = 0 ∨
      (Summable (fun k : ℕ ↦
          φ (2 * (m + 1 + k)) r + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) r) ∧
        μ r / (1 + γ) ^ 2 *
          (∑' k : ℕ, (φ (2 * (m + 1 + k)) r + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) r)) ≤
          ((p / 2) * φ m r - (1 / (1 + γ)) * weightTailSum φ (m + 1) r) +
            (p * (2 - p) / 4) * φ m r)) :
    φ m r * ‖maclaurinCoeff f m‖ ^ p +
      (∑' k : ℕ, ‖maclaurinCoeff f (m + 1 + k)‖ * φ (m + 1 + k) r) +
      μ r * refinedBohrTerm f m φ r ≤ φ m r := by
  have hp_pos : 0 < p := hp.1
  have h1γ_pos : 0 < 1 + γ := by linarith
  have hφm_nn : 0 ≤ φ m r := hφ.nonneg m hr
  rcases subsingleton_or_nontrivial H with _ | _
  · have h0m : maclaurinCoeff f m = 0 := Subsingleton.elim _ _
    have h0k : ∀ k : ℕ, maclaurinCoeff f (m + 1 + k) = 0 := fun _ ↦ Subsingleton.elim _ _
    have href0 : refinedBohrTerm f m φ r = 0 := by
      rw [refinedBohrTerm_def]
      refine (tsum_congr fun k ↦ ?_).trans tsum_zero
      rw [← maclaurinCoeff_def, h0k k, norm_zero, zero_pow (by omega), zero_mul]
    simp [h0m, h0k, href0, Real.zero_rpow hp_pos.ne', hφm_nn]
  · obtain ⟨h, hh_ub, _, hmac, hh0_le⟩ :=
      exists_unitBallHolomorphicOn_pow_smul_shiftedDisk hγ0 hγ1 hf hvan
    have hh0_eq : maclaurinCoeff h 0 = a_m • (1 : H →L[ℂ] H) := by rw [← hmac 0, add_zero, ham]
    have ha_eq : ‖maclaurinCoeff f m‖ = ‖a_m‖ := by
      rw [ham, norm_smul, show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
        ContinuousLinearMap.norm_id, mul_one]
    have ha_le : ‖a_m‖ ≤ 1 := by
      have h1 : (1 / (1 + γ)) ^ m ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_one h1γ_pos).mpr (by linarith))
      have hm0 := hmac 0
      rw [add_zero, maclaurinCoeff_zero] at hm0
      have h2 : ‖a_m‖ = ‖h 0‖ := by rw [← ha_eq, hm0]
      exact h2 ▸ hh0_le.trans h1
    let a : ℝ := ‖a_m‖
    have ha_nn : 0 ≤ a := norm_nonneg a_m
    have hcoeff : ∀ k : ℕ, ‖maclaurinCoeff f (m + 1 + k)‖ ≤ (1 - a ^ 2) / (1 + γ) := fun k ↦ by
      rw [show m + 1 + k = m + (k + 1) by omega, hmac (k + 1)]
      have hle := norm_maclaurinCoeff_le_lambdaH_mul
        (ball_zero_one_subset_shiftedDisk hγ0 hγ1) hh_ub hh0_eq (Nat.succ_pos k)
      rwa [lambdaH_shiftedDisk H hγ0 hγ1, one_div, inv_mul_eq_div] at hle
    have htail_sum : Summable (fun k : ℕ ↦ φ (m + 1 + k) r) := (hφ.shift (m + 1)).summable hr
    have hseries_le :
        (∑' k : ℕ, ‖maclaurinCoeff f (m + 1 + k)‖ * φ (m + 1 + k) r) ≤
          ((1 - a ^ 2) / (1 + γ)) * weightTailSum φ (m + 1) r := by
      have hs : Summable (fun k : ℕ ↦ ‖maclaurinCoeff f (m + 1 + k)‖ * φ (m + 1 + k) r) :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (hφ.nonneg _ hr))
          (fun k ↦ mul_le_mul_of_nonneg_right (hcoeff k) (hφ.nonneg _ hr))
          (htail_sum.mul_left _)
      rw [weightTailSum_def, ← tsum_mul_left]
      exact hs.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right (hcoeff k) (hφ.nonneg _ hr))
        (htail_sum.mul_left _)
    have hgap_nn : 0 ≤ (p / 2) * φ m r - (1 / (1 + γ)) * weightTailSum φ (m + 1) r := by
      have hm1 := mul_le_mul_of_nonneg_left hr_cond (div_nonneg hp_pos.le two_pos.le)
      rw [← mul_assoc, show (p / 2) * (2 / (p * (1 + γ))) = 1 / (1 + γ) by
        field_simp [hp_pos.ne', h1γ_pos.ne']] at hm1
      linarith
    have hpow_ineq := one_sub_rpow_ge_half_add hp ⟨ha_nn, ha_le⟩
    have hφ_pow := mul_le_mul_of_nonneg_left hpow_ineq hφm_nn
    have href_bound : μ r * refinedBohrTerm f m φ r ≤
        (1 - a) ^ 2 * (1 + a) *
          (((p / 2) * φ m r - (1 / (1 + γ)) * weightTailSum φ (m + 1) r) +
            (p * (2 - p) / 4) * φ m r) := by
      rcases hμ_cond with hμ0 | ⟨hS2_sum, hS2_le⟩
      · rw [hμ0, zero_mul]
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
          (add_nonneg hgap_nn (mul_nonneg (by nlinarith [hp.1, hp.2]) hφm_nn))
      · have hterm_le : ∀ k : ℕ,
            ‖(Nat.factorial (m + 1 + k) : ℂ)⁻¹ • iteratedDeriv (m + 1 + k) f 0‖ ^
                (2 * (m + 1 + k)) *
              (φ (2 * (m + 1 + k)) r /
                (1 + ‖(Nat.factorial m : ℂ)⁻¹ • iteratedDeriv m f 0‖) +
                weightTailSum φ (2 * (m + 1 + k) + 1) r) ≤
            ((1 - a) ^ 2 * (1 + a) / (1 + γ) ^ 2) *
              (φ (2 * (m + 1 + k)) r + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) r) := by
          intro k
          rw [← maclaurinCoeff_def, ← maclaurinCoeff_def, ha_eq]
          have hck_le1 : ‖maclaurinCoeff f (m + 1 + k)‖ ≤ 1 :=
            (hcoeff k).trans ((div_le_one h1γ_pos).mpr (by nlinarith))
          have hpow_le : ‖maclaurinCoeff f (m + 1 + k)‖ ^ (2 * (m + 1 + k)) ≤
              ((1 - a ^ 2) / (1 + γ)) ^ 2 := by
            calc ‖maclaurinCoeff f (m + 1 + k)‖ ^ (2 * (m + 1 + k))
                ≤ ‖maclaurinCoeff f (m + 1 + k)‖ ^ 2 :=
                  pow_le_pow_of_le_one (norm_nonneg _) hck_le1 (by omega)
              _ ≤ ((1 - a ^ 2) / (1 + γ)) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (hcoeff k) 2
          have hφ2_nn : 0 ≤ φ (2 * (m + 1 + k)) r := hφ.nonneg _ hr
          have hwt_nn : 0 ≤ weightTailSum φ (2 * (m + 1 + k) + 1) r :=
            hφ.weightTailSum_nonneg _ hr
          calc ‖maclaurinCoeff f (m + 1 + k)‖ ^ (2 * (m + 1 + k)) *
                (φ (2 * (m + 1 + k)) r / (1 + a) + weightTailSum φ (2 * (m + 1 + k) + 1) r)
              ≤ ((1 - a ^ 2) / (1 + γ)) ^ 2 *
                  (φ (2 * (m + 1 + k)) r / (1 + a) + weightTailSum φ (2 * (m + 1 + k) + 1) r) :=
                mul_le_mul_of_nonneg_right hpow_le
                  (add_nonneg (div_nonneg hφ2_nn (by linarith)) hwt_nn)
            _ = ((1 - a) ^ 2 * (1 + a) / (1 + γ) ^ 2) *
                  (φ (2 * (m + 1 + k)) r +
                    (1 + a) * weightTailSum φ (2 * (m + 1 + k) + 1) r) := by
                have h1a_ne : 1 + a ≠ 0 := by linarith
                field_simp [h1a_ne, h1γ_pos.ne']; ring
            _ ≤ ((1 - a) ^ 2 * (1 + a) / (1 + γ) ^ 2) *
                  (φ (2 * (m + 1 + k)) r + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) r) :=
                mul_le_mul_of_nonneg_left (by nlinarith [ha_le, hwt_nn])
                  (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _))
        have href_sum : Summable (fun k : ℕ ↦
            ‖(Nat.factorial (m + 1 + k) : ℂ)⁻¹ • iteratedDeriv (m + 1 + k) f 0‖ ^
                (2 * (m + 1 + k)) *
              (φ (2 * (m + 1 + k)) r /
                (1 + ‖(Nat.factorial m : ℂ)⁻¹ • iteratedDeriv m f 0‖) +
                weightTailSum φ (2 * (m + 1 + k) + 1) r)) :=
          Summable.of_nonneg_of_le
            (fun k ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _)
              (add_nonneg (div_nonneg (hφ.nonneg _ hr) (by positivity))
                (hφ.weightTailSum_nonneg _ hr)))
            hterm_le (hS2_sum.mul_left _)
        have href_tsum : refinedBohrTerm f m φ r ≤
            ((1 - a) ^ 2 * (1 + a) / (1 + γ) ^ 2) *
              ∑' k : ℕ, (φ (2 * (m + 1 + k)) r + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) r) := by
          rw [refinedBohrTerm_def, ← tsum_mul_left]
          exact href_sum.tsum_le_tsum hterm_le (hS2_sum.mul_left _)
        calc μ r * refinedBohrTerm f m φ r
            ≤ μ r * (((1 - a) ^ 2 * (1 + a) / (1 + γ) ^ 2) *
                ∑' k : ℕ, (φ (2 * (m + 1 + k)) r +
                  2 * weightTailSum φ (2 * (m + 1 + k) + 1) r)) :=
              mul_le_mul_of_nonneg_left href_tsum hμ_nn
          _ = (1 - a) ^ 2 * (1 + a) * (μ r / (1 + γ) ^ 2 *
                ∑' k : ℕ, (φ (2 * (m + 1 + k)) r +
                  2 * weightTailSum φ (2 * (m + 1 + k) + 1) r)) := by ring
          _ ≤ (1 - a) ^ 2 * (1 + a) *
                (((p / 2) * φ m r - (1 / (1 + γ)) * weightTailSum φ (m + 1) r) +
                  (p * (2 - p) / 4) * φ m r) :=
              mul_le_mul_of_nonneg_left hS2_le (mul_nonneg (sq_nonneg _) (by linarith))
    have hsub_le : (1 - a) ^ 2 * (1 + a) *
        ((p / 2) * φ m r - (1 / (1 + γ)) * weightTailSum φ (m + 1) r) ≤
        (1 - a ^ 2) * ((p / 2) * φ m r - (1 / (1 + γ)) * weightTailSum φ (m + 1) r) :=
      mul_le_mul_of_nonneg_right (by nlinarith [ha_nn, ha_le]) hgap_nn
    have halg : ((1 - a ^ 2) / (1 + γ)) * weightTailSum φ (m + 1) r +
        ((1 - a ^ 2) * ((p / 2) * φ m r - (1 / (1 + γ)) * weightTailSum φ (m + 1) r) +
          (1 - a) ^ 2 * (1 + a) * ((p * (2 - p) / 4) * φ m r)) =
        φ m r * ((p / 2) * (1 - a ^ 2) + (p * (2 - p) / 4) * (1 - a) ^ 2 * (1 + a)) := by
      field_simp [h1γ_pos.ne']; ring
    have href_bound' : μ r * refinedBohrTerm f m φ r ≤
        (1 - a ^ 2) * ((p / 2) * φ m r - (1 / (1 + γ)) * weightTailSum φ (m + 1) r) +
          (1 - a) ^ 2 * (1 + a) * ((p * (2 - p) / 4) * φ m r) :=
      href_bound.trans (by linarith [hsub_le])
    have hφ_pow' : φ m r * a ^ p +
        φ m r * ((p / 2) * (1 - a ^ 2) + (p * (2 - p) / 4) * (1 - a) ^ 2 * (1 + a)) ≤ φ m r := by
      linarith [hφ_pow]
    rw [ha_eq]
    change φ m r * a ^ p +
      (∑' k : ℕ, ‖maclaurinCoeff f (m + 1 + k)‖ * φ (m + 1 + k) r) +
      μ r * refinedBohrTerm f m φ r ≤ φ m r
    linarith [hseries_le, href_bound', halg, hφ_pow']

/-- **Sharp `μ`-bounded refined weighted Bohr inequality on `shiftedDisk γ`** (minimal-root form):
if `R ∈ (0, 1)` is a root of `φ m R = (2 / (p * (1 + γ))) * weightTailSum φ (m + 1) R` with
`(2 / (p * (1 + γ))) * weightTailSum φ (m + 1) r ≤ φ m r` on `[0, R)`, then the refined weighted
Bohr inequality holds for every `r ∈ [0, R]` satisfying the `μ`-bound. -/
theorem refined_weighted_bohr_shiftedDisk_le_of_root {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 2) {m : ℕ} {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ)
    {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ t ∈ Set.Ico (0 : ℝ) R, (2 / (p * (1 + γ))) * weightTailSum φ (m + 1) t ≤ φ m t)
    (hroot : φ m R = (2 / (p * (1 + γ))) * weightTailSum φ (m + 1) R)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f)
    (hvan : ∀ j < m, iteratedDeriv j f 0 = 0) {a_m : ℂ}
    (ham : maclaurinCoeff f m = a_m • (1 : H →L[ℂ] H)) {μ : ℝ → ℝ} {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) R) (hμ_nn : 0 ≤ μ r)
    (hμ_cond : μ r = 0 ∨
      (Summable (fun k : ℕ ↦
          φ (2 * (m + 1 + k)) r + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) r) ∧
        μ r / (1 + γ) ^ 2 *
          (∑' k : ℕ, (φ (2 * (m + 1 + k)) r + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) r)) ≤
          ((p / 2) * φ m r - (1 / (1 + γ)) * weightTailSum φ (m + 1) r) +
            (p * (2 - p) / 4) * φ m r)) :
    φ m r * ‖maclaurinCoeff f m‖ ^ p +
      (∑' k : ℕ, ‖maclaurinCoeff f (m + 1 + k)‖ * φ (m + 1 + k) r) +
      μ r * refinedBohrTerm f m φ r ≤ φ m r := by
  have hr_Ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_lt hR.2⟩
  have hr_cond : (2 / (p * (1 + γ))) * weightTailSum φ (m + 1) r ≤ φ m r := by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · exact hroot.symm.le
    · exact hpos r ⟨hr.1, hlt⟩
  exact refined_weighted_bohr_shiftedDisk_le hγ0 hγ1 hp hφ hf hvan ham hr_Ico hμ_nn hr_cond
    hμ_cond

/-- **Unconstrained-`μ` counterexample on `shiftedDisk γ`**: for every `0 ≤ γ < 1`, at `m = 0`,
`p = 1`, `φ = geomWeightSeq`, root `R = (1 + γ) / (3 + γ)`, and `r = R / 2 ∈ (0, R)`, there exist
a continuous non-negative function `μ : ℝ → ℝ` on `[0, 1]` and a unit-ball holomorphic contraction
`f : ℂ → ℂ →L[ℂ] ℂ` on `shiftedDisk γ` with `f 0 = 0` (`maclaurinCoeff f 0 = 0 • 1`) such that
the refined Bohr sum strictly exceeds `geomWeightSeq 0 r = 1`. -/
theorem exists_counterexample_thm31_unconstrained_mu {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let R := (1 + γ) / (3 + γ)
    let r := R / 2
    ∃ (μ : ℝ → ℝ) (f : ℂ → ℂ →L[ℂ] ℂ),
      ContinuousOn μ (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ μ t) ∧
      r ∈ Set.Ioo 0 R ∧
      IsUnitBallHolomorphicOn (shiftedDisk γ) f ∧
      maclaurinCoeff f 0 = (0 : ℂ) • (1 : ℂ →L[ℂ] ℂ) ∧
      geomWeightSeq 0 r <
        geomWeightSeq 0 r * ‖maclaurinCoeff f 0‖ ^ (1 : ℝ) +
          (∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * geomWeightSeq (1 + k) r) +
          μ r * refinedBohrTerm f 0 geomWeightSeq r := by
  intro R r
  have hR_pos : 0 < R := div_pos (by linarith) (by linarith)
  have hR_lt1 : R < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hr_pos : 0 < r := half_pos hR_pos
  have hr_lt_R : r < R := half_lt_self hR_pos
  have hr_Ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr_pos.le, hr_lt_R.trans hR_lt1⟩
  let f : ℂ → ℂ →L[ℂ] ℂ := fun z ↦ shiftedDiskToDisk γ z • (1 : ℂ →L[ℂ] ℂ)
  have hφ_diff : DifferentiableOn ℂ (shiftedDiskToDisk γ) (shiftedDisk γ) :=
    differentiableOn_id.div
      ((differentiableOn_const (((1 + γ : ℝ) : ℂ))).sub (differentiableOn_id.const_mul _))
      fun z hz ↦ by
        let u : ℂ := ((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)
        have hu : ‖u‖ < 1 := (mem_shiftedDisk_iff_norm_affine_lt_one hγ1).mp hz
        have hmu : -u ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_neg]; exact hu
        have h1gu_ne : 1 - (γ : ℂ) * u ≠ 0 := by
          simpa [sub_eq_add_neg, mul_neg] using one_add_gamma_mul_ne_zero hγ0 hγ1 hmu
        intro h0
        have : 1 - (γ : ℂ) * u = ((1 - γ : ℝ) : ℂ) * (((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z) := by
          dsimp [u]; push_cast; ring
        rw [h0, mul_zero] at this
        exact h1gu_ne this
  have hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f :=
    ⟨hφ_diff.smul_const _, fun z hz ↦ by
      dsimp [f]
      rw [norm_smul, show (1 : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.id ℂ ℂ from rfl,
        ContinuousLinearMap.norm_id, mul_one]
      exact (mem_ball_zero_iff.mp (mapsTo_and_rightInv_shiftedDiskToDisk hγ0 hγ1 hz).1).le⟩
  have hf0 : maclaurinCoeff f 0 = (0 : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
    simp [f, shiftedDiskToDisk]
  have h1γ_pos : 0 < 1 + γ := by linarith
  have h1γc_ne : ((1 + γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1γ_pos.ne'
  have hc1 : maclaurinCoeff f 1 = (((1 / (1 + γ) : ℝ) : ℂ)) • (1 : ℂ →L[ℂ] ℂ) := by
    rw [maclaurinCoeff_one]
    have hd_num : HasDerivAt (fun z : ℂ ↦ z) 1 0 := hasDerivAt_id 0
    have hd_den : HasDerivAt (fun z : ℂ ↦ ((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z) (-(γ : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (γ : ℂ)).const_sub ((1 + γ : ℝ) : ℂ)
    have hd_div := (hd_num.div hd_den (by simpa using h1γc_ne)).smul_const (1 : ℂ →L[ℂ] ℂ)
    refine (hd_div.congr_deriv ?_).deriv
    congr 1
    have h1γc_ne' : (1 : ℂ) + (γ : ℂ) ≠ 0 := by push_cast at h1γc_ne; exact h1γc_ne
    push_cast
    field_simp [h1γc_ne']
    ring
  have hc1_norm : ‖maclaurinCoeff f 1‖ = 1 / (1 + γ) := by
    rw [hc1, norm_smul, show (1 : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.id ℂ ℂ from rfl,
      ContinuousLinearMap.norm_id, mul_one, Complex.norm_of_nonneg (by positivity)]
  have href_pos : 0 < refinedBohrTerm f 0 geomWeightSeq r := by
    rw [refinedBohrTerm_zero_geomWeightSeq f hr_Ico]
    have hdiff_ball := (hf.mono (ball_zero_one_subset_shiftedDisk hγ0 hγ1)).differentiableOn
    have hs_sq := (summable_nat_add_iff 1).mpr
      (summable_norm_maclaurinCoeff_sq_mul_pow hdiff_ball hr_Ico.1 hr_Ico.2)
    have hsum_A : Summable (fun n : ℕ ↦
        ‖((n + 1).factorial : ℂ)⁻¹ • iteratedDeriv (n + 1) f 0‖ ^ (2 * (n + 1)) *
          r ^ (2 * (n + 1))) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hs_sq
      rw [← maclaurinCoeff_def]
      have hle1 : ‖maclaurinCoeff f (n + 1)‖ ≤ 1 :=
        hf.norm_maclaurinCoeff_le_one (ball_zero_one_subset_shiftedDisk hγ0 hγ1) (n + 1)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (norm_nonneg _) hle1 (by omega)) (by positivity)
    have h0_term : ‖maclaurinCoeff f 1‖ ^ 2 * r ^ 2 ≤
        ∑' n : ℕ, ‖((n + 1).factorial : ℂ)⁻¹ • iteratedDeriv (n + 1) f 0‖ ^ (2 * (n + 1)) *
          r ^ (2 * (n + 1)) := by
      have := hsum_A.le_tsum 0 fun k _ ↦ by positivity
      simpa [← maclaurinCoeff_def] using this
    have hpos_term : 0 < ‖maclaurinCoeff f 1‖ ^ 2 * r ^ 2 := by
      rw [hc1_norm]; positivity
    have hfac_pos : 0 < 1 / (1 + ‖f 0‖) + r / (1 - r) :=
      add_pos_of_pos_of_nonneg (by positivity) (div_nonneg hr_Ico.1 (sub_nonneg.mpr hr_Ico.2.le))
    exact mul_pos hfac_pos (hpos_term.trans_le h0_term)
  let μ : ℝ → ℝ := fun _ ↦ 2 / refinedBohrTerm f 0 geomWeightSeq r
  refine ⟨μ, f, continuousOn_const, fun _ _ ↦ div_nonneg zero_le_two href_pos.le,
    ⟨hr_pos, hr_lt_R⟩, hf, hf0, ?_⟩
  have hμ_mul : μ r * refinedBohrTerm f 0 geomWeightSeq r = 2 :=
    div_mul_cancel₀ 2 href_pos.ne'
  have htsum_nn : 0 ≤ ∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * geomWeightSeq (1 + k) r :=
    tsum_nonneg fun k ↦ mul_nonneg (norm_nonneg _) (isBohrWeightSeq_geomWeightSeq.nonneg _ hr_Ico)
  have hf0_norm : ‖maclaurinCoeff f 0‖ ^ (1 : ℝ) = 0 := by simp [hf0]
  rw [geomWeightSeq_apply, pow_zero, hf0_norm, mul_zero, zero_add, hμ_mul]
  linarith

/-- **Sharpness of the root radius `R_{Ω_γ}(p, m)` when `m = 0` or `γ = 0`**: on any nontrivial
Hilbert space `H`, for `0 ≤ γ < 1`, `p ∈ (0, 2]`, `m : ℕ` with `m = 0 ∨ γ = 0`, `φ ∈ ℱ`,
`0 ≤ μ r`, and `r ∈ (0, 1)` satisfying `(1 + γ) * φ m r < (2 / p) * weightTailSum φ (m + 1) r`,
there exists a unit-ball holomorphic contraction `f : ℂ → H →L[ℂ] H` on `shiftedDisk γ` vanishing
to order `m` at `0` with scalar `m`-th coefficient `maclaurinCoeff f m = a_m • 1` (`‖a_m‖ < 1`)
violating the refined weighted Bohr inequality at `r`. -/
theorem exists_refined_weighted_bohr_shiftedDisk_gt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {γ p : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hp : p ∈ Set.Ioc (0 : ℝ) 2) {m : ℕ} (hmγ : m = 0 ∨ γ = 0)
    {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ) {μ : ℝ → ℝ} {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hμ_nn : 0 ≤ μ r)
    (hgt : (1 + γ) * φ m r < (2 / p) * weightTailSum φ (m + 1) r) :
    ∃ (f : ℂ → H →L[ℂ] H) (a_m : ℂ),
      IsUnitBallHolomorphicOn (shiftedDisk γ) f ∧
      (∀ j < m, iteratedDeriv j f 0 = 0) ∧
      ‖a_m‖ < 1 ∧ maclaurinCoeff f m = a_m • (1 : H →L[ℂ] H) ∧
      φ m r <
        φ m r * ‖maclaurinCoeff f m‖ ^ p +
          (∑' k : ℕ, ‖maclaurinCoeff f (m + 1 + k)‖ * φ (m + 1 + k) r) +
          μ r * refinedBohrTerm f m φ r := by
  have hp_pos : 0 < p := hp.1
  have h1γ_sub : 0 < 1 - γ := sub_pos.mpr hγ1
  have hr_Ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  have hsum_tail : Summable (fun k : ℕ ↦ φ (m + 1 + k) r) := (hφ.shift (m + 1)).summable hr_Ico
  have hlim_K : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, φ (m + 1 + k) r) atTop
      (𝓝 (weightTailSum φ (m + 1) r)) :=
    hsum_tail.hasSum.tendsto_sum_nat
  have hlt_tail : (p * (1 + γ) / 2) * φ m r < weightTailSum φ (m + 1) r := by
    have hm1 := mul_lt_mul_of_pos_left hgt (div_pos hp_pos two_pos)
    have hcancel : (p / 2) * (2 / p) = 1 := by field_simp [hp_pos.ne']
    rw [← mul_assoc (p / 2) (2 / p), hcancel, one_mul] at hm1
    linarith
  obtain ⟨K, hK⟩ := (hlim_K.eventually (Ioi_mem_nhds hlt_tail)).exists
  have hK' : (p * (1 + γ) / 2) * φ m r < ∑ k ∈ Finset.range K, φ (m + 1 + k) r := hK
  let Φ : ℝ → ℝ := fun a ↦
    φ m r * ((a - γ) / (1 - a * γ)) ^ p +
      ∑ k ∈ Finset.range K,
        (1 - a ^ 2) * (((1 - γ) / (1 - a * γ) ^ 2) *
          (a * (1 - γ) / (1 - a * γ)) ^ k * φ (m + 1 + k) r)
  have hΦ1 : Φ 1 = φ m r := by
    dsimp [Φ]
    rw [one_mul, div_self h1γ_sub.ne', Real.one_rpow, mul_one, one_pow, sub_self]
    simp
  have hd_Φ : HasDerivAt Φ
      ((p * (1 + γ) * φ m r - 2 * ∑ k ∈ Finset.range K, φ (m + 1 + k) r) / (1 - γ)) 1 := by
    have hd_num : HasDerivAt (fun a : ℝ ↦ a - γ) 1 1 := (hasDerivAt_id 1).sub_const γ
    have hd_den : HasDerivAt (fun a : ℝ ↦ 1 - a * γ) (-γ) 1 := by
      simpa using ((hasDerivAt_id 1).mul_const γ).const_sub 1
    have hd_q : HasDerivAt (fun a : ℝ ↦ (a - γ) / (1 - a * γ))
        ((1 + γ) / (1 - γ)) 1 := by
      refine (hd_num.div hd_den (by linarith)).congr_deriv ?_
      field_simp [h1γ_sub.ne']; ring
    have hq1 : (1 - γ) / (1 - 1 * γ) = 1 := by rw [one_mul, div_self h1γ_sub.ne']
    have hd_rp : HasDerivAt (fun a : ℝ ↦ φ m r * ((a - γ) / (1 - a * γ)) ^ p)
        (φ m r * (p * ((1 + γ) / (1 - γ)))) 1 := by
      have hrp := (Real.hasDerivAt_rpow_const (p := p) (x := (1 - γ) / (1 - 1 * γ))
        (Or.inl (by rw [hq1]; exact one_ne_zero))).comp 1 hd_q
      exact (hrp.const_mul (φ m r)).congr_deriv (by rw [hq1, Real.one_rpow]; ring)
    have hd_term : ∀ k ∈ Finset.range K,
        HasDerivAt
          (fun a : ℝ ↦ (1 - a ^ 2) * (((1 - γ) / (1 - a * γ) ^ 2) *
            (a * (1 - γ) / (1 - a * γ)) ^ k * φ (m + 1 + k) r))
          (-2 * (φ (m + 1 + k) r / (1 - γ))) 1 := by
      intro k _
      let g_k : ℝ → ℝ := fun a ↦
        ((1 - γ) / (1 - a * γ) ^ 2) * (a * (1 - γ) / (1 - a * γ)) ^ k * φ (m + 1 + k) r
      have hg_diff : DifferentiableAt ℝ g_k 1 := by
        dsimp [g_k]
        have h1 : DifferentiableAt ℝ (fun a : ℝ ↦ 1 - a * γ) 1 :=
          differentiableAt_const _ |>.sub (differentiableAt_id.mul (differentiableAt_const _))
        exact (((differentiableAt_const _).div (h1.pow 2) (pow_ne_zero 2 (by linarith))).mul
          (((differentiableAt_id.mul (differentiableAt_const _)).div h1 (by linarith)).pow k)).mul
          (differentiableAt_const _)
      have hd_1a2 : HasDerivAt (fun a : ℝ ↦ 1 - a ^ 2) (-2) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).pow 2).const_sub 1
      refine (hd_1a2.mul hg_diff.hasDerivAt).congr_deriv ?_
      dsimp [g_k]
      rw [one_pow, sub_self, zero_mul, add_zero, one_mul, one_mul, div_self h1γ_sub.ne', one_pow,
        mul_one]
      field_simp [h1γ_sub.ne']
    refine (hd_rp.add (HasDerivAt.fun_sum hd_term)).congr_deriv ?_
    rw [← Finset.mul_sum, ← Finset.sum_div]
    field_simp [h1γ_sub.ne']; ring
  have hderiv_neg :
      (p * (1 + γ) * φ m r - 2 * ∑ k ∈ Finset.range K, φ (m + 1 + k) r) / (1 - γ) < 0 :=
    div_neg_of_neg_of_pos (by linarith) h1γ_sub
  have hev_slope : ∀ᶠ a in 𝓝[<] (1 : ℝ), slope Φ 1 a < 0 :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hd_Φ).1 (Iio_mem_nhds hderiv_neg)
  obtain ⟨a, ⟨ha_lo, ha_hi⟩, hsl⟩ := (nhdsLT_neBot (1 : ℝ)).nonempty_of_mem <|
    Filter.inter_mem (Ioo_mem_nhdsLT hγ1) hev_slope
  have hΦ_gt : φ m r < Φ a := by
    change slope Φ 1 a < 0 at hsl
    rw [slope_def_field, hΦ1] at hsl
    have hneg : a - 1 < 0 := sub_neg.mpr ha_hi
    have hpos_num : 0 < Φ a - φ m r := by
      by_contra hle; push Not at hle
      linarith [div_nonneg_of_nonpos hle hneg.le]
    linarith
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha_hi⟩
  have haγ_pos : 0 < 1 - a * γ := by nlinarith
  let F : ℂ → H →L[ℂ] H := fun z ↦ z ^ m • shiftedMoebiusOp (H := H) γ a z
  have hsm_ub : IsUnitBallHolomorphicOn (shiftedDisk γ) (shiftedMoebiusOp (H := H) γ a) :=
    isUnitBallHolomorphicOn_shiftedMoebiusOp hγ1 ha_abs
  have hF_ub : IsUnitBallHolomorphicOn (shiftedDisk γ) F := by
    refine ⟨((differentiable_pow m).differentiableOn).smul hsm_ub.1, fun z hz ↦ ?_⟩
    dsimp [F]
    rcases hmγ with rfl | rfl
    · simpa using hsm_ub.2 z hz
    · rw [shiftedDisk_zero] at hz
      rw [norm_smul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)).trans
        (hsm_ub.2 z (by simpa [shiftedDisk_zero] using hz))
  have hsm_ball : DifferentiableOn ℂ (shiftedMoebiusOp (H := H) γ a) (ball 0 1) :=
    (hsm_ub.mono (ball_zero_one_subset_shiftedDisk hγ0 hγ1)).differentiableOn
  have hvan_F : ∀ j < m, iteratedDeriv j F 0 = 0 := fun j hj ↦ by
    have hm_eq := maclaurinCoeff_pow_smul hsm_ball m j
    rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hj)), maclaurinCoeff_def] at hm_eq
    have hfn : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    simpa [smul_smul, mul_inv_cancel₀ hfn] using congrArg ((j.factorial : ℂ) • ·) hm_eq
  let a_m : ℂ := (((a - γ) / (1 - a * γ) : ℝ) : ℂ)
  have ham_lt : ‖a_m‖ < 1 := by
    rw [Complex.norm_of_nonneg (div_nonneg (sub_nonneg.mpr ha_lo.le) haγ_pos.le),
      div_lt_one haγ_pos]
    nlinarith
  have ham_eq : maclaurinCoeff F m = a_m • (1 : H →L[ℂ] H) := by
    dsimp [F]
    rw [maclaurinCoeff_pow_smul hsm_ball m m, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      Nat.sub_self, maclaurinCoeff_shiftedMoebiusOp_zero]
  have hFm_norm : ‖maclaurinCoeff F m‖ = (a - γ) / (1 - a * γ) := by
    rw [ham_eq, norm_smul, show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
      ContinuousLinearMap.norm_id, mul_one,
      Complex.norm_of_nonneg (div_nonneg (sub_nonneg.mpr ha_lo.le) haγ_pos.le)]
  have hFk_norm : ∀ k : ℕ, ‖maclaurinCoeff F (m + 1 + k)‖ =
      (1 - a ^ 2) * ((1 - γ) / (1 - a * γ) ^ 2) * (a * (1 - γ) / (1 - a * γ)) ^ k := fun k ↦ by
    dsimp [F]
    rw [maclaurinCoeff_pow_smul hsm_ball m (m + 1 + k),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      show m + 1 + k - m = k + 1 by omega,
      maclaurinCoeff_shiftedMoebiusOp_succ hγ0 hγ1 ha_abs k, norm_smul,
      show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
      ContinuousLinearMap.norm_id, mul_one, norm_neg, Complex.norm_real]
    have hq_nn : 0 ≤ a * (1 - γ) / (1 - a * γ) :=
      div_nonneg (mul_nonneg (hγ0.trans ha_lo.le) h1γ_sub.le) haγ_pos.le
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by nlinarith) h1γ_sub.le)
      (sq_nonneg _)) (pow_nonneg hq_nn k))]
    ring
  have hsum_F : Summable (fun k : ℕ ↦ ‖maclaurinCoeff F (m + 1 + k)‖ * φ (m + 1 + k) r) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (norm_nonneg _) (hφ.nonneg _ hr_Ico))
      (fun k ↦ mul_le_mul_of_nonneg_right
        (hF_ub.norm_maclaurinCoeff_le_one (ball_zero_one_subset_shiftedDisk hγ0 hγ1) _)
        (hφ.nonneg _ hr_Ico))
      (by simpa using hsum_tail)
  have hfin_le : ∑ k ∈ Finset.range K,
      (1 - a ^ 2) * (((1 - γ) / (1 - a * γ) ^ 2) *
        (a * (1 - γ) / (1 - a * γ)) ^ k * φ (m + 1 + k) r) ≤
      ∑' k : ℕ, ‖maclaurinCoeff F (m + 1 + k)‖ * φ (m + 1 + k) r := by
    have heq_sum : ∑ k ∈ Finset.range K,
        (1 - a ^ 2) * (((1 - γ) / (1 - a * γ) ^ 2) *
          (a * (1 - γ) / (1 - a * γ)) ^ k * φ (m + 1 + k) r) =
        ∑ k ∈ Finset.range K, ‖maclaurinCoeff F (m + 1 + k)‖ * φ (m + 1 + k) r :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hFk_norm k]; ring
    rw [heq_sum]
    exact hsum_F.sum_le_tsum (Finset.range K) fun k _ ↦
      mul_nonneg (norm_nonneg _) (hφ.nonneg _ hr_Ico)
  have href_nn : 0 ≤ μ r * refinedBohrTerm F m φ r :=
    mul_nonneg hμ_nn (hφ.refinedBohrTerm_nonneg F m hr_Ico)
  refine ⟨F, a_m, hF_ub, hvan_F, ham_lt, ham_eq, ?_⟩
  rw [hFm_norm]
  dsimp [Φ] at hΦ_gt
  linarith

/-- **Strict non-sharpness of the printed root radius when `m ≥ 1` and `γ > 0`**: at `γ = 1 / 2`,
`p = 1`, `m = 1`, `φ = geomWeightSeq`, and `μ = 0`, the root `R = 3 / 7` solves
`geomWeightSeq 1 R = (2 / (1 * (1 + 1 / 2))) * weightTailSum geomWeightSeq 2 R` and satisfies
`(1 + 1 / 2) * geomWeightSeq 1 t < 2 * weightTailSum geomWeightSeq 2 t` for all `t ∈ (3 / 7, 1)`,
yet at `r = 4 / 9 > 3 / 7` the inequality still holds for every Hilbert space `H` and every
unit-ball holomorphic `f : ℂ → H →L[ℂ] H` on `shiftedDisk (1 / 2)` with `f 0 = 0` and scalar
`maclaurinCoeff f 1 = a₁ • 1`. -/
theorem refined_bohr_shiftedDisk_holds_above_root_m_one :
    geomWeightSeq 1 (3 / 7) =
        (2 / (1 * (1 + 1 / 2))) * weightTailSum geomWeightSeq 2 (3 / 7) ∧
      (∀ t ∈ Set.Ioo (3 / 7 : ℝ) 1,
        (1 + 1 / 2) * geomWeightSeq 1 t < (2 / 1) * weightTailSum geomWeightSeq 2 t) ∧
      (3 / 7 : ℝ) < 4 / 9 ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (f : ℂ → H →L[ℂ] H) (a₁ : ℂ),
        IsUnitBallHolomorphicOn (shiftedDisk (1 / 2)) f →
        f 0 = 0 →
        maclaurinCoeff f 1 = a₁ • (1 : H →L[ℂ] H) →
        geomWeightSeq 1 (4 / 9) * ‖maclaurinCoeff f 1‖ ^ (1 : ℝ) +
          (∑' k : ℕ, ‖maclaurinCoeff f (2 + k)‖ * geomWeightSeq (2 + k) (4 / 9)) ≤
          geomWeightSeq 1 (4 / 9) := by
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · rw [weightTailSum_geomWeightSeq 2 ⟨by norm_num, by norm_num⟩]
    norm_num [geomWeightSeq_apply]
  · intro t ht
    rw [weightTailSum_geomWeightSeq 2 ⟨by linarith [ht.1], ht.2⟩, geomWeightSeq_apply, pow_one,
      div_one, mul_div_assoc', lt_div_iff₀ (sub_pos.mpr ht.2)]
    nlinarith [ht.1, ht.2]
  · intro H _ _ _ f a₁ hf hf0 ha₁
    have hvan : ∀ j < 1, iteratedDeriv j f 0 = 0 := fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      simpa using hf0
    rcases subsingleton_or_nontrivial H with _ | _
    · simp [Subsingleton.elim (maclaurinCoeff f _) 0]
      norm_num
    · obtain ⟨h, hh_ub, _, hmac, hh0_le⟩ :=
        exists_unitBallHolomorphicOn_pow_smul_shiftedDisk (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) hf hvan
      have hh0_eq : maclaurinCoeff h 0 = a₁ • (1 : H →L[ℂ] H) := by
        rw [← hmac 0, add_zero, ha₁]
      have ha_eq : ‖maclaurinCoeff f 1‖ = ‖a₁‖ := by
        rw [ha₁, norm_smul, show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
          ContinuousLinearMap.norm_id, mul_one]
      have ha_le : ‖a₁‖ ≤ 2 / 3 := by
        have hm0 := hmac 0
        rw [add_zero, maclaurinCoeff_zero] at hm0
        have h2 : ‖a₁‖ = ‖h 0‖ := by rw [← ha_eq, hm0]
        exact h2 ▸ hh0_le.trans_eq (by norm_num)
      let a : ℝ := ‖a₁‖
      have ha_nn : 0 ≤ a := norm_nonneg a₁
      have hcoeff : ∀ k : ℕ, ‖maclaurinCoeff f (2 + k)‖ ≤ (2 / 3) * (1 - a ^ 2) := fun k ↦ by
        rw [show 2 + k = 1 + (k + 1) by omega, hmac (k + 1)]
        have hle := norm_maclaurinCoeff_le_lambdaH_mul
          (ball_zero_one_subset_shiftedDisk (by norm_num) (by norm_num)) hh_ub hh0_eq
          (Nat.succ_pos k)
        rw [lambdaH_shiftedDisk H (by norm_num) (by norm_num)] at hle
        exact hle.trans_eq (by ring)
      have hr_Ico : (4 / 9 : ℝ) ∈ Set.Ico 0 1 := ⟨by norm_num, by norm_num⟩
      have htail_sum : Summable (fun k : ℕ ↦ geomWeightSeq (2 + k) (4 / 9)) :=
        (isBohrWeightSeq_geomWeightSeq.shift 2).summable hr_Ico
      have hgw_nn : ∀ k : ℕ, 0 ≤ geomWeightSeq (2 + k) (4 / 9) := fun k ↦
        isBohrWeightSeq_geomWeightSeq.nonneg (2 + k) hr_Ico
      have hseries_le :
          (∑' k : ℕ, ‖maclaurinCoeff f (2 + k)‖ * geomWeightSeq (2 + k) (4 / 9)) ≤
            ((2 / 3) * (1 - a ^ 2)) * weightTailSum geomWeightSeq 2 (4 / 9) := by
        have hs : Summable (fun k : ℕ ↦
            ‖maclaurinCoeff f (2 + k)‖ * geomWeightSeq (2 + k) (4 / 9)) :=
          Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (hgw_nn k))
            (fun k ↦ mul_le_mul_of_nonneg_right (hcoeff k) (hgw_nn k))
            (htail_sum.mul_left _)
        rw [weightTailSum_def, ← tsum_mul_left]
        exact hs.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right (hcoeff k) (hgw_nn k))
          (htail_sum.mul_left _)
      rw [weightTailSum_geomWeightSeq 2 hr_Ico] at hseries_le
      rw [ha_eq, Real.rpow_one, geomWeightSeq_apply, pow_one]
      change (4 / 9 : ℝ) * a +
        (∑' k : ℕ, ‖maclaurinCoeff f (2 + k)‖ * geomWeightSeq (2 + k) (4 / 9)) ≤ 4 / 9
      nlinarith [sq_nonneg (2 / 3 - a), hseries_le]

end Theorem31

end Papers.arxiv_2411_04000

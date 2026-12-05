/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TaylorIntegral

/-!
# Blow-Up Implicit Function Theorem and Planar Linear-Plus-Cubic Bifurcation Systems

Finite-dimensional analytical and algebraic engines for Section 3 (Theorems 2–4 and Remarks 2–2.1)
of `arXiv:2401.14108v1`: smooth Taylor blow-up implicit function theorem, real cube root and
isotropic cubic root (`\eqref{eqR11a}`), skew-damping and Cramer linear solvers (`\eqref{eqR11b}`,
`\eqref{der}`), universal nondegeneracy $\det DG(w) = 2 r^2 (\widetilde{a} + \widetilde{d} + 2 r^2)$
and unconditional root classifications for `\eqref{eqTh4_2}`, `\eqref{con2}`, and `\eqref{con3}`,
and Remark 2.1 slope formulas `\eqref{det1}`–`\eqref{det2}`.

## Main declarations

* `planarCLM_isInvertible_of_det_ne_zero`,
  `exists_smooth_branch_of_rescaled_jet`.
* `realCbrt`, `isotropicCubicMap`,
  `cubicRootThm2`, `cubicRootThm2_eq_paper_formula`,
  `isotropicCubicMap_cubicRootThm2`,
  `isInvertible_fderiv_isotropicCubicMap_cubicRootThm2`.
* `skewLinearMap`, `linearRootThm3`,
  `skewLinearMap_linearRootThm3`,
  `isInvertible_fderiv_skewLinearMap`,
  `solvePlanarLinear`, `eq_solvePlanarLinear_iff`.
* `planarCubicMap`, `planarCubicJacDet`,
  `planarCubicMap_radius_quad_eq_zero`,
  `planarCubicJacDet_eq_of_root`,
  `saddleCubicRoot`, `saddleCubicRoot_spec`,
  `planarCubicMap_eq_zero_iff_of_det_neg`, `fourCubicRoot1`,
  `fourCubicRoot2`, `fourCubicRoot3`,
  `fourCubicRoot4`, `fourCubicRoots_spec`,
  `planarCubicMap_eq_zero_iff_of_det_pos_trace_nonneg`,
  `planarCubicJacDet_slope_eq`, `remarkTwoQ1`,
  `remarkTwoQ2`, `remarkTwoY1`, `remarkTwoY2`,
  `remarkTwoAPlus`, `remarkTwoBPlus`,
  `remarkTwoAMinus`, `remarkTwoBMinus`,
  `planarCubicJacDet_mu0_plus_eq`,
  `planarCubicJacDet_mu0_minus_eq`.

## Source correspondence

* `P3.tex`:
  * `\eqref{eqScala}`–`\eqref{eqScalc}`: `exists_smooth_branch_of_rescaled_jet`.
  * `\eqref{eqR11a}` (Theorem 2): `realCbrt`, `isotropicCubicMap`,
    `cubicRootThm2`, `isotropicCubicMap_cubicRootThm2`,
    `isInvertible_fderiv_isotropicCubicMap_cubicRootThm2`.
  * `\eqref{eqR11b}` (Theorem 3), `\eqref{der}`: `skewLinearMap`,
    `linearRootThm3`, `solvePlanarLinear`,
    `eq_solvePlanarLinear_iff`.
  * `\eqref{eqR11c}`, `\eqref{con1}`–`\eqref{con2}` (Theorem 4): `planarCubicMap`,
    `isInvertible_fderiv_planarCubicMap_zero`, `saddleCubicRoot`,
    `isInvertible_fderiv_planarCubicMap_saddleCubicRoot`,
    `planarCubicMap_eq_zero_iff_of_det_neg`.
  * Remark 2.1 (`\eqref{eqTh4_1}`–`\eqref{det2}`): `fourCubicRoots_spec`,
    `planarCubicMap_eq_zero_iff_of_det_pos_trace_nonneg`,
    `planarCubicJacDet_slope_eq`, `saddleCubicRoot_eq_remarkTwo`,
    `fourCubicRoots_eq_remarkTwo`,
    `planarCubicJacDet_mu0_plus_eq`,
    `planarCubicJacDet_mu0_minus_eq`.

## Formalization Notes

* In `P3.tex` (`arXiv:2401.14108v1`, Remark 2.1, line 816), the derivation of `\eqref{eqTh4_2}`
  states that $y = 0$ whenever $x = 0$ and vice versa, and divides by $x$, $y$, and
  $2\widetilde{c}$.
  When $\widetilde{c} = 0$ and $\widetilde{a} < 0$ (or $\widetilde{b} = 0$ and $\widetilde{d} < 0$),
  nontrivial coordinate-axis roots exist (`planarCubicMap_axis_x_root`,
  `exists_axis_root_under_saddle_cond`). `saddleCubicRoot` and
  `fourCubicRoots_spec` classify all roots unconditionally without assuming
  $\widetilde{b} \ne 0$ or $\widetilde{c} \ne 0$.
* In `P3.tex` (`arXiv:2401.14108v1`, Remark 2.1, lines 865–866), two occurrences of $\widetilde{c}$
  in $a_-(r_1, q, \widetilde{b}, \widetilde{c}, \upsilon)$ are typeset without tildes as $c$
  (`remarkTwoAMinus_literal_ne_jacDet`). Using $\widetilde{c}$ in both positions
  (`remarkTwoAMinus`) makes `\eqref{det2}` hold identically
  (`planarCubicJacDet_mu0_minus_eq`).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Nat

namespace Papers.arxiv_2401_14108

/-! ### Smooth rescaling and blow-up implicit function theorem -/

section RescaledIFT

private theorem planar_clm_eq (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (v : ℝ × ℝ) :
    L v = (v.1 * (L (1, 0)).1 + v.2 * (L (0, 1)).1, v.1 * (L (1, 0)).2 + v.2 * (L (0, 1)).2) := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]; ext <;> simp

/-- A continuous linear endomorphism `L` of `ℝ × ℝ` is invertible whenever its `2 × 2` matrix
determinant `(L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2` is nonzero. -/
theorem planarCLM_isInvertible_of_det_ne_zero (L : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hdet : (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 ≠ 0) : L.IsInvertible := by
  set a := (L (1, 0)).1; set c := (L (1, 0)).2; set b := (L (0, 1)).1; set d := (L (0, 1)).2
  set Δ := a * d - b * c; have hΔ : Δ ≠ 0 := hdet
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ; let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  let M : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((d / Δ) • fst - (b / Δ) • snd).prod (-(c / Δ) • fst + (a / Δ) • snd)
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := M)
    (ContinuousLinearMap.ext fun u ↦ ?_) (ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_)
  · refine Prod.ext ?_ ?_ <;> {
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, planar_clm_eq L (M u)]
      simp only [M, fst, snd, ContinuousLinearMap.prod_apply, sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp [hΔ]; ring }
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, M, fst, snd,
      ContinuousLinearMap.prod_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, planar_clm_eq L v]; field_simp [hΔ]; ring
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, M, fst, snd,
      ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, planar_clm_eq L v]; field_simp [hΔ]; ring

private theorem integral_one_sub_pow (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ k = ((k + 1 : ℕ) : ℝ)⁻¹ := by
  have hpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ((1 - x) ^ k) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (1 - x) ^ k * (-1)) x := by
      simpa using! ((hasDerivAt_id x).const_sub 1).fun_pow (k + 1)
    convert h1.neg.div_const ((k + 1 : ℕ) : ℝ) using 1; field_simp [hpos]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ k).intervalIntegrable 0 1)]
  simp [zero_pow (Nat.succ_ne_zero k), div_eq_mul_inv]

private theorem multilinear_apply_smul_const {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ}
    (M : E [×j]→L[ℝ] F) (s : ℝ) (e : E) :
    M (fun _ : Fin j ↦ s • e) = s ^ j • M (fun _ : Fin j ↦ e) := by
  simpa using M.map_smul_univ (fun _ : Fin j ↦ s) (fun _ : Fin j ↦ e)

private theorem contDiffOn_iteratedFDeriv_eval {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {R : E → F} {S : Set E}
    (hS : IsOpen S) (hR : ContDiffOn ℝ (⊤ : ℕ∞) R S) (j : ℕ) (e : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p ↦ iteratedFDeriv ℝ j R p (fun _ : Fin j ↦ e)) S :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ E) F (fun _ ↦ e)).contDiff.comp_contDiffOn <|
    hS.contDiffOn_iff.mpr fun p hp ↦
      (hR.contDiffAt (hS.mem_nhds hp)).iteratedFDeriv_right (i := j) (m := (⊤ : ℕ∞)) (by simp)

private def taylorKernel (R : ℝ × (ℝ × ℝ) → ℝ × ℝ) (k : ℕ) (q : (ℝ × (ℝ × ℝ)) × ℝ) : ℝ × ℝ :=
  (1 - q.2) ^ k • iteratedFDeriv ℝ (k + 1) R (q.2 * q.1.1, q.1.2)
    (fun _ ↦ ((1 : ℝ), ((0 : ℝ), (0 : ℝ))))

private theorem contDiffOn_taylorRemainder {U₀ : Set (ℝ × ℝ)} {R : ℝ × (ℝ × ℝ) → ℝ × ℝ} {r : ℝ}
    (hU₀ : IsOpen U₀) (hR : ContDiffOn ℝ (⊤ : ℕ∞) R (Ioo (-r) r ×ˢ U₀)) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (ℝ × ℝ) ↦ (k ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, taylorKernel R k (p, t))
      (Ioo (-r) r ×ˢ U₀) := by
  let S := Ioo (-r) r ×ˢ U₀; have hS : IsOpen S := isOpen_Ioo.prod hU₀
  have hev := contDiffOn_iteratedFDeriv_eval hS hR (k + 1) (1, (0, 0))
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × (ℝ × ℝ)) × ℝ ↦ (1 - q.2) ^ k) :=
    (contDiff_const.sub contDiff_snd).pow k
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × (ℝ × ℝ)) × ℝ ↦ (q.2 * q.1.1, q.1.2)) :=
    (contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst)
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (taylorKernel R k) (S ×ˢ [[(0 : ℝ), 1]]) := by
    refine h1.contDiffOn.smul (hev.comp h2.contDiffOn ?_)
    rintro ⟨⟨s, w⟩, t⟩ ⟨⟨hs, hw⟩, ht⟩; rw [Set.uIcc_of_le zero_le_one] at ht; rw [mem_Ioo] at hs
    exact ⟨⟨by nlinarith [hs.1, hs.2, ht.1, ht.2], by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩, hw⟩
  exact (ContDiffOn.parametric_intervalIntegral
    (f := fun p t ↦ taylorKernel R k (p, t)) hS hg).const_smul _

private theorem slice_taylor_integral {U₀ : Set (ℝ × ℝ)} {R : ℝ × (ℝ × ℝ) → ℝ × ℝ} {r : ℝ}
    (hU₀ : IsOpen U₀) (hR : ContDiffOn ℝ (⊤ : ℕ∞) R (Ioo (-r) r ×ˢ U₀)) {w : ℝ × ℝ} (hw : w ∈ U₀)
    {s : ℝ} (hs : s ∈ Ioo (-r) r) (k : ℕ) (hzero : ∀ i < k + 1,
      iteratedFDeriv ℝ i R (0, w) (fun _ : Fin i ↦ ((1 : ℝ), ((0 : ℝ), (0 : ℝ)))) = 0) :
    R (s, w) = s ^ (k + 1) • ((k ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, taylorKernel R k ((s, w), t)) := by
  let e₁ : ℝ × (ℝ × ℝ) := (1, (0, 0)); have hS : IsOpen (Ioo (-r) r ×ˢ U₀) := isOpen_Ioo.prod hU₀
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (k + 1) R ((0, w) + t • (s • e₁)) := fun t ht ↦ by
    rw [show (0, w) + t • (s • e₁) = (t * s, w) by ext <;> simp [e₁] ]
    refine (hR.contDiffAt (hS.mem_nhds ⟨?_, hw⟩)).of_le (by simp); rw [mem_Ioo] at hs ⊢
    exact ⟨by nlinarith [hs.1, hs.2, ht.1, ht.2], by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := k) hseg
  have hsum : (∑ i ∈ Finset.range (k + 1),
      (i ! : ℝ)⁻¹ • iteratedFDeriv ℝ i R (0, w) (fun _ ↦ s • e₁)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [multilinear_apply_smul_const, hzero i (Finset.mem_range.mp hi), smul_zero, smul_zero]
  rw [show (0, w) + s • e₁ = (s, w) by ext <;> simp [e₁], hsum, zero_add] at htaylor
  have hint_eq : (∫ t in (0 : ℝ)..1,
      (1 - t) ^ k • iteratedFDeriv ℝ (k + 1) R ((0, w) + t • (s • e₁)) (fun _ ↦ s • e₁)) =
      s ^ (k + 1) • ∫ t in (0 : ℝ)..1, taylorKernel R k ((s, w), t) := by
    rw [← intervalIntegral.integral_smul]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show (0, w) + t • (s • e₁) = (t * s, w) by ext <;> simp [e₁],
      multilinear_apply_smul_const, smul_comm]; rfl
  rw [htaylor, hint_eq, smul_comm]

private theorem iteratedFDeriv_slice_eq_zero {U₀ : Set (ℝ × ℝ)} {R : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    {m : ℕ} {r C : ℝ} (hr : 0 < r) (hU₀ : IsOpen U₀)
    (hR : ContDiffOn ℝ (⊤ : ℕ∞) R (Ioo (-r) r ×ˢ U₀))
    (hbound : ∀ s : ℝ, |s| < r → ∀ w ∈ U₀, ‖R (s, w)‖ ≤ C * |s| ^ (m + 1))
    {w : ℝ × ℝ} (hw : w ∈ U₀) : ∀ j ≤ m,
      iteratedFDeriv ℝ j R (0, w) (fun _ : Fin j ↦ ((1 : ℝ), ((0 : ℝ), (0 : ℝ)))) = 0 := by
  have hS : IsOpen (Ioo (-r) r ×ˢ U₀) := isOpen_Ioo.prod hU₀
  intro j hj; induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases eq_or_ne j 0 with rfl | hj0
    · simpa using norm_le_zero_iff.mp
        (by simpa [zero_pow (Nat.succ_ne_zero m)] using hbound 0 (by simpa using hr) w hw)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      let ψ : ℝ → ℝ × ℝ := fun s ↦ (k ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, taylorKernel R k ((s, w), t)
      have hψ_cont : ContinuousAt ψ 0 := by
        have h0_mem : ((0 : ℝ), w) ∈ Ioo (-r) r ×ˢ U₀ := ⟨⟨by linarith, hr⟩, hw⟩
        have hrem := (contDiffOn_taylorRemainder hU₀ hR k).contDiffAt (hS.mem_nhds h0_mem)
        exact ContinuousAt.comp (f := fun s : ℝ ↦ (s, w)) hrem.continuousAt
          (continuous_id.prodMk continuous_const).continuousAt
      let seq : ℕ → ℝ := fun n ↦ (r / 2) / ((n : ℝ) + 1)
      have hseq_pos : ∀ n : ℕ, 0 < seq n := fun _ ↦ by positivity
      have hseq_lt : ∀ n : ℕ, seq n < r := fun n ↦ by
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [div_le_self (by positivity : 0 ≤ r / 2) h1]
      have hseq_tendsto : Tendsto seq atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hψ_norm : ∀ n : ℕ, ‖ψ (seq n)‖ ≤ max C 0 * (seq n) ^ (m - k) := fun n ↦ by
        have hs_mem : seq n ∈ Ioo (-r) r := ⟨by linarith [hseq_pos n], hseq_lt n⟩
        have hR_ψ : R (seq n, w) = (seq n) ^ (k + 1) • ψ (seq n) :=
          slice_taylor_integral hU₀ hR hw hs_mem k fun i hi ↦ ih i hi (by omega)
        have hb := hbound (seq n) (by rw [abs_of_pos (hseq_pos n)]; exact hseq_lt n) w hw
        rw [abs_of_pos (hseq_pos n)] at hb
        have hC_le : C * (seq n) ^ (m + 1) ≤ max C 0 * (seq n) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
        have hnorm_eq : (seq n) ^ (k + 1) * ‖ψ (seq n)‖ = ‖R (seq n, w)‖ := by
          rw [hR_ψ, norm_smul (seq n ^ (k + 1)) (ψ (seq n)), Real.norm_eq_abs,
            abs_of_pos (pow_pos (hseq_pos n) _)]
        have hrhs : max C 0 * (seq n) ^ (m + 1) =
            (seq n) ^ (k + 1) * (max C 0 * (seq n) ^ (m - k)) := by
          rw [show m + 1 = (k + 1) + (m - k) by omega, pow_add]; ring
        exact le_of_mul_le_mul_left
          (by linarith [hnorm_eq, hb, hC_le, hrhs]) (pow_pos (hseq_pos n) (k + 1))
      have hψ_tendsto0 : Tendsto (ψ ∘ seq) atTop (𝓝 0) := squeeze_zero_norm hψ_norm <| by
        simpa [zero_pow (by omega : m - k ≠ 0)] using (hseq_tendsto.pow (m - k)).const_mul (max C 0)
      have hψ0 : ψ 0 = 0 := tendsto_nhds_unique (hψ_cont.tendsto.comp hseq_tendsto) hψ_tendsto0
      have hψ0_eval : ψ 0 = ((k ! : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ)⁻¹) •
          iteratedFDeriv ℝ (k + 1) R (0, w) (fun _ ↦ ((1 : ℝ), ((0 : ℝ), (0 : ℝ)))) := by
        simp only [ψ, taylorKernel, mul_zero, intervalIntegral.integral_smul_const,
          integral_one_sub_pow, smul_smul]
      rw [hψ0_eval] at hψ0
      have hne1 : (k ! : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      have hne2 : ((k + 1 : ℕ) : ℝ)⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
      exact (smul_eq_zero.mp hψ0).resolve_left (mul_ne_zero hne1 hne2)

private theorem taylor_bounds_of_contDiffAt_two {w : ℝ → ℝ × ℝ} {w₀ : ℝ × ℝ}
    (hw0 : w 0 = w₀) (hw_cd : ContDiffAt ℝ (⊤ : ℕ∞) w 0) :
    ∃ δ_b > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∀ s : ℝ, |s| < δ_b →
      ‖w s - w₀‖ ≤ C₁ * |s| ∧
      ‖(s * (w s).1, s * (w s).2) - (s * w₀.1, s * w₀.2)‖ ≤ C₁ * s ^ 2 ∧
      ‖w s - (w₀ + s • deriv w 0)‖ ≤ C₂ * s ^ 2 := by
  obtain ⟨Iw, hIw_open, h0_Iw, hw_on⟩ :=
    (hw_cd : ContDiffWithinAt ℝ (⊤ : ℕ∞) w univ 0).contDiffOn' (m := (2 : ℕ)) (by simp) (by simp)
  rw [insert_eq_of_mem (mem_univ 0), univ_inter] at hw_on
  obtain ⟨δ_w, hδ_w_pos, hball⟩ := Metric.isOpen_iff.mp hIw_open 0 h0_Iw
  set δ_b := δ_w / 2; have hδ_lt : δ_b < δ_w := half_lt_self hδ_w_pos
  have hIcc_sub : Icc (-δ_b) δ_b ⊆ Iw := fun τ hτ ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hw2_cont : ContinuousOn (fun τ ↦ iteratedFDeriv ℝ 2 w τ (fun _ ↦ (1 : ℝ)))
      (Icc (-δ_b) δ_b) := fun τ hτ ↦ by
    have hifd := ((hw_on.contDiffAt (hIw_open.mem_nhds (hIcc_sub hτ))).iteratedFDeriv_right
      (i := 2) (m := (0 : ℕ)) (by norm_num)).continuousAt
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) (ℝ × ℝ)
      (fun _ ↦ 1)).continuous.continuousAt.comp hifd).continuousWithinAt
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hw2_cont
  let C₂ := max M₂ 1; let C₁ := C₂ * δ_b + ‖deriv w 0‖ + 1
  refine ⟨δ_b, half_pos hδ_w_pos, C₁, by positivity, C₂, by positivity, fun s hs_abs ↦ ?_⟩
  have hs := abs_lt.mp hs_abs
  have hseg2 : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 w (0 + t • s) := fun t ht ↦ by
    refine hw_on.contDiffAt (hIw_open.mem_nhds (hIcc_sub ?_))
    simp only [zero_add, smul_eq_mul, mem_Icc]
    exact ⟨by nlinarith [hs.1, hs.2, ht.1, ht.2], by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
  have ht2 := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) hseg2
  have hsum2 : (∑ k ∈ Finset.range 2, (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k w 0 (fun _ ↦ s)) =
      w₀ + s • deriv w 0 := by
    rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply, one_smul,
      Nat.factorial_one, hw0]
    congr 1; rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]; simp [iteratedDeriv_one]
  rw [zero_add, hsum2, Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at ht2
  have hsub2 : w s - (w₀ + s • deriv w 0) = ∫ t in (0 : ℝ)..1,
      (1 - t) • (s ^ 2 • iteratedFDeriv ℝ 2 w (t * s) (fun _ ↦ (1 : ℝ))) := by
    rw [ht2, add_sub_cancel_left]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [pow_one, smul_eq_mul]; congr 1
    simpa using multilinear_apply_smul_const (iteratedFDeriv ℝ 2 w (t * s)) s 1
  have hb2 : ‖w s - (w₀ + s • deriv w 0)‖ ≤ C₂ * s ^ 2 := by
    rw [hsub2]
    have hle : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 - t) • (s ^ 2 • iteratedFDeriv ℝ 2 w (t * s) (fun _ ↦ (1 : ℝ)))‖ ≤ C₂ * s ^ 2 := by
      intro t ht; rw [Set.uIoc_of_le zero_le_one] at ht
      have hts : t * s ∈ Icc (-δ_b) δ_b :=
        ⟨by nlinarith [hs.1, hs.2, ht.1.le, ht.2], by nlinarith [hs.1, hs.2, ht.1.le, ht.2]⟩
      have ht_abs : |1 - t| ≤ 1 := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1.le]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
      have h2 := (hM₂ (t * s) hts).trans (le_max_left M₂ 1)
      calc |1 - t| * (s ^ 2 * ‖iteratedFDeriv ℝ 2 w (t * s) (fun _ ↦ (1 : ℝ))‖)
          ≤ 1 * (s ^ 2 * C₂) :=
            mul_le_mul ht_abs (mul_le_mul_of_nonneg_left h2 (sq_nonneg s)) (by positivity)
              zero_le_one
        _ = C₂ * s ^ 2 := by ring
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hle
  have hb1 : ‖w s - w₀‖ ≤ C₁ * |s| := by
    have hsplit : w s - w₀ = (w s - (w₀ + s • deriv w 0)) + s • deriv w 0 := by abel
    have hs2 : s ^ 2 = |s| * |s| := by rw [← sq, sq_abs]
    have hC₂s : C₂ * |s| ≤ C₂ * δ_b := mul_le_mul_of_nonneg_left hs_abs.le (by positivity)
    calc ‖w s - w₀‖ ≤ ‖w s - (w₀ + s • deriv w 0)‖ + ‖s • deriv w 0‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ C₂ * (|s| * |s|) + |s| * ‖deriv w 0‖ := by
          rw [← hs2, norm_smul, Real.norm_eq_abs]; linarith
      _ = (C₂ * |s| + ‖deriv w 0‖) * |s| := by ring
      _ ≤ C₁ * |s| := mul_le_mul_of_nonneg_right (by dsimp only [C₁]; linarith) (abs_nonneg s)
  have hb1_scaled : ‖(s * (w s).1, s * (w s).2) - (s * w₀.1, s * w₀.2)‖ ≤ C₁ * s ^ 2 := by
    rw [show (s * (w s).1, s * (w s).2) - (s * w₀.1, s * w₀.2) = s • (w s - w₀) by
      ext <;> simp [mul_sub], norm_smul, Real.norm_eq_abs, ← sq_abs]
    calc |s| * ‖w s - w₀‖ ≤ |s| * (C₁ * |s|) := mul_le_mul_of_nonneg_left hb1 (abs_nonneg s)
      _ = C₁ * |s| ^ 2 := by ring
  exact ⟨hb1, hb1_scaled, hb2⟩

/-- **Smooth Rescaling and Blow-Up Implicit Function Theorem**: if an analytic planar map `Φ`
rescaled by `((s * w.1, s * w.2), σ * s ^ d)` agrees with `s ^ m • G w` up to `O(|s| ^ (m + 1))`
around a root `w₀` of `G` with invertible Jacobian `fderiv ℝ G w₀`, then there is a locally unique
smooth branch `w : ℝ → ℝ × ℝ` with `w 0 = w₀` solving the rescaled equation for `|s| < δ₁`,
together with quantitative first- and second-order Taylor bounds. -/
theorem exists_smooth_branch_of_rescaled_jet
    {Φ : (ℝ × ℝ) × ℝ → ℝ × ℝ} {G : ℝ × ℝ → ℝ × ℝ} {w₀ : ℝ × ℝ} {m d : ℕ} {σ : ℝ}
    (hΦ : ContDiffAt ℝ (⊤ : ℕ∞ω) Φ ((0, 0), 0)) (hG : ContDiff ℝ (⊤ : ℕ∞ω) G)
    (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hjet : ∃ U ∈ 𝓝 w₀, ∃ δ > 0, ∃ C > 0, ∀ w ∈ U, ∀ s : ℝ, |s| < δ →
      ‖Φ ((s * w.1, s * w.2), σ * s ^ d) - s ^ m • G w‖ ≤ C * |s| ^ (m + 1))
    (hroot : G w₀ = (0, 0)) (hinv : (fderiv ℝ G w₀).IsInvertible) :
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ w₀ ∈ W ∧
      ∃ δ₁ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ w : ℝ → ℝ × ℝ,
        w 0 = w₀ ∧ ContDiffAt ℝ (⊤ : ℕ∞) w 0 ∧
        (∀ s : ℝ, |s| < δ₁ → w s ∈ W ∧ Φ ((s * (w s).1, s * (w s).2), σ * s ^ d) = (0, 0)) ∧
        (∀ s : ℝ, |s| < δ₁ → ∀ v ∈ W, s ≠ 0 →
          (Φ ((s * v.1, s * v.2), σ * s ^ d) = (0, 0) ↔ v = w s)) ∧
        (∀ s : ℝ, |s| < δ₁ → ‖w s - w₀‖ ≤ C₁ * |s| ∧
          ‖(s * (w s).1, s * (w s).2) - (s * w₀.1, s * w₀.2)‖ ≤ C₁ * s ^ 2 ∧
          ‖w s - (w₀ + s • deriv w 0)‖ ≤ C₂ * s ^ 2) := by
  obtain ⟨U, hU_nhds, δ, hδ_pos, C, _, hjet_le⟩ := hjet
  obtain ⟨U₁, hU₁_sub, hU₁_open, hw₀_U₁⟩ := mem_nhds_iff.mp hU_nhds
  obtain ⟨OΦ, hOΦ_open, h0_OΦ, hΦ_on⟩ :=
    (hΦ : ContDiffWithinAt ℝ (⊤ : ℕ∞ω) Φ univ ((0, 0), 0)).contDiffOn'
      (m := (⊤ : ℕ∞)) le_top (fun _ ↦ rfl)
  rw [insert_eq_of_mem (mem_univ _), univ_inter] at hΦ_on
  let scaleMap : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × ℝ :=
    fun p ↦ ((p.1 * p.2.1, p.1 * p.2.2), σ * p.1 ^ d)
  have hscale_cd : ContDiff ℝ (⊤ : ℕ∞) scaleMap :=
    ((contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_fst.mul (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_const.mul (contDiff_fst.pow d))
  have hpre_mem : (0, w₀) ∈ scaleMap ⁻¹' OΦ := by
    simpa [scaleMap, zero_pow (by omega : d ≠ 0)] using h0_OΦ
  obtain ⟨A, B, hA_open, hB_open, h0_A, hw₀_B, hAB_sub⟩ :=
    isOpen_prod_iff.mp (hOΦ_open.preimage hscale_cd.continuous) 0 w₀ hpre_mem
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hA_open 0 h0_A
  let r := min r₀ δ; have hr_pos : 0 < r := lt_min hr₀_pos hδ_pos
  let U₀ := U₁ ∩ B; have hU₀_open : IsOpen U₀ := hU₁_open.inter hB_open
  have hw₀_U₀ : w₀ ∈ U₀ := ⟨hw₀_U₁, hw₀_B⟩
  let S := Ioo (-r) r ×ˢ U₀; have hS_open : IsOpen S := isOpen_Ioo.prod hU₀_open
  have h0_S : (0, w₀) ∈ S := ⟨by simpa using hr_pos, hw₀_U₀⟩
  let R : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ Φ (scaleMap p) - p.1 ^ m • G p.2
  have hR_cd : ContDiffOn ℝ (⊤ : ℕ∞) R S := by
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p ↦ Φ (scaleMap p)) S := by
      refine hΦ_on.comp hscale_cd.contDiffOn fun ⟨s, w⟩ ⟨hs, hw⟩ ↦ hAB_sub ⟨hr₀_sub ?_, hw.2⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact (abs_lt.mpr hs).trans_le (min_le_left _ _)
    exact hcomp.sub ((contDiff_fst.pow m).smul ((hG.of_le le_top).comp contDiff_snd)).contDiffOn
  have hR_bound : ∀ s : ℝ, |s| < r → ∀ w ∈ U₀, ‖R (s, w)‖ ≤ C * |s| ^ (m + 1) :=
    fun s hs w hw ↦ hjet_le w (hU₁_sub hw.1) s (hs.trans_le (min_le_right r₀ δ))
  let k := m - 1; have hk : k + 1 = m := Nat.sub_add_cancel hm
  let Q : ℝ × (ℝ × ℝ) → ℝ × ℝ :=
    fun p ↦ (k ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, taylorKernel R k (p, t)
  have hQ_zero : ∀ w ∈ U₀, Q (0, w) = (0, 0) := fun w hw ↦ by
    have hz := iteratedFDeriv_slice_eq_zero hr_pos hU₀_open hR_cd hR_bound hw (k + 1) (by omega)
    ext <;> simp [Q, taylorKernel, hz]
  let H : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ G p.2 + Q p
  have hH_cd : ContDiffOn ℝ (⊤ : ℕ∞) H S :=
    ((hG.of_le le_top).comp contDiff_snd).contDiffOn.add
      (contDiffOn_taylorRemainder hU₀_open hR_cd k)
  have hH_zero : ∀ w ∈ U₀, H (0, w) = G w := fun w hw ↦ by simp [H, hQ_zero w hw]
  have hΦ_eq_H : ∀ s : ℝ, |s| < r → ∀ w ∈ U₀,
      Φ ((s * w.1, s * w.2), σ * s ^ d) = s ^ m • H (s, w) := fun s hs w hw ↦ by
    have hR_eq := slice_taylor_integral hU₀_open hR_cd hw (abs_lt.mp hs) k fun i hi ↦
      iteratedFDeriv_slice_eq_zero hr_pos hU₀_open hR_cd hR_bound hw i (by omega)
    have hR_Q : R (s, w) = s ^ m • Q (s, w) := by simpa [Q, hk] using hR_eq
    have hsub : Φ ((s * w.1, s * w.2), σ * s ^ d) - s ^ m • G w = R (s, w) := rfl
    rw [sub_eq_iff_eq_add'.mp hsub, hR_Q, ← smul_add]
  have hcdf : ContDiffAt ℝ (⊤ : ℕ∞) H (0, w₀) := hH_cd.contDiffAt (hS_open.mem_nhds h0_S)
  have hpn : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  have hfderiv_H : fderiv ℝ H (0, w₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) = fderiv ℝ G w₀ := by
    have hcomp := (hcdf.differentiableAt hpn).hasFDerivAt.comp w₀
      ((hasFDerivAt_const (0 : ℝ) w₀).prodMk (hasFDerivAt_id w₀))
    have hev : (H ∘ fun w : ℝ × ℝ ↦ ((0 : ℝ), w)) =ᶠ[𝓝 w₀] G := by
      filter_upwards [hU₀_open.mem_nhds hw₀_U₀] with w hw using hH_zero w hw
    exact (hcomp.congr_of_eventuallyEq hev.symm).fderiv.symm
  have hif₂ : (fderiv ℝ H (0, w₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    rwa [hfderiv_H]
  let w : ℝ → ℝ × ℝ := hcdf.implicitFunction hpn hif₂
  have hw0 : w 0 = w₀ := hcdf.implicitFunction_apply_self hpn hif₂
  have hw_cd : ContDiffAt ℝ (⊤ : ℕ∞) w 0 := hcdf.contDiffAt_implicitFunction hpn hif₂
  have hev_iff := hcdf.eventually_apply_eq_iff_implicitFunction hpn hif₂
  rw [show H (0, w₀) = (0, 0) by rw [hH_zero w₀ hw₀_U₀, hroot] ] at hev_iff
  obtain ⟨A₁, hA₁_nhds, W₁, hW₁_nhds, hAW₁_sub⟩ :=
    mem_nhds_prod_iff.mp (Filter.inter_mem hev_iff (hS_open.mem_nhds h0_S))
  obtain ⟨W, hW_sub, hW_open, hw₀_W⟩ := mem_nhds_iff.mp hW₁_nhds
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hA₁_nhds
  obtain ⟨δ_w, hδ_w_pos, hδ_w_sub⟩ :=
    Metric.mem_nhds_iff.mp (hw_cd.continuousAt.eventually (hw0.symm ▸ hW_open.mem_nhds hw₀_W))
  obtain ⟨δ_b, hδ_b_pos, C₁, hC₁_pos, C₂, hC₂_pos, hbounds⟩ :=
    taylor_bounds_of_contDiffAt_two hw0 hw_cd
  let δ₁ := min (min δ₀ δ_w) δ_b
  refine ⟨W, hW_open, hw₀_W, δ₁, lt_min (lt_min hδ₀_pos hδ_w_pos) hδ_b_pos,
    C₁, hC₁_pos, C₂, hC₂_pos, w, hw0, hw_cd, ?_, ?_, ?_⟩
  · intro s hs
    have hs_δ₀ : |s| < δ₀ := hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hs_δw : |s| < δ_w := hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hws_W : w s ∈ W := hδ_w_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hs_δw)
    have hball_s : s ∈ A₁ := hδ₀_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hs_δ₀)
    have hpair := @hAW₁_sub (s, w s) ⟨hball_s, hW_sub hws_W⟩
    refine ⟨hws_W, ?_⟩
    rw [hΦ_eq_H s (abs_lt.mpr hpair.2.1) (w s) hpair.2.2, hpair.1.mpr rfl]; simp
  · intro s hs v hv hs0
    have hs_δ₀ : |s| < δ₀ := hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hball_s : s ∈ A₁ := hδ₀_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hs_δ₀)
    have hpair := @hAW₁_sub (s, v) ⟨hball_s, hW_sub hv⟩
    rw [hΦ_eq_H s (abs_lt.mpr hpair.2.1) v hpair.2.2, Prod.mk_zero_zero, smul_eq_zero,
      ← Prod.mk_zero_zero]
    simp only [pow_ne_zero m hs0, false_or]; exact hpair.1.trans eq_comm
  · exact fun s hs ↦ hbounds s (hs.trans_le (min_le_right _ _))

end RescaledIFT

/-! ### Real cube root and isotropic planar cubic system -/

section RealCbrtAndIsotropicCubic

/-- Odd real cube root `∛x`, defined via fractional exponent `1 / 3` on `[0, ∞)` and odd reflection
on `(-∞, 0)`. -/
def realCbrt (x : ℝ) : ℝ := if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3))

theorem realCbrt_def (x : ℝ) :
    realCbrt x = if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3)) := by rfl

@[simp, grind =] theorem realCbrt_zero : realCbrt 0 = 0 := by simp [realCbrt]

@[simp, grind =] theorem realCbrt_neg (x : ℝ) : realCbrt (-x) = -realCbrt x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [realCbrt, show 0 ≤ -x by linarith, show ¬ 0 ≤ x by linarith]
  · simp
  · simp [realCbrt, show ¬ 0 ≤ -x by linarith, hx.le]

@[simp, grind =] theorem realCbrt_pow_three (x : ℝ) : (realCbrt x) ^ 3 = x := by
  by_cases hx : 0 ≤ x
  · simp only [realCbrt, hx, ↓reduceIte]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  · have hnx : 0 ≤ -x := by linarith
    simp only [realCbrt, hx, ↓reduceIte]
    rw [(by decide : Odd 3).neg_pow, ← Real.rpow_natCast, ← Real.rpow_mul hnx]; norm_num

@[simp, grind =] theorem pow_three_realCbrt (x : ℝ) : realCbrt (x ^ 3) = x :=
  (Odd.strictMono_pow (by decide : Odd 3)).injective (realCbrt_pow_three (x ^ 3))

/-- The absolute value of `realCbrt x` equals `|x| ^ (1 / 3)` for every `x : ℝ`. -/
theorem abs_realCbrt (x : ℝ) : |realCbrt x| = |x| ^ ((1 : ℝ) / 3) := by
  by_cases hx : 0 ≤ x
  · simp [realCbrt, hx, abs_of_nonneg hx, abs_of_nonneg (Real.rpow_nonneg hx _)]
  · have hnx : 0 < -x := by linarith
    simp [realCbrt, hx, abs_of_neg (not_le.mp hx), abs_of_nonneg (Real.rpow_nonneg hnx.le _)]

@[simp, grind =] theorem realCbrt_eq_zero_iff {x : ℝ} : realCbrt x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by simpa [h] using (realCbrt_pow_three x).symm, fun h ↦ by simp [h]⟩

/-- Leading-order isotropic planar cubic map
`(μ + υ * x * (x ^ 2 + y ^ 2), ν + υ * y * (x ^ 2 + y ^ 2))`. -/
def isotropicCubicMap (μ ν υ : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (μ + υ * w.1 * (w.1 ^ 2 + w.2 ^ 2), ν + υ * w.2 * (w.1 ^ 2 + w.2 ^ 2))

theorem isotropicCubicMap_def (μ ν υ : ℝ) (w : ℝ × ℝ) : isotropicCubicMap μ ν υ w =
    (μ + υ * w.1 * (w.1 ^ 2 + w.2 ^ 2), ν + υ * w.2 * (w.1 ^ 2 + w.2 ^ 2)) := by rfl

@[simp, grind =] theorem isotropicCubicMap_apply (μ ν υ x y : ℝ) : isotropicCubicMap μ ν υ (x, y) =
    (μ + υ * x * (x ^ 2 + y ^ 2), ν + υ * y * (x ^ 2 + y ^ 2)) := by rfl

/-- Analyticity of `isotropicCubicMap μ ν υ` on `ℝ × ℝ`. -/
theorem contDiff_isotropicCubicMap (μ ν υ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (isotropicCubicMap μ ν υ) := by unfold isotropicCubicMap; fun_prop

/-- Explicit root `-∛(1 / (υ * (μ ^ 2 + ν ^ 2))) • (μ, ν)` of `isotropicCubicMap μ ν υ`. -/
def cubicRootThm2 (μ ν υ : ℝ) : ℝ × ℝ :=
  let r := -realCbrt (1 / (υ * (μ ^ 2 + ν ^ 2))); (r * μ, r * ν)

theorem cubicRootThm2_def (μ ν υ : ℝ) : cubicRootThm2 μ ν υ =
    (-realCbrt (1 / (υ * (μ ^ 2 + ν ^ 2))) * μ, -realCbrt (1 / (υ * (μ ^ 2 + ν ^ 2))) * ν) := by rfl

/-- Equivalence between `cubicRootThm2` at `υ = 2 * (1 - δ₂) / δ₂` and
`-∛(δ₂ / (2 * (1 - δ₂) * (μ ^ 2 + ν ^ 2))) • (μ, ν)`. -/
theorem cubicRootThm2_eq_paper_formula (μ ν δ₂ : ℝ) :
    cubicRootThm2 μ ν (2 * (1 - δ₂) / δ₂) =
      -realCbrt (δ₂ / (2 * (1 - δ₂) * (μ ^ 2 + ν ^ 2))) • (μ, ν) := by
  have hfrac : 1 / ((2 * (1 - δ₂) / δ₂) * (μ ^ 2 + ν ^ 2)) =
      δ₂ / (2 * (1 - δ₂) * (μ ^ 2 + ν ^ 2)) := by
    by_cases hδ : δ₂ = 0
    · simp [hδ]
    · by_cases h1 : 1 - δ₂ = 0
      · simp [h1]
      · by_cases hμν : μ ^ 2 + ν ^ 2 = 0
        · simp [hμν]
        · field_simp [hδ, h1, hμν]
  ext <;> simp [cubicRootThm2_def, hfrac]

private theorem sq_sum_pos_of_pair_ne_zero {μ ν : ℝ} (hμν : (μ, ν) ≠ (0, 0)) :
    0 < μ ^ 2 + ν ^ 2 := by
  by_contra hle
  have h0 : μ ^ 2 + ν ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
  exact hμν (Prod.ext (by nlinarith [sq_nonneg μ, sq_nonneg ν])
    (by nlinarith [sq_nonneg μ, sq_nonneg ν]))

/-- When `(μ, ν) ≠ (0, 0)` and `υ ≠ 0`, `cubicRootThm2 μ ν υ` is a zero of `isotropicCubicMap`. -/
theorem isotropicCubicMap_cubicRootThm2 {μ ν υ : ℝ} (hμν : (μ, ν) ≠ (0, 0)) (hυ : υ ≠ 0) :
    isotropicCubicMap μ ν υ (cubicRootThm2 μ ν υ) = (0, 0) := by
  have hS : μ ^ 2 + ν ^ 2 ≠ 0 := (sq_sum_pos_of_pair_ne_zero hμν).ne'
  set c := realCbrt (1 / (υ * (μ ^ 2 + ν ^ 2)))
  have hrel : υ * (μ ^ 2 + ν ^ 2) * c ^ 3 = 1 := by rw [realCbrt_pow_three]; field_simp [hυ, hS]
  ext
  · simp only [isotropicCubicMap_def, cubicRootThm2_def]
    change μ + υ * (-c * μ) * ((-c * μ) ^ 2 + (-c * ν) ^ 2) = 0; linear_combination -μ * hrel
  · simp only [isotropicCubicMap_def, cubicRootThm2_def]
    change ν + υ * (-c * ν) * ((-c * μ) ^ 2 + (-c * ν) ^ 2) = 0; linear_combination -ν * hrel

private theorem hasFDerivAt_cubicTerm (w : ℝ × ℝ) :
    HasFDerivAt (fun v : ℝ × ℝ ↦ (v.1 * (v.1 ^ 2 + v.2 ^ 2), v.2 * (v.1 ^ 2 + v.2 ^ 2)))
      (((3 * w.1 ^ 2 + w.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * w.1 * w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
       ((2 * w.1 * w.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (w.1 ^ 2 + 3 * w.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) w := by
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ; let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h1 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1) fst w := fst.hasFDerivAt
  have h2 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.2) snd w := snd.hasFDerivAt
  have hr2 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1 ^ 2 + v.2 ^ 2)
      ((2 * w.1) • fst + (2 * w.2) • snd) w := by
    convert (h1.pow 2).add (h2.pow 2) using 1; ext <;> simp [fst, snd]
  refine HasFDerivAt.prodMk ?_ ?_
  · convert h1.mul hr2 using 1; ext <;> simp [fst, snd] <;> ring
  · convert h2.mul hr2 using 1; ext <;> simp [fst, snd] <;> ring

/-- When `(μ, ν) ≠ (0, 0)` and `υ ≠ 0`, `fderiv` of `isotropicCubicMap` at `cubicRootThm2` is
invertible. -/
theorem isInvertible_fderiv_isotropicCubicMap_cubicRootThm2 {μ ν υ : ℝ}
    (hμν : (μ, ν) ≠ (0, 0)) (hυ : υ ≠ 0) :
    (fderiv ℝ (isotropicCubicMap μ ν υ) (cubicRootThm2 μ ν υ)).IsInvertible := by
  set w := cubicRootThm2 μ ν υ
  have hS_pos : 0 < μ ^ 2 + ν ^ 2 := sq_sum_pos_of_pair_ne_zero hμν
  have hc_ne : realCbrt (1 / (υ * (μ ^ 2 + ν ^ 2))) ≠ 0 :=
    mt realCbrt_eq_zero_iff.mp (one_div_ne_zero (mul_ne_zero hυ hS_pos.ne'))
  have hw_pos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    simp only [w, cubicRootThm2_def]
    rw [show (-realCbrt (1 / (υ * (μ ^ 2 + ν ^ 2))) * μ) ^ 2 +
        (-realCbrt (1 / (υ * (μ ^ 2 + ν ^ 2))) * ν) ^ 2 =
        (realCbrt (1 / (υ * (μ ^ 2 + ν ^ 2)))) ^ 2 * (μ ^ 2 + ν ^ 2) by ring]
    exact mul_pos (sq_pos_of_ne_zero hc_ne) hS_pos
  have hf : HasFDerivAt (isotropicCubicMap μ ν υ)
      (υ • (((3 * w.1 ^ 2 + w.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * w.1 * w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
       ((2 * w.1 * w.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (w.1 ^ 2 + 3 * w.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) w := by
    convert! (hasFDerivAt_const (μ, ν) w).add ((hasFDerivAt_cubicTerm w).const_smul υ) using 1
    · ext v <;> simp [isotropicCubicMap_def] <;> ring
    · simp
  rw [hf.fderiv]; apply planarCLM_isInvertible_of_det_ne_zero
  simp only [smul_apply, ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
  rw [show υ * (3 * w.1 ^ 2 + w.2 ^ 2) * (υ * (w.1 ^ 2 + 3 * w.2 ^ 2)) -
      υ * (2 * w.1 * w.2) * (υ * (2 * w.1 * w.2)) = 3 * υ ^ 2 * (w.1 ^ 2 + w.2 ^ 2) ^ 2 by ring]
  have hυ2 : 0 < υ ^ 2 := sq_pos_of_ne_zero hυ; positivity

end RealCbrtAndIsotropicCubic

/-! ### Skew-damping and general `2 × 2` planar linear systems -/

section SkewLinearAndCramer

/-- Leading-order skew-symmetric planar affine map `(α * y + μ, -α * x + ν)`. -/
def skewLinearMap (α μ ν : ℝ) (w : ℝ × ℝ) : ℝ × ℝ := (α * w.2 + μ, -α * w.1 + ν)

theorem skewLinearMap_def (α μ ν : ℝ) (w : ℝ × ℝ) :
    skewLinearMap α μ ν w = (α * w.2 + μ, -α * w.1 + ν) := by rfl

@[simp, grind =] theorem skewLinearMap_apply (α μ ν x y : ℝ) :
    skewLinearMap α μ ν (x, y) = (α * y + μ, -α * x + ν) := by rfl

/-- Analyticity of `skewLinearMap α μ ν` on `ℝ × ℝ`. -/
theorem contDiff_skewLinearMap (α μ ν : ℝ) : ContDiff ℝ (⊤ : ℕ∞ω) (skewLinearMap α μ ν) := by
  unfold skewLinearMap; fun_prop

/-- Explicit root `(ν / α, -μ / α)` of `skewLinearMap α μ ν`. -/
def linearRootThm3 (α μ ν : ℝ) : ℝ × ℝ := (ν / α, -μ / α)

theorem linearRootThm3_def (α μ ν : ℝ) : linearRootThm3 α μ ν = (ν / α, -μ / α) := by rfl

/-- When `α ≠ 0`, `linearRootThm3 α μ ν` is a zero of `skewLinearMap α μ ν`. -/
theorem skewLinearMap_linearRootThm3 {α : ℝ} (μ ν : ℝ) (hα : α ≠ 0) :
    skewLinearMap α μ ν (linearRootThm3 α μ ν) = (0, 0) := by
  ext <;> simp [skewLinearMap_def, linearRootThm3_def] <;> field_simp [hα] <;> ring

/-- When `α ≠ 0`, `fderiv ℝ (skewLinearMap α μ ν) w` is invertible for every `w : ℝ × ℝ`. -/
theorem isInvertible_fderiv_skewLinearMap {α : ℝ} (μ ν : ℝ) (w : ℝ × ℝ) (hα : α ≠ 0) :
    (fderiv ℝ (skewLinearMap α μ ν) w).IsInvertible := by
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ; let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf : HasFDerivAt (skewLinearMap α μ ν) ((α • snd).prod ((-α) • fst)) w := by
    convert! (((snd.hasFDerivAt.const_mul α).add_const μ).prodMk
      ((fst.hasFDerivAt.const_mul (-α)).add_const ν)) using 1
  rw [hf.fderiv]; apply planarCLM_isInvertible_of_det_ne_zero
  simp only [ContinuousLinearMap.prod_apply, smul_apply, fst, snd, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one, zero_sub]
  rw [show -(α * (-α)) = α ^ 2 by ring]; exact pow_ne_zero 2 hα

/-- Cramer's rule solver for `a * x + b * y = rhs₁` and `c * x + d * y = rhs₂`. -/
def solvePlanarLinear (a b c d rhs₁ rhs₂ : ℝ) : ℝ × ℝ :=
  ((d * rhs₁ - b * rhs₂) / (a * d - b * c), (a * rhs₂ - c * rhs₁) / (a * d - b * c))

theorem solvePlanarLinear_def (a b c d rhs₁ rhs₂ : ℝ) : solvePlanarLinear a b c d rhs₁ rhs₂ =
    ((d * rhs₁ - b * rhs₂) / (a * d - b * c), (a * rhs₂ - c * rhs₁) / (a * d - b * c)) := by rfl

/-- When `a * d - b * c ≠ 0`, `w` solves the linear system iff `w = solvePlanarLinear ...`. -/
theorem eq_solvePlanarLinear_iff {a b c d : ℝ} (rhs₁ rhs₂ : ℝ) (hdet : a * d - b * c ≠ 0)
    (w : ℝ × ℝ) :
    (a * w.1 + b * w.2 = rhs₁ ∧ c * w.1 + d * w.2 = rhs₂) ↔
      w = solvePlanarLinear a b c d rhs₁ rhs₂ := by
  refine ⟨fun ⟨h1, h2⟩ ↦ Prod.ext ?_ ?_, ?_⟩
  · simp only [solvePlanarLinear_def]; rw [eq_div_iff hdet]; linear_combination d * h1 - b * h2
  · simp only [solvePlanarLinear_def]; rw [eq_div_iff hdet]; linear_combination a * h2 - c * h1
  · rintro rfl; simp only [solvePlanarLinear_def]
    constructor <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet] <;> ring

end SkewLinearAndCramer

/-! ### General planar linear-plus-cubic system -/

section PlanarLinearPlusCubic

/-- Normalized planar linear-plus-cubic map
`(at_ * x + bt * y + x * (x ^ 2 + y ^ 2), ct * x + dt * y + y * (x ^ 2 + y ^ 2))`. -/
def planarCubicMap (at_ bt ct dt : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (at_ * w.1 + bt * w.2 + w.1 * (w.1 ^ 2 + w.2 ^ 2),
   ct * w.1 + dt * w.2 + w.2 * (w.1 ^ 2 + w.2 ^ 2))

theorem planarCubicMap_def (at_ bt ct dt : ℝ) (w : ℝ × ℝ) : planarCubicMap at_ bt ct dt w =
    (at_ * w.1 + bt * w.2 + w.1 * (w.1 ^ 2 + w.2 ^ 2),
     ct * w.1 + dt * w.2 + w.2 * (w.1 ^ 2 + w.2 ^ 2)) := by rfl

@[simp, grind =] theorem planarCubicMap_apply (at_ bt ct dt x y : ℝ) :
    planarCubicMap at_ bt ct dt (x, y) =
      (at_ * x + bt * y + x * (x ^ 2 + y ^ 2), ct * x + dt * y + y * (x ^ 2 + y ^ 2)) := by rfl

/-- At the origin `(0, 0)`, `planarCubicMap` evaluates to `(0, 0)`. -/
theorem planarCubicMap_zero (at_ bt ct dt : ℝ) :
    planarCubicMap at_ bt ct dt (0, 0) = (0, 0) := by simp

@[simp, grind =] theorem planarCubicMap_neg (at_ bt ct dt : ℝ) (w : ℝ × ℝ) :
    planarCubicMap at_ bt ct dt (-w) = -planarCubicMap at_ bt ct dt w := by
  ext <;> simp [planarCubicMap_def] <;> ring

/-- Analyticity of `planarCubicMap at_ bt ct dt` on `ℝ × ℝ`. -/
theorem contDiff_planarCubicMap (at_ bt ct dt : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (planarCubicMap at_ bt ct dt) := by unfold planarCubicMap; fun_prop

/-- Jacobian determinant of `planarCubicMap at_ bt ct dt` at `w : ℝ × ℝ`. -/
def planarCubicJacDet (at_ bt ct dt : ℝ) (w : ℝ × ℝ) : ℝ :=
  (at_ + 3 * w.1 ^ 2 + w.2 ^ 2) * (dt + w.1 ^ 2 + 3 * w.2 ^ 2) -
    (bt + 2 * w.1 * w.2) * (ct + 2 * w.1 * w.2)

theorem planarCubicJacDet_def (at_ bt ct dt : ℝ) (w : ℝ × ℝ) : planarCubicJacDet at_ bt ct dt w =
    (at_ + 3 * w.1 ^ 2 + w.2 ^ 2) * (dt + w.1 ^ 2 + 3 * w.2 ^ 2) -
      (bt + 2 * w.1 * w.2) * (ct + 2 * w.1 * w.2) := by rfl

@[simp, grind =] theorem planarCubicJacDet_zero (at_ bt ct dt : ℝ) :
    planarCubicJacDet at_ bt ct dt (0, 0) = at_ * dt - bt * ct := by simp [planarCubicJacDet_def]

@[simp, grind =] theorem planarCubicJacDet_neg (at_ bt ct dt : ℝ) (w : ℝ × ℝ) :
    planarCubicJacDet at_ bt ct dt (-w) = planarCubicJacDet at_ bt ct dt w := by
  simp only [planarCubicJacDet_def, Prod.fst_neg, Prod.snd_neg]; ring

/-- Explicit Fréchet derivative of `planarCubicMap at_ bt ct dt` at `w : ℝ × ℝ`. -/
theorem hasFDerivAt_planarCubicMap (at_ bt ct dt : ℝ) (w : ℝ × ℝ) :
    HasFDerivAt (planarCubicMap at_ bt ct dt)
      (((at_ + 3 * w.1 ^ 2 + w.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (bt + 2 * w.1 * w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
       ((ct + 2 * w.1 * w.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (dt + w.1 ^ 2 + 3 * w.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) w := by
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ; let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hl := ((fst.hasFDerivAt (x := w)).const_mul at_ |>.add
      ((snd.hasFDerivAt (x := w)).const_mul bt)).prodMk
    ((fst.hasFDerivAt (x := w)).const_mul ct |>.add ((snd.hasFDerivAt (x := w)).const_mul dt))
  convert! hl.add (hasFDerivAt_cubicTerm w) using 1
  refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_ <;> simp [fst, snd] <;> ring

/-- Whenever `planarCubicJacDet at_ bt ct dt w ≠ 0`, `fderiv` of `planarCubicMap` at `w` is
invertible. -/
theorem isInvertible_fderiv_planarCubicMap_of_jacDet_ne_zero {at_ bt ct dt : ℝ} {w : ℝ × ℝ}
    (hjac : planarCubicJacDet at_ bt ct dt w ≠ 0) :
    (fderiv ℝ (planarCubicMap at_ bt ct dt) w).IsInvertible := by
  rw [(hasFDerivAt_planarCubicMap at_ bt ct dt w).fderiv]
  exact planarCLM_isInvertible_of_det_ne_zero _ (by simpa [planarCubicJacDet_def] using hjac)

/-- When `at_ * dt - bt * ct ≠ 0`, `fderiv` of `planarCubicMap` at `(0, 0)` is invertible. -/
theorem isInvertible_fderiv_planarCubicMap_zero {at_ bt ct dt : ℝ} (hdet : at_ * dt - bt * ct ≠ 0) :
    (fderiv ℝ (planarCubicMap at_ bt ct dt) (0, 0)).IsInvertible :=
  isInvertible_fderiv_planarCubicMap_of_jacDet_ne_zero (by simpa using hdet)

/-- **Universal Nondegeneracy Identity (Part 1)**: for any nonzero root `w ≠ (0, 0)` of
`planarCubicMap at_ bt ct dt w = (0, 0)` with `r² = w.1 ^ 2 + w.2 ^ 2`,
`(at_ + r²) * (dt + r²) - bt * ct = 0`. -/
theorem planarCubicMap_radius_quad_eq_zero {at_ bt ct dt : ℝ} {w : ℝ × ℝ} (hw : w ≠ (0, 0))
    (hroot : planarCubicMap at_ bt ct dt w = (0, 0)) :
    (at_ + (w.1 ^ 2 + w.2 ^ 2)) * (dt + (w.1 ^ 2 + w.2 ^ 2)) - bt * ct = 0 := by
  have h1 : (at_ + (w.1 ^ 2 + w.2 ^ 2)) * w.1 + bt * w.2 = 0 := by
    have := congrArg Prod.fst hroot; simp only [planarCubicMap_def] at this; linear_combination this
  have h2 : ct * w.1 + (dt + (w.1 ^ 2 + w.2 ^ 2)) * w.2 = 0 := by
    have := congrArg Prod.snd hroot; simp only [planarCubicMap_def] at this; linear_combination this
  set Δ := (at_ + (w.1 ^ 2 + w.2 ^ 2)) * (dt + (w.1 ^ 2 + w.2 ^ 2)) - bt * ct
  have hx : Δ * w.1 = 0 := by linear_combination (dt + (w.1 ^ 2 + w.2 ^ 2)) * h1 - bt * h2
  have hy : Δ * w.2 = 0 := by linear_combination -ct * h1 + (at_ + (w.1 ^ 2 + w.2 ^ 2)) * h2
  by_cases hw1 : w.1 = 0
  · exact (mul_eq_zero.mp hy).resolve_right fun hw2 ↦ hw (Prod.ext hw1 hw2)
  · exact (mul_eq_zero.mp hx).resolve_right hw1

/-- **Universal Nondegeneracy Identity (Part 2)**: for any nonzero root `w ≠ (0, 0)` of
`planarCubicMap at_ bt ct dt w = (0, 0)` with `r² = w.1 ^ 2 + w.2 ^ 2`, `planarCubicJacDet` equals
`2 * r² * (at_ + dt + 2 * r²)`. -/
theorem planarCubicJacDet_eq_of_root {at_ bt ct dt : ℝ} {w : ℝ × ℝ} (hw : w ≠ (0, 0))
    (hroot : planarCubicMap at_ bt ct dt w = (0, 0)) :
    planarCubicJacDet at_ bt ct dt w =
      2 * (w.1 ^ 2 + w.2 ^ 2) * (at_ + dt + 2 * (w.1 ^ 2 + w.2 ^ 2)) := by
  have h0 := planarCubicMap_radius_quad_eq_zero hw hroot
  have h1 : at_ * w.1 + bt * w.2 + w.1 * (w.1 ^ 2 + w.2 ^ 2) = 0 := congrArg Prod.fst hroot
  have h2 : ct * w.1 + dt * w.2 + w.2 * (w.1 ^ 2 + w.2 ^ 2) = 0 := congrArg Prod.snd hroot
  rw [planarCubicJacDet_def]; linear_combination h0 - 2 * w.1 * h1 - 2 * w.2 * h2

/-! #### Unconditional radial eigenvector root construction -/

private def planarRadiusDir (at_ bt ct dt R : ℝ) : ℝ × ℝ :=
  if 0 < ct then (-(dt + R), ct) else if ct < 0 then (dt + R, -ct)
  else if dt + R ≠ 0 then (-(dt + R), 0) else (-bt, at_ + R)

private def planarRadiusRoot (at_ bt ct dt R : ℝ) : ℝ × ℝ :=
  let dir := planarRadiusDir at_ bt ct dt R
  let scale := Real.sqrt (R / (dir.1 ^ 2 + dir.2 ^ 2)); (scale * dir.1, scale * dir.2)

private theorem pair_ne_neg_self {v : ℝ × ℝ} (hv : v ≠ (0, 0)) : v ≠ -v := fun h ↦
  hv <| Prod.ext (by have := congrArg Prod.fst h; simp at this; linarith)
    (by have := congrArg Prod.snd h; simp at this; linarith)

private theorem planarRadiusDir_props {at_ bt ct dt R : ℝ}
    (hquad : (at_ + R) * (dt + R) - bt * ct = 0) (htr : at_ + dt + 2 * R ≠ 0) :
    let dir := planarRadiusDir at_ bt ct dt R
    0 < dir.1 ^ 2 + dir.2 ^ 2 ∧ (at_ + R) * dir.1 + bt * dir.2 = 0 ∧
      ct * dir.1 + (dt + R) * dir.2 = 0 ∧
      ∀ v : ℝ × ℝ, (at_ + R) * v.1 + bt * v.2 = 0 → ct * v.1 + (dt + R) * v.2 = 0 →
        v.1 * dir.2 - v.2 * dir.1 = 0 := by
  dsimp only [planarRadiusDir]
  have hAD_ne : ¬ (at_ + R = 0 ∧ dt + R = 0) := fun ⟨hA, hD⟩ ↦ htr (by linear_combination hA + hD)
  split_ifs with hct_pos hct_neg hD_ne
  · exact ⟨by positivity, by linear_combination -hquad, by ring, fun v _ h2 ↦ by
      dsimp only; linear_combination h2⟩
  · exact ⟨by nlinarith, by linear_combination hquad, by ring, fun v _ h2 ↦ by
      dsimp only; linear_combination -h2⟩
  · have hct0 : ct = 0 := le_antisymm (not_lt.mp hct_pos) (not_lt.mp hct_neg)
    have hD2 : 0 < (-(dt + R)) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr hD_ne)
    refine ⟨by dsimp only; linarith, by dsimp only; subst hct0; linear_combination -hquad,
      by simp [hct0], fun v _ h2 ↦ ?_⟩; dsimp only; subst hct0; linear_combination h2
  · have hct0 : ct = 0 := le_antisymm (not_lt.mp hct_pos) (not_lt.mp hct_neg)
    have hD0 : dt + R = 0 := not_ne_iff.mp hD_ne
    have hA2 : 0 < (at_ + R) ^ 2 := sq_pos_of_ne_zero fun hA0 ↦ hAD_ne ⟨hA0, hD0⟩
    refine ⟨by dsimp only; nlinarith [sq_nonneg (-bt)], by dsimp only; ring,
      by simp [hct0, hD0], fun v h1 _ ↦ ?_⟩; dsimp only; linear_combination h1

private theorem planarRadiusRoot_props {at_ bt ct dt R : ℝ} (hR : 0 < R)
    (hquad : (at_ + R) * (dt + R) - bt * ct = 0) (htr : at_ + dt + 2 * R ≠ 0) :
    let w := planarRadiusRoot at_ bt ct dt R
    w.1 ^ 2 + w.2 ^ 2 = R ∧ w ≠ (0, 0) ∧ planarCubicMap at_ bt ct dt w = (0, 0) ∧
      planarCubicJacDet at_ bt ct dt w = 2 * R * (at_ + dt + 2 * R) ∧
      ∀ v : ℝ × ℝ, planarCubicMap at_ bt ct dt v = (0, 0) → v.1 ^ 2 + v.2 ^ 2 = R →
        v = w ∨ v = -w := by
  dsimp only; obtain ⟨hdir_pos, hker1, hker2, hcol⟩ := planarRadiusDir_props hquad htr
  set dir := planarRadiusDir at_ bt ct dt R; set S := dir.1 ^ 2 + dir.2 ^ 2
  set s := Real.sqrt (R / S); set w := planarRadiusRoot at_ bt ct dt R
  have hs2 : s ^ 2 = R / S := Real.sq_sqrt (div_nonneg hR.le hdir_pos.le)
  have hnorm : w.1 ^ 2 + w.2 ^ 2 = R := by
    calc w.1 ^ 2 + w.2 ^ 2 = (s * dir.1) ^ 2 + (s * dir.2) ^ 2 := rfl
      _ = s ^ 2 * S := by ring
      _ = R := by rw [hs2]; exact div_mul_cancel₀ R hdir_pos.ne'
  have hw_ne : w ≠ (0, 0) := fun h0 ↦ by
    have hzero : w.1 ^ 2 + w.2 ^ 2 = 0 := by simp [h0]
    linarith
  have hroot : planarCubicMap at_ bt ct dt w = (0, 0) := by
    ext
    · change at_ * w.1 + bt * w.2 + w.1 * (w.1 ^ 2 + w.2 ^ 2) = 0
      rw [hnorm]; change at_ * (s * dir.1) + bt * (s * dir.2) + (s * dir.1) * R = 0
      linear_combination s * hker1
    · change ct * w.1 + dt * w.2 + w.2 * (w.1 ^ 2 + w.2 ^ 2) = 0
      rw [hnorm]; change ct * (s * dir.1) + dt * (s * dir.2) + (s * dir.2) * R = 0
      linear_combination s * hker2
  have hjac : planarCubicJacDet at_ bt ct dt w = 2 * R * (at_ + dt + 2 * R) := by
    rw [planarCubicJacDet_eq_of_root hw_ne hroot, hnorm]
  refine ⟨hnorm, hw_ne, hroot, hjac, fun v hv hvR ↦ ?_⟩
  have hv1 : (at_ + R) * v.1 + bt * v.2 = 0 := by
    have := congrArg Prod.fst hv; simp only [planarCubicMap_def, hvR] at this
    linear_combination this
  have hv2 : ct * v.1 + (dt + R) * v.2 = 0 := by
    have := congrArg Prod.snd hv; simp only [planarCubicMap_def, hvR] at this
    linear_combination this
  have hcross : v.1 * w.2 - v.2 * w.1 = 0 := by
    change v.1 * (s * dir.2) - v.2 * (s * dir.1) = 0; linear_combination s * hcol v hv1 hv2
  have hbf : (v.1 * w.1 + v.2 * w.2) ^ 2 = R ^ 2 := by
    calc (v.1 * w.1 + v.2 * w.2) ^ 2
        = (v.1 ^ 2 + v.2 ^ 2) * (w.1 ^ 2 + w.2 ^ 2) - (v.1 * w.2 - v.2 * w.1) ^ 2 := by ring
      _ = R ^ 2 := by rw [hvR, hnorm, hcross]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hbf with hdot | hdot
  · left
    have hdiff : (v.1 - w.1) ^ 2 + (v.2 - w.2) ^ 2 = 0 := by
      calc (v.1 - w.1) ^ 2 + (v.2 - w.2) ^ 2
          = (v.1 ^ 2 + v.2 ^ 2) + (w.1 ^ 2 + w.2 ^ 2) - 2 * (v.1 * w.1 + v.2 * w.2) := by ring
        _ = 0 := by rw [hvR, hnorm, hdot]; ring
    have hx0 : v.1 - w.1 = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg (v.2 - w.2)]) (sq_nonneg _))
    have hy0 : v.2 - w.2 = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg (v.1 - w.1)]) (sq_nonneg _))
    exact Prod.ext (sub_eq_zero.mp hx0) (sub_eq_zero.mp hy0)
  · right
    have hsum : (v.1 + w.1) ^ 2 + (v.2 + w.2) ^ 2 = 0 := by
      calc (v.1 + w.1) ^ 2 + (v.2 + w.2) ^ 2
          = (v.1 ^ 2 + v.2 ^ 2) + (w.1 ^ 2 + w.2 ^ 2) + 2 * (v.1 * w.1 + v.2 * w.2) := by ring
        _ = 0 := by rw [hvR, hnorm, hdot]; ring
    have hx0 : v.1 + w.1 = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg (v.2 + w.2)]) (sq_nonneg _))
    have hy0 : v.2 + w.2 = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg (v.1 + w.1)]) (sq_nonneg _))
    exact Prod.ext (eq_neg_of_add_eq_zero_left hx0) (eq_neg_of_add_eq_zero_left hy0)

/-! #### Unconditional saddle root theorem (`at_ * dt - bt * ct < 0`) -/

/-- When `at_ * dt - bt * ct < 0`, `(at_ + dt) ^ 2 < (at_ - dt) ^ 2 + 4 * bt * ct`. -/
theorem planarCubicDisc_gt_sq_trace_of_det_neg {at_ bt ct dt : ℝ} (hdet : at_ * dt - bt * ct < 0) :
    (at_ + dt) ^ 2 < (at_ - dt) ^ 2 + 4 * bt * ct := by
  have hid : (at_ - dt) ^ 2 + 4 * bt * ct = (at_ + dt) ^ 2 - 4 * (at_ * dt - bt * ct) := by ring
  linarith

/-- Explicit positive-branch nonzero root of `planarCubicMap at_ bt ct dt` in the saddle regime
`at_ * dt - bt * ct < 0`, constructed unconditionally without assuming `bt ≠ 0` or `ct ≠ 0`. -/
def saddleCubicRoot (at_ bt ct dt : ℝ) : ℝ × ℝ :=
  planarRadiusRoot at_ bt ct dt ((-(at_ + dt) + Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct)) / 2)

private theorem saddle_radius_props {at_ bt ct dt : ℝ} (hdet : at_ * dt - bt * ct < 0) :
    let disc := (at_ - dt) ^ 2 + 4 * bt * ct; let R := (-(at_ + dt) + Real.sqrt disc) / 2
    0 < disc ∧ 0 < R ∧ (at_ + R) * (dt + R) - bt * ct = 0 ∧ at_ + dt + 2 * R = Real.sqrt disc := by
  dsimp only; have hgt := planarCubicDisc_gt_sq_trace_of_det_neg hdet
  have hdisc_pos : 0 < (at_ - dt) ^ 2 + 4 * bt * ct := lt_of_le_of_lt (sq_nonneg _) hgt
  have hsqrt_gt : |at_ + dt| < Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
  have hR_pos : 0 < (-(at_ + dt) + Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct)) / 2 := by
    linarith [le_abs_self (at_ + dt)]
  have hsq : (Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct)) ^ 2 = (at_ - dt) ^ 2 + 4 * bt * ct :=
    Real.sq_sqrt hdisc_pos.le
  exact ⟨hdisc_pos, hR_pos, by linear_combination (1 / 4) * hsq, by ring⟩

/-- **Unconditional Saddle Root Theorem**: when `at_ * dt - bt * ct < 0` (without assuming
`bt ≠ 0` or `ct ≠ 0`), `wp := saddleCubicRoot at_ bt ct dt` and `wm := -wp` are distinct nonzero
roots of `planarCubicMap at_ bt ct dt` with strictly positive Jacobian determinant and invertible
Fréchet derivative, and every root of `planarCubicMap at_ bt ct dt` is `(0, 0)`, `wp`, or `wm`. -/
theorem saddleCubicRoot_spec {at_ bt ct dt : ℝ} (hdet : at_ * dt - bt * ct < 0) :
    let wp := saddleCubicRoot at_ bt ct dt; let wm := -wp
    wp ≠ (0, 0) ∧ wm ≠ (0, 0) ∧ wp ≠ wm ∧
      planarCubicMap at_ bt ct dt wp = (0, 0) ∧ planarCubicMap at_ bt ct dt wm = (0, 0) ∧
      0 < planarCubicJacDet at_ bt ct dt wp ∧ 0 < planarCubicJacDet at_ bt ct dt wm ∧
      (fderiv ℝ (planarCubicMap at_ bt ct dt) wp).IsInvertible ∧
      (fderiv ℝ (planarCubicMap at_ bt ct dt) wm).IsInvertible ∧
      ∀ w : ℝ × ℝ, planarCubicMap at_ bt ct dt w = (0, 0) ↔ w = (0, 0) ∨ w = wp ∨ w = wm := by
  dsimp only; obtain ⟨hdisc, hR, hquad, htr⟩ := saddle_radius_props hdet
  have hs : 0 < Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct) := Real.sqrt_pos.mpr hdisc
  obtain ⟨_, hwp_ne, hwp_root, hwp_jac, hexh⟩ :=
    planarRadiusRoot_props hR hquad (by rw [htr]; exact hs.ne')
  have hwp_def : saddleCubicRoot at_ bt ct dt =
      planarRadiusRoot at_ bt ct dt
        ((-(at_ + dt) + Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct)) / 2) := rfl
  have hwm_root : planarCubicMap at_ bt ct dt (-saddleCubicRoot at_ bt ct dt) = (0, 0) := by
    rw [planarCubicMap_neg, hwp_def, hwp_root]; simp
  have hjac_pos : 0 < planarCubicJacDet at_ bt ct dt (saddleCubicRoot at_ bt ct dt) := by
    rw [hwp_def, hwp_jac, htr]; positivity
  have hjac_m_pos : 0 < planarCubicJacDet at_ bt ct dt (-saddleCubicRoot at_ bt ct dt) := by
    rw [planarCubicJacDet_neg]; exact hjac_pos
  refine ⟨hwp_ne, neg_ne_zero.mpr hwp_ne, pair_ne_neg_self hwp_ne, hwp_root, hwm_root, hjac_pos,
    hjac_m_pos, isInvertible_fderiv_planarCubicMap_of_jacDet_ne_zero hjac_pos.ne',
    isInvertible_fderiv_planarCubicMap_of_jacDet_ne_zero hjac_m_pos.ne',
    fun w ↦ ⟨fun hroot ↦ ?_, ?_⟩⟩
  · by_cases hw0 : w = (0, 0)
    · exact Or.inl hw0
    · right; set disc := (at_ - dt) ^ 2 + 4 * bt * ct
      let Rp := (-(at_ + dt) + Real.sqrt disc) / 2; let Rm := (-(at_ + dt) - Real.sqrt disc) / 2
      have hsq : (Real.sqrt disc) ^ 2 = disc := Real.sq_sqrt hdisc.le
      have hrad_quad := planarCubicMap_radius_quad_eq_zero hw0 hroot
      let r2 := w.1 ^ 2 + w.2 ^ 2
      have hfac : (r2 - Rp) * (r2 - Rm) = 0 := by linear_combination hrad_quad - (1 / 4) * hsq
      rcases mul_eq_zero.mp hfac with hr_plus | hr_minus
      · exact hexh w hroot (sub_eq_zero.mp hr_plus)
      · exfalso; have hr2_pos : 0 < r2 := sq_sum_pos_of_pair_ne_zero hw0
        have hsqrt_gt : |at_ + dt| < Real.sqrt disc := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (planarCubicDisc_gt_sq_trace_of_det_neg hdet)
        have hRm_neg : Rm < 0 := by dsimp only [Rm]; linarith [neg_abs_le (at_ + dt)]
        linarith [sub_eq_zero.mp hr_minus]
  · rintro (rfl | rfl | rfl)
    · exact planarCubicMap_zero at_ bt ct dt
    · exact hwp_root
    · exact hwm_root

/-- Nonvanishing of `saddleCubicRoot` when `at_ * dt - bt * ct < 0`. -/
theorem saddleCubicRoot_ne_zero {at_ bt ct dt : ℝ} (hdet : at_ * dt - bt * ct < 0) :
    saddleCubicRoot at_ bt ct dt ≠ (0, 0) := (saddleCubicRoot_spec hdet).1

/-- Nonvanishing of `-saddleCubicRoot` when `at_ * dt - bt * ct < 0`. -/
theorem neg_saddleCubicRoot_ne_zero {at_ bt ct dt : ℝ} (hdet : at_ * dt - bt * ct < 0) :
    -saddleCubicRoot at_ bt ct dt ≠ (0, 0) := (saddleCubicRoot_spec hdet).2.1

/-- Distinctness of `saddleCubicRoot` and `-saddleCubicRoot` when `at_ * dt - bt * ct < 0`. -/
theorem saddleCubicRoot_ne_neg {at_ bt ct dt : ℝ} (hdet : at_ * dt - bt * ct < 0) :
    saddleCubicRoot at_ bt ct dt ≠ -saddleCubicRoot at_ bt ct dt :=
  (saddleCubicRoot_spec hdet).2.2.1

/-- Root property of `saddleCubicRoot` when `at_ * dt - bt * ct < 0`. -/
theorem planarCubicMap_saddleCubicRoot {at_ bt ct dt : ℝ} (hdet : at_ * dt - bt * ct < 0) :
    planarCubicMap at_ bt ct dt (saddleCubicRoot at_ bt ct dt) = (0, 0) :=
  (saddleCubicRoot_spec hdet).2.2.2.1

/-- Root property of `-saddleCubicRoot` when `at_ * dt - bt * ct < 0`. -/
theorem planarCubicMap_neg_saddleCubicRoot {at_ bt ct dt : ℝ} (hdet : at_ * dt - bt * ct < 0) :
    planarCubicMap at_ bt ct dt (-saddleCubicRoot at_ bt ct dt) = (0, 0) :=
  (saddleCubicRoot_spec hdet).2.2.2.2.1

/-- Positivity of `planarCubicJacDet` at `saddleCubicRoot` when `at_ * dt - bt * ct < 0`. -/
theorem planarCubicJacDet_saddleCubicRoot_pos {at_ bt ct dt : ℝ} (hdet : at_ * dt - bt * ct < 0) :
    0 < planarCubicJacDet at_ bt ct dt (saddleCubicRoot at_ bt ct dt) :=
  (saddleCubicRoot_spec hdet).2.2.2.2.2.1

/-- Positivity of `planarCubicJacDet` at `-saddleCubicRoot` when `at_ * dt - bt * ct < 0`. -/
theorem planarCubicJacDet_neg_saddleCubicRoot_pos {at_ bt ct dt : ℝ}
    (hdet : at_ * dt - bt * ct < 0) :
    0 < planarCubicJacDet at_ bt ct dt (-saddleCubicRoot at_ bt ct dt) :=
  (saddleCubicRoot_spec hdet).2.2.2.2.2.2.1

/-- Jacobian invertibility at `saddleCubicRoot` when `at_ * dt - bt * ct < 0`. -/
theorem isInvertible_fderiv_planarCubicMap_saddleCubicRoot {at_ bt ct dt : ℝ}
    (hdet : at_ * dt - bt * ct < 0) :
    (fderiv ℝ (planarCubicMap at_ bt ct dt) (saddleCubicRoot at_ bt ct dt)).IsInvertible :=
  (saddleCubicRoot_spec hdet).2.2.2.2.2.2.2.1

/-- Jacobian invertibility at `-saddleCubicRoot` when `at_ * dt - bt * ct < 0`. -/
theorem isInvertible_fderiv_planarCubicMap_neg_saddleCubicRoot {at_ bt ct dt : ℝ}
    (hdet : at_ * dt - bt * ct < 0) :
    (fderiv ℝ (planarCubicMap at_ bt ct dt) (-saddleCubicRoot at_ bt ct dt)).IsInvertible :=
  (saddleCubicRoot_spec hdet).2.2.2.2.2.2.2.2.1

/-- **Exhaustive Saddle Root Classification**: when `at_ * dt - bt * ct < 0`, the zeros of
`planarCubicMap at_ bt ct dt` are `(0, 0)`, `saddleCubicRoot`, and `-saddleCubicRoot`. -/
theorem planarCubicMap_eq_zero_iff_of_det_neg {at_ bt ct dt : ℝ} (hdet : at_ * dt - bt * ct < 0)
    (w : ℝ × ℝ) : planarCubicMap at_ bt ct dt w = (0, 0) ↔
      w = (0, 0) ∨ w = saddleCubicRoot at_ bt ct dt ∨ w = -saddleCubicRoot at_ bt ct dt :=
  (saddleCubicRoot_spec hdet).2.2.2.2.2.2.2.2.2 w

/-! #### Unconditional four-root / zero-root dichotomy (`0 < at_ * dt - bt * ct`) -/

/-- First nonzero root (smaller positive radial branch) in the four-root regime. -/
def fourCubicRoot1 (at_ bt ct dt : ℝ) : ℝ × ℝ :=
  planarRadiusRoot at_ bt ct dt ((-(at_ + dt) - Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct)) / 2)

/-- Second nonzero root `-fourCubicRoot1` in the four-root regime. -/
def fourCubicRoot2 (at_ bt ct dt : ℝ) : ℝ × ℝ := -fourCubicRoot1 at_ bt ct dt

/-- Third nonzero root (larger positive radial branch) in the four-root regime. -/
def fourCubicRoot3 (at_ bt ct dt : ℝ) : ℝ × ℝ :=
  planarRadiusRoot at_ bt ct dt ((-(at_ + dt) + Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct)) / 2)

/-- Fourth nonzero root `-fourCubicRoot3` in the four-root regime. -/
def fourCubicRoot4 (at_ bt ct dt : ℝ) : ℝ × ℝ := -fourCubicRoot3 at_ bt ct dt

theorem fourCubicRoot2_def (at_ bt ct dt : ℝ) :
    fourCubicRoot2 at_ bt ct dt = -fourCubicRoot1 at_ bt ct dt := by rfl

theorem fourCubicRoot4_def (at_ bt ct dt : ℝ) :
    fourCubicRoot4 at_ bt ct dt = -fourCubicRoot3 at_ bt ct dt := by rfl

private theorem four_radius_bounds {at_ bt ct dt : ℝ} (hdet : 0 < at_ * dt - bt * ct)
    (hdisc : 0 < (at_ - dt) ^ 2 + 4 * bt * ct) (htrace : at_ + dt < 0) :
    0 < (-(at_ + dt) - Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct)) / 2 ∧
      0 < (-(at_ + dt) + Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct)) / 2 := by
  set disc := (at_ - dt) ^ 2 + 4 * bt * ct
  have hdisc_lt : disc < (at_ + dt) ^ 2 := by
    have hid : disc = (at_ + dt) ^ 2 - 4 * (at_ * dt - bt * ct) := by ring
    linarith
  have hsqrt_lt : Real.sqrt disc < -(at_ + dt) := by
    have hlt_abs : Real.sqrt disc < |at_ + dt| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt hdisc.le hdisc_lt
    rwa [abs_of_neg htrace] at hlt_abs
  exact ⟨by linarith, by linarith [Real.sqrt_pos.mpr hdisc]⟩

/-- **Unconditional Four-Root Theorem**: when `0 < at_ * dt - bt * ct`,
`0 < (at_ - dt) ^ 2 + 4 * bt * ct`, and `at_ + dt < 0` (without assuming `bt ≠ 0` or `ct ≠ 0`),
`fourCubicRoot1` through `fourCubicRoot4` are four pairwise distinct nonzero roots of
`planarCubicMap at_ bt ct dt`, all four have nonzero Jacobian determinant and invertible Fréchet
derivative, and every nonzero root is one of these four. -/
theorem fourCubicRoots_spec {at_ bt ct dt : ℝ} (hdet : 0 < at_ * dt - bt * ct)
    (hdisc : 0 < (at_ - dt) ^ 2 + 4 * bt * ct) (htrace : at_ + dt < 0) :
    let w₁ := fourCubicRoot1 at_ bt ct dt; let w₂ := fourCubicRoot2 at_ bt ct dt
    let w₃ := fourCubicRoot3 at_ bt ct dt; let w₄ := fourCubicRoot4 at_ bt ct dt
    w₂ = -w₁ ∧ w₄ = -w₃ ∧ w₁ ≠ (0, 0) ∧ w₂ ≠ (0, 0) ∧ w₃ ≠ (0, 0) ∧ w₄ ≠ (0, 0) ∧
      w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
      planarCubicMap at_ bt ct dt w₁ = (0, 0) ∧ planarCubicMap at_ bt ct dt w₂ = (0, 0) ∧
      planarCubicMap at_ bt ct dt w₃ = (0, 0) ∧ planarCubicMap at_ bt ct dt w₄ = (0, 0) ∧
      planarCubicJacDet at_ bt ct dt w₁ ≠ 0 ∧ planarCubicJacDet at_ bt ct dt w₂ ≠ 0 ∧
      planarCubicJacDet at_ bt ct dt w₃ ≠ 0 ∧ planarCubicJacDet at_ bt ct dt w₄ ≠ 0 ∧
      (fderiv ℝ (planarCubicMap at_ bt ct dt) w₁).IsInvertible ∧
      (fderiv ℝ (planarCubicMap at_ bt ct dt) w₂).IsInvertible ∧
      (fderiv ℝ (planarCubicMap at_ bt ct dt) w₃).IsInvertible ∧
      (fderiv ℝ (planarCubicMap at_ bt ct dt) w₄).IsInvertible ∧
      ∀ v : ℝ × ℝ, planarCubicMap at_ bt ct dt v = (0, 0) ↔
        v = (0, 0) ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ := by
  dsimp only; obtain ⟨hRm_pos, hRp_pos⟩ := four_radius_bounds hdet hdisc htrace
  set disc := (at_ - dt) ^ 2 + 4 * bt * ct
  have hsqrt_pos : 0 < Real.sqrt disc := Real.sqrt_pos.mpr hdisc
  let Rm := (-(at_ + dt) - Real.sqrt disc) / 2; let Rp := (-(at_ + dt) + Real.sqrt disc) / 2
  have hR_ne : Rm ≠ Rp := by dsimp only [Rm, Rp]; linarith
  have hsq : (Real.sqrt disc) ^ 2 = disc := Real.sq_sqrt hdisc.le
  have hquad_m : (at_ + Rm) * (dt + Rm) - bt * ct = 0 := by linear_combination (1 / 4) * hsq
  have hquad_p : (at_ + Rp) * (dt + Rp) - bt * ct = 0 := by linear_combination (1 / 4) * hsq
  have htr_m : at_ + dt + 2 * Rm = -Real.sqrt disc := by ring
  have htr_p : at_ + dt + 2 * Rp = Real.sqrt disc := by ring
  obtain ⟨hw1_norm, hw1_ne, hr1, hjac1_eq, hexh1⟩ :=
    planarRadiusRoot_props hRm_pos hquad_m (by rw [htr_m]; exact neg_ne_zero.mpr hsqrt_pos.ne')
  obtain ⟨hw3_norm, hw3_ne, hr3, hjac3_eq, hexh3⟩ :=
    planarRadiusRoot_props hRp_pos hquad_p (by rw [htr_p]; exact hsqrt_pos.ne')
  set w₁ := fourCubicRoot1 at_ bt ct dt; set w₂ := fourCubicRoot2 at_ bt ct dt
  set w₃ := fourCubicRoot3 at_ bt ct dt; set w₄ := fourCubicRoot4 at_ bt ct dt
  have hw1_def : w₁ = planarRadiusRoot at_ bt ct dt Rm := rfl
  have hw3_def : w₃ = planarRadiusRoot at_ bt ct dt Rp := rfl
  have hw2_eq : w₂ = -w₁ := rfl; have hw4_eq : w₄ = -w₃ := rfl
  have hw1_n : w₁.1 ^ 2 + w₁.2 ^ 2 = Rm := hw1_norm
  have hw3_n : w₃.1 ^ 2 + w₃.2 ^ 2 = Rp := hw3_norm
  have hw2_norm : w₂.1 ^ 2 + w₂.2 ^ 2 = Rm := by rw [hw2_eq]; simpa [sq] using hw1_n
  have hw4_norm : w₄.1 ^ 2 + w₄.2 ^ 2 = Rp := by rw [hw4_eq]; simpa [sq] using hw3_n
  have hr2 : planarCubicMap at_ bt ct dt w₂ = (0, 0) := by
    rw [hw2_eq, planarCubicMap_neg, hw1_def, hr1]; simp
  have hr4 : planarCubicMap at_ bt ct dt w₄ = (0, 0) := by
    rw [hw4_eq, planarCubicMap_neg, hw3_def, hr3]; simp
  have hjac1 : planarCubicJacDet at_ bt ct dt w₁ ≠ 0 := by
    rw [hw1_def, hjac1_eq, htr_m]; nlinarith
  have hjac2 : planarCubicJacDet at_ bt ct dt w₂ ≠ 0 := by
    rw [hw2_eq, planarCubicJacDet_neg]; exact hjac1
  have hjac3 : planarCubicJacDet at_ bt ct dt w₃ ≠ 0 := by
    rw [hw3_def, hjac3_eq, htr_p]; positivity
  have hjac4 : planarCubicJacDet at_ bt ct dt w₄ ≠ 0 := by
    rw [hw4_eq, planarCubicJacDet_neg]; exact hjac3
  refine ⟨hw2_eq, hw4_eq, hw1_ne, neg_ne_zero.mpr hw1_ne, hw3_ne, neg_ne_zero.mpr hw3_ne,
    pair_ne_neg_self hw1_ne, fun h ↦ hR_ne (by rw [← hw1_n, h, hw3_n]),
    fun h ↦ hR_ne (by rw [← hw1_n, h, hw4_norm]), fun h ↦ hR_ne (by rw [← hw2_norm, h, hw3_n]),
    fun h ↦ hR_ne (by rw [← hw2_norm, h, hw4_norm]), pair_ne_neg_self hw3_ne,
    hr1, hr2, hr3, hr4, hjac1, hjac2, hjac3, hjac4,
    isInvertible_fderiv_planarCubicMap_of_jacDet_ne_zero hjac1,
    isInvertible_fderiv_planarCubicMap_of_jacDet_ne_zero hjac2,
    isInvertible_fderiv_planarCubicMap_of_jacDet_ne_zero hjac3,
    isInvertible_fderiv_planarCubicMap_of_jacDet_ne_zero hjac4, fun v ↦ ⟨fun hv ↦ ?_, ?_⟩⟩
  · by_cases hv0 : v = (0, 0)
    · exact Or.inl hv0
    · right; have hrad := planarCubicMap_radius_quad_eq_zero hv0 hv
      let r2 := v.1 ^ 2 + v.2 ^ 2
      have hfac : (r2 - Rm) * (r2 - Rp) = 0 := by linear_combination hrad - (1 / 4) * hsq
      rcases mul_eq_zero.mp hfac with hr_m | hr_p
      · rcases hexh1 v hv (sub_eq_zero.mp hr_m) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases hexh3 v hv (sub_eq_zero.mp hr_p) with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact planarCubicMap_zero at_ bt ct dt
    · exact hr1
    · exact hr2
    · exact hr3
    · exact hr4

/-- **Zero-Root Dichotomy**: when `0 < at_ * dt - bt * ct` and `0 ≤ at_ + dt`, `(0, 0)` is the
unique zero of `planarCubicMap at_ bt ct dt` in `ℝ × ℝ`. -/
theorem planarCubicMap_eq_zero_iff_of_det_pos_trace_nonneg {at_ bt ct dt : ℝ}
    (hdet : 0 < at_ * dt - bt * ct) (htrace : 0 ≤ at_ + dt) (w : ℝ × ℝ) :
    planarCubicMap at_ bt ct dt w = (0, 0) ↔ w = (0, 0) := by
  refine ⟨fun hroot ↦ ?_, fun hw ↦ by simp [hw]⟩; by_contra hw0
  have hquad := planarCubicMap_radius_quad_eq_zero hw0 hroot
  have hr2 : 0 < w.1 ^ 2 + w.2 ^ 2 := sq_sum_pos_of_pair_ne_zero hw0
  have hexpand : (at_ + (w.1 ^ 2 + w.2 ^ 2)) * (dt + (w.1 ^ 2 + w.2 ^ 2)) - bt * ct =
      (w.1 ^ 2 + w.2 ^ 2) ^ 2 + (at_ + dt) * (w.1 ^ 2 + w.2 ^ 2) + (at_ * dt - bt * ct) := by ring
  nlinarith

/-! #### Explicit slope formulas, coordinate-axis roots, and `\eqref{det2}` polynomial repair -/

/-- Biquadratic expansion of `planarCubicJacDet at_ bt ct dt` along `(q * y, y)`. -/
theorem planarCubicJacDet_slope_eq (at_ bt ct dt q y : ℝ) :
    planarCubicJacDet at_ bt ct dt (q * y, y) = -bt * ct + at_ * dt +
      (3 * at_ + dt + q * (-2 * (bt + ct) + (at_ + 3 * dt) * q)) * y ^ 2 +
      3 * (1 + q ^ 2) ^ 2 * y ^ 4 := by rw [planarCubicJacDet_def]; ring

/-- Plus-branch slope `q₁ = ((at_ - dt) + √((at_ - dt) ^ 2 + 4 * bt * ct)) / (2 * ct)`. -/
def remarkTwoQ1 (at_ bt ct dt : ℝ) : ℝ :=
  ((at_ - dt) + Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct)) / (2 * ct)

/-- Minus-branch slope `q₂ = ((at_ - dt) - √((at_ - dt) ^ 2 + 4 * bt * ct)) / (2 * ct)`. -/
def remarkTwoQ2 (at_ bt ct dt : ℝ) : ℝ :=
  ((at_ - dt) - Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct)) / (2 * ct)

/-- Positive `y`-amplitude `y₁(q) = √(-(ct * q + dt) / (1 + q ^ 2))`. -/
def remarkTwoY1 (ct dt q : ℝ) : ℝ := Real.sqrt (-(ct * q + dt) / (1 + q ^ 2))

/-- Negative `y`-amplitude `y₂(q) = -√(-(ct * q + dt) / (1 + q ^ 2))`. -/
def remarkTwoY2 (ct dt q : ℝ) : ℝ := -Real.sqrt (-(ct * q + dt) / (1 + q ^ 2))

theorem remarkTwoQ1_def (at_ bt ct dt : ℝ) : remarkTwoQ1 at_ bt ct dt =
    ((at_ - dt) + Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct)) / (2 * ct) := by rfl

theorem remarkTwoQ2_def (at_ bt ct dt : ℝ) : remarkTwoQ2 at_ bt ct dt =
    ((at_ - dt) - Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct)) / (2 * ct) := by rfl

theorem remarkTwoY1_def (ct dt q : ℝ) :
    remarkTwoY1 ct dt q = Real.sqrt (-(ct * q + dt) / (1 + q ^ 2)) := by rfl

theorem remarkTwoY2_def (ct dt q : ℝ) :
    remarkTwoY2 ct dt q = -Real.sqrt (-(ct * q + dt) / (1 + q ^ 2)) := by rfl

private theorem planarRadiusRoot_eq_slope (at_ bt : ℝ) {ct dt R q : ℝ} (hR : 0 < R)
    (hct : ct ≠ 0) (hq : q = -(dt + R) / ct) :
    planarRadiusRoot at_ bt ct dt R = (q * remarkTwoY1 ct dt q, remarkTwoY1 ct dt q) := by
  have h1q2 : 0 < 1 + q ^ 2 := by positivity
  have hy1_eq : remarkTwoY1 ct dt q = Real.sqrt (R / (1 + q ^ 2)) := by
    rw [remarkTwoY1_def, show -(ct * q + dt) = R by rw [hq]; field_simp [hct]; ring]
  unfold planarRadiusRoot planarRadiusDir
  rcases lt_or_gt_of_ne hct with hct_neg | hct_pos
  · simp only [not_lt.mpr hct_neg.le, ↓reduceIte, hct_neg]
    have hD_eq : dt + R = -ct * q := by rw [hq]; field_simp [hct]
    have hscale : Real.sqrt (R / ((dt + R) ^ 2 + (-ct) ^ 2)) = remarkTwoY1 ct dt q / (-ct) := by
      rw [show (dt + R) ^ 2 + (-ct) ^ 2 = (-ct) ^ 2 * (1 + q ^ 2) by rw [hD_eq]; ring,
        hy1_eq, div_mul_eq_div_div_swap, Real.sqrt_div (div_nonneg hR.le h1q2.le),
        Real.sqrt_sq (by linarith : 0 ≤ -ct)]
    have hnc : -ct ≠ 0 := by linarith
    ext <;> dsimp only <;> rw [hscale]
    · rw [hD_eq]; field_simp [hnc]
    · field_simp [hnc]
  · simp only [hct_pos, ↓reduceIte]
    have hD_eq : -(dt + R) = ct * q := by rw [hq]; field_simp [hct]
    have hscale : Real.sqrt (R / ((-(dt + R)) ^ 2 + ct ^ 2)) = remarkTwoY1 ct dt q / ct := by
      rw [show (-(dt + R)) ^ 2 + ct ^ 2 = ct ^ 2 * (1 + q ^ 2) by rw [hD_eq]; ring,
        hy1_eq, div_mul_eq_div_div_swap, Real.sqrt_div (div_nonneg hR.le h1q2.le),
        Real.sqrt_sq hct_pos.le]
    ext <;> dsimp only <;> rw [hscale]
    · rw [hD_eq]; field_simp [hct]
    · field_simp [hct]

/-- When `ct ≠ 0` and `at_ * dt - bt * ct < 0`, `saddleCubicRoot` and `-saddleCubicRoot` coincide
with `(q₂ * y₁(q₂), y₁(q₂))` and `(q₂ * y₂(q₂), y₂(q₂))`. -/
theorem saddleCubicRoot_eq_remarkTwo {at_ bt ct dt : ℝ} (hdet : at_ * dt - bt * ct < 0)
    (hct : ct ≠ 0) :
    let q₂ := remarkTwoQ2 at_ bt ct dt
    saddleCubicRoot at_ bt ct dt = (q₂ * remarkTwoY1 ct dt q₂, remarkTwoY1 ct dt q₂) ∧
      -saddleCubicRoot at_ bt ct dt = (q₂ * remarkTwoY2 ct dt q₂, remarkTwoY2 ct dt q₂) := by
  dsimp only; obtain ⟨_, hR, _, _⟩ := saddle_radius_props hdet
  have hq2 : remarkTwoQ2 at_ bt ct dt =
      -(dt + (-(at_ + dt) + Real.sqrt ((at_ - dt) ^ 2 + 4 * bt * ct)) / 2) / ct := by
    rw [remarkTwoQ2_def]; field_simp [hct]; ring
  have h1 : saddleCubicRoot at_ bt ct dt = _ := planarRadiusRoot_eq_slope at_ bt hR hct hq2
  refine ⟨h1, ?_⟩; rw [h1, remarkTwoY2_def, ← remarkTwoY1_def]; ext <;> simp

/-- When `ct ≠ 0`, `0 < at_ * dt - bt * ct`, `0 < (at_ - dt) ^ 2 + 4 * bt * ct`, and
`at_ + dt < 0`, `fourCubicRoot1` through `fourCubicRoot4` coincide with `(qᵢ * yⱼ(qᵢ), yⱼ(qᵢ))`. -/
theorem fourCubicRoots_eq_remarkTwo {at_ bt ct dt : ℝ} (hdet : 0 < at_ * dt - bt * ct)
    (hdisc : 0 < (at_ - dt) ^ 2 + 4 * bt * ct) (htrace : at_ + dt < 0) (hct : ct ≠ 0) :
    let q₁ := remarkTwoQ1 at_ bt ct dt; let q₂ := remarkTwoQ2 at_ bt ct dt
    fourCubicRoot1 at_ bt ct dt = (q₁ * remarkTwoY1 ct dt q₁, remarkTwoY1 ct dt q₁) ∧
      fourCubicRoot2 at_ bt ct dt = (q₁ * remarkTwoY2 ct dt q₁, remarkTwoY2 ct dt q₁) ∧
      fourCubicRoot3 at_ bt ct dt = (q₂ * remarkTwoY1 ct dt q₂, remarkTwoY1 ct dt q₂) ∧
      fourCubicRoot4 at_ bt ct dt = (q₂ * remarkTwoY2 ct dt q₂, remarkTwoY2 ct dt q₂) := by
  dsimp only; obtain ⟨hRm, hRp⟩ := four_radius_bounds hdet hdisc htrace
  set disc := (at_ - dt) ^ 2 + 4 * bt * ct
  have hq1 : remarkTwoQ1 at_ bt ct dt = -(dt + (-(at_ + dt) - Real.sqrt disc) / 2) / ct := by
    rw [remarkTwoQ1_def]; field_simp [hct]; ring
  have hq2 : remarkTwoQ2 at_ bt ct dt = -(dt + (-(at_ + dt) + Real.sqrt disc) / 2) / ct := by
    rw [remarkTwoQ2_def]; field_simp [hct]; ring
  have h1 : fourCubicRoot1 at_ bt ct dt = _ := planarRadiusRoot_eq_slope at_ bt hRm hct hq1
  have h3 : fourCubicRoot3 at_ bt ct dt = _ := planarRadiusRoot_eq_slope at_ bt hRp hct hq2
  refine ⟨h1, ?_, h3, ?_⟩
  · rw [fourCubicRoot2_def, h1, remarkTwoY2_def, ← remarkTwoY1_def]; ext <;> simp
  · rw [fourCubicRoot4_def, h3, remarkTwoY2_def, ← remarkTwoY1_def]; ext <;> simp

/-- Coordinate-axis root `(√(-at_), 0)` of `planarCubicMap at_ bt 0 dt` when `at_ < 0`. -/
theorem planarCubicMap_axis_x_root {at_ bt dt : ℝ} (hat : at_ < 0) :
    Real.sqrt (-at_) ≠ 0 ∧ planarCubicMap at_ bt 0 dt (Real.sqrt (-at_), 0) = (0, 0) := by
  have hpos : 0 < -at_ := by linarith
  refine ⟨(Real.sqrt_pos.mpr hpos).ne', Prod.ext ?_ (by simp [planarCubicMap_apply])⟩
  simp only [planarCubicMap_apply, mul_zero, add_zero, zero_pow two_ne_zero]
  linear_combination Real.sqrt (-at_) * (Real.sq_sqrt hpos.le)

/-- Coordinate-axis root `(0, √(-dt))` of `planarCubicMap at_ 0 ct dt` when `dt < 0`. -/
theorem planarCubicMap_axis_y_root {at_ ct dt : ℝ} (hdt : dt < 0) :
    Real.sqrt (-dt) ≠ 0 ∧ planarCubicMap at_ 0 ct dt (0, Real.sqrt (-dt)) = (0, 0) := by
  have hpos : 0 < -dt := by linarith
  refine ⟨(Real.sqrt_pos.mpr hpos).ne', Prod.ext (by simp [planarCubicMap_apply]) ?_⟩
  simp only [planarCubicMap_apply, mul_zero, zero_add, zero_pow two_ne_zero]
  linear_combination Real.sqrt (-dt) * (Real.sq_sqrt hpos.le)

/-- Concrete saddle-regime witness (`at_ = -1`, `bt = 0`, `ct = 0`, `dt = 1`) admitting `(1, 0)`. -/
theorem exists_axis_root_under_saddle_cond :
    (-1 : ℝ) * 1 - 0 * 0 < 0 ∧
      planarCubicMap (-1) 0 0 1 (1, 0) = (0, 0) ∧ (1 : ℝ) ≠ 0 ∧ (0 : ℝ) = 0 :=
  ⟨by norm_num, by ext <;> norm_num [planarCubicMap_def], one_ne_zero, rfl⟩

/-- Polynomial `a_+(r₁, q, bt, ct, υ)` in the `μ₀`-affine Jacobian determinant formula. -/
def remarkTwoAPlus (r₁ q bt ct υ : ℝ) : ℝ :=
  ct * (-bt + (bt + 5 * ct) * q ^ 2 + 3 * ct * q ^ 4) * υ ^ 2 -
    4 * q * (bt + ct * (5 + 2 * q ^ 2)) * υ * r₁ + 16 * r₁ ^ 2

/-- Polynomial `b_+(r₁, q, bt, ct, υ)` in the `μ₀`-affine Jacobian determinant formula. -/
def remarkTwoBPlus (r₁ q bt ct υ : ℝ) : ℝ := 4 * (q * (bt + ct * (2 + q ^ 2)) * υ - 4 * r₁)

/-- Repaired polynomial `a_-(r₁, q, bt, ct, υ)` (with `ct` in both tilded positions). -/
def remarkTwoAMinus (r₁ q bt ct υ : ℝ) : ℝ :=
  ct * (-bt + (bt + 5 * ct) * q ^ 2 + 3 * ct * q ^ 4) * υ ^ 2 +
    4 * r₁ * (q * (bt + ct * (5 + 2 * q ^ 2)) * υ + 4 * r₁)

/-- Polynomial `b_-(r₁, q, bt, ct, υ)` in the `μ₀`-affine Jacobian determinant formula. -/
def remarkTwoBMinus (r₁ q bt ct υ : ℝ) : ℝ := -4 * (q * (bt + ct * (2 + q ^ 2)) * υ + 4 * r₁)

theorem remarkTwoAPlus_def (r₁ q bt ct υ : ℝ) : remarkTwoAPlus r₁ q bt ct υ =
    ct * (-bt + (bt + 5 * ct) * q ^ 2 + 3 * ct * q ^ 4) * υ ^ 2 -
      4 * q * (bt + ct * (5 + 2 * q ^ 2)) * υ * r₁ + 16 * r₁ ^ 2 := by rfl

theorem remarkTwoBPlus_def (r₁ q bt ct υ : ℝ) :
    remarkTwoBPlus r₁ q bt ct υ = 4 * (q * (bt + ct * (2 + q ^ 2)) * υ - 4 * r₁) := by rfl

theorem remarkTwoAMinus_def (r₁ q bt ct υ : ℝ) : remarkTwoAMinus r₁ q bt ct υ =
    ct * (-bt + (bt + 5 * ct) * q ^ 2 + 3 * ct * q ^ 4) * υ ^ 2 +
      4 * r₁ * (q * (bt + ct * (5 + 2 * q ^ 2)) * υ + 4 * r₁) := by rfl

theorem remarkTwoBMinus_def (r₁ q bt ct υ : ℝ) :
    remarkTwoBMinus r₁ q bt ct υ = -4 * (q * (bt + ct * (2 + q ^ 2)) * υ + 4 * r₁) := by rfl

/-- Exact `μ₀`-affine representation of `planarCubicJacDet` for the `+` sign branch when `υ ≠ 0`. -/
theorem planarCubicJacDet_mu0_plus_eq {r₁ q bt ct υ μ₀ y : ℝ} (hυ : υ ≠ 0)
    (hy2 : y ^ 2 = (-ct * υ * q + 2 * (r₁ - μ₀)) / (υ * (1 + q ^ 2))) :
    planarCubicJacDet ((2 / υ) * (r₁ + μ₀)) bt ct ((2 / υ) * (-r₁ + μ₀)) (q * y, y) =
      (1 / (υ ^ 2 * (1 + q ^ 2))) *
        (remarkTwoAPlus r₁ q bt ct υ + remarkTwoBPlus r₁ q bt ct υ * μ₀) := by
  have h1q2 : 1 + q ^ 2 ≠ 0 := by positivity
  have hy4 : y ^ 4 = ((-ct * υ * q + 2 * (r₁ - μ₀)) / (υ * (1 + q ^ 2))) ^ 2 := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2]
  rw [planarCubicJacDet_slope_eq, hy2, hy4, remarkTwoAPlus_def, remarkTwoBPlus_def]
  field_simp [hυ, h1q2]; ring

/-- Exact `μ₀`-affine representation of `planarCubicJacDet` for the `-` sign branch when `υ ≠ 0`. -/
theorem planarCubicJacDet_mu0_minus_eq {r₁ q bt ct υ μ₀ y : ℝ} (hυ : υ ≠ 0)
    (hy2 : y ^ 2 = (-ct * υ * q - 2 * (r₁ - μ₀)) / (υ * (1 + q ^ 2))) :
    planarCubicJacDet (-(2 / υ) * (r₁ + μ₀)) bt ct (-(2 / υ) * (-r₁ + μ₀)) (q * y, y) =
      (1 / (υ ^ 2 * (1 + q ^ 2))) *
        (remarkTwoAMinus r₁ q bt ct υ + remarkTwoBMinus r₁ q bt ct υ * μ₀) := by
  have h1q2 : 1 + q ^ 2 ≠ 0 := by positivity
  have hy4 : y ^ 4 = ((-ct * υ * q - 2 * (r₁ - μ₀)) / (υ * (1 + q ^ 2))) ^ 2 := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2]
  rw [planarCubicJacDet_slope_eq, hy2, hy4, remarkTwoAMinus_def, remarkTwoBMinus_def]
  field_simp [hυ, h1q2]; ring

/-- Concrete `-`-branch witness (`υ = -296 / 123`, `ct = -1`, `c = ct * υ`, `bt = -1`, `r₁ = 0`,
`q = 1`, `μ₀ = 0`, `y = √(1 / 2)`) where using `c` instead of `ct` in `a_-` disagrees with
`planarCubicJacDet`. -/
theorem remarkTwoAMinus_literal_ne_jacDet :
    let υ : ℝ := -296 / 123; let ct : ℝ := -1; let c : ℝ := ct * υ; let bt : ℝ := -1
    let r₁ : ℝ := 0; let q : ℝ := 1; let μ₀ : ℝ := 0; let y : ℝ := Real.sqrt (1 / 2)
    let aMinusLiteral : ℝ :=
      c * (-bt + (bt + 5 * ct) * q ^ 2 + 3 * ct * q ^ 4) * υ ^ 2 +
        4 * r₁ * (q * (bt + c * (5 + 2 * q ^ 2)) * υ + 4 * r₁)
    q = remarkTwoQ2 (-(2 / υ) * (r₁ + μ₀)) bt ct (-(2 / υ) * (-r₁ + μ₀)) ∧
      y ^ 2 = (-ct * υ * q - 2 * (r₁ - μ₀)) / (υ * (1 + q ^ 2)) ∧
      planarCubicJacDet (-(2 / υ) * (r₁ + μ₀)) bt ct (-(2 / υ) * (-r₁ + μ₀)) (q * y, y) ≠
        (1 / (υ ^ 2 * (1 + q ^ 2))) *
          (aMinusLiteral + remarkTwoBMinus r₁ q bt ct υ * μ₀) := by
  dsimp only
  have hy2 : (Real.sqrt (1 / 2)) ^ 2 = (1 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsqrt4 : Real.sqrt ((-(2 / (-296 / 123)) * (0 + 0) - -(2 / (-296 / 123)) * (-0 + 0)) ^ 2 +
      4 * (-1) * (-1)) = 2 := by
    rw [show (-(2 / (-296 / 123 : ℝ)) * (0 + 0) - -(2 / (-296 / 123)) * (-0 + 0)) ^ 2 +
        4 * (-1) * (-1) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by rw [remarkTwoQ2_def, hsqrt4]; norm_num, by rw [hy2]; norm_num, ?_⟩
  rw [planarCubicJacDet_slope_eq, hy2, remarkTwoBMinus_def]
  rw [show (Real.sqrt (1 / 2)) ^ 4 = ((Real.sqrt (1 / 2)) ^ 2) ^ 2 by ring, hy2]; norm_num

end PlanarLinearPlusCubic

end Papers.arxiv_2401_14108

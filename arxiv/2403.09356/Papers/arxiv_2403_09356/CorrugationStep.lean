module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongtong Li, Guohuan Qiu, "Very weak
   solutions of the Dirichlet problem for 2-Hessian equation", arXiv:2403.09356,
   https://arxiv.org/abs/2403.09356, DOI: https://doi.org/10.1016/j.jde.2025.113577. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09356.CorrugationProfiles
public import Papers.arxiv_2403_09356.Defs
public import Papers.arxiv_2403_09356.MatrixDecomp

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# One-Step and Multi-Step Corrugation Updates and Pointwise Estimates

This module formalizes the one-step convex integration corrugation perturbation
`(v, w) ↦ (corrugationV a ξ μ v, corrugationW a ξ μ v w)`, its exact algebraic deficit-cancellation
error identity, regularity and boundary/support preservation properties, pointwise derivative norm
bounds up to order $3$ for $v' - v$ and order $2$ for $w' - w$, and the $N$-step recursive
corrugation sequence `corrugationStepPair` used in both the interior and cut-off convex integration
stages for the $2$-Hessian equation.

## Main declarations

* `Papers.«arxiv-2403.09356».corrugationV`, `Papers.«arxiv-2403.09356».corrugationW`: scalar and
  vector one-step corrugation updates on `EuclideanSpace ℝ (Fin n)`, with unfolding/evaluation
  lemmas (`corrugationV_def`, `corrugationW_def`, `corrugationV_apply`, `corrugationW_apply`),
  pointwise zero-amplitude preservation (`corrugationV_eq_of_amp_zero`,
  `corrugationW_eq_of_amp_zero`), local germ congruence (`corrugationV_congr_nhds_of_amp_zero`,
  `corrugationW_congr_nhds_of_amp_zero`), smoothness on open sets (`contDiffOn_corrugationV`,
  `contDiffOn_corrugationW`), and continuity on `closure Ω` (`continuousOn_corrugationV`,
  `continuousOn_corrugationW`, `continuousOn_corrugationW_of_support_subset`).
* `Papers.«arxiv-2403.09356».corrugationError`,
  `Papers.«arxiv-2403.09356».corrugation_error_identity`,
  `Papers.«arxiv-2403.09356».corrugation_error_matrix_identity`,
  `Papers.«arxiv-2403.09356».corrugation_error_rankOneMat_smul_identity`: exact entrywise and matrix
  deficit-cancellation error identities in terms of `rankOneMat`, `gradOuter`, and `symGrad`, plus
  neighborhood zero-amplitude vanishing (`corrugationError_eq_zero_of_amp_zero_nhds`).
* `Papers.«arxiv-2403.09356».abs_corrugationError_le`,
  `Papers.«arxiv-2403.09356».abs_corrugationV_sub_le`,
  `Papers.«arxiv-2403.09356».norm_fderiv_corrugationV_sub_le`,
  `Papers.«arxiv-2403.09356».norm_iteratedFDeriv_two_corrugationV_sub_le`,
  `Papers.«arxiv-2403.09356».norm_iteratedFDeriv_three_corrugationV_sub_le`,
  `Papers.«arxiv-2403.09356».norm_corrugationW_sub_le`,
  `Papers.«arxiv-2403.09356».norm_fderiv_corrugationW_sub_le`,
  `Papers.«arxiv-2403.09356».norm_iteratedFDeriv_two_corrugationW_sub_le`: pointwise norm bounds on
  the algebraic error and on the perturbations $v' - v$ (orders $0, 1, 2, 3$) and $w' - w$ (orders
  $0, 1, 2$).
* `Papers.«arxiv-2403.09356».corrugationStepPair`: finite $N$-step corrugation sequence indexed by
  `Fin (N + 1)`, with `@[simp]` recursion lemmas (`corrugationStepPair_zero`,
  `corrugationStepPair_succ`, `corrugationStepPair_castSucc`), telescoping deficit-cancellation
  identity (`corrugationStepPair_telescoping_identity`), zero-amplitude preservation
  (`corrugationStepPair_eq_of_amp_zero`, `corrugationStepPair_congr_nhds_of_amp_zero`), regularity
  preservation on open sets (`contDiffOn_corrugationStepPair`,
  `contDiffOn_corrugationStepPair_three_two`), and continuity preservation on `closure Ω`
  (`continuousOn_corrugationStepPair_of_support_subset`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.09356`):

* Section 3, Step 1 (`\label{bar1}`–`\label{bar3}`, `\label{relation'}`, lines 373–455), Step 2
  (lines 496–546), and Step 3 (`\label{403}`–`\label{405}`, lines 660–755):
  `corrugationV`, `corrugationW`, `corrugationError`, `corrugation_error_identity`,
  `corrugation_error_matrix_identity`, `corrugationStepPair`,
  `corrugationStepPair_telescoping_identity`, and the pointwise $C^0$–$C^3$ estimates.
* Section 4, Step 2 (`\label{2020}`, `\label{hhhh}`, lines 959–997) and Step 3 (`\label{a-i}`,
  `\label{dddd}`, `\label{ttt}`, `\label{sss}`, lines 1206–1384): zero-amplitude preservation,
  neighborhood vanishing of `corrugationError`, and continuous extension to `closure Ω` under
  closed interior support containment.

-/

open scoped ContDiff Gradient InnerProductSpace Topology

public section

noncomputable section

namespace Papers.arxiv_2403_09356

section OneStepCorrugation

/-- Scalar one-step corrugation update
$v'(x) = v(x) + \mu^{-1} \Gamma_1(a(x), \mu \langle x, \xi \rangle)$. -/
def corrugationV {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  v x + μ⁻¹ * gamma1 (a x) (μ * ⟪x, ξ⟫_ℝ)

/-- Vector one-step corrugation update
$w'(x) = w(x) - \mu^{-1} \Gamma_1(a(x), \mu \langle x, \xi \rangle) \nabla v(x) +
\mu^{-1} \Gamma_2(a(x), \mu \langle x, \xi \rangle) \xi$. -/
def corrugationW {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  w x - (μ⁻¹ * gamma1 (a x) (μ * ⟪x, ξ⟫_ℝ)) •
    (WithLp.toLp 2 fun i ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) +
    (μ⁻¹ * gamma2 (a x) (μ * ⟪x, ξ⟫_ℝ)) • ξ

/-- Unfolding identity for `corrugationV`. -/
theorem corrugationV_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    corrugationV a ξ μ v = fun x ↦ v x + μ⁻¹ * gamma1 (a x) (μ * ⟪x, ξ⟫_ℝ) := by
  unfold corrugationV; rfl

/-- Unfolding identity for `corrugationW`. -/
theorem corrugationW_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    corrugationW a ξ μ v w = fun x ↦
      w x - (μ⁻¹ * gamma1 (a x) (μ * ⟪x, ξ⟫_ℝ)) •
        (WithLp.toLp 2 fun i ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) +
        (μ⁻¹ * gamma2 (a x) (μ * ⟪x, ξ⟫_ℝ)) • ξ := by
  unfold corrugationW; rfl

/-- Pointwise evaluation of `corrugationV`. -/
@[simp, grind =]
theorem corrugationV_apply {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    corrugationV a ξ μ v x = v x + μ⁻¹ * gamma1 (a x) (μ * ⟪x, ξ⟫_ℝ) := by
  rw [corrugationV]

/-- Pointwise evaluation of `corrugationW`. -/
@[simp, grind =]
theorem corrugationW_apply {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    corrugationW a ξ μ v w x =
      w x - (μ⁻¹ * gamma1 (a x) (μ * ⟪x, ξ⟫_ℝ)) •
        (WithLp.toLp 2 fun i ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) +
        (μ⁻¹ * gamma2 (a x) (μ * ⟪x, ξ⟫_ℝ)) • ξ := by
  rw [corrugationW]

/-- Where the amplitude `a x` vanishes, `corrugationV` leaves `v x` unchanged. -/
theorem corrugationV_eq_of_amp_zero {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (ha : a x = 0) :
    corrugationV a ξ μ v x = v x := by
  simp [ha]

/-- Where the amplitude `a x` vanishes, `corrugationW` leaves `w x` unchanged. -/
theorem corrugationW_eq_of_amp_zero {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (ha : a x = 0) :
    corrugationW a ξ μ v w x = w x := by
  simp [ha]

/-- If `a` vanishes on a neighborhood of `x`, then `corrugationV a ξ μ v =ᶠ[𝓝 x] v`. -/
theorem corrugationV_congr_nhds_of_amp_zero {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (ha : a =ᶠ[𝓝 x] 0) :
    corrugationV a ξ μ v =ᶠ[𝓝 x] v :=
  ha.mono fun _ hy ↦ corrugationV_eq_of_amp_zero ξ μ v hy

/-- If `a` vanishes on a neighborhood of `x`, then `corrugationW a ξ μ v w =ᶠ[𝓝 x] w`. -/
theorem corrugationW_congr_nhds_of_amp_zero {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (ha : a =ᶠ[𝓝 x] 0) :
    corrugationW a ξ μ v w =ᶠ[𝓝 x] w :=
  ha.mono fun _ hy ↦ corrugationW_eq_of_amp_zero ξ μ v w hy

private lemma toLp_fderiv_eq_gradient {n : ℕ} (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (WithLp.toLp 2 fun i ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) = ∇ v x := by
  ext i
  change fderiv ℝ v x (EuclideanSpace.single i 1) = (∇ v x) i
  rw [← inner_gradient_left, real_inner_comm, EuclideanSpace.inner_single_left, map_one, one_mul]

private lemma contDiff_phase_linear {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    {m : ℕ∞ω} : ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin n) ↦ μ * ⟪x, ξ⟫_ℝ) := by
  have h : (fun x : EuclideanSpace ℝ (Fin n) ↦ μ * ⟪x, ξ⟫_ℝ) = ⇑(μ • innerSL ℝ ξ) := by
    ext x; simp [real_inner_comm]
  rw [h]
  exact ContinuousLinearMap.contDiff _

private lemma contDiffOn_gamma1_comp {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) {U : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ∞}
    (ha : ContDiffOn ℝ k a U) :
    ContDiffOn ℝ k (fun x ↦ gamma1 (a x) (μ * ⟪x, ξ⟫_ℝ)) U :=
  (contDiff_gamma1.of_le (by simp)).comp_contDiffOn
    (ha.prodMk (contDiff_phase_linear ξ μ).contDiffOn)

private lemma contDiffOn_gamma2_comp {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) {U : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ∞}
    (ha : ContDiffOn ℝ k a U) :
    ContDiffOn ℝ k (fun x ↦ gamma2 (a x) (μ * ⟪x, ξ⟫_ℝ)) U :=
  (contDiff_gamma2.of_le (by simp)).comp_contDiffOn
    (ha.prodMk (contDiff_phase_linear ξ μ).contDiffOn)

/-- Regularity preservation for `corrugationV`: if `a` and `v` are `C^k` on `U`, then so is
`corrugationV a ξ μ v`. -/
theorem contDiffOn_corrugationV {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ∞}
    (ha : ContDiffOn ℝ k a U) (hv : ContDiffOn ℝ k v U) :
    ContDiffOn ℝ k (corrugationV a ξ μ v) U := by
  rw [corrugationV_def]
  exact hv.add (contDiff_const.contDiffOn.mul (contDiffOn_gamma1_comp ξ μ ha))

/-- Regularity preservation for `corrugationW`: on an open set `U`, if `a` and `w` are `C^k` on `U`
and `v` is `C^{k+1}` on `U`, then `corrugationW a ξ μ v w` is `C^k` on `U`. -/
theorem contDiffOn_corrugationW {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    (ha : ContDiffOn ℝ k a U) (hv : ContDiffOn ℝ (k + 1) v U)
    (hw : ContDiffOn ℝ k w U) (hU : IsOpen U) :
    ContDiffOn ℝ k (corrugationW a ξ μ v w) U := by
  rw [corrugationW_def]
  have hgrad : ContDiffOn ℝ k
      (fun x ↦ WithLp.toLp 2 fun i ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) U := by
    rw [funext (toLp_fderiv_eq_gradient v)]
    exact fun x hx ↦
      ((hv.contDiffAt (hU.mem_nhds hx)).gradient_right (m := k) (by simp)).contDiffWithinAt
  have hg1 : ContDiffOn ℝ k (fun x ↦ μ⁻¹ * gamma1 (a x) (μ * ⟪x, ξ⟫_ℝ)) U :=
    contDiff_const.contDiffOn.mul (contDiffOn_gamma1_comp (k := k) ξ μ ha)
  have hg2 : ContDiffOn ℝ k (fun x ↦ μ⁻¹ * gamma2 (a x) (μ * ⟪x, ξ⟫_ℝ)) U :=
    contDiff_const.contDiffOn.mul (contDiffOn_gamma2_comp (k := k) ξ μ ha)
  exact (hw.sub (hg1.smul hgrad)).add (hg2.smul contDiff_const.contDiffOn)

/-- Continuity of `corrugationV` on an arbitrary set `S` (such as `closure Ω`) when `a` and `v`
are continuous on `S`. -/
theorem continuousOn_corrugationV {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (ha : ContinuousOn a S) (hv : ContinuousOn v S) :
    ContinuousOn (corrugationV a ξ μ v) S :=
  (contDiffOn_corrugationV (k := 0) ξ μ (contDiffOn_zero.mpr ha)
    (contDiffOn_zero.mpr hv)).continuousOn

/-- Continuity of `corrugationW` on an arbitrary set `S` (such as `closure Ω`) when `a`, `w`,
and `fderiv ℝ v` are continuous on `S`. -/
theorem continuousOn_corrugationW {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (ha : ContinuousOn a S) (hfd : ContinuousOn (fderiv ℝ v) S) (hw : ContinuousOn w S) :
    ContinuousOn (corrugationW a ξ μ v w) S := by
  rw [corrugationW_def]
  have hgrad : ContinuousOn
      (fun x ↦ WithLp.toLp 2 fun i ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) S := by
    have heq : (fun x ↦ WithLp.toLp 2 fun i ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ v :=
      funext (toLp_fderiv_eq_gradient v)
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      hfd
  have hg1 : ContinuousOn (fun x ↦ μ⁻¹ * gamma1 (a x) (μ * ⟪x, ξ⟫_ℝ)) S :=
    continuousOn_const.mul
      (contDiffOn_gamma1_comp (k := 0) ξ μ (contDiffOn_zero.mpr ha)).continuousOn
  have hg2 : ContinuousOn (fun x ↦ μ⁻¹ * gamma2 (a x) (μ * ⟪x, ξ⟫_ℝ)) S :=
    continuousOn_const.mul
      (contDiffOn_gamma2_comp (k := 0) ξ μ (contDiffOn_zero.mpr ha)).continuousOn
  exact (hw.sub (hg1.smul hgrad)).add (hg2.smul continuousOn_const)

/-- Continuity of `corrugationW` on `closure Ω` when `a` is supported inside a closed subset
`K ⊆ Ω` and `v` is `C¹` on the open domain `Ω` (the Dirichlet cut-off setting). -/
theorem continuousOn_corrugationW_of_support_subset {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (ha : ContinuousOn a (closure Ω)) (hv : ContDiffOn ℝ 1 v Ω)
    (hw : ContinuousOn w (closure Ω))
    (hsupp : ∃ K ⊆ Ω, IsClosed K ∧ ∀ x ∈ closure Ω \ K, a x = 0) :
    ContinuousOn (corrugationW a ξ μ v w) (closure Ω) := by
  rcases hsupp with ⟨K, hKΩ, hKclosed, haK⟩
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · exact ((continuousOn_corrugationW ξ μ (ha.mono subset_closure)
      (hv.continuousOn_fderiv_of_isOpen hΩ le_rfl) (hw.mono subset_closure)).continuousAt
      (hΩ.mem_nhds hxΩ)).continuousWithinAt
  · have hxKc : x ∈ Kᶜ := fun hxK ↦ hxΩ (hKΩ hxK)
    refine (hw x hx).congr_of_eventuallyEq ?_
      (corrugationW_eq_of_amp_zero ξ μ v w (haK x ⟨hx, hxKc⟩))
    filter_upwards [nhdsWithin_le_nhds (hKclosed.isOpen_compl.mem_nhds hxKc),
      self_mem_nhdsWithin] with y hyKc hycl
    exact corrugationW_eq_of_amp_zero ξ μ v w (haK y ⟨hycl, hyKc⟩)

end OneStepCorrugation

section ErrorIdentity

/-- Exact $(i, j)$ algebraic error matrix produced by one corrugation step
`(v, w) ↦ (corrugationV a ξ μ v, corrugationW a ξ μ v w)`. -/
def corrugationError {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  μ⁻¹ * gamma1 (a x) (μ * ⟪x, ξ⟫_ℝ) *
    (fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
  - μ⁻¹ * (deriv (fun s ↦ gamma2 s (μ * ⟪x, ξ⟫_ℝ)) (a x) +
      deriv (fun s ↦ gamma1 s (μ * ⟪x, ξ⟫_ℝ)) (a x) *
      deriv (gamma1 (a x)) (μ * ⟪x, ξ⟫_ℝ)) *
    ((1 / 2) * (fderiv ℝ a x (EuclideanSpace.single i 1) * ξ j +
      fderiv ℝ a x (EuclideanSpace.single j 1) * ξ i))
  - (1 / (2 * μ ^ 2)) * (deriv (fun s ↦ gamma1 s (μ * ⟪x, ξ⟫_ℝ)) (a x)) ^ 2 *
    (fderiv ℝ a x (EuclideanSpace.single i 1) * fderiv ℝ a x (EuclideanSpace.single j 1))

/-- Unfolding identity for `corrugationError`. -/
theorem corrugationError_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    corrugationError a ξ μ v = fun x i j ↦
      μ⁻¹ * gamma1 (a x) (μ * ⟪x, ξ⟫_ℝ) *
        (fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      - μ⁻¹ * (deriv (fun s ↦ gamma2 s (μ * ⟪x, ξ⟫_ℝ)) (a x) +
          deriv (fun s ↦ gamma1 s (μ * ⟪x, ξ⟫_ℝ)) (a x) *
          deriv (gamma1 (a x)) (μ * ⟪x, ξ⟫_ℝ)) *
        ((1 / 2) * (fderiv ℝ a x (EuclideanSpace.single i 1) * ξ j +
          fderiv ℝ a x (EuclideanSpace.single j 1) * ξ i))
      - (1 / (2 * μ ^ 2)) * (deriv (fun s ↦ gamma1 s (μ * ⟪x, ξ⟫_ℝ)) (a x)) ^ 2 *
        (fderiv ℝ a x (EuclideanSpace.single i 1) * fderiv ℝ a x (EuclideanSpace.single j 1)) := by
  unfold corrugationError; rfl

/-- Pointwise evaluation of `corrugationError`. -/
@[simp, grind =]
theorem corrugationError_apply {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    corrugationError a ξ μ v x i j =
      μ⁻¹ * gamma1 (a x) (μ * ⟪x, ξ⟫_ℝ) *
        (fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      - μ⁻¹ * (deriv (fun s ↦ gamma2 s (μ * ⟪x, ξ⟫_ℝ)) (a x) +
          deriv (fun s ↦ gamma1 s (μ * ⟪x, ξ⟫_ℝ)) (a x) *
          deriv (gamma1 (a x)) (μ * ⟪x, ξ⟫_ℝ)) *
        ((1 / 2) * (fderiv ℝ a x (EuclideanSpace.single i 1) * ξ j +
          fderiv ℝ a x (EuclideanSpace.single j 1) * ξ i))
      - (1 / (2 * μ ^ 2)) * (deriv (fun s ↦ gamma1 s (μ * ⟪x, ξ⟫_ℝ)) (a x)) ^ 2 *
        (fderiv ℝ a x (EuclideanSpace.single i 1) * fderiv ℝ a x (EuclideanSpace.single j 1)) := by
  rw [corrugationError]

/-- Where `a` vanishes in a neighborhood of `x`, `corrugationError` vanishes at `x`. -/
theorem corrugationError_eq_zero_of_amp_zero_nhds {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (ha : a =ᶠ[𝓝 x] 0) (i j : Fin n) :
    corrugationError a ξ μ v x i j = 0 := by
  have ha0 : a x = 0 := ha.self_of_nhds
  have hda : fderiv ℝ a x = 0 := ha.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
  rw [corrugationError_apply, ha0, hda]; simp

private lemma hasFDerivAt_phase_linear {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ μ * ⟪y, ξ⟫_ℝ) (μ • innerSL ℝ ξ) x := by
  have h : (fun y : EuclideanSpace ℝ (Fin n) ↦ μ * ⟪y, ξ⟫_ℝ) = ⇑(μ • innerSL ℝ ξ) := by
    ext y; simp [real_inner_comm]
  rw [h]
  exact ContinuousLinearMap.hasFDerivAt _

private lemma hasFDerivAt_gamma1_comp {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (ha : DifferentiableAt ℝ a x) :
    HasFDerivAt (fun y ↦ gamma1 (a y) (μ * ⟪y, ξ⟫_ℝ))
      (deriv (fun s ↦ gamma1 s (μ * ⟪x, ξ⟫_ℝ)) (a x) • fderiv ℝ a x +
        (μ * deriv (gamma1 (a x)) (μ * ⟪x, ξ⟫_ℝ)) • innerSL ℝ ξ) x := by
  set t := μ * ⟪x, ξ⟫_ℝ
  have hphi : HasFDerivAt (fun y ↦ phi1 (μ * ⟪y, ξ⟫_ℝ))
      (deriv phi1 t • (μ • innerSL ℝ ξ)) x :=
    ((contDiff_phi1 (m := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt
      |>.comp_hasFDerivAt x (hasFDerivAt_phase_linear ξ μ x)
  have hfn : (fun y ↦ gamma1 (a y) (μ * ⟪y, ξ⟫_ℝ)) = fun y ↦ a y * phi1 (μ * ⟪y, ξ⟫_ℝ) :=
    funext fun y ↦ gamma1_eq_mul_phi1 (a y) (μ * ⟪y, ξ⟫_ℝ)
  have hs : deriv (fun s ↦ gamma1 s t) (a x) = phi1 t := by rw [deriv_gamma1_s, phi1_apply]
  have ht : deriv (gamma1 (a x)) t = a x * deriv phi1 t := by
    rw [funext (gamma1_eq_mul_phi1 (a x)),
      (((contDiff_phi1 (m := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt.const_mul
        (a x)).deriv]
  rw [hfn, hs, ht]
  refine (ha.hasFDerivAt.mul hphi).congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_gamma2_comp {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (ha : DifferentiableAt ℝ a x) :
    HasFDerivAt (fun y ↦ gamma2 (a y) (μ * ⟪y, ξ⟫_ℝ))
      (deriv (fun s ↦ gamma2 s (μ * ⟪x, ξ⟫_ℝ)) (a x) • fderiv ℝ a x +
        (μ * deriv (gamma2 (a x)) (μ * ⟪x, ξ⟫_ℝ)) • innerSL ℝ ξ) x := by
  set t := μ * ⟪x, ξ⟫_ℝ
  have ha2 : HasFDerivAt (fun y ↦ a y * a y) (a x • fderiv ℝ a x + a x • fderiv ℝ a x) x :=
    ha.hasFDerivAt.mul ha.hasFDerivAt
  have hphi : HasFDerivAt (fun y ↦ phi2 (μ * ⟪y, ξ⟫_ℝ))
      (deriv phi2 t • (μ • innerSL ℝ ξ)) x :=
    ((contDiff_phi2 (m := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt
      |>.comp_hasFDerivAt x (hasFDerivAt_phase_linear ξ μ x)
  have hfn : (fun y ↦ gamma2 (a y) (μ * ⟪y, ξ⟫_ℝ)) = fun y ↦ (a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ) :=
    funext fun y ↦ by rw [gamma2_eq_mul_phi2, sq]
  have hs : deriv (fun s ↦ gamma2 s t) (a x) = 2 * a x * phi2 t := by
    rw [deriv_gamma2_s, phi2_apply]; ring
  have ht : deriv (gamma2 (a x)) t = a x ^ 2 * deriv phi2 t := by
    rw [funext (gamma2_eq_mul_phi2 (a x)),
      (((contDiff_phi2 (m := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt.const_mul
        (a x ^ 2)).deriv]
  rw [hfn, hs, ht]
  refine (ha2.mul hphi).congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- Exact algebraic error identity for one corrugation step
`(v, w) ↦ (corrugationV a ξ μ v, corrugationW a ξ μ v w)`. -/
theorem corrugation_error_identity {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) {μ : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (ha : ContDiffAt ℝ 1 a x) (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 1 w x)
    (hμ : μ ≠ 0) (i j : Fin n) :
    (a x) ^ 2 * ξ i * ξ j +
      ((1 / 2) * (fderiv ℝ v x (EuclideanSpace.single i 1) *
        fderiv ℝ v x (EuclideanSpace.single j 1)) +
      (1 / 2) * (fderiv ℝ (fun y ↦ w y j) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y ↦ w y i) x (EuclideanSpace.single j 1))) -
      ((1 / 2) * (fderiv ℝ (corrugationV a ξ μ v) x (EuclideanSpace.single i 1) *
        fderiv ℝ (corrugationV a ξ μ v) x (EuclideanSpace.single j 1)) +
      (1 / 2) * (fderiv ℝ (fun y ↦ corrugationW a ξ μ v w y j) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y ↦ corrugationW a ξ μ v w y i) x (EuclideanSpace.single j 1))) =
      corrugationError a ξ μ v x i j := by
  have ha1 : DifferentiableAt ℝ a x := ha.differentiableAt one_ne_zero
  have hv1 : DifferentiableAt ℝ v x := hv.differentiableAt two_ne_zero
  have hv2 : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hw1 : DifferentiableAt ℝ w x := hw.differentiableAt one_ne_zero
  have hg1 := hasFDerivAt_gamma1_comp ξ μ ha1
  have hg2 := hasFDerivAt_gamma2_comp ξ μ ha1
  have hV : HasFDerivAt (corrugationV a ξ μ v)
      (fderiv ℝ v x + μ⁻¹ • (deriv (fun s ↦ gamma1 s (μ * ⟪x, ξ⟫_ℝ)) (a x) • fderiv ℝ a x +
        (μ * deriv (gamma1 (a x)) (μ * ⟪x, ξ⟫_ℝ)) • innerSL ℝ ξ)) x := by
    rw [corrugationV_def]; exact hv1.hasFDerivAt.add (hg1.const_smul μ⁻¹)
  let projCLM : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun k ↦ EuclideanSpace.proj (𝕜 := ℝ) k
  let evalSingleCLM : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))
  have hWj (k : Fin n) :
      HasFDerivAt (fun y ↦ corrugationW a ξ μ v w y k)
        ((projCLM k).comp (fderiv ℝ w x) -
          ((μ⁻¹ * gamma1 (a x) (μ * ⟪x, ξ⟫_ℝ)) •
            ((evalSingleCLM k).comp (fderiv ℝ (fderiv ℝ v) x)) +
            (fderiv ℝ v x (EuclideanSpace.single k 1)) •
              (μ⁻¹ • (deriv (fun s ↦ gamma1 s (μ * ⟪x, ξ⟫_ℝ)) (a x) • fderiv ℝ a x +
                (μ * deriv (gamma1 (a x)) (μ * ⟪x, ξ⟫_ℝ)) • innerSL ℝ ξ))) +
          (ξ k) • (μ⁻¹ • (deriv (fun s ↦ gamma2 s (μ * ⟪x, ξ⟫_ℝ)) (a x) • fderiv ℝ a x +
            (μ * deriv (gamma2 (a x)) (μ * ⟪x, ξ⟫_ℝ)) • innerSL ℝ ξ))) x := by
    have hfun : (fun y ↦ corrugationW a ξ μ v w y k) =
        fun y ↦ projCLM k (w y) -
          (μ⁻¹ * gamma1 (a y) (μ * ⟪y, ξ⟫_ℝ)) * evalSingleCLM k (fderiv ℝ v y) +
          (μ⁻¹ * gamma2 (a y) (μ * ⟪y, ξ⟫_ℝ)) * ξ k := by
      ext y; simp [corrugationW_apply, projCLM, evalSingleCLM]
    rw [hfun]
    have hwj : HasFDerivAt (fun y ↦ projCLM k (w y)) ((projCLM k).comp (fderiv ℝ w x)) x :=
      (projCLM k).hasFDerivAt.comp x hw1.hasFDerivAt
    have hvj : HasFDerivAt (fun y ↦ evalSingleCLM k (fderiv ℝ v y))
        ((evalSingleCLM k).comp (fderiv ℝ (fderiv ℝ v) x)) x :=
      (evalSingleCLM k).hasFDerivAt.comp x hv2.hasFDerivAt
    refine ((hwj.sub ((hg1.const_smul μ⁻¹).mul hvj)).add
      ((hg2.const_smul μ⁻¹).mul_const (ξ k))).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp only [add_apply, sub_apply, smul_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      evalSingleCLM, ContinuousLinearMap.apply_apply, smul_eq_mul]
  have hwk_eq (k : Fin n) : fderiv ℝ (fun y ↦ w y k) x = (projCLM k).comp (fderiv ℝ w x) :=
    ((projCLM k).hasFDerivAt.comp x hw1.hasFDerivAt).fderiv
  have hsymm :
      fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
        fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    simpa only [secondPartialDeriv_apply] using secondPartialDeriv_comm hv j i
  have hrel := gamma_relation (a x) (μ * ⟪x, ξ⟫_ℝ)
  have hinner (k : Fin n) : innerSL ℝ ξ (EuclideanSpace.single k 1) = ξ k := by
    simp [EuclideanSpace.inner_single_right]
  have hproj (k : Fin n) (u : EuclideanSpace ℝ (Fin n)) : projCLM k u = u k := rfl
  rw [hV.fderiv, (hWj j).fderiv, (hWj i).fderiv, hwk_eq j, hwk_eq i]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    evalSingleCLM, ContinuousLinearMap.apply_apply, hproj, smul_eq_mul, hinner, hsymm]
  rw [corrugationError_apply]
  have hdt2 : deriv (gamma2 (a x)) (μ * ⟪x, ξ⟫_ℝ) =
      (a x) ^ 2 - (1 / 2) * (deriv (gamma1 (a x)) (μ * ⟪x, ξ⟫_ℝ)) ^ 2 := by linarith
  rw [hdt2]; field_simp; ring

/-- Matrix form of the one-step corrugation error identity in terms of `rankOneMat`, `gradOuter`,
and `symGrad`:
`(a x) ^ 2 • rankOneMat ξ + ((1 / 2) • gradOuter v x + symGrad w x) -
  ((1 / 2) • gradOuter v' x + symGrad w' x) = Matrix.of (corrugationError a ξ μ v x)`. -/
theorem corrugation_error_matrix_identity {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) {μ : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (ha : ContDiffAt ℝ 1 a x) (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 1 w x)
    (hμ : μ ≠ 0) :
    (a x) ^ 2 • rankOneMat ξ + ((1 / 2 : ℝ) • gradOuter v x + symGrad w x) -
        ((1 / 2 : ℝ) • gradOuter (corrugationV a ξ μ v) x +
          symGrad (corrugationW a ξ μ v w) x) =
      Matrix.of (corrugationError a ξ μ v x) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, rankOneMat_apply,
    gradOuter_apply, partialDeriv_apply, symGrad_apply, Matrix.of_apply, smul_eq_mul]
  rw [← mul_assoc (a x ^ 2)]
  exact corrugation_error_identity ξ ha hv hw hμ i j

/-- Equivalent matrix form of `corrugation_error_matrix_identity` written with
`rankOneMat (a x • ξ)`. -/
theorem corrugation_error_rankOneMat_smul_identity {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) {μ : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (ha : ContDiffAt ℝ 1 a x) (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 1 w x)
    (hμ : μ ≠ 0) :
    rankOneMat (a x • ξ) + ((1 / 2 : ℝ) • gradOuter v x + symGrad w x) -
        ((1 / 2 : ℝ) • gradOuter (corrugationV a ξ μ v) x +
          symGrad (corrugationW a ξ μ v w) x) =
      Matrix.of (corrugationError a ξ μ v x) := by
  rw [rankOneMat_smul]
  exact corrugation_error_matrix_identity ξ ha hv hw hμ

end ErrorIdentity

section PointwiseBounds

private lemma abs_fderiv_single_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (i : Fin n) :
    |fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ ‖fderiv ℝ f x‖ := by
  calc |fderiv ℝ f x (EuclideanSpace.single i 1)|
      = ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ f x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ f x‖ * 1 := by gcongr; simp [PiLp.norm_single]
    _ = ‖fderiv ℝ f x‖ := mul_one _

private lemma abs_fderiv_fderiv_single_le {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (i j : Fin n) :
    |fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      ‖iteratedFDeriv ℝ 2 v x‖ := by
  have hn : ‖fderiv ℝ (fderiv ℝ v) x‖ = ‖iteratedFDeriv ℝ 2 v x‖ := by
    rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two v x,
      LinearIsometryEquiv.norm_map]
  calc |fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
      = ‖fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)‖ *
          ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ v) x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) *
          ‖EuclideanSpace.single j (1 : ℝ)‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖iteratedFDeriv ℝ 2 v x‖ * 1) * 1 := by rw [hn]; gcongr <;> simp [PiLp.norm_single]
    _ = ‖iteratedFDeriv ℝ 2 v x‖ := by ring

private lemma abs_coord_le_norm {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |ξ i| ≤ ‖ξ‖ := by
  simpa using PiLp.norm_apply_le ξ i

/-- Pointwise bound on `corrugationError` for `0 < μ` and `‖ξ‖ ≤ 1`. -/
theorem abs_corrugationError_le {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ} (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) :
    |corrugationError a ξ μ v x i j| ≤
      μ⁻¹ * |a x| * ‖iteratedFDeriv ℝ 2 v x‖ +
        μ⁻¹ * |a x| * ‖fderiv ℝ a x‖ + μ⁻¹ ^ 2 * ‖fderiv ℝ a x‖ ^ 2 := by
  rw [corrugationError_apply, deriv_gamma2_s, deriv_gamma1_s, deriv_gamma1_t]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi0 : 0 < Real.pi := Real.pi_pos
  set t := μ * ⟪x, ξ⟫_ℝ
  have hξi : |ξ i| ≤ 1 := (abs_coord_le_norm ξ i).trans hξ
  have hξj : |ξ j| ≤ 1 := (abs_coord_le_norm ξ j).trans hξ
  have hai : |fderiv ℝ a x (EuclideanSpace.single i 1)| ≤ ‖fderiv ℝ a x‖ := abs_fderiv_single_le i
  have haj : |fderiv ℝ a x (EuclideanSpace.single j 1)| ≤ ‖fderiv ℝ a x‖ := abs_fderiv_single_le j
  have ht1 : |μ⁻¹ * gamma1 (a x) t *
      fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      μ⁻¹ * |a x| * ‖iteratedFDeriv ℝ 2 v x‖ := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hμ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_gamma1_le (a x) t) (inv_nonneg.mpr hμ.le))
      (abs_fderiv_fderiv_single_le i j) (abs_nonneg _) (by positivity)
  have hcoeff2 : |-(a x / (2 * Real.pi)) * Real.sin (4 * Real.pi * t) +
      1 / Real.pi * Real.sin (2 * Real.pi * t) * (2 * a x * Real.cos (2 * Real.pi * t))| ≤
      |a x| := by
    have hA : |-(a x / (2 * Real.pi)) * Real.sin (4 * Real.pi * t)| ≤ |a x| / (2 * Real.pi) := by
      rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (4 * Real.pi * t)) (by positivity)
    have hB : |1 / Real.pi * Real.sin (2 * Real.pi * t) * (2 * a x * Real.cos (2 * Real.pi * t))| ≤
        2 * |a x| / Real.pi := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi), abs_two]
      calc (1 / Real.pi) * |Real.sin (2 * Real.pi * t)| *
            (2 * |a x| * |Real.cos (2 * Real.pi * t)|)
          ≤ (1 / Real.pi) * 1 * (2 * |a x| * 1) := by
            gcongr; exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
        _ = 2 * |a x| / Real.pi := by ring
    have hsum : |a x| / (2 * Real.pi) + 2 * |a x| / Real.pi ≤ |a x| := by
      rw [show |a x| / (2 * Real.pi) + 2 * |a x| / Real.pi = (5 / (2 * Real.pi)) * |a x| by
        field_simp; ring]
      have h5 : (5 / (2 * Real.pi) : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      simpa using mul_le_mul_of_nonneg_right h5 (abs_nonneg (a x))
    exact (abs_add_le _ _).trans ((add_le_add hA hB).trans hsum)
  have hsymm_grad : |(1 / 2 : ℝ) * (fderiv ℝ a x (EuclideanSpace.single i 1) * ξ j +
      fderiv ℝ a x (EuclideanSpace.single j 1) * ξ i)| ≤ ‖fderiv ℝ a x‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h1 : |fderiv ℝ a x (EuclideanSpace.single i 1) * ξ j| ≤ ‖fderiv ℝ a x‖ := by
      rw [abs_mul]; simpa using mul_le_mul hai hξj (abs_nonneg _) (norm_nonneg _)
    have h2 : |fderiv ℝ a x (EuclideanSpace.single j 1) * ξ i| ≤ ‖fderiv ℝ a x‖ := by
      rw [abs_mul]; simpa using mul_le_mul haj hξi (abs_nonneg _) (norm_nonneg _)
    linarith [(abs_add_le (fderiv ℝ a x (EuclideanSpace.single i 1) * ξ j)
      (fderiv ℝ a x (EuclideanSpace.single j 1) * ξ i)).trans (add_le_add h1 h2)]
  have ht2 : |μ⁻¹ * (-(a x / (2 * Real.pi)) * Real.sin (4 * Real.pi * t) +
        1 / Real.pi * Real.sin (2 * Real.pi * t) * (2 * a x * Real.cos (2 * Real.pi * t))) *
      ((1 / 2) * (fderiv ℝ a x (EuclideanSpace.single i 1) * ξ j +
        fderiv ℝ a x (EuclideanSpace.single j 1) * ξ i))| ≤ μ⁻¹ * |a x| * ‖fderiv ℝ a x‖ := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hμ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcoeff2 (inv_nonneg.mpr hμ.le)) hsymm_grad
      (abs_nonneg _) (by positivity)
  have ht3 : |1 / (2 * μ ^ 2) * (1 / Real.pi * Real.sin (2 * Real.pi * t)) ^ 2 *
      (fderiv ℝ a x (EuclideanSpace.single i 1) * fderiv ℝ a x (EuclideanSpace.single j 1))| ≤
      μ⁻¹ ^ 2 * ‖fderiv ℝ a x‖ ^ 2 := by
    have hs : |1 / Real.pi * Real.sin (2 * Real.pi * t)| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have hpi : (1 / Real.pi : ℝ) ≤ 1 := by rw [div_le_one hpi0]; linarith
      simpa using mul_le_mul hpi (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
    have hsq : (1 / Real.pi * Real.sin (2 * Real.pi * t)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (1 / Real.pi * Real.sin (2 * Real.pi * t))]
    have hgrad : |fderiv ℝ a x (EuclideanSpace.single i 1) *
        fderiv ℝ a x (EuclideanSpace.single j 1)| ≤ ‖fderiv ℝ a x‖ ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hai haj (abs_nonneg _) (norm_nonneg _)
    have hhalf : (1 / (2 * μ ^ 2) : ℝ) ≤ μ⁻¹ ^ 2 := by
      rw [inv_pow, ← one_div]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hμ) (by linarith [sq_pos_of_pos hμ])
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
    calc 1 / (2 * μ ^ 2) * (1 / Real.pi * Real.sin (2 * Real.pi * t)) ^ 2 *
          |fderiv ℝ a x (EuclideanSpace.single i 1) * fderiv ℝ a x (EuclideanSpace.single j 1)|
        ≤ μ⁻¹ ^ 2 * 1 * ‖fderiv ℝ a x‖ ^ 2 := by gcongr
      _ = μ⁻¹ ^ 2 * ‖fderiv ℝ a x‖ ^ 2 := by ring
  have hsub1 := abs_sub
    (μ⁻¹ * gamma1 (a x) t *
      fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      μ⁻¹ * (-(a x / (2 * Real.pi)) * Real.sin (4 * Real.pi * t) +
          1 / Real.pi * Real.sin (2 * Real.pi * t) * (2 * a x * Real.cos (2 * Real.pi * t))) *
        ((1 / 2) * (fderiv ℝ a x (EuclideanSpace.single i 1) * ξ j +
          fderiv ℝ a x (EuclideanSpace.single j 1) * ξ i)))
    (1 / (2 * μ ^ 2) * (1 / Real.pi * Real.sin (2 * Real.pi * t)) ^ 2 *
      (fderiv ℝ a x (EuclideanSpace.single i 1) * fderiv ℝ a x (EuclideanSpace.single j 1)))
  have hsub2 := abs_sub
    (μ⁻¹ * gamma1 (a x) t *
      fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (μ⁻¹ * (-(a x / (2 * Real.pi)) * Real.sin (4 * Real.pi * t) +
        1 / Real.pi * Real.sin (2 * Real.pi * t) * (2 * a x * Real.cos (2 * Real.pi * t))) *
      ((1 / 2) * (fderiv ℝ a x (EuclideanSpace.single i 1) * ξ j +
        fderiv ℝ a x (EuclideanSpace.single j 1) * ξ i)))
  linarith

private lemma contDiffAt_norm_iteratedFDeriv_mul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℝ} {x : E} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨v, hv, hgv⟩ := hg.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨s, hsuv, hs, hxs⟩ := mem_nhds_iff.mp (Filter.inter_mem hu hv)
  simpa only [iteratedFDerivWithin_of_isOpen _ hs hxs] using
    norm_iteratedFDerivWithin_mul_le (hfu.mono fun _ hy ↦ (hsuv hy).1)
      (hgv.mono fun _ hy ↦ (hsuv hy).2) hs.uniqueDiffOn hxs le_rfl

private lemma contDiffAt_norm_iteratedFDeriv_smul_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} {g : E → F}
    {x : E} {n : ℕ} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y • g y) x‖ ≤
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨v, hv, hgv⟩ := hg.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨s, hsuv, hs, hxs⟩ := mem_nhds_iff.mp (Filter.inter_mem hu hv)
  simpa only [iteratedFDerivWithin_of_isOpen _ hs hxs] using
    norm_iteratedFDerivWithin_smul_le (hfu.mono fun _ hy ↦ (hsuv hy).1)
      (hgv.mono fun _ hy ↦ (hsuv hy).2) hs.uniqueDiffOn hxs le_rfl

private lemma norm_iteratedFDeriv_one_mul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) :
    ‖iteratedFDeriv ℝ 1 (fun y ↦ f y * g y) x‖ ≤
      |f x| * ‖iteratedFDeriv ℝ 1 g x‖ + ‖fderiv ℝ f x‖ * |g x| := by
  have hmul := contDiffAt_norm_iteratedFDeriv_mul_le hf hg
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, show (1 - 1 : ℕ) = 0 from rfl]
    at hmul
  simpa only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
    norm_iteratedFDeriv_zero, Real.norm_eq_abs, norm_iteratedFDeriv_one] using hmul

private lemma norm_iteratedFDeriv_two_mul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ f y * g y) x‖ ≤
      |f x| * ‖iteratedFDeriv ℝ 2 g x‖ +
        2 * ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 1 g x‖ +
        ‖iteratedFDeriv ℝ 2 f x‖ * |g x| := by
  have hmul := contDiffAt_norm_iteratedFDeriv_mul_le hf hg
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero,
    show (2 - 1 : ℕ) = 1 from rfl, show (2 - 2 : ℕ) = 0 from rfl,
    show (2 : ℕ).choose 1 = 2 from rfl] at hmul
  simpa only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, one_mul,
    norm_iteratedFDeriv_zero, Real.norm_eq_abs, ← norm_iteratedFDeriv_one] using hmul

private lemma norm_phase_clm_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) : ‖μ • innerSL ℝ ξ‖ ≤ μ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
  refine mul_le_of_le_one_right hμ.le (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_)
  simpa only [innerSL_apply_apply, one_mul] using
    (norm_inner_le_norm ξ y).trans (mul_le_mul_of_nonneg_right hξ (norm_nonneg y))

private lemma norm_iteratedFDeriv_phi1_comp_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (fun y ↦ phi1 (μ * ⟪y, ξ⟫_ℝ)) x‖ ≤
      (1 / Real.pi) * (2 * Real.pi) ^ k * μ ^ k := by
  have hfn : (fun y ↦ phi1 (μ * ⟪y, ξ⟫_ℝ)) = phi1 ∘ ⇑(μ • innerSL ℝ ξ) := by
    ext y; simp [real_inner_comm]
  rw [hfn]
  have hle := (μ • innerSL ℝ ξ).norm_iteratedFDeriv_comp_right_le (contDiff_phi1 (m := k)) x le_rfl
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, iteratedDeriv_eq_iterate] at hle
  exact hle.trans (mul_le_mul (abs_iterate_deriv_phi1_le k ((μ • innerSL ℝ ξ) x))
    (pow_le_pow_left₀ (norm_nonneg _) (norm_phase_clm_le hξ hμ) k) (by positivity) (by positivity))

private lemma norm_iteratedFDeriv_phi2_comp_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (fun y ↦ phi2 (μ * ⟪y, ξ⟫_ℝ)) x‖ ≤
      (1 / (4 * Real.pi)) * (4 * Real.pi) ^ k * μ ^ k := by
  have hfn : (fun y ↦ phi2 (μ * ⟪y, ξ⟫_ℝ)) = phi2 ∘ ⇑(μ • innerSL ℝ ξ) := by
    ext y; simp [real_inner_comm]
  rw [hfn]
  have hle := (μ • innerSL ℝ ξ).norm_iteratedFDeriv_comp_right_le (contDiff_phi2 (m := k)) x le_rfl
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, iteratedDeriv_eq_iterate] at hle
  exact hle.trans (mul_le_mul (abs_iterate_deriv_phi2_le k ((μ • innerSL ℝ ξ) x))
    (pow_le_pow_left₀ (norm_nonneg _) (norm_phase_clm_le hξ hμ) k) (by positivity) (by positivity))

private lemma abs_phi1_comp_le_one {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin n)) :
    |phi1 (μ * ⟪x, ξ⟫_ℝ)| ≤ 1 := by
  simpa [norm_iteratedFDeriv_zero] using (norm_iteratedFDeriv_phi1_comp_le hξ hμ 0 x).trans (by
    rw [pow_zero, pow_zero, mul_one, mul_one, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three])

private lemma norm_fderiv_phi1_comp_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ 1 (fun y ↦ phi1 (μ * ⟪y, ξ⟫_ℝ)) x‖ ≤ 2 * μ := by
  have hp := norm_iteratedFDeriv_phi1_comp_le hξ hμ 1 x
  rwa [pow_one, pow_one, show (1 / Real.pi) * (2 * Real.pi) = 2 by field_simp] at hp

private lemma norm_iteratedFDeriv_two_phi1_comp_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ phi1 (μ * ⟪y, ξ⟫_ℝ)) x‖ ≤ 16 * μ ^ 2 := by
  refine (norm_iteratedFDeriv_phi1_comp_le hξ hμ 2 x).trans
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg μ))
  rw [show (1 / Real.pi) * (2 * Real.pi) ^ 2 = 4 * Real.pi by field_simp; ring]
  linarith [Real.pi_lt_four]

private lemma norm_iteratedFDeriv_three_phi1_comp_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ 3 (fun y ↦ phi1 (μ * ⟪y, ξ⟫_ℝ)) x‖ ≤ 128 * μ ^ 3 := by
  refine (norm_iteratedFDeriv_phi1_comp_le hξ hμ 3 x).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (phi1_deriv_bound_of_le_three le_rfl).trans (by nlinarith [Real.pi_pos, Real.pi_lt_four])

private lemma abs_phi2_comp_le_one {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin n)) :
    |phi2 (μ * ⟪x, ξ⟫_ℝ)| ≤ 1 := by
  simpa [norm_iteratedFDeriv_zero] using (norm_iteratedFDeriv_phi2_comp_le hξ hμ 0 x).trans (by
    rw [pow_zero, pow_zero, mul_one, mul_one, div_le_one (by positivity)]
    linarith [Real.pi_gt_three])

private lemma norm_fderiv_phi2_comp_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ 1 (fun y ↦ phi2 (μ * ⟪y, ξ⟫_ℝ)) x‖ ≤ μ := by
  have hp := norm_iteratedFDeriv_phi2_comp_le hξ hμ 1 x
  rwa [pow_one, pow_one, show (1 / (4 * Real.pi)) * (4 * Real.pi) = 1 by field_simp, one_mul] at hp

private lemma norm_iteratedFDeriv_two_phi2_comp_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ phi2 (μ * ⟪y, ξ⟫_ℝ)) x‖ ≤ 16 * μ ^ 2 := by
  refine (norm_iteratedFDeriv_phi2_comp_le hξ hμ 2 x).trans
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg μ))
  rw [show (1 / (4 * Real.pi)) * (4 * Real.pi) ^ 2 = 4 * Real.pi by field_simp]
  linarith [Real.pi_lt_four]

private lemma contDiffAt_phi1_comp {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (m : ℕ∞ω) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ m (fun y ↦ phi1 (μ * ⟪y, ξ⟫_ℝ)) x :=
  contDiff_phi1.contDiffAt.comp x (contDiff_phase_linear ξ μ).contDiffAt

private lemma contDiffAt_phi2_comp {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (m : ℕ∞ω) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ m (fun y ↦ phi2 (μ * ⟪y, ξ⟫_ℝ)) x :=
  contDiff_phi2.contDiffAt.comp x (contDiff_phase_linear ξ μ).contDiffAt

private lemma norm_iteratedFDeriv_corrugationV_sub_eq {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) {k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (ha : ContDiffAt ℝ k a x) (hμ : 0 < μ) :
    ‖iteratedFDeriv ℝ k (fun y ↦ corrugationV a ξ μ v y - v y) x‖ =
      μ⁻¹ * ‖iteratedFDeriv ℝ k (fun y ↦ a y * phi1 (μ * ⟪y, ξ⟫_ℝ)) x‖ := by
  have hfn : (fun y ↦ corrugationV a ξ μ v y - v y) =
      fun y ↦ μ⁻¹ • (a y * phi1 (μ * ⟪y, ξ⟫_ℝ)) := by
    ext y; rw [corrugationV_apply, add_sub_cancel_left, gamma1_eq_mul_phi1, smul_eq_mul]
  rw [hfn, iteratedFDeriv_const_smul_apply' (ha.mul (contDiffAt_phi1_comp ξ μ k x)),
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ)]

private lemma norm_iteratedFDeriv_one_corrugationV_sub_raw {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (v : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (ha : ContDiffAt ℝ 1 a x) (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) :
    ‖iteratedFDeriv ℝ 1 (fun y ↦ corrugationV a ξ μ v y - v y) x‖ ≤
      2 * (|a x| + μ⁻¹ * ‖fderiv ℝ a x‖) := by
  rw [norm_iteratedFDeriv_corrugationV_sub_eq a ξ μ v ha hμ]
  have hstep : ‖iteratedFDeriv ℝ 1 (fun y ↦ a y * phi1 (μ * ⟪y, ξ⟫_ℝ)) x‖ ≤
      |a x| * (2 * μ) + ‖fderiv ℝ a x‖ * 1 :=
    (norm_iteratedFDeriv_one_mul_le ha (contDiffAt_phi1_comp ξ μ 1 x)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (norm_fderiv_phi1_comp_le hξ hμ x) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (abs_phi1_comp_le_one hξ hμ x) (norm_nonneg _)))
  calc μ⁻¹ * ‖iteratedFDeriv ℝ 1 (fun y ↦ a y * phi1 (μ * ⟪y, ξ⟫_ℝ)) x‖
      ≤ μ⁻¹ * (|a x| * (2 * μ) + ‖fderiv ℝ a x‖ * 1) :=
        mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hμ.le)
    _ = 2 * |a x| + μ⁻¹ * ‖fderiv ℝ a x‖ := by field_simp
    _ ≤ 2 * (|a x| + μ⁻¹ * ‖fderiv ℝ a x‖) := by
        have : 0 ≤ μ⁻¹ * ‖fderiv ℝ a x‖ := by positivity
        linarith

private lemma norm_iteratedFDeriv_two_corrugationV_sub_raw {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (v : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (ha : ContDiffAt ℝ 2 a x) (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ corrugationV a ξ μ v y - v y) x‖ ≤
      16 * μ * |a x| + 4 * ‖fderiv ℝ a x‖ + μ⁻¹ * ‖iteratedFDeriv ℝ 2 a x‖ := by
  rw [norm_iteratedFDeriv_corrugationV_sub_eq a ξ μ v ha hμ]
  have hstep : ‖iteratedFDeriv ℝ 2 (fun y ↦ a y * phi1 (μ * ⟪y, ξ⟫_ℝ)) x‖ ≤
      |a x| * (16 * μ ^ 2) + 2 * ‖fderiv ℝ a x‖ * (2 * μ) + ‖iteratedFDeriv ℝ 2 a x‖ * 1 :=
    (norm_iteratedFDeriv_two_mul_le ha (contDiffAt_phi1_comp ξ μ 2 x)).trans (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_two_phi1_comp_le hξ hμ x)
        (abs_nonneg _)) (mul_le_mul_of_nonneg_left (norm_fderiv_phi1_comp_le hξ hμ x)
        (by positivity)))
      (mul_le_mul_of_nonneg_left (abs_phi1_comp_le_one hξ hμ x) (norm_nonneg _)))
  calc μ⁻¹ * ‖iteratedFDeriv ℝ 2 (fun y ↦ a y * phi1 (μ * ⟪y, ξ⟫_ℝ)) x‖
      ≤ μ⁻¹ * (|a x| * (16 * μ ^ 2) + 2 * ‖fderiv ℝ a x‖ * (2 * μ) +
          ‖iteratedFDeriv ℝ 2 a x‖ * 1) := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hμ.le)
    _ = 16 * μ * |a x| + 4 * ‖fderiv ℝ a x‖ + μ⁻¹ * ‖iteratedFDeriv ℝ 2 a x‖ := by
        field_simp; ring

/-- Pointwise $C^0$ bound on `corrugationV a ξ μ v - v`. -/
theorem abs_corrugationV_sub_le {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hμ : 0 < μ) :
    |corrugationV a ξ μ v x - v x| ≤ μ⁻¹ * |a x| := by
  rw [corrugationV_apply, add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.mpr hμ)]
  exact mul_le_mul_of_nonneg_left (abs_gamma1_le (a x) (μ * ⟪x, ξ⟫_ℝ)) (inv_nonneg.mpr hμ.le)

/-- Pointwise $C^1$ bound on `corrugationV a ξ μ v - v`. -/
theorem norm_fderiv_corrugationV_sub_le {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ} (v : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (ha : ContDiffAt ℝ 1 a x) (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) :
    ‖fderiv ℝ (fun y ↦ corrugationV a ξ μ v y - v y) x‖ ≤
      2 * (|a x| + μ⁻¹ * ‖fderiv ℝ a x‖) := by
  rw [← norm_iteratedFDeriv_one]
  exact norm_iteratedFDeriv_one_corrugationV_sub_raw v ha hξ hμ

/-- Pointwise $C^2$ bound on `corrugationV a ξ μ v - v`. -/
theorem norm_iteratedFDeriv_two_corrugationV_sub_le {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (v : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (ha : ContDiffAt ℝ 2 a x) (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ corrugationV a ξ μ v y - v y) x‖ ≤
      16 * (μ * |a x| + ‖fderiv ℝ a x‖ + μ⁻¹ * ‖iteratedFDeriv ℝ 2 a x‖) := by
  have h := norm_iteratedFDeriv_two_corrugationV_sub_raw v ha hξ hμ
  have h1 : 0 ≤ ‖fderiv ℝ a x‖ := norm_nonneg _
  have h2 : 0 ≤ μ⁻¹ * ‖iteratedFDeriv ℝ 2 a x‖ := by positivity
  linarith

/-- Pointwise $C^3$ bound on `corrugationV a ξ μ v - v`. -/
theorem norm_iteratedFDeriv_three_corrugationV_sub_le {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (v : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (ha : ContDiffAt ℝ 3 a x) (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) :
    ‖iteratedFDeriv ℝ 3 (fun y ↦ corrugationV a ξ μ v y - v y) x‖ ≤
      128 * (μ ^ 2 * |a x| + μ * ‖fderiv ℝ a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ +
        μ⁻¹ * ‖iteratedFDeriv ℝ 3 a x‖) := by
  rw [norm_iteratedFDeriv_corrugationV_sub_eq a ξ μ v ha hμ]
  have hmul := contDiffAt_norm_iteratedFDeriv_mul_le ha (contDiffAt_phi1_comp ξ μ 3 x)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.sub_zero, show (3 - 1 : ℕ) = 2 from rfl, show (3 - 2 : ℕ) = 1 from rfl,
    show (3 - 3 : ℕ) = 0 from rfl, show (3 : ℕ).choose 1 = 3 from rfl,
    show (3 : ℕ).choose 2 = 3 from rfl] at hmul
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, one_mul,
    norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hmul
  rw [norm_iteratedFDeriv_one (f := a)] at hmul
  have hstep : ‖iteratedFDeriv ℝ 3 (fun y ↦ a y * phi1 (μ * ⟪y, ξ⟫_ℝ)) x‖ ≤
      |a x| * (128 * μ ^ 3) + 3 * ‖fderiv ℝ a x‖ * (16 * μ ^ 2) +
        3 * ‖iteratedFDeriv ℝ 2 a x‖ * (2 * μ) + ‖iteratedFDeriv ℝ 3 a x‖ * 1 :=
    hmul.trans (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_three_phi1_comp_le hξ hμ x) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_two_phi1_comp_le hξ hμ x) (by positivity)))
      (mul_le_mul_of_nonneg_left (norm_fderiv_phi1_comp_le hξ hμ x) (by positivity)))
      (mul_le_mul_of_nonneg_left (abs_phi1_comp_le_one hξ hμ x) (norm_nonneg _)))
  have h1 : 0 ≤ μ * ‖fderiv ℝ a x‖ := by positivity
  have h2 : 0 ≤ ‖iteratedFDeriv ℝ 2 a x‖ := norm_nonneg _
  have h3 : 0 ≤ μ⁻¹ * ‖iteratedFDeriv ℝ 3 a x‖ := by positivity
  calc μ⁻¹ * ‖iteratedFDeriv ℝ 3 (fun y ↦ a y * phi1 (μ * ⟪y, ξ⟫_ℝ)) x‖
      ≤ μ⁻¹ * (|a x| * (128 * μ ^ 3) + 3 * ‖fderiv ℝ a x‖ * (16 * μ ^ 2) +
          3 * ‖iteratedFDeriv ℝ 2 a x‖ * (2 * μ) + ‖iteratedFDeriv ℝ 3 a x‖ * 1) :=
        mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hμ.le)
    _ = 128 * μ ^ 2 * |a x| + 48 * (μ * ‖fderiv ℝ a x‖) + 6 * ‖iteratedFDeriv ℝ 2 a x‖ +
          μ⁻¹ * ‖iteratedFDeriv ℝ 3 a x‖ := by field_simp; ring
    _ ≤ 128 * (μ ^ 2 * |a x| + μ * ‖fderiv ℝ a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ +
          μ⁻¹ * ‖iteratedFDeriv ℝ 3 a x‖) := by linarith

private lemma norm_iteratedFDeriv_gradient_eq {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (gradient v) x‖ = ‖iteratedFDeriv ℝ (k + 1) v x‖ := by
  have hgrad : gradient v =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ v := rfl
  rw [hgrad, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_fderiv]

private lemma contDiffAt_gradient {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {k : ℕ} (hv : ContDiffAt ℝ (k + 1) v x) :
    ContDiffAt ℝ k (gradient v) x :=
  hv.gradient_right (m := k) (by simp)

private lemma contDiffAt_corrugationV_sub {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {k : ℕ} (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun y ↦ corrugationV a ξ μ v y - v y) x := by
  have hfn : (fun y ↦ corrugationV a ξ μ v y - v y) =
      fun y ↦ μ⁻¹ * (a y * phi1 (μ * ⟪y, ξ⟫_ℝ)) := by
    ext y; rw [corrugationV_apply, add_sub_cancel_left, gamma1_eq_mul_phi1]
  rw [hfn]
  exact contDiffAt_const.mul (ha.mul (contDiffAt_phi1_comp ξ μ k x))

private lemma norm_iteratedFDeriv_one_a_sq_le {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (ha : ContDiffAt ℝ 1 a x) :
    ‖iteratedFDeriv ℝ 1 (fun y ↦ a y * a y) x‖ ≤ 2 * |a x| * ‖fderiv ℝ a x‖ := by
  have hmul := norm_iteratedFDeriv_one_mul_le ha ha
  rw [norm_iteratedFDeriv_one (f := a)] at hmul
  linarith

private lemma norm_iteratedFDeriv_two_a_sq_le {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (ha : ContDiffAt ℝ 2 a x) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ a y * a y) x‖ ≤
      2 * |a x| * ‖iteratedFDeriv ℝ 2 a x‖ + 2 * ‖fderiv ℝ a x‖ ^ 2 := by
  have hmul := norm_iteratedFDeriv_two_mul_le ha ha
  rw [norm_iteratedFDeriv_one (f := a)] at hmul
  linarith [sq (‖fderiv ℝ a x‖)]

private lemma norm_iteratedFDeriv_smul_const_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin n)) {k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ k f x) :
    ‖iteratedFDeriv ℝ k (fun y ↦ f y • ξ) x‖ ≤ ‖ξ‖ * ‖iteratedFDeriv ℝ k f x‖ := by
  refine (((ContinuousLinearMap.id ℝ ℝ).smulRight ξ).norm_iteratedFDeriv_comp_left hf
    (le_refl (k : ℕ∞ω))).trans ?_
  gcongr; rw [ContinuousLinearMap.norm_smulRight_apply]; simp

private lemma corrugationW_sub_eq {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    (fun y ↦ corrugationW a ξ μ v w y - w y) =
      -(fun y ↦ (corrugationV a ξ μ v y - v y) • gradient v y) +
        (fun y ↦ (μ⁻¹ * ((a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ))) • ξ) := by
  ext y i
  rw [Pi.add_apply, Pi.neg_apply, corrugationW_apply, corrugationV_apply, add_sub_cancel_left,
    toLp_fderiv_eq_gradient, gamma2_eq_mul_phi2]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, sq]
  ring

/-- Pointwise $C^0$ bound on `corrugationW a ξ μ v w - w`. -/
theorem norm_corrugationW_sub_le {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ} (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) :
    ‖corrugationW a ξ μ v w x - w x‖ ≤ μ⁻¹ * (|a x| * ‖fderiv ℝ v x‖ + |a x| ^ 2) := by
  have h1 : ‖corrugationW a ξ μ v w x - w x‖ ≤
      ‖(μ⁻¹ * gamma1 (a x) (μ * ⟪x, ξ⟫_ℝ)) • gradient v x‖ +
        ‖(μ⁻¹ * gamma2 (a x) (μ * ⟪x, ξ⟫_ℝ)) • ξ‖ := by
    have heq : corrugationW a ξ μ v w x - w x =
        -((μ⁻¹ * gamma1 (a x) (μ * ⟪x, ξ⟫_ℝ)) • gradient v x) +
          (μ⁻¹ * gamma2 (a x) (μ * ⟪x, ξ⟫_ℝ)) • ξ := by
      ext i
      rw [corrugationW_apply, toLp_fderiv_eq_gradient]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    simpa [norm_neg] using norm_add_le
      (-((μ⁻¹ * gamma1 (a x) (μ * ⟪x, ξ⟫_ℝ)) • gradient v x))
      ((μ⁻¹ * gamma2 (a x) (μ * ⟪x, ξ⟫_ℝ)) • ξ)
  have hterm1 :
      ‖(μ⁻¹ * gamma1 (a x) (μ * ⟪x, ξ⟫_ℝ)) • gradient v x‖ ≤ μ⁻¹ * |a x| * ‖fderiv ℝ v x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hμ),
      TauCeti.norm_gradient_eq_norm_fderiv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_gamma1_le (a x) _) (inv_nonneg.mpr hμ.le)) (norm_nonneg _)
  have hterm2 : ‖(μ⁻¹ * gamma2 (a x) (μ * ⟪x, ξ⟫_ℝ)) • ξ‖ ≤ μ⁻¹ * |a x| ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hμ)]
    have hg2 : μ⁻¹ * |gamma2 (a x) (μ * ⟪x, ξ⟫_ℝ)| ≤ μ⁻¹ * |a x| ^ 2 := by
      simpa [sq_abs] using mul_le_mul_of_nonneg_left (abs_gamma2_le (a x) (μ * ⟪x, ξ⟫_ℝ))
        (inv_nonneg.mpr hμ.le)
    exact (mul_le_mul_of_nonneg_left hξ (by positivity)).trans_eq (mul_one _) |>.trans hg2
  calc ‖corrugationW a ξ μ v w x - w x‖
      ≤ μ⁻¹ * |a x| * ‖fderiv ℝ v x‖ + μ⁻¹ * |a x| ^ 2 := h1.trans (add_le_add hterm1 hterm2)
    _ = μ⁻¹ * (|a x| * ‖fderiv ℝ v x‖ + |a x| ^ 2) := by ring

/-- Pointwise $C^1$ bound on `corrugationW a ξ μ v w - w`. -/
theorem norm_fderiv_corrugationW_sub_le {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (ha : ContDiffAt ℝ 1 a x) (hv : ContDiffAt ℝ 2 v x) (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) :
    ‖fderiv ℝ (fun y ↦ corrugationW a ξ μ v w y - w y) x‖ ≤
      2 * (|a x| * ‖fderiv ℝ v x‖ + μ⁻¹ * ‖fderiv ℝ a x‖ * ‖fderiv ℝ v x‖ +
        μ⁻¹ * |a x| * ‖iteratedFDeriv ℝ 2 v x‖ + |a x| ^ 2 + μ⁻¹ * |a x| * ‖fderiv ℝ a x‖) := by
  rw [← norm_iteratedFDeriv_one, corrugationW_sub_eq]
  have hVsub := contDiffAt_corrugationV_sub (k := 1) ξ μ v ha
  have hgrad := contDiffAt_gradient (k := 1) hv
  have h1c : ContDiffAt ℝ 1 (-(fun y ↦ (corrugationV a ξ μ v y - v y) • gradient v y)) x :=
    (hVsub.smul hgrad).neg
  have ha2 : ContDiffAt ℝ 1 (fun y ↦ a y * a y) x := ha.mul ha
  have h2s : ContDiffAt ℝ 1 (fun y ↦ μ⁻¹ * ((a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ))) x :=
    contDiffAt_const.mul (ha2.mul (contDiffAt_phi2_comp ξ μ 1 x))
  have h2c : ContDiffAt ℝ 1 (fun y ↦ (μ⁻¹ * ((a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ))) • ξ) x :=
    h2s.smul contDiffAt_const
  rw [iteratedFDeriv_add_apply h1c h2c]
  have hterm1 :
      ‖iteratedFDeriv ℝ 1 (-(fun y ↦ (corrugationV a ξ μ v y - v y) • gradient v y)) x‖ ≤
        2 * |a x| * ‖fderiv ℝ v x‖ + 2 * μ⁻¹ * ‖fderiv ℝ a x‖ * ‖fderiv ℝ v x‖ +
          μ⁻¹ * |a x| * ‖iteratedFDeriv ℝ 2 v x‖ := by
    rw [iteratedFDeriv_neg_apply, norm_neg]
    have hsm := contDiffAt_norm_iteratedFDeriv_smul_le hVsub hgrad
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, show (1 - 1 : ℕ) = 0 from rfl]
      at hsm
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
      norm_iteratedFDeriv_zero, Real.norm_eq_abs, norm_iteratedFDeriv_gradient_eq] at hsm
    rw [TauCeti.norm_gradient_eq_norm_fderiv] at hsm
    calc ‖iteratedFDeriv ℝ 1 (fun y ↦ (corrugationV a ξ μ v y - v y) • gradient v y) x‖
        ≤ (μ⁻¹ * |a x|) * ‖iteratedFDeriv ℝ 2 v x‖ +
            (2 * (|a x| + μ⁻¹ * ‖fderiv ℝ a x‖)) * ‖fderiv ℝ v x‖ :=
          hsm.trans (add_le_add (mul_le_mul_of_nonneg_right (abs_corrugationV_sub_le a ξ v x hμ)
            (norm_nonneg _)) (mul_le_mul_of_nonneg_right
            (norm_iteratedFDeriv_one_corrugationV_sub_raw v ha hξ hμ) (norm_nonneg _)))
      _ = 2 * |a x| * ‖fderiv ℝ v x‖ + 2 * μ⁻¹ * ‖fderiv ℝ a x‖ * ‖fderiv ℝ v x‖ +
            μ⁻¹ * |a x| * ‖iteratedFDeriv ℝ 2 v x‖ := by ring
  have hterm2 : ‖iteratedFDeriv ℝ 1
      (fun y ↦ (μ⁻¹ * ((a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ))) • ξ) x‖ ≤
      |a x| ^ 2 + 2 * μ⁻¹ * |a x| * ‖fderiv ℝ a x‖ := by
    have hsc := (norm_iteratedFDeriv_smul_const_le ξ h2s).trans
      (mul_le_of_le_one_left (norm_nonneg _) hξ)
    rw [show (fun y ↦ μ⁻¹ * ((a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ))) =
        fun y ↦ μ⁻¹ • ((a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ)) from rfl,
      iteratedFDeriv_const_smul_apply' (ha2.mul (contDiffAt_phi2_comp ξ μ 1 x)),
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ)] at hsc
    have hmul := norm_iteratedFDeriv_one_mul_le ha2 (contDiffAt_phi2_comp ξ μ 1 x)
    rw [abs_mul, ← sq, ← norm_iteratedFDeriv_one (f := fun y ↦ a y * a y)] at hmul
    have hmul2 : ‖iteratedFDeriv ℝ 1 (fun y ↦ (a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ)) x‖ ≤
        |a x| ^ 2 * μ + (2 * |a x| * ‖fderiv ℝ a x‖) * 1 :=
      hmul.trans (add_le_add
        (mul_le_mul_of_nonneg_left (norm_fderiv_phi2_comp_le hξ hμ x) (sq_nonneg _))
        (mul_le_mul (norm_iteratedFDeriv_one_a_sq_le ha) (abs_phi2_comp_le_one hξ hμ x)
          (abs_nonneg _) (by positivity)))
    calc ‖iteratedFDeriv ℝ 1 (fun y ↦ (μ⁻¹ * ((a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ))) • ξ) x‖
        ≤ μ⁻¹ * (|a x| ^ 2 * μ + (2 * |a x| * ‖fderiv ℝ a x‖) * 1) :=
          hsc.trans (mul_le_mul_of_nonneg_left hmul2 (inv_nonneg.mpr hμ.le))
      _ = |a x| ^ 2 + 2 * μ⁻¹ * |a x| * ‖fderiv ℝ a x‖ := by field_simp
  have hp1 : 0 ≤ μ⁻¹ * |a x| * ‖iteratedFDeriv ℝ 2 v x‖ := by positivity
  have hp2 : 0 ≤ |a x| ^ 2 := sq_nonneg _
  linarith [(norm_add_le
    (iteratedFDeriv ℝ 1 (-(fun y ↦ (corrugationV a ξ μ v y - v y) • gradient v y)) x)
    (iteratedFDeriv ℝ 1 (fun y ↦ (μ⁻¹ * ((a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ))) • ξ) x)).trans
    (add_le_add hterm1 hterm2)]

/-- Pointwise $C^2$ bound on `corrugationW a ξ μ v w - w`. -/
theorem norm_iteratedFDeriv_two_corrugationW_sub_le {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} {μ : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (ha : ContDiffAt ℝ 2 a x) (hv : ContDiffAt ℝ 3 v x) (hξ : ‖ξ‖ ≤ 1) (hμ : 0 < μ) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ corrugationW a ξ μ v w y - w y) x‖ ≤
      16 * (μ * |a x| * ‖fderiv ℝ v x‖ + ‖fderiv ℝ a x‖ * ‖fderiv ℝ v x‖ +
        |a x| * ‖iteratedFDeriv ℝ 2 v x‖ + μ⁻¹ * ‖iteratedFDeriv ℝ 2 a x‖ * ‖fderiv ℝ v x‖ +
        μ⁻¹ * ‖fderiv ℝ a x‖ * ‖iteratedFDeriv ℝ 2 v x‖ +
        μ⁻¹ * |a x| * ‖iteratedFDeriv ℝ 3 v x‖ + μ * |a x| ^ 2 +
        |a x| * ‖fderiv ℝ a x‖ + μ⁻¹ * ‖fderiv ℝ a x‖ ^ 2 +
        μ⁻¹ * |a x| * ‖iteratedFDeriv ℝ 2 a x‖) := by
  rw [corrugationW_sub_eq]
  have hVsub := contDiffAt_corrugationV_sub (k := 2) ξ μ v ha
  have hgrad := contDiffAt_gradient (k := 2) hv
  have h1c : ContDiffAt ℝ 2 (-(fun y ↦ (corrugationV a ξ μ v y - v y) • gradient v y)) x :=
    (hVsub.smul hgrad).neg
  have ha2 : ContDiffAt ℝ 2 (fun y ↦ a y * a y) x := ha.mul ha
  have h2s : ContDiffAt ℝ 2 (fun y ↦ μ⁻¹ * ((a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ))) x :=
    contDiffAt_const.mul (ha2.mul (contDiffAt_phi2_comp ξ μ 2 x))
  have h2c : ContDiffAt ℝ 2 (fun y ↦ (μ⁻¹ * ((a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ))) • ξ) x :=
    h2s.smul contDiffAt_const
  rw [iteratedFDeriv_add_apply h1c h2c]
  have hterm1 :
      ‖iteratedFDeriv ℝ 2 (-(fun y ↦ (corrugationV a ξ μ v y - v y) • gradient v y)) x‖ ≤
        16 * μ * |a x| * ‖fderiv ℝ v x‖ + 4 * ‖fderiv ℝ a x‖ * ‖fderiv ℝ v x‖ +
          μ⁻¹ * ‖iteratedFDeriv ℝ 2 a x‖ * ‖fderiv ℝ v x‖ +
          4 * |a x| * ‖iteratedFDeriv ℝ 2 v x‖ +
          4 * μ⁻¹ * ‖fderiv ℝ a x‖ * ‖iteratedFDeriv ℝ 2 v x‖ +
          μ⁻¹ * |a x| * ‖iteratedFDeriv ℝ 3 v x‖ := by
    rw [iteratedFDeriv_neg_apply, norm_neg]
    have hsm := contDiffAt_norm_iteratedFDeriv_smul_le hVsub hgrad
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero,
      show (2 - 1 : ℕ) = 1 from rfl, show (2 - 2 : ℕ) = 0 from rfl,
      show (2 : ℕ).choose 1 = 2 from rfl] at hsm
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, one_mul,
      norm_iteratedFDeriv_zero, Real.norm_eq_abs, norm_iteratedFDeriv_gradient_eq] at hsm
    rw [TauCeti.norm_gradient_eq_norm_fderiv] at hsm
    have hv1 := norm_iteratedFDeriv_one_corrugationV_sub_raw v (ha.of_le (by norm_num)) hξ hμ
    calc ‖iteratedFDeriv ℝ 2 (fun y ↦ (corrugationV a ξ μ v y - v y) • gradient v y) x‖
        ≤ (μ⁻¹ * |a x|) * ‖iteratedFDeriv ℝ 3 v x‖ +
            2 * (2 * (|a x| + μ⁻¹ * ‖fderiv ℝ a x‖)) * ‖iteratedFDeriv ℝ 2 v x‖ +
            (16 * μ * |a x| + 4 * ‖fderiv ℝ a x‖ + μ⁻¹ * ‖iteratedFDeriv ℝ 2 a x‖) *
              ‖fderiv ℝ v x‖ :=
          hsm.trans (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_right (abs_corrugationV_sub_le a ξ v x hμ) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv1 zero_le_two)
              (norm_nonneg _)))
            (mul_le_mul_of_nonneg_right (norm_iteratedFDeriv_two_corrugationV_sub_raw v ha hξ hμ)
              (norm_nonneg _)))
      _ = 16 * μ * |a x| * ‖fderiv ℝ v x‖ + 4 * ‖fderiv ℝ a x‖ * ‖fderiv ℝ v x‖ +
            μ⁻¹ * ‖iteratedFDeriv ℝ 2 a x‖ * ‖fderiv ℝ v x‖ +
            4 * |a x| * ‖iteratedFDeriv ℝ 2 v x‖ +
            4 * μ⁻¹ * ‖fderiv ℝ a x‖ * ‖iteratedFDeriv ℝ 2 v x‖ +
            μ⁻¹ * |a x| * ‖iteratedFDeriv ℝ 3 v x‖ := by ring
  have hterm2 : ‖iteratedFDeriv ℝ 2
      (fun y ↦ (μ⁻¹ * ((a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ))) • ξ) x‖ ≤
      16 * μ * |a x| ^ 2 + 4 * |a x| * ‖fderiv ℝ a x‖ +
        2 * μ⁻¹ * ‖iteratedFDeriv ℝ 2 a x‖ * |a x| + 2 * μ⁻¹ * ‖fderiv ℝ a x‖ ^ 2 := by
    have hsc := (norm_iteratedFDeriv_smul_const_le ξ h2s).trans
      (mul_le_of_le_one_left (norm_nonneg _) hξ)
    rw [show (fun y ↦ μ⁻¹ * ((a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ))) =
        fun y ↦ μ⁻¹ • ((a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ)) from rfl,
      iteratedFDeriv_const_smul_apply' (ha2.mul (contDiffAt_phi2_comp ξ μ 2 x)),
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ)] at hsc
    have hmul := norm_iteratedFDeriv_two_mul_le ha2 (contDiffAt_phi2_comp ξ μ 2 x)
    rw [abs_mul, ← sq, ← norm_iteratedFDeriv_one (f := fun y ↦ a y * a y)] at hmul
    have ha1 := norm_iteratedFDeriv_one_a_sq_le (ha.of_le (by norm_num))
    have hmul2 : ‖iteratedFDeriv ℝ 2 (fun y ↦ (a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ)) x‖ ≤
        |a x| ^ 2 * (16 * μ ^ 2) + 2 * (2 * |a x| * ‖fderiv ℝ a x‖) * μ +
          (2 * |a x| * ‖iteratedFDeriv ℝ 2 a x‖ + 2 * ‖fderiv ℝ a x‖ ^ 2) * 1 :=
      hmul.trans (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_two_phi2_comp_le hξ hμ x) (sq_nonneg _))
        (mul_le_mul (mul_le_mul_of_nonneg_left ha1 zero_le_two)
          (norm_fderiv_phi2_comp_le hξ hμ x) (norm_nonneg _) (by positivity)))
        (mul_le_mul (norm_iteratedFDeriv_two_a_sq_le ha) (abs_phi2_comp_le_one hξ hμ x)
          (abs_nonneg _) (by positivity)))
    calc ‖iteratedFDeriv ℝ 2 (fun y ↦ (μ⁻¹ * ((a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ))) • ξ) x‖
        ≤ μ⁻¹ * (|a x| ^ 2 * (16 * μ ^ 2) + 2 * (2 * |a x| * ‖fderiv ℝ a x‖) * μ +
            (2 * |a x| * ‖iteratedFDeriv ℝ 2 a x‖ + 2 * ‖fderiv ℝ a x‖ ^ 2) * 1) :=
          hsc.trans (mul_le_mul_of_nonneg_left hmul2 (inv_nonneg.mpr hμ.le))
      _ = 16 * μ * |a x| ^ 2 + 4 * |a x| * ‖fderiv ℝ a x‖ +
            2 * μ⁻¹ * ‖iteratedFDeriv ℝ 2 a x‖ * |a x| + 2 * μ⁻¹ * ‖fderiv ℝ a x‖ ^ 2 := by
          field_simp; ring
  have hn1 : 0 ≤ ‖fderiv ℝ a x‖ * ‖fderiv ℝ v x‖ := by positivity
  have hn2 : 0 ≤ |a x| * ‖iteratedFDeriv ℝ 2 v x‖ := by positivity
  have hn3 : 0 ≤ μ⁻¹ * ‖iteratedFDeriv ℝ 2 a x‖ * ‖fderiv ℝ v x‖ := by positivity
  have hn4 : 0 ≤ μ⁻¹ * ‖fderiv ℝ a x‖ * ‖iteratedFDeriv ℝ 2 v x‖ := by positivity
  have hn5 : 0 ≤ μ⁻¹ * |a x| * ‖iteratedFDeriv ℝ 3 v x‖ := by positivity
  have hn6 : 0 ≤ |a x| * ‖fderiv ℝ a x‖ := by positivity
  have hn7 : 0 ≤ μ⁻¹ * ‖fderiv ℝ a x‖ ^ 2 := by positivity
  have hn8 : 0 ≤ μ⁻¹ * |a x| * ‖iteratedFDeriv ℝ 2 a x‖ := by positivity
  linarith [(norm_add_le
    (iteratedFDeriv ℝ 2 (-(fun y ↦ (corrugationV a ξ μ v y - v y) • gradient v y)) x)
    (iteratedFDeriv ℝ 2 (fun y ↦ (μ⁻¹ * ((a y * a y) * phi2 (μ * ⟪y, ξ⟫_ℝ))) • ξ) x)).trans
    (add_le_add hterm1 hterm2)]

end PointwiseBounds

section CorrugationSequence

/-- Finite $N$-step corrugation sequence `(v_k, w_k)` for `k : Fin (N + 1)`, starting from
`corrugationStepPair a ξ μ v₀ w₀ 0 = (v₀, w₀)` and updating `(v_{i+1}, w_{i+1})` via
`(corrugationV (a i) (ξ i) (μ i) v_i, corrugationW (a i) (ξ i) (μ i) v_i w_i)`. -/
def corrugationStepPair {n N : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin n)) (μ : Fin N → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Fin (N + 1) → (EuclideanSpace ℝ (Fin n) → ℝ) ×
      (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
  Fin.induction (v₀, w₀) fun i prev ↦
    (corrugationV (a i) (ξ i) (μ i) prev.1, corrugationW (a i) (ξ i) (μ i) prev.1 prev.2)

/-- Unfolding identity for `corrugationStepPair`. -/
theorem corrugationStepPair_def {n N : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin n)) (μ : Fin N → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    corrugationStepPair a ξ μ v₀ w₀ = Fin.induction (v₀, w₀) fun i prev ↦
      (corrugationV (a i) (ξ i) (μ i) prev.1, corrugationW (a i) (ξ i) (μ i) prev.1 prev.2) := by
  unfold corrugationStepPair; rfl

/-- Initial state `k = 0` of `corrugationStepPair`. -/
@[simp, grind =]
theorem corrugationStepPair_zero {n N : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin n)) (μ : Fin N → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    corrugationStepPair a ξ μ v₀ w₀ 0 = (v₀, w₀) := by
  rw [corrugationStepPair_def]; rfl

/-- Successor step `Fin.succ i` of `corrugationStepPair`. -/
@[simp, grind =]
theorem corrugationStepPair_succ {n N : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin n)) (μ : Fin N → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    corrugationStepPair a ξ μ v₀ w₀ i.succ =
      (corrugationV (a i) (ξ i) (μ i) (corrugationStepPair a ξ μ v₀ w₀ i.castSucc).1,
        corrugationW (a i) (ξ i) (μ i) (corrugationStepPair a ξ μ v₀ w₀ i.castSucc).1
          (corrugationStepPair a ξ μ v₀ w₀ i.castSucc).2) := by
  rw [corrugationStepPair_def]; exact Fin.induction_succ _ _ i

/-- Natural compatibility with `Fin.castSucc`: restricting an `(N + 1)`-step sequence to its first
`N + 1` indices agrees with the `N`-step sequence on the truncated amplitude/direction/frequency
arrays. -/
theorem corrugationStepPair_castSucc {n N : ℕ}
    (a : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (μ : Fin (N + 1) → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : Fin (N + 1)) :
    corrugationStepPair a ξ μ v₀ w₀ k.castSucc =
      corrugationStepPair (fun i ↦ a i.castSucc) (fun i ↦ ξ i.castSucc) (fun i ↦ μ i.castSucc)
        v₀ w₀ k := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih => rw [← Fin.succ_castSucc, corrugationStepPair_succ, corrugationStepPair_succ, ih]

/-- Pointwise zero-amplitude preservation across `k` corrugation steps: if `a i x = 0` for all `i`,
then `(step k).1 x = v₀ x` and `(step k).2 x = w₀ x` for every `k : Fin (N + 1)`. -/
theorem corrugationStepPair_eq_of_amp_zero {n N : ℕ}
    {a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin n)) (μ : Fin N → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (ha : ∀ i : Fin N, a i x = 0) (k : Fin (N + 1)) :
    ((corrugationStepPair a ξ μ v₀ w₀ k).1 x, (corrugationStepPair a ξ μ v₀ w₀ k).2 x) =
      (v₀ x, w₀ x) := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [corrugationStepPair_succ]; dsimp only
    rw [corrugationV_eq_of_amp_zero _ _ _ (ha i), corrugationW_eq_of_amp_zero _ _ _ _ (ha i),
      (Prod.mk.inj ih).1, (Prod.mk.inj ih).2]

/-- Neighborhood zero-amplitude congruence across `k` corrugation steps: if `a i =ᶠ[𝓝 x] 0` for
all `i`, then `(step k).1 =ᶠ[𝓝 x] v₀` and `(step k).2 =ᶠ[𝓝 x] w₀`. -/
theorem corrugationStepPair_congr_nhds_of_amp_zero {n N : ℕ}
    {a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin n)) (μ : Fin N → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (ha : ∀ i : Fin N, a i =ᶠ[𝓝 x] 0) (k : Fin (N + 1)) :
    (corrugationStepPair a ξ μ v₀ w₀ k).1 =ᶠ[𝓝 x] v₀ ∧
      (corrugationStepPair a ξ μ v₀ w₀ k).2 =ᶠ[𝓝 x] w₀ := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [corrugationStepPair_succ]
    exact ⟨(corrugationV_congr_nhds_of_amp_zero (ξ i) (μ i)
        (corrugationStepPair a ξ μ v₀ w₀ i.castSucc).1 (ha i)).trans ih.1,
      (corrugationW_congr_nhds_of_amp_zero (ξ i) (μ i)
        (corrugationStepPair a ξ μ v₀ w₀ i.castSucc).1
        (corrugationStepPair a ξ μ v₀ w₀ i.castSucc).2 (ha i)).trans ih.2⟩

/-- General `C^{m+1}` / `C^m` regularity preservation on an open set `Ω` across all steps
`k : Fin (N + 1)` of `corrugationStepPair`. -/
theorem contDiffOn_corrugationStepPair {n N : ℕ} {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin n)) (μ : Fin N → ℝ)
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i : Fin N, ContDiffOn ℝ (m + 1 : ℕ) (a i) Ω)
    (hv₀ : ContDiffOn ℝ (m + 1 : ℕ) v₀ Ω) (hw₀ : ContDiffOn ℝ m w₀ Ω) (k : Fin (N + 1)) :
    ContDiffOn ℝ (m + 1 : ℕ) (corrugationStepPair a ξ μ v₀ w₀ k).1 Ω ∧
      ContDiffOn ℝ m (corrugationStepPair a ξ μ v₀ w₀ k).2 Ω := by
  induction k using Fin.induction with
  | zero => rw [corrugationStepPair_zero]; exact ⟨hv₀, hw₀⟩
  | succ i ih =>
    rw [corrugationStepPair_succ]
    exact ⟨contDiffOn_corrugationV (k := (m + 1 : ℕ)) (ξ i) (μ i) (ha i) ih.1,
      contDiffOn_corrugationW (ξ i) (μ i) ((ha i).of_le (by norm_cast; omega))
        (by simpa using ih.1) ih.2 hΩ⟩

/-- `C³` / `C²` regularity preservation on an open set `Ω` across all steps `k : Fin (N + 1)` of
`corrugationStepPair`. -/
theorem contDiffOn_corrugationStepPair_three_two {n N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin n)) (μ : Fin N → ℝ)
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i : Fin N, ContDiffOn ℝ 3 (a i) Ω)
    (hv₀ : ContDiffOn ℝ 3 v₀ Ω) (hw₀ : ContDiffOn ℝ 2 w₀ Ω) (k : Fin (N + 1)) :
    ContDiffOn ℝ 3 (corrugationStepPair a ξ μ v₀ w₀ k).1 Ω ∧
      ContDiffOn ℝ 2 (corrugationStepPair a ξ μ v₀ w₀ k).2 Ω :=
  contDiffOn_corrugationStepPair (m := 2) hΩ ξ μ ha hv₀ hw₀ k

/-- Pointwise `ContDiffAt ℝ 2` / `ContDiffAt ℝ 1` preservation across all steps `k : Fin (N + 1)`
of `corrugationStepPair`. -/
theorem contDiffAt_corrugationStepPair_two_one {n N : ℕ}
    {a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin n)) (μ : Fin N → ℝ)
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (ha : ∀ i : Fin N, ContDiffAt ℝ 2 (a i) x)
    (hv₀ : ContDiffAt ℝ 2 v₀ x) (hw₀ : ContDiffAt ℝ 1 w₀ x) (k : Fin (N + 1)) :
    ContDiffAt ℝ 2 (corrugationStepPair a ξ μ v₀ w₀ k).1 x ∧
      ContDiffAt ℝ 1 (corrugationStepPair a ξ μ v₀ w₀ k).2 x := by
  induction k using Fin.induction with
  | zero => rw [corrugationStepPair_zero]; exact ⟨hv₀, hw₀⟩
  | succ i ih =>
    obtain ⟨U₁, hU₁, haU⟩ := (ha i).contDiffOn (m := (2 : ℕ)) le_rfl (by simp)
    obtain ⟨U₂, hU₂, hvU⟩ := ih.1.contDiffOn (m := (2 : ℕ)) le_rfl (by simp)
    obtain ⟨U₃, hU₃, hwU⟩ := ih.2.contDiffOn (m := (1 : ℕ)) le_rfl (by simp)
    obtain ⟨V, hVsub, hVopen, hxV⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem hU₁ hU₂) hU₃)
    have haV : ContDiffOn ℝ (2 : ℕ) (a i) V := haU.mono fun _ hy ↦ (hVsub hy).1.1
    have hvV : ContDiffOn ℝ ((1 : ℕ) + 1) (corrugationStepPair a ξ μ v₀ w₀ i.castSucc).1 V :=
      hvU.mono fun _ hy ↦ (hVsub hy).1.2
    have hwV : ContDiffOn ℝ (1 : ℕ) (corrugationStepPair a ξ μ v₀ w₀ i.castSucc).2 V :=
      hwU.mono fun _ hy ↦ (hVsub hy).2
    rw [corrugationStepPair_succ]
    exact ⟨(contDiffOn_corrugationV (k := (2 : ℕ)) (ξ i) (μ i) haV hvV).contDiffAt
        (hVopen.mem_nhds hxV),
      (contDiffOn_corrugationW (k := 1) (ξ i) (μ i) (haV.of_le (by norm_num))
        hvV hwV hVopen).contDiffAt (hVopen.mem_nhds hxV)⟩

/-- Continuity preservation on `closure Ω` across all steps `k : Fin (N + 1)` when `a i` are
supported inside closed subsets of the open domain `Ω` and `v₀, a i` are `C¹` on `Ω`. -/
theorem continuousOn_corrugationStepPair_of_support_subset {n N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin n)) (μ : Fin N → ℝ)
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (ha_cont : ∀ i : Fin N, ContinuousOn (a i) (closure Ω))
    (ha_diff : ∀ i : Fin N, ContDiffOn ℝ 1 (a i) Ω)
    (hv₀_cont : ContinuousOn v₀ (closure Ω)) (hv₀_diff : ContDiffOn ℝ 1 v₀ Ω)
    (hw₀_cont : ContinuousOn w₀ (closure Ω))
    (hsupp : ∀ i : Fin N, ∃ K ⊆ Ω, IsClosed K ∧ ∀ x ∈ closure Ω \ K, a i x = 0)
    (k : Fin (N + 1)) :
    ContinuousOn (corrugationStepPair a ξ μ v₀ w₀ k).1 (closure Ω) ∧
      ContinuousOn (corrugationStepPair a ξ μ v₀ w₀ k).2 (closure Ω) := by
  have hv_diff : ∀ j : Fin (N + 1), ContDiffOn ℝ 1 (corrugationStepPair a ξ μ v₀ w₀ j).1 Ω :=
    fun j ↦ Fin.induction (by rw [corrugationStepPair_zero]; exact hv₀_diff)
      (fun i ih ↦ by
        rw [corrugationStepPair_succ]
        exact contDiffOn_corrugationV (k := 1) (ξ i) (μ i) (ha_diff i) ih) j
  induction k using Fin.induction with
  | zero => rw [corrugationStepPair_zero]; exact ⟨hv₀_cont, hw₀_cont⟩
  | succ i ih =>
    rw [corrugationStepPair_succ]
    exact ⟨continuousOn_corrugationV (ξ i) (μ i) (ha_cont i) ih.1,
      continuousOn_corrugationW_of_support_subset hΩ (ξ i) (μ i) (ha_cont i)
        (hv_diff i.castSucc) ih.2 (hsupp i)⟩

/-- Telescoping matrix error identity across `N` corrugation steps:
`(∑ i : Fin N, (a i x) ^ 2 • rankOneMat (ξ i)) + ((1 / 2) • gradOuter v₀ x + symGrad w₀ x) -
  ((1 / 2) • gradOuter v_N x + symGrad w_N x) =
  ∑ i : Fin N, Matrix.of (corrugationError (a i) (ξ i) (μ i) (step i.castSucc).1 x)`. -/
theorem corrugationStepPair_telescoping_identity {n N : ℕ}
    {a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (ξ : Fin N → EuclideanSpace ℝ (Fin n))
    {μ : Fin N → ℝ} {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i : Fin N, ContDiffAt ℝ 2 (a i) x) (hv₀ : ContDiffAt ℝ 2 v₀ x)
    (hw₀ : ContDiffAt ℝ 1 w₀ x) (hμ : ∀ i : Fin N, μ i ≠ 0) :
    (∑ i : Fin N, (a i x) ^ 2 • rankOneMat (ξ i)) +
        ((1 / 2 : ℝ) • gradOuter v₀ x + symGrad w₀ x) -
        ((1 / 2 : ℝ) • gradOuter (corrugationStepPair a ξ μ v₀ w₀ (Fin.last N)).1 x +
          symGrad (corrugationStepPair a ξ μ v₀ w₀ (Fin.last N)).2 x) =
      ∑ i : Fin N, Matrix.of (corrugationError (a i) (ξ i) (μ i)
        (corrugationStepPair a ξ μ v₀ w₀ i.castSucc).1 x) := by
  induction N with
  | zero => simp
  | succ M ih =>
    let a' : Fin M → EuclideanSpace ℝ (Fin n) → ℝ := fun i ↦ a i.castSucc
    let ξ' : Fin M → EuclideanSpace ℝ (Fin n) := fun i ↦ ξ i.castSucc
    let μ' : Fin M → ℝ := fun i ↦ μ i.castSucc
    have hprev := ih (a := a') (ξ := ξ') (μ := μ') (fun i ↦ ha i.castSucc) (fun i ↦ hμ i.castSucc)
    have hcast : ∀ k : Fin (M + 1),
        corrugationStepPair a' ξ' μ' v₀ w₀ k = corrugationStepPair a ξ μ v₀ w₀ k.castSucc :=
      fun k ↦ (corrugationStepPair_castSucc a ξ μ v₀ w₀ k).symm
    rw [hcast (Fin.last M)] at hprev
    simp only [hcast] at hprev
    have hreg := contDiffAt_corrugationStepPair_two_one ξ μ ha hv₀ hw₀ (Fin.last M).castSucc
    have hlast := corrugation_error_matrix_identity (ξ (Fin.last M))
      ((ha (Fin.last M)).of_le one_le_two) hreg.1 hreg.2 (hμ (Fin.last M))
    have hstep_last : corrugationStepPair a ξ μ v₀ w₀ (Fin.last (M + 1)) =
        (corrugationV (a (Fin.last M)) (ξ (Fin.last M)) (μ (Fin.last M))
            (corrugationStepPair a ξ μ v₀ w₀ (Fin.last M).castSucc).1,
          corrugationW (a (Fin.last M)) (ξ (Fin.last M)) (μ (Fin.last M))
            (corrugationStepPair a ξ μ v₀ w₀ (Fin.last M).castSucc).1
            (corrugationStepPair a ξ μ v₀ w₀ (Fin.last M).castSucc).2) := by
      rw [← Fin.succ_last, corrugationStepPair_succ]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hstep_last, ← hprev, ← hlast]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply]
    ring

end CorrugationSequence

end Papers.arxiv_2403_09356

end

end

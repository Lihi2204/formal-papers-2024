module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Lampariello, Simone Sagratella,
   Valerio Giuseppe Sasso, Vladimir Shikhman, "Scalarization via utility functions in
   multi-objective optimization", arXiv:2401.13831, https://arxiv.org/abs/2401.13831. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ClusterSet
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2401_13831.Algorithm
public import Papers.arxiv_2401_13831.CobbDouglas
public import Papers.arxiv_2401_13831.Defs
public import Papers.arxiv_2401_13831.Framework

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4 Algorithmic Errata Counterexamples

Compiling counterexamples on genuine `Mathlib`/`TauCeti`/`PaperLib` carriers demonstrating the
necessity of the repaired Section 4 hypotheses in `README.md#formalization-notes` under
standard Lean axioms. Section 3 counterexamples live in
`Papers/arxiv_2401_13831/Counterexamples.lean`.

## Main declarations

- `Papers.arxiv_2401_13831.counterexample_armijo_lipschitz_requires_mem`
  (`\label{th: algorithm results}` (iv)).
- `Papers.arxiv_2401_13831.counterexample_convergence_requires_alphaBase_lower_bound`.

## Source correspondence

- `main3.tex` (`arXiv:2401.13831`, Section 4).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_13831

open Filter Set Topology
open scoped Gradient InnerProductSpace NNReal

section AlgorithmCounterexamples

/-- Counterexample for `\label{th: algorithm results}` (iv): even with closed convex `K`,
convex `f`, Slater point `x0`, `L`-Lipschitz gradient on `L_{x0}`, projected-gradient direction
`dk = Optimization.metricProj K (xk + (1 / β) • ∇ hReal xk) - xk` with `xk + dk ∈ K`, and
`0 < α ≤ 2 * (1 - γ) * β / L`, `IsArmijoStep` fails when `xk + α • dk ∉ K` (`α > 1`). -/
theorem counterexample_armijo_lipschitz_requires_mem :
    let K : Set ℝ := Icc 0 1
    let f : ℝ → Fin 1 → ℝ := fun x _ ↦ (x - 1 / 2) ^ 4 + 10 * x
    let a : Fin 1 → ℝ := fun _ ↦ 10
    let u : (Fin 1 → ℝ) → EReal := uCD (fun _ ↦ 1)
    let x0 : ℝ := 1 / 2
    let xk : ℝ := 1 / 2
    let dk : ℝ := -(1 / 2)
    let L : ℝ := 3
    let β : ℝ := 20
    let γ : ℝ := 1 / 2
    let α : ℝ := 5
    IsClosed K ∧ Convex ℝ K ∧ Bornology.IsBounded (disagFeasibleSet K f a) ∧
      (∀ j, ConvexOn ℝ K (fun x ↦ f x j)) ∧ IsSlaterPoint K f a x0 ∧
      xk ∈ {x ∈ K | scalarObj u a f x0 ≤ scalarObj u a f x} ∧
      dk = Optimization.metricProj K
        (xk + (1 / β) • ∇ (fun w ↦ (scalarObj u a f w).toReal) xk) - xk ∧
      xk + dk ∈ K ∧ xk + α • dk ∉ K ∧
      (∀ y ∈ {x ∈ K | scalarObj u a f x0 ≤ scalarObj u a f x},
        ∀ z ∈ {x ∈ K | scalarObj u a f x0 ≤ scalarObj u a f x},
          ‖∇ (fun w ↦ (scalarObj u a f w).toReal) y -
            ∇ (fun w ↦ (scalarObj u a f w).toReal) z‖ ≤ L * ‖y - z‖) ∧
      β * ‖dk‖ ^ 2 ≤ ⟪∇ (fun w ↦ (scalarObj u a f w).toReal) xk, dk⟫_ℝ ∧
      0 < α ∧ α ≤ 2 * (1 - γ) * β / L ∧
      ¬ IsArmijoStep u a f γ α xk dk := by
  intro K f a u x0 xk dk L β γ α
  have hu_pos : ∀ z ∈ Ioo (-(1 / 4 : ℝ)) (3 / 4),
      (scalarObj u a f z).toReal = 10 - ((z - 1 / 2) ^ 4 + 10 * z) := fun z hz ↦ by
    have hsq : (z - 1 / 2) ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
    have hpow : (z - 1 / 2) ^ 4 ≤ 1 := by
      have hsq_nn : 0 ≤ (z - 1 / 2) ^ 2 := sq_nonneg _
      nlinarith
    have hnn : a - f z ∈ nonnegOrthant (Fin 1) := mem_nonnegOrthant_iff.mpr fun _ ↦ by
      simp only [Pi.sub_apply, a, f]; linarith [hz.2]
    rw [scalarObj_apply]
    dsimp [u]
    rw [uCD_toReal_of_mem hnn, Fin.prod_univ_one]
    simp [a, f]
  have hgrad_real : ∀ z ∈ Ioo (-(1 / 4 : ℝ)) (3 / 4),
      ∇ (fun w ↦ (scalarObj u a f w).toReal) z = -4 * (z - 1 / 2) ^ 3 - 10 := fun z hz ↦ by
    let g : ℝ → ℝ := fun w ↦ 10 - ((w - 1 / 2) ^ 4 + 10 * w)
    have hsub : HasDerivAt (fun w : ℝ ↦ w - 1 / 2) 1 z := by
      simpa using (hasDerivAt_id z).sub_const (1 / 2 : ℝ)
    have hpow : HasDerivAt (fun w : ℝ ↦ (w - 1 / 2) ^ 4) (4 * (z - 1 / 2) ^ 3) z := by
      simpa using hsub.fun_pow 4
    have hlin : HasDerivAt (fun w : ℝ ↦ 10 * w) 10 z := by
      simpa using (hasDerivAt_id z).const_mul 10
    have hderiv : HasDerivAt g (-4 * (z - 1 / 2) ^ 3 - 10) z := by
      simpa [g] using ((hasDerivAt_const z 10).fun_sub (hpow.fun_add hlin)).congr_deriv (by ring)
    have hev : (fun w ↦ (scalarObj u a f w).toReal) =ᶠ[𝓝 z] g := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
      exact hu_pos w hw
    simpa using (hderiv.congr_of_eventuallyEq hev).hasGradientAt.gradient
  have hx0_nn : a - f x0 ∈ nonnegOrthant (Fin 1) := mem_nonnegOrthant_iff.mpr fun _ ↦ by
    simp [a, f, x0]; norm_num
  have hx0_val : scalarObj u a f x0 = (5 : EReal) := by
    have hr : ∏ j : Fin 1, ((a - f x0) j) ^ (1 : ℝ) = 5 := by simp [a, f, x0]; norm_num
    rw [scalarObj_apply]
    dsimp [u]
    rw [uCD_apply_of_mem hx0_nn, hr]
    rfl
  have hL_sub : ∀ y ∈ {x ∈ K | scalarObj u a f x0 ≤ scalarObj u a f x},
      y ∈ Icc (0 : ℝ) (1 / 2) := fun y ⟨hyK, hy_ge⟩ ↦ by
    by_cases hnn : a - f y ∈ nonnegOrthant (Fin 1)
    · have hval : scalarObj u a f y = ((10 - ((y - 1 / 2) ^ 4 + 10 * y) : ℝ) : EReal) := by
        rw [scalarObj_apply]; dsimp [u]; rw [uCD_apply_of_mem hnn, Fin.prod_univ_one]; simp [a, f]
      rw [hx0_val, hval] at hy_ge
      have hreal : (5 : ℝ) ≤ 10 - ((y - 1 / 2) ^ 4 + 10 * y) := EReal.coe_le_coe_iff.mp hy_ge
      have hpow_nn : 0 ≤ (y - 1 / 2) ^ 4 := by
        have hsq_nn : 0 ≤ (y - 1 / 2) ^ 2 := sq_nonneg _
        nlinarith
      exact ⟨hyK.1, by linarith⟩
    · rw [hx0_val, scalarObj_apply] at hy_ge
      dsimp [u] at hy_ge
      rw [uCD_apply_of_notMem hnn] at hy_ge
      exact absurd hy_ge (by rw [le_bot_iff]; exact EReal.coe_ne_bot _)
  have hf_conv : ∀ j, ConvexOn ℝ K (fun x ↦ f x j) := fun j ↦ by
    have hderiv_univ : ∀ z : ℝ, HasDerivAt (fun w ↦ f w j) (4 * (z - 1 / 2) ^ 3 + 10) z := by
      intro z
      have hsub : HasDerivAt (fun w : ℝ ↦ w - 1 / 2) 1 z := by
        simpa using (hasDerivAt_id z).sub_const (1 / 2 : ℝ)
      have hpow : HasDerivAt (fun w : ℝ ↦ (w - 1 / 2) ^ 4) (4 * (z - 1 / 2) ^ 3) z := by
        simpa using hsub.fun_pow 4
      have hlin : HasDerivAt (fun w : ℝ ↦ 10 * w) 10 z := by
        simpa using (hasDerivAt_id z).const_mul 10
      simpa [f] using hpow.fun_add hlin
    have hmono : MonotoneOn (fun z : ℝ ↦ 4 * (z - 1 / 2) ^ 3 + 10) univ := by
      intro x _ y _ hxy
      have hsq : 0 ≤ (y - 1 / 2) ^ 2 + (y - 1 / 2) * (x - 1 / 2) + (x - 1 / 2) ^ 2 := by
        nlinarith [sq_nonneg ((y - 1 / 2) + (x - 1 / 2) / 2), sq_nonneg (x - 1 / 2)]
      have hdiff : 0 ≤ (y - 1 / 2) ^ 3 - (x - 1 / 2) ^ 3 := by
        calc (0 : ℝ) ≤ (y - x) *
              ((y - 1 / 2) ^ 2 + (y - 1 / 2) * (x - 1 / 2) + (x - 1 / 2) ^ 2) :=
              mul_nonneg (sub_nonneg.mpr hxy) hsq
          _ = (y - 1 / 2) ^ 3 - (x - 1 / 2) ^ 3 := by ring
      linarith
    exact (MonotoneOn.convexOn_of_deriv convex_univ
      (fun z _ ↦ (hderiv_univ z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hderiv_univ z).differentiableAt.differentiableWithinAt)
      fun x _ y _ hxy ↦ by
        rw [(hderiv_univ x).deriv, (hderiv_univ y).deriv]
        exact hmono (mem_univ x) (mem_univ y) hxy).subset (subset_univ _) (convex_Icc 0 1)
  have hxk_in : xk ∈ Ioo (-(1 / 4 : ℝ)) (3 / 4) := ⟨by norm_num [xk], by norm_num [xk]⟩
  have hgrad_xk : ∇ (fun w ↦ (scalarObj u a f w).toReal) xk = -10 := by
    rw [hgrad_real xk hxk_in]; norm_num [xk]
  have hproj : dk = Optimization.metricProj K
      (xk + (1 / β) • ∇ (fun w ↦ (scalarObj u a f w).toReal) xk) - xk := by
    rw [hgrad_xk]
    have hpt : xk + (1 / β) • (-10 : ℝ) = 0 := by norm_num [xk, β]
    rw [hpt, Optimization.metricProj_eq_self (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ K)]
    norm_num [dk, xk]
  have hnot_arm : ¬ IsArmijoStep u a f γ α xk dk := by
    intro harm
    rw [isArmijoStep_iff, scalarObj_apply, scalarObj_apply] at harm
    have hnot_nn : a - f (xk + α * dk) ∉ nonnegOrthant (Fin 1) := fun h ↦ by
      have h0 := mem_nonnegOrthant_iff.mp h 0
      simp only [Pi.sub_apply, a, f, xk, α, dk] at h0
      norm_num at h0
    dsimp [u] at harm
    rw [uCD_apply_of_notMem hnot_nn, uCD_apply_of_mem hx0_nn, Fin.prod_univ_one] at harm
    have hcoe : ((((∏ j : Fin 1, ((a - f x0) j) ^ (1 : ℝ)) +
        γ * α * ⟪∇ (fun z ↦ (scalarObj u a f z).toReal) xk, dk⟫_ℝ : ℝ)) : EReal) ≤ ⊥ := by
      simpa [EReal.coe_add] using harm
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hcoe)
  refine ⟨isClosed_Icc, convex_Icc 0 1,
    (Metric.isBounded_Icc 0 1).subset disagFeasibleSet_subset,
    hf_conv, isSlaterPoint_iff.mpr ⟨⟨by norm_num, by norm_num⟩, fun j ↦ by
      simp [f, a, x0]; norm_num⟩,
    ⟨⟨by norm_num, by norm_num⟩, le_rfl⟩, hproj,
    ⟨by norm_num [xk, dk], by norm_num [xk, dk]⟩,
    fun hmem ↦ by norm_num [K, xk, α, dk] at hmem, ?_, ?_, by norm_num [α],
    by norm_num [α, γ, β, L], hnot_arm⟩
  · intro y hy z hz
    have hy' := hL_sub y hy
    have hz' := hL_sub z hz
    rw [hgrad_real y ⟨by linarith [hy'.1], by linarith [hy'.2]⟩,
      hgrad_real z ⟨by linarith [hz'.1], by linarith [hz'.2]⟩]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hdiff_eq : (-4 * (y - 1 / 2) ^ 3 - 10) - (-4 * (z - 1 / 2) ^ 3 - 10) =
        -4 * ((y - 1 / 2) ^ 2 + (y - 1 / 2) * (z - 1 / 2) + (z - 1 / 2) ^ 2) * (y - z) := by
      ring
    have hq_nn : 0 ≤ (y - 1 / 2) ^ 2 + (y - 1 / 2) * (z - 1 / 2) + (z - 1 / 2) ^ 2 := by
      nlinarith [hy'.1, hy'.2, hz'.1, hz'.2]
    have hq_le : (y - 1 / 2) ^ 2 + (y - 1 / 2) * (z - 1 / 2) + (z - 1 / 2) ^ 2 ≤ 3 / 4 := by
      nlinarith [hy'.1, hy'.2, hz'.1, hz'.2]
    rw [hdiff_eq, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg hq_nn]
    calc (4 : ℝ) * ((y - 1 / 2) ^ 2 + (y - 1 / 2) * (z - 1 / 2) + (z - 1 / 2) ^ 2) * |y - z|
        ≤ 4 * (3 / 4) * |y - z| := by gcongr
      _ = L * |y - z| := by norm_num [L]
  · rw [hgrad_xk]
    norm_num [β, dk]

/-- Counterexample for `\label{th:convergence}`: every hypothesis of
`isScalarOpt_of_mem_clusterSet_projectedGrad` holds EXCEPT the uniform positive lower bound
`∃ η₀ > 0, ∀ k, η₀ ≤ αBase k`, yet the projected-gradient backtracking sequence converges to the
non-optimal Slater point `xBar ∈ [1/4, 1/2]`. -/
theorem counterexample_convergence_requires_alphaBase_lower_bound :
    let K : Set ℝ := Icc (-1) 1
    let f : ℝ → Fin 1 → ℝ := fun x _ ↦ x ^ 2
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let u : (Fin 1 → ℝ) → EReal := uCD (fun _ ↦ 1)
    let τ : ℝ := 1
    let γ : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    let αBase : ℕ → ℝ := fun k ↦ 1 / 2 ^ (k + 3)
    let x : ℕ → ℝ := Nat.rec (1 / 2 : ℝ) fun k xk ↦ xk * (1 - 2 * αBase k)
    let d : ℕ → ℝ := fun k ↦ -2 * x k
    let α : ℕ → ℝ := αBase
    let xBar : ℝ := ⨅ k, x k
    IsClosed K ∧ Convex ℝ K ∧ Bornology.IsBounded (disagFeasibleSet K f a) ∧
      (∀ j, Differentiable ℝ (fun w ↦ f w j)) ∧
      (∀ j, ConvexOn ℝ K (fun w ↦ f w j)) ∧
      (∀ j, LocallyLipschitz (∇ (fun w ↦ f w j))) ∧
      IsBarrierUtility u 0 ∧ IsUtilityMonoOn u (nonnegOrthant (Fin 1)) ∧
      IsPseudoconcaveRealOn (posOrthant (Fin 1)) (fun y ↦ (u y).toReal) ∧
      ContinuousOnDom u ∧
      DifferentiableOn ℝ (fun y ↦ (u y).toReal) (posOrthant (Fin 1)) ∧
      LocallyLipschitzOn (posOrthant (Fin 1)) (fderiv ℝ (fun y ↦ (u y).toReal)) ∧
      0 < τ ∧ δ ∈ Ioo (0 : ℝ) 1 ∧ (∀ k, 0 < αBase k) ∧ (∀ η₀ > 0, ∃ k, αBase k < η₀) ∧
      IsAlgOneSeq K f a u 0 (1 / τ) γ x d α ∧
      (∀ k, d k = Optimization.metricProj K
        (x k + τ • ∇ (fun z ↦ (scalarObj u a f z).toReal) (x k)) - x k) ∧
      (∀ k, IsBacktrackStep K u a f γ δ (αBase k) (x k) (d k) 0) ∧
      (∀ k, α k = δ ^ 0 * αBase k) ∧
      xBar ∈ Optimization.clusterSet x ∧
      ¬ IsScalarOpt K (scalarObj u a f) xBar := by
  intro K f a u τ γ δ αBase x d α xBar
  have h1 : ∀ _ : Fin 1, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hf_diff : ∀ j, Differentiable ℝ (fun w ↦ f w j) := fun _ ↦ differentiable_pow 2
  have hf_conv : ∀ j, ConvexOn ℝ K (fun w ↦ f w j) := fun _ ↦
    (MonotoneOn.convexOn_of_deriv convex_univ
      (fun z _ ↦ ((hasDerivAt_id z).fun_pow 2).continuousAt.continuousWithinAt)
      (fun z _ ↦ ((hasDerivAt_id z).fun_pow 2).differentiableAt.differentiableWithinAt)
      fun y _ z _ hyz ↦ by
        rw [((hasDerivAt_id y).fun_pow 2).deriv, ((hasDerivAt_id z).fun_pow 2).deriv]
        norm_num; linarith).subset (subset_univ _) (convex_Icc (-1) 1)
  have hf_grad : ∀ (j : Fin 1) (w : ℝ), ∇ (fun z ↦ f z j) w = 2 * w := fun _ w ↦ by
    have hderiv : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * w) w := by
      simpa using (hasDerivAt_id w).fun_pow 2
    simpa [f] using hderiv.hasGradientAt.gradient
  have hf_lip : ∀ j, LocallyLipschitz (∇ (fun w ↦ f w j)) := fun j ↦
    (LipschitzWith.of_dist_le_mul (K := 2) fun y z ↦ by
      rw [hf_grad j y, hf_grad j z, Real.dist_eq, Real.dist_eq]
      have hcalc : |2 * y - 2 * z| = ((2 : ℝ≥0) : ℝ) * |y - z| := by
        rw [← mul_sub, abs_mul, abs_of_pos two_pos]; simp
      exact hcalc.le).locallyLipschitz
  have hu_diff : DifferentiableOn ℝ (fun y ↦ (u y).toReal) (posOrthant (Fin 1)) := fun y hy ↦
    (hasFDerivAt_uCD_toReal (fun _ ↦ 1) hy).differentiableAt.differentiableWithinAt
  have hu_fderiv : ∀ y ∈ posOrthant (Fin 1), fderiv ℝ (fun z ↦ (u z).toReal) y =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 := fun y hy ↦ by
    have hproj : HasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
    refine (hproj.congr_of_eventuallyEq ?_).fderiv
    filter_upwards [isOpen_posOrthant.mem_nhds hy] with z hz
    dsimp [u]
    rw [uCD_toReal_of_mem (posOrthant_subset_nonnegOrthant (Fin 1) hz), Fin.prod_univ_one]
    simp
  have hu_lip : LocallyLipschitzOn (posOrthant (Fin 1)) (fderiv ℝ (fun y ↦ (u y).toReal)) := by
    intro w _
    refine ⟨0, posOrthant (Fin 1), self_mem_nhdsWithin, fun y hy z hz ↦ ?_⟩
    rw [hu_fderiv y hy, hu_fderiv z hz, edist_self]
    simp
  have hx_lo : ∀ k, 1 / 4 + 1 / 2 ^ (k + 2) ≤ x k := fun k ↦ by
    induction k with
    | zero => norm_num [x]
    | succ k ih =>
      let t : ℝ := 1 / 2 ^ (k + 2)
      have ht_pos : 0 < t := by positivity
      have hpow_ge : (4 : ℝ) ≤ 2 ^ (k + 2) := by
        have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 ≤ k + 2)
        norm_num at h
        exact h
      have ht_le : t ≤ 1 / 4 := by
        dsimp [t]
        rw [one_div_le (by positivity) (by norm_num)]
        linarith
      have h1mt_pos : 0 < 1 - t := by linarith
      have hx_succ : x (k + 1) = x k * (1 - t) := by
        change x k * (1 - 2 * (1 / 2 ^ (k + 3))) = x k * (1 - t)
        dsimp [t]
        rw [show (2 : ℝ) ^ (k + 3) = 2 * 2 ^ (k + 2) by ring]
        ring
      have hpow_next : (1 : ℝ) / 2 ^ (k + 1 + 2) = t / 2 := by
        dsimp [t]
        rw [show (2 : ℝ) ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) by ring]
        ring
      rw [hx_succ, hpow_next]
      have hmul1 : (1 / 4 + t) * (1 - t) ≤ x k * (1 - t) :=
        mul_le_mul_of_nonneg_right ih h1mt_pos.le
      have hmul2 : 1 / 4 + t / 2 ≤ (1 / 4 + t) * (1 - t) := by nlinarith
      exact hmul2.trans hmul1
  have hα_pos : ∀ k, 0 < αBase k := fun k ↦ by positivity
  have hα_le : ∀ k, 2 * αBase k ≤ 1 / 4 := fun k ↦ by
    have hpow_ge : (4 : ℝ) ≤ 2 ^ (k + 2) := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 ≤ k + 2)
      norm_num at h
      exact h
    dsimp [αBase]
    rw [show (2 : ℝ) ^ (k + 3) = 2 * 2 ^ (k + 2) by ring,
      show 2 * (1 / (2 * (2 : ℝ) ^ (k + 2))) = 1 / 2 ^ (k + 2) by ring,
      one_div_le (by positivity) (by norm_num)]
    linarith
  have hx_anti : Antitone x := antitone_nat_of_succ_le fun k ↦ by
    change x k * (1 - 2 * αBase k) ≤ x k
    have hx_nn : 0 ≤ x k := by linarith [hx_lo k, (by positivity : (0 : ℝ) ≤ 1 / 2 ^ (k + 2))]
    nlinarith [hα_pos k]
  have hx_range : ∀ k, x k ∈ Icc (1 / 4 : ℝ) (1 / 2) := fun k ↦
    ⟨by linarith [hx_lo k, (by positivity : (0 : ℝ) ≤ 1 / 2 ^ (k + 2))], hx_anti (Nat.zero_le k)⟩
  have hx_Ioo : ∀ k, x k ∈ Ioo (-1 : ℝ) 1 := fun k ↦
    ⟨by linarith [(hx_range k).1], by linarith [(hx_range k).2]⟩
  have htoReal_eq : ∀ w ∈ Ioo (-1 : ℝ) 1, (scalarObj u a f w).toReal = 1 - w ^ 2 := fun w hw ↦ by
    have hnn : a - f w ∈ nonnegOrthant (Fin 1) := mem_nonnegOrthant_iff.mpr fun _ ↦ by
      simp only [Pi.sub_apply, a, f]; nlinarith [hw.1, hw.2]
    rw [scalarObj_apply]
    dsimp [u]
    rw [uCD_toReal_of_mem hnn, Fin.prod_univ_one]
    simp [a, f]
  have hgrad_h : ∀ w ∈ Ioo (-1 : ℝ) 1,
      ∇ (fun z ↦ (scalarObj u a f z).toReal) w = -2 * w := fun w hw ↦ by
    let g : ℝ → ℝ := fun z ↦ 1 - z ^ 2
    have hderiv : HasDerivAt g (-2 * w) w := by
      simpa [g] using (hasDerivAt_const w (1 : ℝ)).fun_sub ((hasDerivAt_id w).fun_pow 2)
    have hev : (fun z ↦ (scalarObj u a f z).toReal) =ᶠ[𝓝 w] g := by
      filter_upwards [isOpen_Ioo.mem_nhds hw] with z hz
      exact htoReal_eq z hz
    simpa using (hderiv.congr_of_eventuallyEq hev).hasGradientAt.gradient
  have hx0_gt : (0 : EReal) < scalarObj u a f (x 0) := by
    have hnn0 : a - f (x 0) ∈ nonnegOrthant (Fin 1) := mem_nonnegOrthant_iff.mpr fun _ ↦ by
      simp [a, f, x]; norm_num
    have hr : ∏ j : Fin 1, ((a - f (x 0)) j) ^ (1 : ℝ) = 3 / 4 := by simp [a, f, x]; norm_num
    rw [scalarObj_apply]
    dsimp [u]
    rw [uCD_apply_of_mem hnn0, hr]
    norm_num
  have hascent : ∀ k, (1 / τ) * ‖d k‖ ^ 2 ≤
      ⟪∇ (fun z ↦ (scalarObj u a f z).toReal) (x k), d k⟫_ℝ := fun k ↦ by
    rw [hgrad_h (x k) (hx_Ioo k)]
    simp only [τ, div_one, one_mul, d, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    linarith
  have hx_upd : ∀ k, x (k + 1) = x k + α k • d k := fun k ↦ by
    change x k * (1 - 2 * αBase k) = x k + αBase k * (-2 * x k)
    ring
  have harm : ∀ k, IsArmijoStep u a f γ (α k) (x k) (d k) := fun k ↦ by
    have hfeas_k : x k ∈ disagFeasibleSet K f a := mem_disagFeasibleSet_iff.mpr
      ⟨⟨by linarith [(hx_Ioo k).1], by linarith [(hx_Ioo k).2]⟩, fun _ ↦ by
        dsimp [f, a]; nlinarith [(hx_Ioo k).1, (hx_Ioo k).2]⟩
    have hfeas_next : x k + α k • d k ∈ disagFeasibleSet K f a := by
      rw [← hx_upd k]
      exact mem_disagFeasibleSet_iff.mpr
        ⟨⟨by linarith [(hx_Ioo (k + 1)).1], by linarith [(hx_Ioo (k + 1)).2]⟩, fun _ ↦ by
          dsimp [f, a]; nlinarith [(hx_Ioo (k + 1)).1, (hx_Ioo (k + 1)).2]⟩
    rw [isArmijoStep_iff_toReal (hasNonnegOrthantDom_uCD _) hfeas_k hfeas_next,
      htoReal_eq (x k) (hx_Ioo k), ← hx_upd k, htoReal_eq (x (k + 1)) (hx_Ioo (k + 1)),
      hgrad_h (x k) (hx_Ioo k)]
    change (1 - x k ^ 2) + (1 / 2) * αBase k * ((-2 * x k) * (-2 * x k)) ≤
      1 - (x k * (1 - 2 * αBase k)) ^ 2
    have hdiff : (1 - (x k * (1 - 2 * αBase k)) ^ 2) -
        ((1 - x k ^ 2) + (1 / 2) * αBase k * ((-2 * x k) * (-2 * x k))) =
        2 * x k ^ 2 * αBase k * (1 - 2 * αBase k) := by ring
    have hpos_prod : 0 ≤ 2 * x k ^ 2 * αBase k * (1 - 2 * αBase k) :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (sq_nonneg _)) (hα_pos k).le)
        (by linarith [hα_le k])
    linarith
  have hproj : ∀ k, d k = Optimization.metricProj K
      (x k + τ • ∇ (fun z ↦ (scalarObj u a f z).toReal) (x k)) - x k := fun k ↦ by
    rw [hgrad_h (x k) (hx_Ioo k)]
    have hpt : x k + τ • (-2 * x k) = -x k := by simp [τ]; ring
    have hneg_mem : -x k ∈ K := ⟨by linarith [(hx_Ioo k).2], by linarith [(hx_Ioo k).1]⟩
    rw [hpt, Optimization.metricProj_eq_self hneg_mem]
    dsimp [d]; ring
  have hsmall : ∀ η₀ > 0, ∃ k, αBase k < η₀ := fun η₀ hη₀ ↦ by
    have htend : Tendsto αBase atTop (𝓝 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      have hshift : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 3)) atTop (𝓝 0) :=
        hpow.comp (tendsto_add_atTop_nat 3)
      refine hshift.congr fun k ↦ by dsimp [αBase]; rw [one_div, one_div, inv_pow]
    exact (htend.eventually (Iio_mem_nhds hη₀)).exists
  have hbdd_below : BddBelow (Set.range x) := ⟨1 / 4, by
    rintro _ ⟨k, rfl⟩; exact (hx_range k).1⟩
  have hlim : Tendsto x atTop (𝓝 xBar) := tendsto_atTop_ciInf hx_anti hbdd_below
  have hxBar_mem : xBar ∈ Optimization.clusterSet x := by
    rw [Optimization.clusterSet_eq_singleton_of_tendsto hlim]; rfl
  have hxBar_lo : 1 / 4 ≤ xBar := le_ciInf fun k ↦ (hx_range k).1
  have hxBar_hi : xBar ≤ 1 / 2 := (ciInf_le hbdd_below 0).trans (hx_range 0).2
  have hnot_opt : ¬ IsScalarOpt K (scalarObj u a f) xBar := by
    intro hopt
    have h0_mem : (0 : ℝ) ∈ K := ⟨by norm_num, by norm_num⟩
    have h0_nn : a - f 0 ∈ nonnegOrthant (Fin 1) := mem_nonnegOrthant_iff.mpr fun _ ↦ by
      simp [a, f]
    have hxBar_nn : a - f xBar ∈ nonnegOrthant (Fin 1) := mem_nonnegOrthant_iff.mpr fun _ ↦ by
      simp only [Pi.sub_apply, a, f]; nlinarith
    have hle := hopt.le h0_mem
    rw [scalarObj_apply, scalarObj_apply] at hle
    dsimp [u] at hle
    rw [uCD_apply_of_mem h0_nn, uCD_apply_of_mem hxBar_nn,
      Fin.prod_univ_one, Fin.prod_univ_one, EReal.coe_le_coe_iff] at hle
    simp only [Pi.sub_apply, a, f, zero_pow (by norm_num : 2 ≠ 0), sub_zero,
      Real.rpow_one] at hle
    nlinarith
  exact ⟨isClosed_Icc, convex_Icc (-1) 1,
    (Metric.isBounded_Icc (-1) 1).subset disagFeasibleSet_subset, hf_diff, hf_conv, hf_lip,
    isBarrierUtility_uCD h1, isUtilityMonoOn_uCD (fun _ ↦ zero_le_one),
    isPseudoconcaveRealOn_uCD_posOrthant (fun _ ↦ zero_le_one),
    continuousOnDom_uCD (fun _ ↦ zero_le_one), hu_diff, hu_lip, zero_lt_one,
    ⟨by norm_num, by norm_num⟩, hα_pos, hsmall,
    isAlgOneSeq_iff.mpr ⟨by norm_num [τ], ⟨by norm_num, by norm_num⟩,
      ⟨⟨by norm_num [x], by norm_num [x]⟩, hx0_gt⟩, hascent,
      fun k ↦ ⟨hα_pos k, (hx_upd k) ▸ ⟨by linarith [(hx_Ioo (k + 1)).1],
        by linarith [(hx_Ioo (k + 1)).2]⟩, harm k⟩,
      hx_upd⟩,
    hproj, fun k ↦ isBacktrackStep_iff.mpr ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), by
      have hk := (hx_upd k) ▸ (⟨by linarith [(hx_Ioo (k + 1)).1],
        by linarith [(hx_Ioo (k + 1)).2]⟩ : x (k + 1) ∈ K)
      simpa [α, K] using hk, by simpa [α] using harm k⟩,
    fun _ ↦ by simp [α], hxBar_mem, hnot_opt⟩

end AlgorithmCounterexamples

end Papers.arxiv_2401_13831

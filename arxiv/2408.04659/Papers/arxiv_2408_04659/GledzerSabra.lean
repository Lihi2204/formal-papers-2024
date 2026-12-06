module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei A Mailybaev, "RG approach to the
   inviscid limit for shell models of turbulence", arXiv:2408.04659,
   https://arxiv.org/abs/2408.04659v2, DOI: https://doi.org/10.1088/1361-6544/adf407. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.ODE.GlobalRay
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2408_04659.FiveNeighbor

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Truncated Gledzer and Sabra Canonical Regularizations, Perturbations, and Benchmark Data

This module formalizes under standard Lean axioms the global ODE well-posedness, exact
renormalization group (RG) recursion $\Phi^{(N+1,J)} = \mathcal{R}[\Phi^{(N,J)}]$, canonical
regularization theorems, Fibonacci phase equivariance of perturbed Sabra regularizations
$\Phi^{(N,J,\varepsilon)}$, perturbation energy norms $\|\delta u(t)\|$, and concrete initial and
boundary benchmark data for the Gledzer and Sabra five-neighbor shell models from Sections 6, 7,
and Appendix (Sections 9.1--9.2) of Mailybaev, *RG approach to the inviscid limit for shell models
of turbulence* (`arXiv:2408.04659v2`).

## Main declarations

- **Truncated vector fields and eddy-viscosity damping**: `twoBoundaryExtZero`,
  `twoBoundaryTruncField`, `twoBoundaryDamping`, `twoBoundaryDamping_lt`, `twoBoundaryDamping_ge`.
- **Gledzer truncated canonical regularizations, specification API, and benchmark data**:
  `existsUnique_gledzerTruncSol`, `gledzerTruncSol`, `gledzerTruncSol_spec`,
  `gledzerTruncatedFlowMap`, `gledzerStandardFlowMap`, `gledzerTruncatedFlowMap_apply_lt`,
  `gledzerTruncatedFlowMap_apply_ge_of_pos`, `gledzerTruncatedFlowMap_odeSol`,
  `gledzerTruncatedFlowMap_ne_of_damping_ne`, `gledzerTruncatedFlowMap_timeScaleInvariant`,
  `gledzerTruncatedFlowMap_rg_eq`, `gledzerTruncatedFlowMap_canonical`, `gledzerIC1`, `gledzerIC2`,
  `gledzerBC`.
- **Sabra perturbed canonical regularizations, specification API, perturbations, and data**:
  `existsUnique_sabraTruncSol`, `sabraTruncSol`, `sabraTruncSol_spec`, `sabraTruncatedFlowMap`,
  `sabraUnperturbedFlowMap`, `sabraTruncatedFlowMap_apply_lt`,
  `sabraTruncatedFlowMap_apply_ge_of_pos`, `sabraTruncatedFlowMap_odeSol`,
  `sabraTruncatedFlowMap_timeScaleInvariant`, `sabraTruncatedFlowMap_phaseInvariant`,
  `sabraTruncatedFlowMap_rg_eq`, `sabraTruncatedFlowMap_canonical`, `sabraPerturbation`,
  `sabraPerturbationNorm`, `summable_sabraPerturbation_sq`, `exists_sabraPerturbationNorm_pos`,
  `sabraIC1`, `sabraIC2`, `sabraBC`, `summable_sabraIC1_sq`, `summable_sabraIC2_sq`.

## Source correspondence

- Section 6: truncated eddy-viscosity regularizations $\Phi^{(N,J)}$ ($J \ge 2$, nonnegative
  weights $c_n \ge 0$ including $c_n \equiv 1$ and $c_n \in [0, 3]$), initial data
  $\mathrm{IC}_1, \mathrm{IC}_2$, and boundary condition $b(t) = (1, 2 + \sin t)$.
- Section 7 and Appendix (Sections 9.1--9.2): Eqs. (7.3)--(7.4), perturbed Sabra regularizations
  $\Phi^{(N,J,\varepsilon)}$, perturbation norm $\|\delta u(t)\|$, and Sabra benchmark data
  $\mathrm{IC}_1, \mathrm{IC}_2, b(t) = (1/2, e^{-it})$.

## Formalization Notes

- `TwoBoundaryFlowMap` restricts flow evolution to finite-energy initial states
  (`HasFiniteTwoBoundaryEnergy a`, $\ell^2$) and $C^1$ boundary forcings
  (`ContDiffOn ℝ 1 b (Ici 0)`), normalizing outside this domain.
-/

public section

open Filter Function Metric Real Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2408_04659

/-! ## 1. Global ODE Well-Posedness and Exact RG Recursion for Truncated 5-Neighbor Models -/

/-- Zero-extension of an $M$-shell state $w : \mathrm{Fin}\,M \to \mathbb{K}$ to $\mathbb{N}$. -/
@[expose] def twoBoundaryExtZero {𝕂 : Type*} [Zero 𝕂] {M : ℕ} (w : Fin M → 𝕂) (k : ℕ) : 𝕂 :=
  if hk : k < M then w ⟨k, hk⟩ else 0

@[simp, grind =] theorem twoBoundaryExtZero_lt {𝕂 : Type*} [Zero 𝕂] {M : ℕ} (w : Fin M → 𝕂)
    {k : ℕ} (hk : k < M) : twoBoundaryExtZero w k = w ⟨k, hk⟩ := by
  simp [twoBoundaryExtZero, hk]

@[simp, grind =] theorem twoBoundaryExtZero_ge {𝕂 : Type*} [Zero 𝕂] {M : ℕ} (w : Fin M → 𝕂)
    {k : ℕ} (hk : M ≤ k) : twoBoundaryExtZero w k = 0 := by
  simp [twoBoundaryExtZero, not_lt.mpr hk]

/-- Truncated $M$-shell eddy-viscosity vector field on $\mathrm{Fin}\,M \to \mathbb{K}$. -/
@[expose] noncomputable def twoBoundaryTruncField {𝕂 : Type*} [NormedAddCommGroup 𝕂]
    [NormedSpace ℝ 𝕂] (M : ℕ) (cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂) (d : Fin M → ℝ) (b : ℝ → 𝕂 × 𝕂)
    (t : ℝ) (w : Fin M → 𝕂) (i : Fin M) : 𝕂 :=
  ((2 : ℝ) ^ (i.1 + 1)) •
    (cpl (twoBoundaryPrev2 (b t).1 (b t).2 (twoBoundaryExtZero w) i.1)
        (twoBoundaryPrev1 (b t).2 (twoBoundaryExtZero w) i.1)
        (w i) (twoBoundaryExtZero w (i.1 + 1)) (twoBoundaryExtZero w (i.1 + 2)) -
      (d i * ‖w i‖) • w i)

private structure IsWellPosedFiveCoupling (𝕂 : Type*) [RCLike 𝕂]
    (cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂) : Prop where
  cont : Continuous (fun p : 𝕂 × 𝕂 × 𝕂 × 𝕂 × 𝕂 ↦ cpl p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  hom : ∀ (α : ℝ) (x₁ x₂ x₃ x₄ x₅ : 𝕂),
    cpl (α • x₁) (α • x₂) (α • x₃) (α • x₄) (α • x₅) = (α ^ 2) • cpl x₁ x₂ x₃ x₄ x₅
  lip_ball : ∃ C_lip ≥ (0 : ℝ), ∀ ⦃R : ℝ⦄, 1 ≤ R → ∀ (x y : Fin 5 → 𝕂),
    (∀ j, ‖x j‖ ≤ R) → (∀ j, ‖y j‖ ≤ R) →
    ‖cpl (x 0) (x 1) (x 2) (x 3) (x 4) - cpl (y 0) (y 1) (y 2) (y 3) (y 4)‖ ≤
      C_lip * R * ‖x - y‖
  energy_bound : ∃ C_eng ≥ (0 : ℝ), ∀ (M : ℕ) (b_m1 b_0 : 𝕂) (w : Fin M → 𝕂),
    ∑ i : Fin M, (2 : ℝ) ^ (i.1 + 1) *
      RCLike.re (starRingEnd 𝕂 (w i) *
        cpl (twoBoundaryPrev2 b_m1 b_0 (twoBoundaryExtZero w) i.1)
          (twoBoundaryPrev1 b_0 (twoBoundaryExtZero w) i.1)
          (w i) (twoBoundaryExtZero w (i.1 + 1)) (twoBoundaryExtZero w (i.1 + 2))) ≤
      C_eng * (1 + ‖b_m1‖ ^ 2 + ‖b_0‖ ^ 2) * (1 + ∑ i : Fin M, ‖w i‖ ^ 2)

private lemma norm_mul_sub_mul_le_of_le {𝕂 : Type*} [RCLike 𝕂] {R : ℝ}
    {a₁ b₁ a₂ b₂ : 𝕂} (ha₁ : ‖a₁‖ ≤ R) (hb₂ : ‖b₂‖ ≤ R) :
    ‖a₁ * b₁ - a₂ * b₂‖ ≤ R * ‖b₁ - b₂‖ + R * ‖a₁ - a₂‖ := by
  rw [show a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  linarith [mul_le_mul_of_nonneg_right ha₁ (norm_nonneg (b₁ - b₂)),
    mul_le_mul_of_nonneg_left hb₂ (norm_nonneg (a₁ - a₂))]

private lemma norm_norm_smul_sub_le {𝕂 : Type*} [NormedAddCommGroup 𝕂] [NormedSpace ℝ 𝕂]
    {R : ℝ} {z w : 𝕂} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖‖z‖ • z - ‖w‖ • w‖ ≤ 2 * R * ‖z - w‖ := by
  rw [show ‖z‖ • z - ‖w‖ • w = ‖z‖ • (z - w) + (‖z‖ - ‖w‖) • w by rw [smul_sub, sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg z), Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_right hz (norm_nonneg (z - w))
  have h2 := mul_le_mul (abs_norm_sub_norm_le z w) hw (norm_nonneg w) (norm_nonneg (z - w))
  linarith

private lemma hasDerivWithinAt_rclike_norm_sq {𝕂 : Type*} [RCLike 𝕂]
    {z : ℝ → 𝕂} {z' : 𝕂} {s : Set ℝ} {t : ℝ} (hz : HasDerivWithinAt z z' s t) :
    HasDerivWithinAt (fun τ ↦ ‖z τ‖ ^ 2) (2 * RCLike.re (starRingEnd 𝕂 (z t) * z')) s t := by
  have hre : HasDerivWithinAt (fun τ ↦ RCLike.re (z τ)) (RCLike.re z') s t := by
    simpa only [Function.comp_def, RCLike.reCLM_apply] using
      (RCLike.reCLM (K := 𝕂)).hasFDerivAt.comp_hasDerivWithinAt t hz
  have him : HasDerivWithinAt (fun τ ↦ RCLike.im (z τ)) (RCLike.im z') s t := by
    simpa only [Function.comp_def, RCLike.imCLM_apply] using
      (RCLike.imCLM (K := 𝕂)).hasFDerivAt.comp_hasDerivWithinAt t hz
  have hcongr : (fun τ ↦ ‖z τ‖ ^ 2) = fun τ ↦ RCLike.re (z τ) * RCLike.re (z τ) +
      RCLike.im (z τ) * RCLike.im (z τ) := by ext τ; exact RCLike.norm_sq_eq_def
  rw [hcongr]
  refine ((hre.mul hre).add (him.mul him)).congr_deriv ?_
  rw [RCLike.mul_re, RCLike.conj_re, RCLike.conj_im]; ring

private lemma norm_extZero_le {𝕂 : Type*} [NormedAddCommGroup 𝕂] {M : ℕ} (w : Fin M → 𝕂) (k : ℕ) :
    ‖twoBoundaryExtZero w k‖ ≤ ‖w‖ := by
  by_cases hk : k < M
  · rw [twoBoundaryExtZero_lt w hk]; exact norm_le_pi_norm w ⟨k, hk⟩
  · rw [twoBoundaryExtZero_ge w (not_lt.mp hk), norm_zero]; exact norm_nonneg w

private lemma norm_extZero_sub_le {𝕂 : Type*} [NormedAddCommGroup 𝕂] {M : ℕ}
    (w v : Fin M → 𝕂) (k : ℕ) :
    ‖twoBoundaryExtZero w k - twoBoundaryExtZero v k‖ ≤ ‖w - v‖ := by
  by_cases hk : k < M
  · rw [twoBoundaryExtZero_lt w hk, twoBoundaryExtZero_lt v hk]
    exact norm_le_pi_norm (w - v) ⟨k, hk⟩
  · rw [twoBoundaryExtZero_ge w (not_lt.mp hk), twoBoundaryExtZero_ge v (not_lt.mp hk), sub_self,
      norm_zero]
    exact norm_nonneg (w - v)

private lemma truncField_lip_on_ball {𝕂 : Type*} [RCLike 𝕂] {M : ℕ}
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} (hcpl : IsWellPosedFiveCoupling 𝕂 cpl)
    (d : Fin M → ℝ) {b : ℝ → 𝕂 × 𝕂} :
    ∃ C_M ≥ (0 : ℝ), ∀ (t : ℝ) ⦃R : ℝ⦄, 1 ≤ R →
      ‖(b t).1‖ ≤ R → ‖(b t).2‖ ≤ R →
      ∀ ⦃w v : Fin M → 𝕂⦄, ‖w‖ ≤ R → ‖v‖ ≤ R →
        ‖twoBoundaryTruncField M cpl d b t w - twoBoundaryTruncField M cpl d b t v‖ ≤
          C_M * R * ‖w - v‖ := by
  obtain ⟨C_lip, hClip, hlip⟩ := hcpl.lip_ball
  let D : ℝ := ∑ i : Fin M, |d i|
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ abs_nonneg (d i)
  refine ⟨(2 : ℝ) ^ M * (C_lip + 2 * D), by positivity, fun t R hR hb1 hb2 w v hw hv ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  let stencil (u : Fin M → 𝕂) : Fin 5 → 𝕂 :=
    ![twoBoundaryPrev2 (b t).1 (b t).2 (twoBoundaryExtZero u) i.1,
      twoBoundaryPrev1 (b t).2 (twoBoundaryExtZero u) i.1,
      u i, twoBoundaryExtZero u (i.1 + 1), twoBoundaryExtZero u (i.1 + 2)]
  let x := stencil w; let y := stencil v
  have hstR : ∀ (u : Fin M → 𝕂), ‖u‖ ≤ R → ∀ j : Fin 5, ‖stencil u j‖ ≤ R := fun u hu j ↦ by
    fin_cases j
    · rcases i with ⟨_ | _ | k, _⟩ <;>
        [exact hb1; exact hb2; exact (norm_extZero_le u k).trans hu]
    · rcases i with ⟨_ | k, _⟩ <;> [exact hb2; exact (norm_extZero_le u k).trans hu]
    · exact (norm_le_pi_norm u i).trans hu
    · exact (norm_extZero_le u (i.1 + 1)).trans hu
    · exact (norm_extZero_le u (i.1 + 2)).trans hu
  have hxy : ‖x - y‖ ≤ ‖w - v‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg (w - v))]; intro j; fin_cases j
    · rcases i with ⟨_ | _ | k, _⟩ <;> [simp [x, y, stencil]; simp [x, y, stencil];
        simpa [x, y, stencil] using norm_extZero_sub_le w v k]
    · rcases i with ⟨_ | k, _⟩ <;>
        [simp [x, y, stencil]; simpa [x, y, stencil] using norm_extZero_sub_le w v k]
    · simpa [x, y, stencil] using norm_le_pi_norm (w - v) i
    · simpa [x, y, stencil] using norm_extZero_sub_le w v (i.1 + 1)
    · simpa [x, y, stencil] using norm_extZero_sub_le w v (i.1 + 2)
  have hc_diff := (hlip hR x y (hstR w hw) (hstR v hv)).trans
    (mul_le_mul_of_nonneg_left hxy (by positivity))
  have hd_le : |d i| ≤ D := Finset.single_le_sum (fun j _ ↦ abs_nonneg (d j)) (Finset.mem_univ i)
  have hd_diff : ‖(d i * ‖w i‖) • w i - (d i * ‖v i‖) • v i‖ ≤ 2 * D * R * ‖w - v‖ := by
    rw [show (d i * ‖w i‖) • w i - (d i * ‖v i‖) • v i = d i • (‖w i‖ • w i - ‖v i‖ • v i) by
      rw [smul_sub, smul_smul, smul_smul], norm_smul, Real.norm_eq_abs]
    have hn := norm_norm_smul_sub_le
      ((norm_le_pi_norm w i).trans hw) ((norm_le_pi_norm v i).trans hv)
    calc |d i| * ‖‖w i‖ • w i - ‖v i‖ • v i‖
      _ ≤ D * (2 * R * ‖w i - v i‖) := mul_le_mul hd_le hn (norm_nonneg _) hD
      _ ≤ D * (2 * R * ‖w - v‖) := by gcongr; exact norm_le_pi_norm (w - v) i
      _ = 2 * D * R * ‖w - v‖ := by ring
  have hpow : (2 : ℝ) ^ (i.1 + 1) ≤ (2 : ℝ) ^ M :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt i.2)
  change ‖twoBoundaryTruncField M cpl d b t w i - twoBoundaryTruncField M cpl d b t v i‖ ≤ _
  have hsub : twoBoundaryTruncField M cpl d b t w i - twoBoundaryTruncField M cpl d b t v i =
      ((2 : ℝ) ^ (i.1 + 1)) •
        ((cpl (x 0) (x 1) (x 2) (x 3) (x 4) - cpl (y 0) (y 1) (y 2) (y 3) (y 4)) -
          ((d i * ‖w i‖) • w i - (d i * ‖v i‖) • v i)) := by
    simp only [twoBoundaryTruncField, x, y, stencil, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, smul_sub]; abel
  rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (2 : ℝ) ^ (i.1 + 1) * _
    _ ≤ (2 : ℝ) ^ M * (C_lip * R * ‖w - v‖ + 2 * D * R * ‖w - v‖) :=
        mul_le_mul hpow ((norm_sub_le _ _).trans (add_le_add hc_diff hd_diff))
          (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ M * (C_lip + 2 * D) * R * ‖w - v‖ := by ring

private lemma truncField_eqOn_Icc_unique {𝕂 : Type*} [RCLike 𝕂] {M : ℕ}
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} (hcpl : IsWellPosedFiveCoupling 𝕂 cpl)
    (d : Fin M → ℝ) {b : ℝ → 𝕂 × 𝕂} {T : ℝ}
    (hb : ContinuousOn b (Icc 0 T)) {x₀ : Fin M → 𝕂} {x y : ℝ → Fin M → 𝕂}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hx0 : x 0 = x₀) (hy0 : y 0 = x₀)
    (hxd : ∀ s ∈ Ico 0 T, HasDerivWithinAt x (twoBoundaryTruncField M cpl d b s (x s)) (Ici s) s)
    (hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (twoBoundaryTruncField M cpl d b s (y s)) (Ici s) s) :
    EqOn x y (Icc 0 T) := by
  obtain ⟨C_M, hCM, hlipM⟩ := truncField_lip_on_ball hcpl d (b := b)
  obtain ⟨Bx, hBx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  obtain ⟨By, hBy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  obtain ⟨Bb1, hBb1⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuous_fst.comp_continuousOn hb)
  obtain ⟨Bb2, hBb2⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuous_snd.comp_continuousOn hb)
  let R : ℝ := max 1 (max (max Bx By) (max Bb1 Bb2))
  let K : ℝ≥0 := (C_M * R).toNNReal
  have hKLip : ∀ s ∈ Ico 0 T,
      LipschitzOnWith K (twoBoundaryTruncField M cpl d b s) (closedBall 0 R) := fun s hs ↦ by
    have hs' : s ∈ Icc 0 T := Ico_subset_Icc_self hs
    have hb1 : ‖(b s).1‖ ≤ R :=
      (hBb1 s hs').trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hb2 : ‖(b s).2‖ ≤ R :=
      (hBb2 s hs').trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact hlipM s (le_max_left _ _) hb1 hb2
      (mem_closedBall_zero_iff.mp hu) (mem_closedBall_zero_iff.mp hv)
  have hx_mem : ∀ s ∈ Ico 0 T, x s ∈ closedBall (0 : Fin M → 𝕂) R := fun s hs ↦ by
    rw [mem_closedBall_zero_iff]
    exact (hBx s (Ico_subset_Icc_self hs)).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hy_mem : ∀ s ∈ Ico 0 T, y s ∈ closedBall (0 : Fin M → 𝕂) R := fun s hs ↦ by
    rw [mem_closedBall_zero_iff]
    exact (hBy s (Ico_subset_Icc_self hs)).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  intro t ht
  have hdist := dist_le_of_trajectories_ODE_of_mem hKLip hx_cont hxd hx_mem hy_cont hyd hy_mem
    (by rw [hx0, hy0, dist_self]) t ht
  rw [zero_mul] at hdist; exact dist_le_zero.mp hdist

private theorem existsUnique_twoBoundaryTruncSol_core {𝕂 : Type*} [RCLike 𝕂] (M : ℕ)
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} (hcpl : IsWellPosedFiveCoupling 𝕂 cpl)
    (d : Fin M → ℝ) (hd : ∀ i, 0 ≤ d i) {b : ℝ → 𝕂 × 𝕂} (hb : ContinuousOn b (Ici 0))
    (x₀ : Fin M → 𝕂) :
    ∃ x : ℝ → Fin M → 𝕂,
      ODE.IsGlobalODESolutionIci (twoBoundaryTruncField M cpl d b) x₀ x ∧
      ∀ y : ℝ → Fin M → 𝕂,
        ODE.IsGlobalODESolutionIci (twoBoundaryTruncField M cpl d b) x₀ y → EqOn y x (Ici 0) := by
  classical
  obtain ⟨C_eng, hCeng, heng⟩ := hcpl.energy_bound
  have hex_nat : ∀ N : ℕ, ∃ x : ℝ → Fin M → 𝕂, ContinuousOn x (Icc 0 N) ∧ x 0 = x₀ ∧
      ∀ t ∈ Icc (0 : ℝ) N,
        HasDerivWithinAt x (twoBoundaryTruncField M cpl d b t (x t)) (Icc 0 N) t := by
    intro N
    have hb_Icc : ContinuousOn b (Icc 0 N) := hb.mono Icc_subset_Ici_self
    obtain ⟨Bb1, hBb1⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (continuous_fst.comp_continuousOn hb_Icc)
    obtain ⟨Bb2, hBb2⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (continuous_snd.comp_continuousOn hb_Icc)
    let Rb : ℝ := max 1 (max Bb1 Bb2)
    have hRb1 : 1 ≤ Rb := le_max_left _ _
    let B_env : ℝ := 1 + Rb ^ 2 + Rb ^ 2; let μ : ℝ := 2 * C_eng * B_env
    have hμ_nonneg : 0 ≤ μ := by positivity
    let V0 : ℝ := 1 + ∑ i : Fin M, ‖x₀ i‖ ^ 2
    let R0 : ℝ := Real.sqrt (V0 * Real.exp (μ * N)); let R : ℝ := max Rb R0 + 1
    have hRb_le : Rb ≤ R := (le_max_left _ _).trans (by linarith)
    have hR0_lt : R0 < R := (le_max_right _ _).trans_lt (by linarith)
    have hR1 : 1 ≤ R := hRb1.trans hRb_le
    let bClamp : ℝ → 𝕂 × 𝕂 := fun τ ↦ b (min (max τ 0) N)
    have hbClamp_cont : Continuous bClamp := hb_Icc.comp_continuous (by fun_prop) fun τ ↦
      ⟨le_min (le_max_right τ 0) (Nat.cast_nonneg N), min_le_right _ _⟩
    have hbClamp_bound : ∀ τ : ℝ, ‖(bClamp τ).1‖ ≤ R ∧ ‖(bClamp τ).2‖ ≤ R := fun τ ↦ by
      have hmem : min (max τ 0) (N : ℝ) ∈ Icc (0 : ℝ) N :=
        ⟨le_min (le_max_right τ 0) (Nat.cast_nonneg N), min_le_right _ _⟩
      exact ⟨(hBb1 _ hmem).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hRb_le),
        (hBb2 _ hmem).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hRb_le)⟩
    obtain ⟨C_clamp, hCclamp, hlipClamp⟩ := truncField_lip_on_ball hcpl d (b := bClamp)
    let F_clamp : ℝ → (Fin M → 𝕂) → (Fin M → 𝕂) :=
      fun t w ↦ twoBoundaryTruncField M cpl d bClamp t (TauCeti.radialRetraction R w)
    have hF_cont : ∀ w : Fin M → 𝕂, ContinuousOn (fun t ↦ F_clamp t w) (Ici 0) := fun w ↦ by
      rw [continuousOn_pi]; intro i
      let rw := TauCeti.radialRetraction R w
      have hc1 : Continuous (fun t ↦ twoBoundaryPrev2 (bClamp t).1 (bClamp t).2
          (twoBoundaryExtZero rw) i.1) := by
        rcases i with ⟨_ | _ | _, _⟩ <;>
          [exact continuous_fst.comp hbClamp_cont; exact continuous_snd.comp hbClamp_cont;
            exact continuous_const]
      have hc2 : Continuous (fun t ↦
          twoBoundaryPrev1 (bClamp t).2 (twoBoundaryExtZero rw) i.1) := by
        rcases i with ⟨_ | _, _⟩ <;>
          [exact continuous_snd.comp hbClamp_cont; exact continuous_const]
      exact (continuous_const.smul ((hcpl.cont.comp (hc1.prodMk (hc2.prodMk
        (continuous_const.prodMk (continuous_const.prodMk continuous_const))))).sub
        continuous_const)).continuousOn
    have hF_lip : ∀ t ∈ Ici (0 : ℝ), ∀ u v : Fin M → 𝕂,
        ‖F_clamp t u - F_clamp t v‖ ≤ (2 * (C_clamp * R)) * ‖u - v‖ := fun t _ u v ↦ by
      have hR0 : 0 ≤ R := by linarith
      have huR : ‖TauCeti.radialRetraction R u‖ ≤ R :=
        (TauCeti.norm_radialRetraction hR0 u).trans_le (min_le_right _ _)
      have hvR : ‖TauCeti.radialRetraction R v‖ ≤ R :=
        (TauCeti.norm_radialRetraction hR0 v).trans_le (min_le_right _ _)
      have h1 := hlipClamp t hR1 (hbClamp_bound t).1 (hbClamp_bound t).2 huR hvR
      have h2 : ‖TauCeti.radialRetraction R u - TauCeti.radialRetraction R v‖ ≤ 2 * ‖u - v‖ := by
        simpa [dist_eq_norm] using (TauCeti.lipschitzWith_radialRetraction hR0).dist_le_mul u v
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)
    obtain ⟨z, hz⟩ := ODE.exists_isGlobalODESolutionIci continuousOn_const hF_cont hF_lip x₀
    have hgronwall_on : ∀ ⦃τ : ℝ⦄, τ ∈ Icc (0 : ℝ) N → (∀ s ∈ Ico 0 τ, ‖z s‖ ≤ R) →
        ‖z τ‖ ≤ R0 := fun τ hτ hallR ↦ by
      let V : ℝ → ℝ := fun s ↦ 1 + ∑ i : Fin M, ‖z s i‖ ^ 2
      have hV_cont : ContinuousOn V (Icc 0 τ) :=
        continuousOn_const.add <| continuousOn_finsetSum Finset.univ fun i _ ↦
          (((continuous_apply i).comp_continuousOn (hz.continuousOn_Icc τ)).norm).pow 2
      have hV_deriv : ∀ s ∈ Ico 0 τ, HasDerivWithinAt V
          (2 * ∑ i : Fin M, RCLike.re (starRingEnd 𝕂 (z s i) *
            twoBoundaryTruncField M cpl d b s (z s) i)) (Ici s) s := fun s hs ↦ by
        have hsN : s ∈ Icc (0 : ℝ) N := ⟨hs.1, hs.2.le.trans hτ.2⟩
        have hb_eq : bClamp s = b s := by simp [bClamp, max_eq_left hsN.1, min_eq_left hsN.2]
        have hr_eq := TauCeti.radialRetraction_of_norm_le (hallR s hs)
        have hzs : HasDerivWithinAt z (twoBoundaryTruncField M cpl d b s (z s)) (Ici s) s := by
          have hd_z := hz.hasDerivWithinAt_Ici hs.1
          rwa [show F_clamp s (z s) = twoBoundaryTruncField M cpl d b s (z s) by
            ext j; simp only [F_clamp, twoBoundaryTruncField, hr_eq, hb_eq]] at hd_z
        simpa [V, Finset.mul_sum] using (HasDerivWithinAt.sum fun i (_ : i ∈ Finset.univ) ↦
          hasDerivWithinAt_rclike_norm_sq (hasDerivWithinAt_pi.mp hzs i)).const_add 1
      have hV_le : ∀ s ∈ Ico 0 τ, 2 * ∑ i : Fin M, RCLike.re (starRingEnd 𝕂 (z s i) *
            twoBoundaryTruncField M cpl d b s (z s) i) ≤ -(-μ) * V s := fun s hs ↦ by
        have hsN : s ∈ Icc (0 : ℝ) N := ⟨hs.1, hs.2.le.trans hτ.2⟩
        have hterm (i : Fin M) :
            RCLike.re (starRingEnd 𝕂 (z s i) * twoBoundaryTruncField M cpl d b s (z s) i) ≤
              (2 : ℝ) ^ (i.1 + 1) * RCLike.re (starRingEnd 𝕂 (z s i) *
                cpl (twoBoundaryPrev2 (b s).1 (b s).2 (twoBoundaryExtZero (z s)) i.1)
                  (twoBoundaryPrev1 (b s).2 (twoBoundaryExtZero (z s)) i.1)
                  (z s i) (twoBoundaryExtZero (z s) (i.1 + 1))
                  (twoBoundaryExtZero (z s) (i.1 + 2))) := by
          simp only [twoBoundaryTruncField, Algebra.mul_smul_comm, RCLike.smul_re, mul_sub, map_sub]
          have hdiss : 0 ≤ (d i * ‖z s i‖) * RCLike.re (starRingEnd 𝕂 (z s i) * z s i) := by
            rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
            exact mul_nonneg (mul_nonneg (hd i) (norm_nonneg _)) (sq_nonneg _)
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (i.1 + 1) by positivity]
        have hsum_le := (Finset.sum_le_sum fun i _ ↦ hterm i).trans (heng M (b s).1 (b s).2 (z s))
        have hb_bound : 1 + ‖(b s).1‖ ^ 2 + ‖(b s).2‖ ^ 2 ≤ B_env := by
          have h1 : ‖(b s).1‖ ≤ Rb :=
            (hBb1 s hsN).trans ((le_max_left Bb1 Bb2).trans (le_max_right 1 _))
          have h2 : ‖(b s).2‖ ≤ Rb :=
            (hBb2 s hsN).trans ((le_max_right Bb1 Bb2).trans (le_max_right 1 _))
          linarith [sq_le_sq' (by linarith [norm_nonneg (b s).1]) h1,
            sq_le_sq' (by linarith [norm_nonneg (b s).2]) h2]
        have hVs_pos : 0 ≤ V s := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        calc 2 * ∑ i : Fin M, RCLike.re (starRingEnd 𝕂 (z s i) *
              twoBoundaryTruncField M cpl d b s (z s) i)
          _ ≤ 2 * (C_eng * (1 + ‖(b s).1‖ ^ 2 + ‖(b s).2‖ ^ 2) * V s) := by linarith [hsum_le]
          _ ≤ 2 * (C_eng * B_env * V s) := by gcongr
          _ = -(-μ) * V s := by simp [μ]; ring
      have hVτ := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_deriv hV_le
        ⟨hτ.1, le_rfl⟩
      simp only [sub_zero, neg_mul, neg_neg, show V 0 = V0 by simp [V, V0, hz.apply_zero]] at hVτ
      have hVτ_bound : V τ ≤ V0 * Real.exp (μ * N) := hVτ.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hμ_nonneg)) (by positivity))
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
      have hi : ‖z τ i‖ ^ 2 ≤ V τ := by
        linarith [Finset.single_le_sum (f := fun j : Fin M ↦ ‖z τ j‖ ^ 2)
          (fun j _ ↦ sq_nonneg ‖z τ j‖) (Finset.mem_univ i)]
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (hi.trans hVτ_bound))
    have hz_bound : ∀ t ∈ Icc (0 : ℝ) N, ‖z t‖ ≤ R0 := fun t ht ↦ by
      by_contra hnot
      let S : Set ℝ := {s ∈ Icc (0 : ℝ) N | R ≤ ‖z s‖}
      by_cases hSne : S.Nonempty
      · have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
        have hS_closed : IsClosed S :=
          ((hz.continuousOn_Icc N).norm).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        let tstar := sInf S
        have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hSne hS_bdd
        have hlt_before : ∀ s ∈ Ico 0 tstar, ‖z s‖ ≤ R := fun s hs ↦ by
          by_contra hsR
          exact hs.2.not_ge
            (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, (not_le.mp hsR).le⟩)
        linarith [htstar_mem.2, hR0_lt, hgronwall_on htstar_mem.1 hlt_before]
      · exact hnot (hgronwall_on ht fun s hs ↦ by
          by_contra hsR; exact hSne ⟨s, ⟨hs.1, hs.2.le.trans ht.2⟩, (not_le.mp hsR).le⟩)
    refine ⟨z, hz.continuousOn_Icc N, hz.apply_zero, fun t ht ↦ ?_⟩
    have hd_z := hz.hasDerivWithinAt_Icc N ht
    have hb_eq : bClamp t = b t := by simp [bClamp, max_eq_left ht.1, min_eq_left ht.2]
    have hr_eq := TauCeti.radialRetraction_of_norm_le ((hz_bound t ht).trans hR0_lt.le)
    have hF_eq : F_clamp t (z t) = twoBoundaryTruncField M cpl d b t (z t) := by
      ext j; simp only [F_clamp, twoBoundaryTruncField, hr_eq, hb_eq]
    rwa [hF_eq] at hd_z
  choose xN hxN_cont hxN_zero hxN_deriv using hex_nat
  have hagree : ∀ {K N : ℕ}, K ≤ N → EqOn (xN K) (xN N) (Icc 0 K) := by
    intro K N hKN
    have hderiv_right : ∀ (L : ℕ), K ≤ L → ∀ s ∈ Ico (0 : ℝ) K,
        HasDerivWithinAt (xN L) (twoBoundaryTruncField M cpl d b s (xN L s)) (Ici s) s :=
      fun L hKL s hs ↦ by
        have hsL : s ∈ Ico (0 : ℝ) L := ⟨hs.1, hs.2.trans_le (Nat.cast_le.mpr hKL)⟩
        have hmem : Icc s L ∈ 𝓝[Ici s] s :=
          mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hsL.2))
            fun _ hr ↦ ⟨hr.1, hr.2.le⟩
        exact ((hxN_deriv L s (Ico_subset_Icc_self hsL)).mono
          (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hmem
    exact truncField_eqOn_Icc_unique hcpl d (hb.mono Icc_subset_Ici_self)
      (hxN_cont K) ((hxN_cont N).mono (Icc_subset_Icc_right (Nat.cast_le.mpr hKN)))
      (hxN_zero K) (hxN_zero N) (hderiv_right K le_rfl) (hderiv_right N hKN)
  let x : ℝ → Fin M → 𝕂 := fun t ↦ xN (⌈max t 0⌉₊ + 1) t
  have hx_eq : ∀ (N : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) N → x t = xN N t := fun N t ht ↦ by
    let K : ℕ := ⌈max t 0⌉₊ + 1
    have htK : t ∈ Icc (0 : ℝ) K :=
      ⟨ht.1, (le_max_left t 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))⟩
    rcases le_total K N with hKN | hNK
    · exact hagree hKN htK
    · exact (hagree hNK ht).symm
  have hx_sol : ODE.IsGlobalODESolutionIci (twoBoundaryTruncField M cpl d b) x₀ x := by
    have hlt (t : ℝ) : t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil t).trans_lt (by exact_mod_cast Nat.lt_succ_self ⌈t⌉₊)
    have hmem (t : ℝ) : Icc 0 ((⌈t⌉₊ + 1 : ℕ) : ℝ) ∈ 𝓝[Ici 0] t :=
      mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (hlt t)))
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩
    refine ⟨fun t ht ↦ ?_, by rw [hx_eq 0 ⟨le_rfl, Nat.cast_nonneg 0⟩, hxN_zero 0], fun t ht ↦ ?_⟩
    · exact ((hxN_cont (⌈t⌉₊ + 1) t ⟨ht, (hlt t).le⟩).congr (fun s hs ↦ hx_eq _ hs)
        (hx_eq _ ⟨ht, (hlt t).le⟩)).mono_of_mem_nhdsWithin (hmem t)
    · have hxt : x t = xN (⌈t⌉₊ + 1) t := hx_eq _ ⟨ht, (hlt t).le⟩
      rw [hxt]
      exact ((hxN_deriv (⌈t⌉₊ + 1) t ⟨ht, (hlt t).le⟩).congr (fun s hs ↦ hx_eq _ hs)
        hxt).mono_of_mem_nhdsWithin (hmem t)
  refine ⟨x, hx_sol, fun y hy t ht ↦ ?_⟩
  exact truncField_eqOn_Icc_unique hcpl d (hb.mono Icc_subset_Ici_self)
    (hy.continuousOn_Icc t) (hx_sol.continuousOn_Icc t) hy.apply_zero hx_sol.apply_zero
    (fun s hs ↦ hy.hasDerivWithinAt_Ici hs.1) (fun s hs ↦ hx_sol.hasDerivWithinAt_Ici hs.1)
    ⟨ht, le_rfl⟩

/-- Eddy-viscosity damping profile $d_k = 0$ for $k < N$ and $d_k = c_{k - N}$ for
$N \le k < N + J$. -/
@[expose] noncomputable def twoBoundaryDamping (N J : ℕ) (c : ℕ → ℝ) (i : Fin (N + J)) : ℝ :=
  if i.1 < N then 0 else c (i.1 - N)

@[simp, grind =] theorem twoBoundaryDamping_lt {N J : ℕ} {c : ℕ → ℝ} {i : Fin (N + J)}
    (hi : i.1 < N) : twoBoundaryDamping N J c i = 0 := by
  simp [twoBoundaryDamping, hi]

@[simp, grind =] theorem twoBoundaryDamping_ge {N J : ℕ} {c : ℕ → ℝ} {i : Fin (N + J)}
    (hi : N ≤ i.1) : twoBoundaryDamping N J c i = c (i.1 - N) := by
  simp [twoBoundaryDamping, not_lt.mpr hi]

private lemma twoBoundaryDamping_nonneg {N J : ℕ} {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (i : Fin (N + J)) : 0 ≤ twoBoundaryDamping N J c i := by
  unfold twoBoundaryDamping; split_ifs
  · exact le_rfl
  · exact hc _

private lemma twoBoundaryDamping_succ (N J : ℕ) (c : ℕ → ℝ) (i : Fin (N + J)) :
    twoBoundaryDamping (N + 1) J c ⟨i.1 + 1, by omega⟩ = twoBoundaryDamping N J c i := by
  simp only [twoBoundaryDamping]
  by_cases hi : i.1 < N
  · simp [hi, Nat.succ_lt_succ hi]
  · simp [hi, show ¬ i.1 + 1 < N + 1 from fun h ↦ hi (Nat.lt_of_succ_lt_succ h),
      Nat.succ_sub_succ_eq_sub]

private lemma existsUnique_twoBoundaryTruncSol {𝕂 : Type*} [RCLike 𝕂] (N J : ℕ)
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} (hcpl : IsWellPosedFiveCoupling 𝕂 cpl)
    (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (a : ℕ → 𝕂) {b : ℝ → 𝕂 × 𝕂} (hb : ContinuousOn b (Ici 0)) :
    ∃ x : ℝ → Fin (N + J) → 𝕂,
      ODE.IsGlobalODESolutionIci (twoBoundaryTruncField (N + J) cpl (twoBoundaryDamping N J c) b)
        (fun i ↦ a i.1) x ∧
      ∀ y, ODE.IsGlobalODESolutionIci
          (twoBoundaryTruncField (N + J) cpl (twoBoundaryDamping N J c) b) (fun i ↦ a i.1) y →
        EqOn y x (Ici 0) :=
  existsUnique_twoBoundaryTruncSol_core (N + J) hcpl (twoBoundaryDamping N J c)
    (twoBoundaryDamping_nonneg hc) hb (fun i ↦ a i.1)

private noncomputable def twoBoundaryTruncSol {𝕂 : Type*} [RCLike 𝕂] (N J : ℕ)
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} (hcpl : IsWellPosedFiveCoupling 𝕂 cpl)
    (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (a : ℕ → 𝕂) {b : ℝ → 𝕂 × 𝕂} (hb : ContinuousOn b (Ici 0)) :
    ℝ → Fin (N + J) → 𝕂 :=
  (existsUnique_twoBoundaryTruncSol N J hcpl c hc a hb).choose

private lemma twoBoundaryTruncSol_spec {𝕂 : Type*} [RCLike 𝕂] (N J : ℕ)
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} (hcpl : IsWellPosedFiveCoupling 𝕂 cpl)
    (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (a : ℕ → 𝕂) {b : ℝ → 𝕂 × 𝕂} (hb : ContinuousOn b (Ici 0)) :
    ODE.IsGlobalODESolutionIci (twoBoundaryTruncField (N + J) cpl (twoBoundaryDamping N J c) b)
      (fun i ↦ a i.1) (twoBoundaryTruncSol N J hcpl c hc a hb) ∧
    ∀ y, ODE.IsGlobalODESolutionIci
        (twoBoundaryTruncField (N + J) cpl (twoBoundaryDamping N J c) b) (fun i ↦ a i.1) y →
      EqOn y (twoBoundaryTruncSol N J hcpl c hc a hb) (Ici 0) :=
  (existsUnique_twoBoundaryTruncSol N J hcpl c hc a hb).choose_spec

private noncomputable def twoBoundaryTruncFlowRaw {𝕂 : Type*} [RCLike 𝕂] (N J : ℕ)
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} (hcpl : IsWellPosedFiveCoupling 𝕂 cpl)
    (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (t : ℝ) (a : ℕ → 𝕂) (b : ℝ → 𝕂 × 𝕂) : ℕ → 𝕂 :=
  @dite _ (0 < t ∧ HasFiniteTwoBoundaryEnergy a ∧ ContDiffOn ℝ 1 b (Ici 0))
    (Classical.propDecidable _)
    (fun h ↦ fun k ↦
      if hk : k < N + J then twoBoundaryTruncSol N J hcpl c hc a h.2.2.continuousOn t ⟨k, hk⟩
      else 0)
    (fun _ ↦ a)

private lemma twoBoundaryTruncFlowRaw_zero {𝕂 : Type*} [RCLike 𝕂] (N J : ℕ)
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} (hcpl : IsWellPosedFiveCoupling 𝕂 cpl)
    (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (a : ℕ → 𝕂) (b : ℝ → 𝕂 × 𝕂) :
    twoBoundaryTruncFlowRaw N J hcpl c hc 0 a b = a :=
  dite_eq_right (fun h ↦ (lt_irrefl 0 h.1).elim)

private noncomputable def twoBoundaryTruncFlowMapCore {𝕂 : Type*} [RCLike 𝕂] (N J : ℕ)
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} (hcpl : IsWellPosedFiveCoupling 𝕂 cpl)
    (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) : TwoBoundaryFlowMap 𝕂 where
  flow := twoBoundaryTruncFlowRaw N J hcpl c hc
  init := by exact twoBoundaryTruncFlowRaw_zero N J hcpl c hc
  energy {t} ht {a} ha {b} hb := by
    rcases ht.eq_or_lt with rfl | hgt
    · rw [twoBoundaryTruncFlowRaw_zero]; exact ha
    · rw [twoBoundaryTruncFlowRaw, dite_eq_left ⟨hgt, ha, hb⟩]
      exact summable_of_ne_finset_zero (s := Finset.range (N + J)) fun k hk ↦ by
        simp [not_lt.mp (Finset.mem_range.not.mp hk)]
  causal {t} ht {a} ha {b₁ b₂} hb₁ hb₂ hbeq := by
    rcases ht.eq_or_lt with rfl | hpos
    · rw [twoBoundaryTruncFlowRaw_zero, twoBoundaryTruncFlowRaw_zero]
    · rw [twoBoundaryTruncFlowRaw, twoBoundaryTruncFlowRaw, dite_eq_left ⟨hpos, ha, hb₁⟩,
        dite_eq_left ⟨hpos, ha, hb₂⟩]
      have hu₁ := (twoBoundaryTruncSol_spec N J hcpl c hc a hb₁.continuousOn).1
      have hu₂ := (twoBoundaryTruncSol_spec N J hcpl c hc a hb₂.continuousOn).1
      have hderiv₂ : ∀ s ∈ Ico 0 t,
          HasDerivWithinAt (twoBoundaryTruncSol N J hcpl c hc a hb₂.continuousOn)
            (twoBoundaryTruncField (N + J) cpl (twoBoundaryDamping N J c) b₁ s
              (twoBoundaryTruncSol N J hcpl c hc a hb₂.continuousOn s)) (Ici s) s :=
        fun s hs ↦ (hu₂.hasDerivWithinAt_Ici hs.1).congr_deriv <| by
          ext i; simp only [twoBoundaryTruncField, hbeq (Ico_subset_Icc_self hs)]
      have heq_Icc := truncField_eqOn_Icc_unique hcpl (twoBoundaryDamping N J c)
        (hb₁.continuousOn.mono Icc_subset_Ici_self) (hu₁.continuousOn_Icc t)
        (hu₂.continuousOn_Icc t) hu₁.apply_zero hu₂.apply_zero
        (fun s hs ↦ hu₁.hasDerivWithinAt_Ici hs.1) hderiv₂
      ext k; by_cases hk : k < N + J
      · simp only [hk, ↓reduceDIte]; exact congrFun (heq_Icc ⟨ht, le_rfl⟩) ⟨k, hk⟩
      · simp [hk]
  semigroup {t s} ht hs {a} ha {b} hb := by
    have hb_sh := contDiffOn_twoBoundaryShift ht hb
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [zero_add, twoBoundaryShift_zero, twoBoundaryTruncFlowRaw_zero]
    · rcases hs.eq_or_lt with rfl | hs_pos
      · rw [add_zero, twoBoundaryTruncFlowRaw_zero]
      · have hts_pos : 0 < t + s := add_pos ht_pos hs_pos
        let U := twoBoundaryTruncSol N J hcpl c hc a hb.continuousOn
        have hU := (twoBoundaryTruncSol_spec N J hcpl c hc a hb.continuousOn).1
        let a' : ℕ → 𝕂 := fun k ↦ if hk : k < N + J then U t ⟨k, hk⟩ else 0
        have ha' : HasFiniteTwoBoundaryEnergy a' :=
          summable_of_ne_finset_zero (s := Finset.range (N + J)) fun k hk ↦ by
            simp [a', not_lt.mp (Finset.mem_range.not.mp hk)]
        have hflow_t : twoBoundaryTruncFlowRaw N J hcpl c hc t a b = a' := by
          rw [twoBoundaryTruncFlowRaw, dite_eq_left ⟨ht_pos, ha, hb⟩]
        rw [twoBoundaryTruncFlowRaw, dite_eq_left ⟨hts_pos, ha, hb⟩]
        change _ = twoBoundaryTruncFlowRaw N J hcpl c hc s
          (twoBoundaryTruncFlowRaw N J hcpl c hc t a b) (twoBoundaryShift t b)
        rw [hflow_t, twoBoundaryTruncFlowRaw, dite_eq_left ⟨hs_pos, ha', hb_sh⟩]
        have hshift_sol : ODE.IsGlobalODESolutionIci
            (twoBoundaryTruncField (N + J) cpl (twoBoundaryDamping N J c) (twoBoundaryShift t b))
            (fun i ↦ a' i.1) (fun τ ↦ U (t + τ)) := by
          have hm : MapsTo (fun τ : ℝ ↦ t + τ) (Ici 0) (Ici 0) :=
            fun τ hτ ↦ add_nonneg ht_pos.le hτ
          refine ⟨hU.continuousOn.comp (continuous_const.add continuous_id).continuousOn hm,
            by ext i; simp [a', i.2], fun τ hτ ↦ ?_⟩
          have hlin : HasDerivWithinAt (fun r : ℝ ↦ t + r) 1 (Ici 0) τ := by
            simpa using ((hasDerivAt_id τ).const_add t).hasDerivWithinAt
          have hd_sh := (hU.hasDerivWithinAt (add_nonneg ht_pos.le hτ)).scomp τ hlin hm
          simp only [Function.comp_def, one_smul] at hd_sh
          exact hd_sh.congr_deriv (by ext i; simp [twoBoundaryTruncField, U])
        have heq_s := (twoBoundaryTruncSol_spec N J hcpl c hc a' hb_sh.continuousOn).2
          _ hshift_sol hs_pos.le
        ext k; by_cases hk : k < N + J
        · simp [hk, ← congrFun heq_s ⟨k, hk⟩, U]
        · simp [hk]
  flow_of_neg {_} ht _ _ := dite_eq_right (fun h ↦ (not_lt_of_gt ht h.1).elim)
  flow_of_not_energy _ {_} _ ha := dite_eq_right (fun h ↦ ha h.2.1)
  flow_of_not_contDiffOn _ _ {_} hb := dite_eq_right (fun h ↦ hb h.2.2)

private lemma twoBoundaryTruncFlowMapCore_apply {𝕂 : Type*} [RCLike 𝕂] (N J : ℕ)
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} (hcpl : IsWellPosedFiveCoupling 𝕂 cpl)
    (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) {t : ℝ} (ht : 0 ≤ t) {a : ℕ → 𝕂}
    (ha : HasFiniteTwoBoundaryEnergy a) {b : ℝ → 𝕂 × 𝕂} (hb : ContDiffOn ℝ 1 b (Ici 0)) (k : ℕ) :
    (twoBoundaryTruncFlowMapCore N J hcpl c hc).flow t a b k =
      if hk : k < N + J then twoBoundaryTruncSol N J hcpl c hc a hb.continuousOn t ⟨k, hk⟩
      else if t = 0 then a k else 0 := by
  rcases ht.eq_or_lt with rfl | hpos
  · rw [(twoBoundaryTruncFlowMapCore N J hcpl c hc).init]
    by_cases hk : k < N + J
    · simp [hk, (twoBoundaryTruncSol_spec N J hcpl c hc a hb.continuousOn).1.apply_zero]
    · simp [hk]
  · change twoBoundaryTruncFlowRaw N J hcpl c hc t a b k = _
    rw [twoBoundaryTruncFlowRaw, dite_eq_left ⟨hpos, ha, hb⟩]; simp [hpos.ne']

private lemma twoBoundaryTruncFlowMapCore_timeScaleInvariant {𝕂 : Type*} [RCLike 𝕂] (N J : ℕ)
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} (hcpl : IsWellPosedFiveCoupling 𝕂 cpl)
    (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) :
    IsTwoBoundaryTimeScaleInvariant (twoBoundaryTruncFlowMapCore N J hcpl c hc) := by
  intro α hα t ht a ha b hb
  have hbα := contDiffOn_twoBoundaryTimeScale hα.le hb
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_div, (twoBoundaryTruncFlowMapCore N J hcpl c hc).init,
      (twoBoundaryTruncFlowMapCore N J hcpl c hc).init]
    ext k; simp only [Pi.smul_apply, smul_smul, one_div_mul_cancel hα.ne', one_smul]
  · have htα_pos : 0 < t / α := div_pos ht_pos hα
    let Uα := twoBoundaryTruncSol N J hcpl c hc (α • a) hbα.continuousOn
    have hUα := (twoBoundaryTruncSol_spec N J hcpl c hc (α • a) hbα.continuousOn).1
    let W : ℝ → Fin (N + J) → 𝕂 := fun τ ↦ (1 / α) • Uα (τ / α)
    have hW_sol : ODE.IsGlobalODESolutionIci
        (twoBoundaryTruncField (N + J) cpl (twoBoundaryDamping N J c) b) (fun i ↦ a i.1) W := by
      have hm : MapsTo (fun τ : ℝ ↦ τ / α) (Ici 0) (Ici 0) := fun τ hτ ↦ div_nonneg hτ hα.le
      refine ⟨(hUα.continuousOn.comp (continuous_id.div_const α).continuousOn hm).const_smul
          (1 / α), ?_, fun τ hτ ↦ ?_⟩
      · ext i
        simp only [W, Uα, zero_div, hUα.apply_zero, Pi.smul_apply, smul_smul,
          one_div_mul_cancel hα.ne', one_smul]
      · have hlin : HasDerivWithinAt (fun r : ℝ ↦ r / α) (1 / α) (Ici 0) τ := by
          simpa [one_div] using ((hasDerivAt_id τ).div_const α).hasDerivWithinAt
        have hd := ((hUα.hasDerivWithinAt (div_nonneg hτ hα.le)).scomp τ hlin hm).const_smul
          (1 / α)
        refine hd.congr_deriv ?_
        ext i
        change (1 / α) • (1 / α) • twoBoundaryTruncField (N + J) cpl (twoBoundaryDamping N J c)
          (twoBoundaryTimeScale α b) (τ / α) (Uα (τ / α)) i = _
        simp only [twoBoundaryTruncField]
        have hext : twoBoundaryExtZero (Uα (τ / α)) = α • twoBoundaryExtZero (W τ) := by
          ext k; by_cases hk : k < N + J
          · simp only [twoBoundaryExtZero_lt _ hk, W, Pi.smul_apply, smul_smul]
            field_simp [hα.ne']; exact (one_smul ℝ _).symm
          · simp [twoBoundaryExtZero_ge _ (not_lt.mp hk)]
        have hb1 : (twoBoundaryTimeScale α b (τ / α)).1 = α • (b τ).1 := by
          simp [mul_div_cancel₀ _ hα.ne']
        have hb2 : (twoBoundaryTimeScale α b (τ / α)).2 = α • (b τ).2 := by
          simp [mul_div_cancel₀ _ hα.ne']
        have hp2 := twoBoundaryPrev2_smul α (b τ).1 (b τ).2 (twoBoundaryExtZero (W τ)) i.1
        have hp1 := twoBoundaryPrev1_smul α (b τ).2 (twoBoundaryExtZero (W τ)) i.1
        have hWi : Uα (τ / α) i = α • W τ i := by
          simp only [W, Pi.smul_apply, smul_smul]; field_simp [hα.ne']; exact (one_smul ℝ _).symm
        rw [hext, hb1, hb2, hp2, hp1, hWi, norm_smul, Real.norm_of_nonneg hα.le]
        simp only [Pi.smul_apply]
        rw [hcpl.hom]
        simp only [smul_sub, smul_smul]
        congr 1 <;> congr 1 <;> field_simp [hα.ne']
    have hW_eq := (twoBoundaryTruncSol_spec N J hcpl c hc a hb.continuousOn).2 W hW_sol ht_pos.le
    ext k
    rw [twoBoundaryTruncFlowMapCore_apply N J hcpl c hc ht_pos.le ha hb k, Pi.smul_apply,
      twoBoundaryTruncFlowMapCore_apply N J hcpl c hc htα_pos.le (ha.smul α) hbα k]
    by_cases hk : k < N + J
    · simp only [hk, ↓reduceDIte, ← congrFun hW_eq ⟨k, hk⟩]; rfl
    · simp [hk, ht_pos.ne', htα_pos.ne']

private lemma twoBoundaryTruncFlowMapCore_rg {𝕂 : Type*} [RCLike 𝕂] (N J : ℕ) (hJ : 2 ≤ J)
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} (hcpl : IsWellPosedFiveCoupling 𝕂 cpl)
    (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) :
    ∃ hRen : IsTwoBoundaryRenormalizable cpl (twoBoundaryTruncFlowMapCore N J hcpl c hc),
      twoBoundaryTruncFlowMapCore (N + 1) J hcpl c hc =
        twoBoundaryRgOp cpl (twoBoundaryTruncFlowMapCore N J hcpl c hc) hRen := by
  let ΦN := twoBoundaryTruncFlowMapCore N J hcpl c hc
  have h0lt : 0 < N + J := by omega
  have h1lt : 1 < N + J := by omega
  have h0lt1 : 0 < N + 1 + J := by omega
  have h1lt1 : 1 < N + 1 + J := by omega
  have h2lt1 : 2 < N + 1 + J := by omega
  have hex_match : ∀ {a : ℕ → 𝕂}, HasFiniteTwoBoundaryEnergy a → ∀ {b : ℝ → 𝕂 × 𝕂},
      (hb : ContDiffOn ℝ 1 b (Ici 0)) →
      let U1 := twoBoundaryTruncSol (N + 1) J hcpl c hc a hb.continuousOn
      let u₁ : ℝ → 𝕂 := fun t ↦ U1 t ⟨0, h0lt1⟩
      ∃ hu₁_cd : ContDiffOn ℝ 1 u₁ (Ici 0), IsTwoBoundaryRgShell1Sol cpl ΦN a b u₁ ∧
        ∀ t ≥ 0, ∀ i : Fin (N + J),
          twoBoundaryTruncSol N J hcpl c hc (twoBoundaryScaleUp 2 a)
            (contDiffOn_twoBoundarySpaceScale hb hu₁_cd).continuousOn t i =
          (2 : ℝ) • U1 t ⟨i.1 + 1, by omega⟩ := by
    intro a ha b hb
    let U1 := twoBoundaryTruncSol (N + 1) J hcpl c hc a hb.continuousOn
    have hU1 := (twoBoundaryTruncSol_spec (N + 1) J hcpl c hc a hb.continuousOn).1
    let u₁ : ℝ → 𝕂 := fun t ↦ U1 t ⟨0, h0lt1⟩
    have hu₁_cd : ContDiffOn ℝ 1 u₁ (Ici 0) := by
      refine contDiffOn_one_of_hasDerivWithinAt_vec
        (fun t ht ↦ hasDerivWithinAt_pi.mp (hU1.hasDerivWithinAt ht) ⟨0, h0lt1⟩) ?_
      have hcoord : ∀ m (hm : m < N + 1 + J), ContinuousOn (fun t ↦ U1 t ⟨m, hm⟩) (Ici 0) :=
        fun m hm ↦ (continuous_apply (⟨m, hm⟩ : Fin (N + 1 + J))).comp_continuousOn
          hU1.continuousOn
      have harg : ContinuousOn (fun t ↦ ((b t).1, (b t).2, U1 t ⟨0, h0lt1⟩,
          U1 t ⟨1, h1lt1⟩, U1 t ⟨2, h2lt1⟩)) (Ici 0) :=
        (continuous_fst.comp_continuousOn hb.continuousOn).prodMk
          ((continuous_snd.comp_continuousOn hb.continuousOn).prodMk
            ((hcoord 0 h0lt1).prodMk ((hcoord 1 h1lt1).prodMk (hcoord 2 h2lt1))))
      exact ((hcpl.cont.comp_continuousOn harg).const_smul ((2 : ℝ) ^ (0 + 1))).congr
        fun t _ ↦ by
          simp only [twoBoundaryTruncField, twoBoundaryDamping_lt (i := ⟨0, h0lt1⟩)
            (Nat.zero_lt_succ N), zero_mul, zero_smul, sub_zero, twoBoundaryPrev2_zero,
            twoBoundaryPrev1_zero, twoBoundaryExtZero_lt _ h1lt1, twoBoundaryExtZero_lt _ h2lt1]
          rfl
    have hbT_cd := contDiffOn_twoBoundarySpaceScale hb hu₁_cd
    let V : ℝ → Fin (N + J) → 𝕂 := fun t i ↦ (2 : ℝ) • U1 t ⟨i.1 + 1, by omega⟩
    have hV_sol : ODE.IsGlobalODESolutionIci (twoBoundaryTruncField (N + J) cpl
        (twoBoundaryDamping N J c) (twoBoundarySpaceScale 2 b u₁))
        (fun i ↦ twoBoundaryScaleUp 2 a i.1) V := by
      refine ⟨continuousOn_pi.mpr fun i ↦
          ((continuous_apply (⟨i.1 + 1, by omega⟩ : Fin (N + 1 + J))).comp_continuousOn
            hU1.continuousOn).const_smul (2 : ℝ),
        by ext i; simp [V, U1, hU1.apply_zero], fun t ht ↦ ?_⟩
      rw [hasDerivWithinAt_pi]; intro i
      refine ((hasDerivWithinAt_pi.mp (hU1.hasDerivWithinAt ht) ⟨i.1 + 1, by omega⟩).const_smul
        (2 : ℝ)).congr_deriv ?_
      simp only [twoBoundaryTruncField]
      have hdamp := twoBoundaryDamping_succ N J c i
      have hext_succ (m : ℕ) : (2 : ℝ) • twoBoundaryExtZero (U1 t) (m + 1) =
          twoBoundaryExtZero (V t) m := by
        by_cases hm : m < N + J
        · rw [twoBoundaryExtZero_lt _ (show m + 1 < N + 1 + J by omega), twoBoundaryExtZero_lt _ hm]
        · rw [twoBoundaryExtZero_ge _ (show N + 1 + J ≤ m + 1 by omega),
            twoBoundaryExtZero_ge _ (not_lt.mp hm), smul_zero]
      have hp2 : twoBoundaryPrev2 (twoBoundarySpaceScale 2 b u₁ t).1
          (twoBoundarySpaceScale 2 b u₁ t).2 (twoBoundaryExtZero (V t)) i.1 =
          (2 : ℝ) • twoBoundaryPrev2 (b t).1 (b t).2 (twoBoundaryExtZero (U1 t)) (i.1 + 1) := by
        rcases i with ⟨_ | _ | m, _⟩ <;> [simp; simp [u₁, h0lt1];
          (rw [twoBoundaryPrev2_add_two, twoBoundaryPrev2_add_two]; exact (hext_succ m).symm)]
      have hp1 : twoBoundaryPrev1 (twoBoundarySpaceScale 2 b u₁ t).2
          (twoBoundaryExtZero (V t)) i.1 =
          (2 : ℝ) • twoBoundaryPrev1 (b t).2 (twoBoundaryExtZero (U1 t)) (i.1 + 1) := by
        rcases i with ⟨_ | m, _⟩ <;> [simp [u₁, h0lt1];
          (rw [twoBoundaryPrev1_succ, twoBoundaryPrev1_succ]; exact (hext_succ m).symm)]
      have hVi : V t i = (2 : ℝ) • U1 t ⟨i.1 + 1, by omega⟩ := rfl
      have hnorm : ‖V t i‖ = 2 * ‖U1 t ⟨i.1 + 1, by omega⟩‖ := by
        rw [hVi, norm_smul, Real.norm_of_nonneg (by norm_num)]
      rw [hp2, hp1, ← hext_succ (i.1 + 1), ← hext_succ (i.1 + 2), hVi, hcpl.hom, hnorm, ← hdamp]
      simp only [smul_sub, smul_smul, pow_succ']; congr 1 <;> congr 1 <;> ring
    have hV_eq := (twoBoundaryTruncSol_spec N J hcpl c hc (twoBoundaryScaleUp 2 a)
      hbT_cd.continuousOn).2 V hV_sol
    refine ⟨hu₁_cd, ⟨hu₁_cd, congrFun hU1.apply_zero ⟨0, h0lt1⟩, fun t ht ↦ ?_⟩,
      fun t ht i ↦ (congrFun (hV_eq ht) i).symm⟩
    refine (hasDerivWithinAt_pi.mp (hU1.hasDerivWithinAt ht) ⟨0, h0lt1⟩).congr_deriv ?_
    have huT0 : ΦN.flow t (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b u₁) 0 =
        (2 : ℝ) • U1 t ⟨1, h1lt1⟩ := by
      rw [twoBoundaryTruncFlowMapCore_apply N J hcpl c hc ht (ha.scaleUp 2) hbT_cd 0]
      simp only [h0lt, ↓reduceDIte, ← congrFun (hV_eq ht) ⟨0, h0lt⟩]; rfl
    have huT1 : ΦN.flow t (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b u₁) 1 =
        (2 : ℝ) • U1 t ⟨2, h2lt1⟩ := by
      rw [twoBoundaryTruncFlowMapCore_apply N J hcpl c hc ht (ha.scaleUp 2) hbT_cd 1]
      simp only [h1lt, ↓reduceDIte, ← congrFun (hV_eq ht) ⟨1, h1lt⟩]; rfl
    change twoBoundaryTruncField (N + 1 + J) cpl (twoBoundaryDamping (N + 1) J c) b t (U1 t)
      ⟨0, h0lt1⟩ = _
    simp only [twoBoundaryTruncField, twoBoundaryDamping_lt (i := ⟨0, h0lt1⟩) (Nat.zero_lt_succ N),
      zero_mul, zero_smul, sub_zero, zero_add, pow_one, twoBoundaryPrev2_zero,
      twoBoundaryPrev1_zero, twoBoundaryExtZero_lt _ h1lt1, twoBoundaryExtZero_lt _ h2lt1]
    rw [huT0, huT1, smul_smul, smul_smul]; norm_num; rfl
  have hRen : IsTwoBoundaryRenormalizable cpl ΦN := fun a ha b hb ↦ by
    obtain ⟨_, hu₁_sol, _⟩ := hex_match ha hb
    refine ⟨_, hu₁_sol, fun v₁ hv₁ ↦ ?_⟩
    have hbv_cd := contDiffOn_twoBoundarySpaceScale hb hv₁.1
    let UN := twoBoundaryTruncSol N J hcpl c hc (twoBoundaryScaleUp 2 a) hbv_cd.continuousOn
    have hUN := (twoBoundaryTruncSol_spec N J hcpl c hc (twoBoundaryScaleUp 2 a)
      hbv_cd.continuousOn).1
    let W1 : ℝ → Fin (N + 1 + J) → 𝕂 := fun t j ↦
      if hj0 : j.1 = 0 then v₁ t else (1 / 2 : ℝ) • UN t ⟨j.1 - 1, by omega⟩
    have hW1_sol : ODE.IsGlobalODESolutionIci (twoBoundaryTruncField (N + 1 + J) cpl
        (twoBoundaryDamping (N + 1) J c) b) (fun j ↦ a j.1) W1 := by
      refine ⟨continuousOn_pi.mpr fun j ↦ ?_, ?_, fun t ht ↦ ?_⟩
      · by_cases hj0 : j.1 = 0
        · change ContinuousOn (fun t ↦ if h : j.1 = 0 then v₁ t else _) (Ici 0)
          simpa only [hj0, ↓reduceDIte] using hv₁.1.continuousOn
        · change ContinuousOn (fun t ↦ if h : j.1 = 0 then v₁ t else _) (Ici 0)
          simp only [hj0, ↓reduceDIte]
          exact ((continuous_apply (⟨j.1 - 1, by omega⟩ : Fin (N + J))).comp_continuousOn
            hUN.continuousOn).const_smul (1 / 2 : ℝ)
      · ext ⟨_ | m, hj_lt⟩
        · simp [W1, hv₁.2.1]
        · have hm_lt : m < N + J := by omega
          change (1 / 2 : ℝ) • twoBoundaryTruncSol N J hcpl c hc (twoBoundaryScaleUp 2 a)
            hbv_cd.continuousOn 0 ⟨m, hm_lt⟩ = a (m + 1)
          rw [congrFun hUN.apply_zero ⟨m, hm_lt⟩, twoBoundaryScaleUp_apply, smul_smul]; norm_num
      · rw [hasDerivWithinAt_pi]; intro j
        by_cases hj0 : j.1 = 0
        · rw [show j = ⟨0, h0lt1⟩ from Fin.ext hj0]
          refine ((hv₁.2.2 t ht).congr (f₁ := fun τ ↦ W1 τ ⟨0, h0lt1⟩)
            (fun _ _ ↦ rfl) rfl).congr_deriv ?_
          have huT0 : ΦN.flow t (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b v₁) 0 =
              UN t ⟨0, h0lt⟩ := by
            rw [twoBoundaryTruncFlowMapCore_apply N J hcpl c hc ht (ha.scaleUp 2) hbv_cd 0]
            simp [h0lt, UN]
          have huT1 : ΦN.flow t (twoBoundaryScaleUp 2 a) (twoBoundarySpaceScale 2 b v₁) 1 =
              UN t ⟨1, h1lt⟩ := by
            rw [twoBoundaryTruncFlowMapCore_apply N J hcpl c hc ht (ha.scaleUp 2) hbv_cd 1]
            simp [h1lt, UN]
          simp only [twoBoundaryTruncField,
            twoBoundaryDamping_lt (i := ⟨0, h0lt1⟩) (Nat.zero_lt_succ N), zero_mul, zero_smul,
            sub_zero, zero_add, pow_one, twoBoundaryPrev2_zero, twoBoundaryPrev1_zero,
            twoBoundaryExtZero_lt _ h1lt1, twoBoundaryExtZero_lt _ h2lt1, W1]
          rw [huT0, huT1]; simp
        · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hj0
          have hm_lt : m < N + J := by omega
          rw [show j = ⟨m + 1, by omega⟩ from Fin.ext hm_eq]
          refine (((hasDerivWithinAt_pi.mp (hUN.hasDerivWithinAt ht)
            ⟨m, hm_lt⟩).const_smul (1 / 2 : ℝ)).congr (f₁ := fun τ ↦ W1 τ ⟨m + 1, by omega⟩)
            (fun τ _ ↦ by simp [W1, UN]) (by simp [W1, UN])).congr_deriv ?_
          have hext_m (q : ℕ) : twoBoundaryExtZero (UN t) q =
              (2 : ℝ) • twoBoundaryExtZero (W1 t) (q + 1) := by
            by_cases hq : q < N + J
            · rw [twoBoundaryExtZero_lt _ hq,
                twoBoundaryExtZero_lt _ (show q + 1 < N + 1 + J by omega)]; simp [W1, smul_smul]
            · rw [twoBoundaryExtZero_ge _ (not_lt.mp hq),
                twoBoundaryExtZero_ge _ (show N + 1 + J ≤ q + 1 by omega), smul_zero]
          have hp2 : twoBoundaryPrev2 (twoBoundarySpaceScale 2 b v₁ t).1
              (twoBoundarySpaceScale 2 b v₁ t).2 (twoBoundaryExtZero (UN t)) m =
              (2 : ℝ) • twoBoundaryPrev2 (b t).1 (b t).2 (twoBoundaryExtZero (W1 t)) (m + 1) := by
            rcases m with _ | _ | r <;> [simp; simp [W1, h0lt1];
              (rw [twoBoundaryPrev2_add_two, twoBoundaryPrev2_add_two]; exact hext_m r)]
          have hp1 : twoBoundaryPrev1 (twoBoundarySpaceScale 2 b v₁ t).2
              (twoBoundaryExtZero (UN t)) m =
              (2 : ℝ) • twoBoundaryPrev1 (b t).2 (twoBoundaryExtZero (W1 t)) (m + 1) := by
            rcases m with _ | r <;> [simp [W1, h0lt1];
              (rw [twoBoundaryPrev1_succ, twoBoundaryPrev1_succ]; exact hext_m r)]
          have hUNm : UN t ⟨m, hm_lt⟩ = (2 : ℝ) • W1 t ⟨m + 1, by omega⟩ := by simp [W1, smul_smul]
          change (1 / 2 : ℝ) • twoBoundaryTruncField (N + J) cpl (twoBoundaryDamping N J c)
            (twoBoundarySpaceScale 2 b v₁) t (UN t) ⟨m, hm_lt⟩ = _
          simp only [twoBoundaryTruncField]
          rw [hp2, hp1, hext_m (m + 1), hext_m (m + 2), show m + 2 + 1 = m + 1 + 2 by omega, hUNm,
            norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hcpl.hom,
            ← twoBoundaryDamping_succ N J c ⟨m, hm_lt⟩]
          simp only [smul_sub, smul_smul, pow_succ']; congr 1 <;> congr 1 <;> ring
    intro t ht
    simpa [W1] using congrFun
      ((twoBoundaryTruncSol_spec (N + 1) J hcpl c hc a hb.continuousOn).2 W1 hW1_sol ht)
      ⟨0, h0lt1⟩
  refine ⟨hRen, TwoBoundaryFlowMap.ext_nonneg fun t ht a ha b hb ↦ ?_⟩
  obtain ⟨hu₁_cd, hu₁_sol, hV_match⟩ := hex_match ha hb
  let U1 := twoBoundaryTruncSol (N + 1) J hcpl c hc a hb.continuousOn
  let u₁ : ℝ → 𝕂 := fun τ ↦ U1 τ ⟨0, h0lt1⟩
  have hu₁_eq : EqOn u₁ (twoBoundaryRgShell1 hRen a ha hb) (Ici 0) :=
    (twoBoundaryRgShell1_spec hRen a ha hb).2 u₁ hu₁_sol
  ext k; rcases k with _ | m
  · rw [twoBoundaryTruncFlowMapCore_apply (N + 1) J hcpl c hc ht ha hb 0,
      (twoBoundaryRgOp_flow_eq hRen ht ha hb).1]
    simpa only [h0lt1, ↓reduceDIte] using hu₁_eq ht
  · rw [twoBoundaryTruncFlowMapCore_apply (N + 1) J hcpl c hc ht ha hb (m + 1),
      (twoBoundaryRgOp_flow_eq hRen ht ha hb).2 m]
    have hbu_eq : EqOn (twoBoundarySpaceScale 2 b u₁)
        (twoBoundarySpaceScale 2 b (twoBoundaryRgShell1 hRen a ha hb)) (Icc 0 t) :=
      fun s hs ↦ by simp [hu₁_eq hs.1]
    have hcd_bu1 := contDiffOn_twoBoundarySpaceScale hb hu₁_cd
    have hcd_bu2 := contDiffOn_twoBoundarySpaceScale hb
      (twoBoundaryRgShell1_spec hRen a ha hb).1.1
    rw [← congrFun (ΦN.causal ht (ha.scaleUp 2) hcd_bu1 hcd_bu2 hbu_eq) m,
      twoBoundaryTruncFlowMapCore_apply N J hcpl c hc ht (ha.scaleUp 2) hcd_bu1 m]
    by_cases hm : m < N + J
    · simp only [show m + 1 < N + 1 + J by omega, hm, ↓reduceDIte]
      rw [hV_match t ht ⟨m, hm⟩, smul_smul]; norm_num
    · simp only [show ¬ m + 1 < N + 1 + J by omega, hm, ↓reduceDIte]
      rcases eq_or_lt_of_le ht with rfl | hpos <;> [simp [smul_smul]; simp [hpos.ne']]

/-! ## 2. Concrete Gledzer and Sabra Truncated Flow Maps, Perturbations, and Benchmark Data -/

private lemma norm_extZero_sq_le_sum {𝕂 : Type*} [NormedAddCommGroup 𝕂] {M : ℕ} (w : Fin M → 𝕂)
    (k : ℕ) : ‖twoBoundaryExtZero w k‖ ^ 2 ≤ ∑ i : Fin M, ‖w i‖ ^ 2 := by
  by_cases hk : k < M
  · rw [twoBoundaryExtZero_lt w hk]
    exact Finset.single_le_sum (f := fun j : Fin M ↦ ‖w j‖ ^ 2)
      (fun j _ ↦ sq_nonneg ‖w j‖) (Finset.mem_univ (⟨k, hk⟩ : Fin M))
  · rw [twoBoundaryExtZero_ge w (not_lt.mp hk), norm_zero, zero_pow two_ne_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma gledzer_wellPosed : IsWellPosedFiveCoupling ℝ gledzerCoupling where
  cont := by simp only [gledzerCoupling_def]; fun_prop
  hom α x₁ x₂ x₃ x₄ x₅ := gledzerCoupling_smul α x₁ x₂ x₃ x₄ x₅
  lip_ball := by
    refine ⟨16, by norm_num, fun R hR x y hx hy ↦ ?_⟩
    have hdiff : gledzerCoupling (x 0) (x 1) (x 2) (x 3) (x 4) -
        gledzerCoupling (y 0) (y 1) (y 2) (y 3) (y 4) =
        (9 / 40 : ℝ) * (x 1 * x 0 - y 1 * y 0) + (11 / 20 : ℝ) * (x 3 * x 1 - y 3 * y 1) -
        (2 : ℝ) * (x 4 * x 3 - y 4 * y 3) + (2 : ℝ) * (x 3 * x 3 - y 3 * y 3) -
        (x 2 * x 1 - y 2 * y 1) := by simp only [gledzerCoupling_def]; ring
    rw [hdiff]
    have hsub_le (k : Fin 5) : ‖x k - y k‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) k
    have hbnd (i j : Fin 5) : ‖x i * x j - y i * y j‖ ≤ 2 * R * ‖x - y‖ := by
      linarith [norm_mul_sub_mul_le_of_le (b₁ := x j) (a₂ := y i) (hx i) (hy j),
        mul_le_mul_of_nonneg_left (hsub_le j) (by linarith : 0 ≤ R),
        mul_le_mul_of_nonneg_left (hsub_le i) (by linarith : 0 ≤ R)]
    let t1 := (9 / 40 : ℝ) * (x 1 * x 0 - y 1 * y 0)
    let t2 := (11 / 20 : ℝ) * (x 3 * x 1 - y 3 * y 1)
    let t3 := (2 : ℝ) * (x 4 * x 3 - y 4 * y 3)
    let t4 := (2 : ℝ) * (x 3 * x 3 - y 3 * y 3); let t5 := x 2 * x 1 - y 2 * y 1
    have ht1 : ‖t1‖ ≤ (9 / 20 : ℝ) * R * ‖x - y‖ := by
      rw [norm_mul, Real.norm_of_nonneg (by norm_num)]; linarith [hbnd 1 0]
    have ht2 : ‖t2‖ ≤ (11 / 10 : ℝ) * R * ‖x - y‖ := by
      rw [norm_mul, Real.norm_of_nonneg (by norm_num)]; linarith [hbnd 3 1]
    have ht3 : ‖t3‖ ≤ 4 * R * ‖x - y‖ := by
      rw [norm_mul, Real.norm_of_nonneg (by norm_num)]; linarith [hbnd 4 3]
    have ht4 : ‖t4‖ ≤ 4 * R * ‖x - y‖ := by
      rw [norm_mul, Real.norm_of_nonneg (by norm_num)]; linarith [hbnd 3 3]
    linarith [norm_sub_le (t1 + t2 - t3 + t4) t5, norm_add_le (t1 + t2 - t3) t4,
      norm_sub_le (t1 + t2) t3, norm_add_le t1 t2, hbnd 2 1,
      mul_nonneg (by linarith : 0 ≤ R) (norm_nonneg (x - y))]
  energy_bound := by
    refine ⟨4, by norm_num, fun M b_m1 b_0 w ↦ ?_⟩
    let u := twoBoundaryExtZero w
    have hsum_eq : ∑ i : Fin M, (2 : ℝ) ^ (i.1 + 1) * RCLike.re (starRingEnd ℝ (w i) *
          gledzerCoupling (twoBoundaryPrev2 b_m1 b_0 u i.1) (twoBoundaryPrev1 b_0 u i.1)
            (w i) (u (i.1 + 1)) (u (i.1 + 2))) =
        ∑ k ∈ Finset.range M, (2 : ℝ) ^ (k + 1) * u k *
          gledzerCoupling (twoBoundaryPrev2 b_m1 b_0 u k) (twoBoundaryPrev1 b_0 u k)
            (u k) (u (k + 1)) (u (k + 2)) := by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by simp [u, mul_assoc]
    rw [hsum_eq, gledzerCoupling_energy_sum M b_m1 b_0 u (fun k hk ↦ twoBoundaryExtZero_ge w hk)]
    have hu0 : (u 0) ^ 2 ≤ ∑ i : Fin M, (w i) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using norm_extZero_sq_le_sum w 0
    have hu1 : (u 1) ^ 2 ≤ ∑ i : Fin M, (w i) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using norm_extZero_sq_le_sum w 1
    simp only [Real.norm_eq_abs, sq_abs]
    have hy1 : (9 / 20 : ℝ) * b_0 * b_m1 * u 0 ≤ (b_0 ^ 2 + b_m1 ^ 2) * (1 + (u 0) ^ 2) := by
      nlinarith [sq_nonneg (b_0 - b_m1), sq_nonneg (b_0 + b_m1), sq_nonneg (u 0 - 1),
        sq_nonneg (u 0 + 1), sq_nonneg (b_0 * u 0 - b_m1), sq_nonneg (b_0 * u 0 + b_m1)]
    nlinarith [sq_nonneg (b_0 + 1), sq_nonneg (u 0), sq_nonneg (b_0 * u 0 - u 1),
      sq_nonneg b_m1, sq_nonneg b_0]

private lemma sabra_wellPosed : IsWellPosedFiveCoupling ℂ sabraCoupling where
  cont := by simp only [sabraCoupling_def]; fun_prop
  hom α x₁ x₂ x₃ x₄ x₅ := sabraCoupling_smul α x₁ x₂ x₃ x₄ x₅
  lip_ball := by
    refine ⟨8, by norm_num, fun R hR x y hx hy ↦ ?_⟩
    have hdiff : sabraCoupling (x 0) (x 1) (x 2) (x 3) (x 4) -
        sabraCoupling (y 0) (y 1) (y 2) (y 3) (y 4) =
        Complex.I * ((1 / 4 : ℂ) * (x 1 * x 0 - y 1 * y 0) -
          (1 / 2 : ℂ) * (x 3 * starRingEnd ℂ (x 1) - y 3 * starRingEnd ℂ (y 1)) +
          (2 : ℂ) * (x 4 * starRingEnd ℂ (x 3) - y 4 * starRingEnd ℂ (y 3))) := by
      simp only [sabraCoupling_def]; ring
    rw [hdiff, norm_mul, Complex.norm_I, one_mul]
    have hsub_le (j : Fin 5) : ‖x j - y j‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) j
    have hconj_le (i j : Fin 5) :
        ‖x i * starRingEnd ℂ (x j) - y i * starRingEnd ℂ (y j)‖ ≤ 2 * R * ‖x - y‖ := by
      have h1 := norm_mul_sub_mul_le_of_le (b₁ := starRingEnd ℂ (x j)) (a₂ := y i) (hx i)
        (by rw [RCLike.norm_conj]; exact hy j)
      have hc : ‖starRingEnd ℂ (x j) - starRingEnd ℂ (y j)‖ ≤ ‖x - y‖ := by
        rw [← map_sub, RCLike.norm_conj]; exact hsub_le j
      linarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ R),
        mul_le_mul_of_nonneg_left (hsub_le i) (by linarith : 0 ≤ R)]
    have b10 : ‖x 1 * x 0 - y 1 * y 0‖ ≤ 2 * R * ‖x - y‖ := by
      linarith [norm_mul_sub_mul_le_of_le (b₁ := x 0) (a₂ := y 1) (hx 1) (hy 0),
        mul_le_mul_of_nonneg_left (hsub_le 0) (by linarith : 0 ≤ R),
        mul_le_mul_of_nonneg_left (hsub_le 1) (by linarith : 0 ≤ R)]
    let s1 := (1 / 4 : ℂ) * (x 1 * x 0 - y 1 * y 0)
    let s2 := (1 / 2 : ℂ) * (x 3 * starRingEnd ℂ (x 1) - y 3 * starRingEnd ℂ (y 1))
    let s3 := (2 : ℂ) * (x 4 * starRingEnd ℂ (x 3) - y 4 * starRingEnd ℂ (y 3))
    have hs1 : ‖s1‖ ≤ (1 / 2 : ℝ) * R * ‖x - y‖ := by rw [norm_mul]; norm_num; linarith
    have hs2 : ‖s2‖ ≤ R * ‖x - y‖ := by rw [norm_mul]; norm_num; linarith [hconj_le 3 1]
    have hs3 : ‖s3‖ ≤ 4 * R * ‖x - y‖ := by rw [norm_mul]; norm_num; linarith [hconj_le 4 3]
    linarith [norm_add_le (s1 - s2) s3, norm_sub_le s1 s2,
      mul_nonneg (by linarith : 0 ≤ R) (norm_nonneg (x - y))]
  energy_bound := by
    refine ⟨4, by norm_num, fun M b_m1 b_0 w ↦ ?_⟩
    let u := twoBoundaryExtZero w
    have hsum_eq : ∑ i : Fin M, (2 : ℝ) ^ (i.1 + 1) * RCLike.re (starRingEnd ℂ (w i) *
          sabraCoupling (twoBoundaryPrev2 b_m1 b_0 u i.1) (twoBoundaryPrev1 b_0 u i.1)
            (w i) (u (i.1 + 1)) (u (i.1 + 2))) =
        ∑ k ∈ Finset.range M, (2 : ℝ) ^ (k + 1) * (starRingEnd ℂ (u k) *
          sabraCoupling (twoBoundaryPrev2 b_m1 b_0 u k) (twoBoundaryPrev1 b_0 u k)
            (u k) (u (k + 1)) (u (k + 2))).re := by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by simp [u]
    rw [hsum_eq, sabraCoupling_energy_sum M b_m1 b_0 u (fun k hk ↦ twoBoundaryExtZero_ge w hk)]
    have hre1 : ((1 / 2 : ℂ) * Complex.I * starRingEnd ℂ (u 0) * b_0 * b_m1).re ≤
        (1 / 2 : ℝ) * ‖u 0‖ * ‖b_0‖ * ‖b_m1‖ := (Complex.re_le_norm _).trans <| by
      simp only [norm_mul, Complex.norm_I, RCLike.norm_conj]; norm_num
    have hre2 : (2 * Complex.I * starRingEnd ℂ (u 1) * u 0 * b_0).re ≤
        2 * ‖u 1‖ * ‖u 0‖ * ‖b_0‖ := (Complex.re_le_norm _).trans <| by
      simp only [norm_mul, Complex.norm_I, RCLike.norm_conj, Complex.norm_ofNat]; linarith
    have hy1 : (1 / 2 : ℝ) * ‖u 0‖ * ‖b_0‖ * ‖b_m1‖ ≤
        (‖b_0‖ ^ 2 + ‖b_m1‖ ^ 2) * (1 + ‖u 0‖ ^ 2) := by
      nlinarith [sq_nonneg (‖b_0‖ - ‖b_m1‖), sq_nonneg (‖b_0‖ + ‖b_m1‖), sq_nonneg (‖u 0‖ - 1),
        sq_nonneg (‖u 0‖ + 1), sq_nonneg (‖b_0‖ * ‖u 0‖ - ‖b_m1‖),
        sq_nonneg (‖b_0‖ * ‖u 0‖ + ‖b_m1‖)]
    nlinarith [sq_nonneg (‖b_0‖ * ‖u 0‖ - ‖u 1‖), norm_extZero_sq_le_sum w 0,
      norm_extZero_sq_le_sum w 1, sq_nonneg ‖b_m1‖, sq_nonneg ‖b_0‖]

/-- Global existence and uniqueness on $[0, \infty)$ for the $(N + J)$-shell truncated Gledzer
eddy-viscosity system with nonnegative damping weights $c_n \ge 0$. -/
theorem existsUnique_gledzerTruncSol (N J : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (a : ℕ → ℝ) {b : ℝ → ℝ × ℝ} (hb : ContinuousOn b (Ici 0)) :
    ∃ x : ℝ → Fin (N + J) → ℝ,
      ODE.IsGlobalODESolutionIci
        (twoBoundaryTruncField (N + J) gledzerCoupling (twoBoundaryDamping N J c) b)
        (fun i ↦ a i.1) x ∧
      ∀ y, ODE.IsGlobalODESolutionIci
          (twoBoundaryTruncField (N + J) gledzerCoupling (twoBoundaryDamping N J c) b)
          (fun i ↦ a i.1) y →
        EqOn y x (Ici 0) :=
  existsUnique_twoBoundaryTruncSol N J gledzer_wellPosed c hc a hb

/-- Global existence and uniqueness on $[0, \infty)$ for the $(N + J)$-shell perturbed truncated
Sabra eddy-viscosity system with factor $1 + \varepsilon \ge 0$ ($\varepsilon \ge -1$). -/
theorem existsUnique_sabraTruncSol (N J : ℕ) (ε : ℝ) (hε : -1 ≤ ε)
    (a : ℕ → ℂ) {b : ℝ → ℂ × ℂ} (hb : ContinuousOn b (Ici 0)) :
    ∃ x : ℝ → Fin (N + J) → ℂ,
      ODE.IsGlobalODESolutionIci
        (twoBoundaryTruncField (N + J) sabraCoupling
          (twoBoundaryDamping N J (fun _ ↦ 1 + ε)) b)
        (fun i ↦ a i.1) x ∧
      ∀ y, ODE.IsGlobalODESolutionIci
          (twoBoundaryTruncField (N + J) sabraCoupling
            (twoBoundaryDamping N J (fun _ ↦ 1 + ε)) b)
          (fun i ↦ a i.1) y →
        EqOn y x (Ici 0) :=
  existsUnique_twoBoundaryTruncSol N J sabra_wellPosed (fun _ ↦ 1 + ε) (fun _ ↦ by linarith) a hb

private lemma twoBoundaryTruncFlowMapCore_canonical {𝕂 : Type*} [RCLike 𝕂] (N J : ℕ) (hJ : 2 ≤ J)
    {cpl : 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂 → 𝕂} (hcpl : IsWellPosedFiveCoupling 𝕂 cpl)
    (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) :
    IsTwoBoundaryCanonicalRegularization cpl (twoBoundaryTruncFlowMapCore N J hcpl c hc) ∧
      IsTwoBoundaryNLevelRegularization cpl N (twoBoundaryTruncFlowMapCore N J hcpl c hc) := by
  let Φ (m : ℕ) := twoBoundaryTruncFlowMapCore m J hcpl c hc
  have hrg (m : ℕ) := twoBoundaryTruncFlowMapCore_rg m J hJ hcpl c hc
  have hts (m : ℕ) := twoBoundaryTruncFlowMapCore_timeScaleInvariant m J hcpl c hc
  have hcan0 : IsTwoBoundaryCanonicalRegularization cpl (Φ 0) :=
    ⟨Φ, ⟨rfl, hrg⟩, fun m ↦ ⟨hts m, (hrg m).1⟩⟩
  have hcanN : IsTwoBoundaryCanonicalRegularization cpl (Φ N) :=
    ⟨fun m ↦ Φ (N + m), ⟨rfl, fun m ↦ by dsimp [Φ]; rw [Nat.add_succ]; exact hrg (N + m)⟩,
      fun m ↦ ⟨hts (N + m), (hrg (N + m)).1⟩⟩
  have hiter_eq : twoBoundaryRgIter hcan0 N = Φ N := hcan0.choose_spec.1.unique ⟨rfl, hrg⟩ N
  refine ⟨hcanN, ?_⟩
  change IsTwoBoundaryNLevelRegularization cpl N (Φ N)
  rw [← hiter_eq]; exact twoBoundaryRgIter_isNLevelRegularization hcpl.hom hcan0 N

/-- Canonical global solution on $[0, \infty)$ of the $(N + J)$-shell truncated Gledzer
eddy-viscosity system. -/
@[expose] noncomputable def gledzerTruncSol (N J : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (a : ℕ → ℝ) {b : ℝ → ℝ × ℝ} (hb : ContinuousOn b (Ici 0)) : ℝ → Fin (N + J) → ℝ :=
  (existsUnique_gledzerTruncSol N J c hc a hb).choose

/-- Specification and forward uniqueness on $[0, \infty)$ of `gledzerTruncSol`. -/
theorem gledzerTruncSol_spec (N J : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (a : ℕ → ℝ) {b : ℝ → ℝ × ℝ} (hb : ContinuousOn b (Ici 0)) :
    ODE.IsGlobalODESolutionIci
      (twoBoundaryTruncField (N + J) gledzerCoupling (twoBoundaryDamping N J c) b)
      (fun i ↦ a i.1) (gledzerTruncSol N J c hc a hb) ∧
    ∀ y, ODE.IsGlobalODESolutionIci
        (twoBoundaryTruncField (N + J) gledzerCoupling (twoBoundaryDamping N J c) b)
        (fun i ↦ a i.1) y → EqOn y (gledzerTruncSol N J c hc a hb) (Ici 0) :=
  (existsUnique_gledzerTruncSol N J c hc a hb).choose_spec

/-- **Truncated Gledzer canonical regularization flow map** $\Phi^{(N,J)}$ with general nonnegative
eddy-viscosity weights $c_n \ge 0$ (covering both $c_n \equiv 1$ and random probes
$c_n \in [0, 3]$). -/
noncomputable def gledzerTruncatedFlowMap (N J : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) :
    TwoBoundaryFlowMap ℝ where
  flow t a b :=
    @dite _ (0 < t ∧ HasFiniteTwoBoundaryEnergy a ∧ ContDiffOn ℝ 1 b (Ici 0))
      (Classical.propDecidable _)
      (fun h ↦ fun k ↦
        if hk : k < N + J then gledzerTruncSol N J c hc a h.2.2.continuousOn t ⟨k, hk⟩ else 0)
      (fun _ ↦ a)
  init := (twoBoundaryTruncFlowMapCore N J gledzer_wellPosed c hc).init
  energy := (twoBoundaryTruncFlowMapCore N J gledzer_wellPosed c hc).energy
  causal := (twoBoundaryTruncFlowMapCore N J gledzer_wellPosed c hc).causal
  semigroup := (twoBoundaryTruncFlowMapCore N J gledzer_wellPosed c hc).semigroup
  flow_of_neg := (twoBoundaryTruncFlowMapCore N J gledzer_wellPosed c hc).flow_of_neg
  flow_of_not_energy := (twoBoundaryTruncFlowMapCore N J gledzer_wellPosed c hc).flow_of_not_energy
  flow_of_not_contDiffOn :=
    (twoBoundaryTruncFlowMapCore N J gledzer_wellPosed c hc).flow_of_not_contDiffOn

/-- Standard unperturbed Gledzer truncated flow map $\Phi^{(N,J)}$ ($c_n \equiv 1$). -/
noncomputable def gledzerStandardFlowMap (N J : ℕ) : TwoBoundaryFlowMap ℝ :=
  gledzerTruncatedFlowMap N J (fun _ ↦ 1) (fun _ ↦ zero_le_one)

/-- Evaluation of `gledzerTruncatedFlowMap` on active shells $k < N + J$ for $t \ge 0$. -/
theorem gledzerTruncatedFlowMap_apply_lt (N J : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    {t : ℝ} (ht : 0 ≤ t) {a : ℕ → ℝ} (ha : HasFiniteTwoBoundaryEnergy a)
    {b : ℝ → ℝ × ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) {k : ℕ} (hk : k < N + J) :
    (gledzerTruncatedFlowMap N J c hc).flow t a b k =
      gledzerTruncSol N J c hc a hb.continuousOn t ⟨k, hk⟩ := by
  rcases ht.eq_or_lt with rfl | hpos
  · rw [(gledzerTruncatedFlowMap N J c hc).init,
      (gledzerTruncSol_spec N J c hc a hb.continuousOn).1.apply_zero]
  · rw [gledzerTruncatedFlowMap]; dsimp only; rw [dite_eq_left ⟨hpos, ha, hb⟩, dite_eq_left hk]

/-- Zero cutoff of `gledzerTruncatedFlowMap` on shells $k \ge N + J$ for $t > 0$. -/
theorem gledzerTruncatedFlowMap_apply_ge_of_pos (N J : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    {t : ℝ} (ht : 0 < t) {a : ℕ → ℝ} (ha : HasFiniteTwoBoundaryEnergy a)
    {b : ℝ → ℝ × ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) {k : ℕ} (hk : N + J ≤ k) :
    (gledzerTruncatedFlowMap N J c hc).flow t a b k = 0 := by
  rw [gledzerTruncatedFlowMap]; dsimp only
  rw [dite_eq_left ⟨ht, ha, hb⟩, dite_eq_right (not_lt.mpr hk)]

/-- Active shells $0 \le k < N + J$ of `gledzerTruncatedFlowMap` solve the $(N + J)$-shell
truncated Gledzer eddy-viscosity ODE system on $[0, \infty)$. -/
theorem gledzerTruncatedFlowMap_odeSol (N J : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    {a : ℕ → ℝ} (ha : HasFiniteTwoBoundaryEnergy a)
    {b : ℝ → ℝ × ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    ODE.IsGlobalODESolutionIci
      (twoBoundaryTruncField (N + J) gledzerCoupling (twoBoundaryDamping N J c) b)
      (fun i ↦ a i.1)
      (fun t (i : Fin (N + J)) ↦ (gledzerTruncatedFlowMap N J c hc).flow t a b i.1) := by
  have hsol := (gledzerTruncSol_spec N J c hc a hb.continuousOn).1
  have heq : EqOn (gledzerTruncSol N J c hc a hb.continuousOn)
      (fun t (i : Fin (N + J)) ↦ (gledzerTruncatedFlowMap N J c hc).flow t a b i.1) (Ici 0) :=
    fun t ht ↦ funext fun i ↦ (gledzerTruncatedFlowMap_apply_lt N J c hc ht ha hb i.2).symm
  exact ⟨hsol.continuousOn.congr heq.symm,
    (heq (le_rfl : (0 : ℝ) ∈ Ici 0)).symm.trans hsol.apply_zero,
    fun t ht ↦ ((hsol.hasDerivWithinAt ht).congr heq.symm (heq ht).symm).congr_deriv
      (by rw [heq ht])⟩

/-- Distinct damping weights $c_1(m) \ne c_2(m)$ at any eddy-viscosity shell $m < J$ produce
distinct flow maps `gledzerTruncatedFlowMap N J c₁ hc₁ ≠ gledzerTruncatedFlowMap N J c₂ hc₂`. -/
theorem gledzerTruncatedFlowMap_ne_of_damping_ne (N J : ℕ) {c₁ c₂ : ℕ → ℝ}
    (hc₁ : ∀ k, 0 ≤ c₁ k) (hc₂ : ∀ k, 0 ≤ c₂ k) {m : ℕ} (hm : m < J) (hne : c₁ m ≠ c₂ m) :
    gledzerTruncatedFlowMap N J c₁ hc₁ ≠ gledzerTruncatedFlowMap N J c₂ hc₂ := by
  intro heq
  let a : ℕ → ℝ := fun k ↦ if k = N + m then 1 else 0
  have ha : HasFiniteTwoBoundaryEnergy a :=
    summable_of_ne_finset_zero (s := {N + m}) fun k hk ↦ by simp [a, Finset.mem_singleton.not.mp hk]
  let b : ℝ → ℝ × ℝ := fun _ ↦ (0, 0); let i₀ : Fin (N + J) := ⟨N + m, by omega⟩
  have h0mem : (0 : ℝ) ∈ Ici 0 := le_rfl
  have hd₁ := hasDerivWithinAt_pi.mp ((gledzerTruncatedFlowMap_odeSol N J c₁ hc₁ ha (b := b)
    contDiffOn_const).hasDerivWithinAt h0mem) i₀
  have hd₂ := hasDerivWithinAt_pi.mp ((gledzerTruncatedFlowMap_odeSol N J c₂ hc₂ ha (b := b)
    contDiffOn_const).hasDerivWithinAt h0mem) i₀
  rw [heq, (gledzerTruncatedFlowMap N J c₂ hc₂).init a b] at hd₁
  rw [(gledzerTruncatedFlowMap N J c₂ hc₂).init a b] at hd₂
  have hderiv_eq := (uniqueDiffOn_Ici 0 0 h0mem).eq_deriv _ hd₁ hd₂
  simp only [twoBoundaryTruncField, i₀, twoBoundaryDamping_ge (i := i₀) (Nat.le_add_right N m),
    Nat.add_sub_cancel_left, a, ↓reduceIte, norm_one, mul_one, smul_eq_mul] at hderiv_eq
  exact hne (by linarith [mul_left_cancel₀ (by positivity : (2 : ℝ) ^ (N + m + 1) ≠ 0) hderiv_eq])

/-- Time-scale invariance of `gledzerTruncatedFlowMap`. -/
theorem gledzerTruncatedFlowMap_timeScaleInvariant (N J : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) :
    IsTwoBoundaryTimeScaleInvariant (gledzerTruncatedFlowMap N J c hc) :=
  twoBoundaryTruncFlowMapCore_timeScaleInvariant N J gledzer_wellPosed c hc

/-- **Exact RG recursion $\Phi^{(N+1,J)} = \mathcal{R}[\Phi^{(N,J)}]$ for the truncated Gledzer
model** whenever $J \ge 2$. -/
theorem gledzerTruncatedFlowMap_rg_eq (N J : ℕ) (hJ : 2 ≤ J) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) :
    ∃ hRen : IsTwoBoundaryRenormalizable gledzerCoupling (gledzerTruncatedFlowMap N J c hc),
      gledzerTruncatedFlowMap (N + 1) J c hc =
        twoBoundaryRgOp gledzerCoupling (gledzerTruncatedFlowMap N J c hc) hRen :=
  twoBoundaryTruncFlowMapCore_rg N J hJ gledzer_wellPosed c hc

/-- **Canonical regularization property of `gledzerTruncatedFlowMap`** for $J \ge 2$. -/
theorem gledzerTruncatedFlowMap_canonical (N J : ℕ) (hJ : 2 ≤ J) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) :
    IsTwoBoundaryCanonicalRegularization gledzerCoupling (gledzerTruncatedFlowMap N J c hc) ∧
      IsTwoBoundaryNLevelRegularization gledzerCoupling N (gledzerTruncatedFlowMap N J c hc) :=
  twoBoundaryTruncFlowMapCore_canonical N J hJ gledzer_wellPosed c hc

/-- Canonical global solution on $[0, \infty)$ of the $(N + J)$-shell perturbed truncated Sabra
eddy-viscosity system. -/
@[expose] noncomputable def sabraTruncSol (N J : ℕ) (ε : ℝ) (hε : -1 ≤ ε)
    (a : ℕ → ℂ) {b : ℝ → ℂ × ℂ} (hb : ContinuousOn b (Ici 0)) : ℝ → Fin (N + J) → ℂ :=
  (existsUnique_sabraTruncSol N J ε hε a hb).choose

/-- Specification and forward uniqueness on $[0, \infty)$ of `sabraTruncSol`. -/
theorem sabraTruncSol_spec (N J : ℕ) (ε : ℝ) (hε : -1 ≤ ε)
    (a : ℕ → ℂ) {b : ℝ → ℂ × ℂ} (hb : ContinuousOn b (Ici 0)) :
    ODE.IsGlobalODESolutionIci
      (twoBoundaryTruncField (N + J) sabraCoupling (twoBoundaryDamping N J (fun _ ↦ 1 + ε)) b)
      (fun i ↦ a i.1) (sabraTruncSol N J ε hε a hb) ∧
    ∀ y, ODE.IsGlobalODESolutionIci
        (twoBoundaryTruncField (N + J) sabraCoupling (twoBoundaryDamping N J (fun _ ↦ 1 + ε)) b)
        (fun i ↦ a i.1) y →
      EqOn y (sabraTruncSol N J ε hε a hb) (Ici 0) :=
  (existsUnique_sabraTruncSol N J ε hε a hb).choose_spec

private lemma sabra_eps_nonneg {ε : ℝ} (hε : -1 ≤ ε) (k : ℕ) : 0 ≤ (fun _ : ℕ ↦ 1 + ε) k := by
  linarith

/-- **Perturbed truncated Sabra canonical regularization flow map** $\Phi^{(N,J,\varepsilon)}$
with eddy-viscosity factor $1 + \varepsilon \ge 0$ ($\varepsilon \ge -1$). -/
noncomputable def sabraTruncatedFlowMap (N J : ℕ) (ε : ℝ) (hε : -1 ≤ ε) :
    TwoBoundaryFlowMap ℂ where
  flow t a b :=
    @dite _ (0 < t ∧ HasFiniteTwoBoundaryEnergy a ∧ ContDiffOn ℝ 1 b (Ici 0))
      (Classical.propDecidable _)
      (fun h ↦ fun k ↦
        if hk : k < N + J then sabraTruncSol N J ε hε a h.2.2.continuousOn t ⟨k, hk⟩ else 0)
      (fun _ ↦ a)
  init := (twoBoundaryTruncFlowMapCore N J sabra_wellPosed _ (sabra_eps_nonneg hε)).init
  energy := (twoBoundaryTruncFlowMapCore N J sabra_wellPosed _ (sabra_eps_nonneg hε)).energy
  causal := (twoBoundaryTruncFlowMapCore N J sabra_wellPosed _ (sabra_eps_nonneg hε)).causal
  semigroup :=
    (twoBoundaryTruncFlowMapCore N J sabra_wellPosed _ (sabra_eps_nonneg hε)).semigroup
  flow_of_neg :=
    (twoBoundaryTruncFlowMapCore N J sabra_wellPosed _ (sabra_eps_nonneg hε)).flow_of_neg
  flow_of_not_energy :=
    (twoBoundaryTruncFlowMapCore N J sabra_wellPosed _ (sabra_eps_nonneg hε)).flow_of_not_energy
  flow_of_not_contDiffOn :=
    (twoBoundaryTruncFlowMapCore N J sabra_wellPosed _ (sabra_eps_nonneg hε)).flow_of_not_contDiffOn

/-- Unperturbed truncated Sabra canonical regularization $\Phi^{(N,J)} = \Phi^{(N,J,0)}$. -/
noncomputable def sabraUnperturbedFlowMap (N J : ℕ) : TwoBoundaryFlowMap ℂ :=
  sabraTruncatedFlowMap N J 0 (by norm_num)

@[simp, grind =] theorem sabraTruncatedFlowMap_zero_eps (N J : ℕ) (hε : -1 ≤ (0 : ℝ)) :
    sabraTruncatedFlowMap N J 0 hε = sabraUnperturbedFlowMap N J := by rw [sabraUnperturbedFlowMap]

/-- Evaluation of `sabraTruncatedFlowMap` on active shells $k < N + J$ for $t \ge 0$. -/
theorem sabraTruncatedFlowMap_apply_lt (N J : ℕ) (ε : ℝ) (hε : -1 ≤ ε)
    {t : ℝ} (ht : 0 ≤ t) {a : ℕ → ℂ} (ha : HasFiniteTwoBoundaryEnergy a)
    {b : ℝ → ℂ × ℂ} (hb : ContDiffOn ℝ 1 b (Ici 0)) {k : ℕ} (hk : k < N + J) :
    (sabraTruncatedFlowMap N J ε hε).flow t a b k =
      sabraTruncSol N J ε hε a hb.continuousOn t ⟨k, hk⟩ := by
  rcases ht.eq_or_lt with rfl | hpos
  · rw [(sabraTruncatedFlowMap N J ε hε).init,
      (sabraTruncSol_spec N J ε hε a hb.continuousOn).1.apply_zero]
  · rw [sabraTruncatedFlowMap]; dsimp only; rw [dite_eq_left ⟨hpos, ha, hb⟩, dite_eq_left hk]

/-- Zero cutoff of `sabraTruncatedFlowMap` on shells $k \ge N + J$ for $t > 0$. -/
theorem sabraTruncatedFlowMap_apply_ge_of_pos (N J : ℕ) (ε : ℝ) (hε : -1 ≤ ε)
    {t : ℝ} (ht : 0 < t) {a : ℕ → ℂ} (ha : HasFiniteTwoBoundaryEnergy a)
    {b : ℝ → ℂ × ℂ} (hb : ContDiffOn ℝ 1 b (Ici 0)) {k : ℕ} (hk : N + J ≤ k) :
    (sabraTruncatedFlowMap N J ε hε).flow t a b k = 0 := by
  rw [sabraTruncatedFlowMap]; dsimp only
  rw [dite_eq_left ⟨ht, ha, hb⟩, dite_eq_right (not_lt.mpr hk)]

/-- Active shells $0 \le k < N + J$ of `sabraTruncatedFlowMap` solve the $(N + J)$-shell
perturbed truncated Sabra eddy-viscosity ODE system on $[0, \infty)$. -/
theorem sabraTruncatedFlowMap_odeSol (N J : ℕ) (ε : ℝ) (hε : -1 ≤ ε)
    {a : ℕ → ℂ} (ha : HasFiniteTwoBoundaryEnergy a)
    {b : ℝ → ℂ × ℂ} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    ODE.IsGlobalODESolutionIci
      (twoBoundaryTruncField (N + J) sabraCoupling (twoBoundaryDamping N J (fun _ ↦ 1 + ε)) b)
      (fun i ↦ a i.1)
      (fun t (i : Fin (N + J)) ↦ (sabraTruncatedFlowMap N J ε hε).flow t a b i.1) := by
  have hsol := (sabraTruncSol_spec N J ε hε a hb.continuousOn).1
  have heq : EqOn (sabraTruncSol N J ε hε a hb.continuousOn)
      (fun t (i : Fin (N + J)) ↦ (sabraTruncatedFlowMap N J ε hε).flow t a b i.1) (Ici 0) :=
    fun t ht ↦ funext fun i ↦ (sabraTruncatedFlowMap_apply_lt N J ε hε ht ha hb i.2).symm
  exact ⟨hsol.continuousOn.congr heq.symm,
    (heq (le_rfl : (0 : ℝ) ∈ Ici 0)).symm.trans hsol.apply_zero,
    fun t ht ↦ ((hsol.hasDerivWithinAt ht).congr heq.symm (heq ht).symm).congr_deriv
      (by rw [heq ht])⟩

/-- Time-scale invariance of `sabraTruncatedFlowMap`. -/
theorem sabraTruncatedFlowMap_timeScaleInvariant (N J : ℕ) (ε : ℝ) (hε : -1 ≤ ε) :
    IsTwoBoundaryTimeScaleInvariant (sabraTruncatedFlowMap N J ε hε) :=
  twoBoundaryTruncFlowMapCore_timeScaleInvariant N J sabra_wellPosed _ (sabra_eps_nonneg hε)

/-- **Fibonacci phase invariance of `sabraTruncatedFlowMap`** for all $N, J \in \mathbb{N}$ and
$\varepsilon \ge -1$. -/
theorem sabraTruncatedFlowMap_phaseInvariant (N J : ℕ) (ε : ℝ) (hε : -1 ≤ ε) :
    IsPhaseInvariantFlowMap (sabraTruncatedFlowMap N J ε hε) := by
  intro F hF t ht a ha b hb
  have hbF := contDiffOn_phaseTransformBoundary (F := F) hb
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [(sabraTruncatedFlowMap N J ε hε).init, (sabraTruncatedFlowMap N J ε hε).init]
  · let U := sabraTruncSol N J ε hε a hb.continuousOn
    have hU := (sabraTruncSol_spec N J ε hε a hb.continuousOn).1
    let UF : ℝ → Fin (N + J) → ℂ :=
      fun τ i ↦ Complex.exp (Complex.I * F ((i.1 : ℤ) + 1)) * U τ i
    have hUF_sol : ODE.IsGlobalODESolutionIci (twoBoundaryTruncField (N + J) sabraCoupling
        (twoBoundaryDamping N J (fun _ ↦ 1 + ε)) (phaseTransformBoundary F b))
        (fun i ↦ phaseTransformInit F a i.1) UF := by
      refine ⟨continuousOn_pi.mpr fun i ↦ continuousOn_const.mul
          ((continuous_apply i).comp_continuousOn hU.continuousOn),
        by ext i; simp [UF, U, hU.apply_zero], fun τ hτ ↦ ?_⟩
      rw [hasDerivWithinAt_pi]; intro i
      refine ((hasDerivWithinAt_pi.mp (hU.hasDerivWithinAt hτ) i).const_mul
        (Complex.exp (Complex.I * F ((i.1 : ℤ) + 1)))).congr_deriv ?_
      have hextF : twoBoundaryExtZero (UF τ) = phaseTransformInit F (twoBoundaryExtZero (U τ)) := by
        ext k; by_cases hk : k < N + J <;>
          [simp [twoBoundaryExtZero_lt _ hk, UF]; simp [twoBoundaryExtZero_ge _ (not_lt.mp hk)]]
      have hF0 := hF ((i.1 : ℤ) + 1) (by omega)
      have hF1 : F (((i.1 + 1 : ℕ) : ℤ) + 1) = F ((i.1 : ℤ) + 1) + F ((i.1 : ℤ) + 1 - 1) := by
        simpa only [show (((i.1 + 1 : ℕ) : ℤ) + 1) = (i.1 : ℤ) + 2 by omega,
          show (i.1 : ℤ) + 2 - 1 = (i.1 : ℤ) + 1 by omega,
          show (i.1 : ℤ) + 2 - 2 = (i.1 : ℤ) + 1 - 1 by omega] using hF ((i.1 : ℤ) + 2) (by omega)
      have hF2 : F (((i.1 + 2 : ℕ) : ℤ) + 1) =
          F (((i.1 + 1 : ℕ) : ℤ) + 1) + F ((i.1 : ℤ) + 1) := by
        simpa only [show (((i.1 + 2 : ℕ) : ℤ) + 1) = (i.1 : ℤ) + 3 by omega,
          show (i.1 : ℤ) + 3 - 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) by omega,
          show (i.1 : ℤ) + 3 - 2 = (i.1 : ℤ) + 1 by omega] using hF ((i.1 : ℤ) + 3) (by omega)
      have hnorm : ‖UF τ i‖ = ‖U τ i‖ := by
        simp [UF, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      simp only [twoBoundaryTruncField, phaseTransformBoundary_apply]
      rw [hextF, twoBoundaryPrev2_phaseTransform F (b τ).1 (b τ).2 (twoBoundaryExtZero (U τ)) i.1,
        twoBoundaryPrev1_phaseTransform F (b τ).2 (twoBoundaryExtZero (U τ)) i.1, hnorm]
      change _ = ((2 : ℝ) ^ (i.1 + 1)) • (sabraCoupling _ _
        (Complex.exp (Complex.I * F ((i.1 : ℤ) + 1)) * U τ i)
        (phaseTransformInit F (twoBoundaryExtZero (U τ)) (i.1 + 1))
        (phaseTransformInit F (twoBoundaryExtZero (U τ)) (i.1 + 2)) - _)
      simp only [phaseTransformInit_apply, sabraCoupling_phase hF0 hF1 hF2, UF, Complex.real_smul]
      ring
    have hUF_eq := (sabraTruncSol_spec N J ε hε (phaseTransformInit F a) hbF.continuousOn).2
      UF hUF_sol ht_pos.le
    ext k; rw [phaseTransformInit_apply]
    by_cases hk : k < N + J
    · rw [sabraTruncatedFlowMap_apply_lt N J ε hε ht_pos.le ha.phaseTransformInit hbF hk,
        sabraTruncatedFlowMap_apply_lt N J ε hε ht_pos.le ha hb hk, ← congrFun hUF_eq ⟨k, hk⟩]
    · simp [sabraTruncatedFlowMap_apply_ge_of_pos N J ε hε ht_pos ha.phaseTransformInit hbF
        (not_lt.mp hk),
        sabraTruncatedFlowMap_apply_ge_of_pos N J ε hε ht_pos ha hb (not_lt.mp hk)]

/-- **Exact RG recursion $\Phi^{(N+1,J,\varepsilon)} = \mathcal{R}[\Phi^{(N,J,\varepsilon)}]$ for
the perturbed Sabra model** whenever $J \ge 2$. -/
theorem sabraTruncatedFlowMap_rg_eq (N J : ℕ) (hJ : 2 ≤ J) (ε : ℝ) (hε : -1 ≤ ε) :
    ∃ hRen : IsTwoBoundaryRenormalizable sabraCoupling (sabraTruncatedFlowMap N J ε hε),
      sabraTruncatedFlowMap (N + 1) J ε hε =
        twoBoundaryRgOp sabraCoupling (sabraTruncatedFlowMap N J ε hε) hRen :=
  twoBoundaryTruncFlowMapCore_rg N J hJ sabra_wellPosed (fun _ ↦ 1 + ε) (fun _ ↦ by linarith)

/-- **Canonical regularization property of `sabraTruncatedFlowMap`** for $J \ge 2$ and
$\varepsilon \ge -1$. -/
theorem sabraTruncatedFlowMap_canonical (N J : ℕ) (hJ : 2 ≤ J) (ε : ℝ) (hε : -1 ≤ ε) :
    IsTwoBoundaryCanonicalRegularization sabraCoupling (sabraTruncatedFlowMap N J ε hε) ∧
      IsTwoBoundaryNLevelRegularization sabraCoupling N (sabraTruncatedFlowMap N J ε hε) :=
  twoBoundaryTruncFlowMapCore_canonical N J hJ sabra_wellPosed (fun _ ↦ 1 + ε) (fun _ ↦ by linarith)

/-- Perturbation trajectory $\delta u(t) = \Phi_t^{(N,J,\varepsilon)}(a, b) - \Phi_t^{(N,J)}(a, b)$
measuring sensitivity of the Sabra RG dynamics to the regularization parameter $\varepsilon$. -/
@[expose] noncomputable def sabraPerturbation (N J : ℕ) (ε : ℝ) (hε : -1 ≤ ε)
    (a : ℕ → ℂ) (b : ℝ → ℂ × ℂ) (t : ℝ) (k : ℕ) : ℂ :=
  (sabraTruncatedFlowMap N J ε hε).flow t a b k - (sabraUnperturbedFlowMap N J).flow t a b k

/-- Energy norm $\|\delta u(t)\| = \left(\sum_{k=0}^\infty |\delta u_k(t)|^2\right)^{1/2}$ of the
Sabra RG perturbation. -/
@[expose] noncomputable def sabraPerturbationNorm (N J : ℕ) (ε : ℝ) (hε : -1 ≤ ε)
    (a : ℕ → ℂ) (b : ℝ → ℂ × ℂ) (t : ℝ) : ℝ :=
  Real.sqrt (∑' k : ℕ, ‖sabraPerturbation N J ε hε a b t k‖ ^ 2)

@[simp, grind =] theorem sabraPerturbation_zero_eps (N J : ℕ) (hε : -1 ≤ (0 : ℝ))
    (a : ℕ → ℂ) (b : ℝ → ℂ × ℂ) (t : ℝ) (k : ℕ) :
    sabraPerturbation N J 0 hε a b t k = 0 := by simp [sabraPerturbation]

@[simp, grind =] theorem sabraPerturbation_zero_time (N J : ℕ) (ε : ℝ) (hε : -1 ≤ ε)
    (a : ℕ → ℂ) (b : ℝ → ℂ × ℂ) (k : ℕ) :
    sabraPerturbation N J ε hε a b 0 k = 0 := by
  simp [sabraPerturbation, (sabraTruncatedFlowMap N J ε hε).init,
    (sabraUnperturbedFlowMap N J).init]

@[simp, grind =] theorem sabraPerturbationNorm_zero_eps (N J : ℕ) (hε : -1 ≤ (0 : ℝ))
    (a : ℕ → ℂ) (b : ℝ → ℂ × ℂ) (t : ℝ) :
    sabraPerturbationNorm N J 0 hε a b t = 0 := by simp [sabraPerturbationNorm]

/-- Every Sabra perturbation $\delta u(t)$ has finite $\ell^2$ energy (`Summable`) at all times
$t \ge 0$ for finite-energy $a$ and $C^1$ boundary data $b$, vanishing for $k \ge N + J$. -/
theorem summable_sabraPerturbation_sq (N J : ℕ) (ε : ℝ) (hε : -1 ≤ ε)
    {a : ℕ → ℂ} (ha : HasFiniteTwoBoundaryEnergy a) {b : ℝ → ℂ × ℂ} (hb : ContDiffOn ℝ 1 b (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : Summable (fun k ↦ ‖sabraPerturbation N J ε hε a b t k‖ ^ 2) := by
  refine summable_of_ne_finset_zero (s := Finset.range (N + J)) fun k hk ↦ ?_
  have hge : N + J ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · rw [sq_eq_zero_iff, norm_eq_zero, sabraPerturbation, sabraUnperturbedFlowMap,
      sabraTruncatedFlowMap_apply_ge_of_pos _ _ _ _ hpos ha hb hge,
      sabraTruncatedFlowMap_apply_ge_of_pos _ _ _ _ hpos ha hb hge, sub_self]

/-- Non-vacuity and parameter sensitivity of `sabraPerturbationNorm`: for any $N \in \mathbb{N}$,
$J \ge 1$, and $\varepsilon \ne 0$ ($\varepsilon \ge -1$), there exist $\ell^2$ initial data $a$,
$C^1$ boundary data $b$, and $t > 0$ such that `0 < sabraPerturbationNorm N J ε hε a b t`. -/
theorem exists_sabraPerturbationNorm_pos (N J : ℕ) (hJ : 1 ≤ J) (ε : ℝ) (hε : -1 ≤ ε)
    (hε_ne : ε ≠ 0) :
    ∃ (a : ℕ → ℂ) (b : ℝ → ℂ × ℂ) (t : ℝ),
      HasFiniteTwoBoundaryEnergy a ∧ ContDiffOn ℝ 1 b (Ici 0) ∧ 0 < t ∧
        0 < sabraPerturbationNorm N J ε hε a b t := by
  let a : ℕ → ℂ := fun k ↦ if k = N then 1 else 0
  have ha : HasFiniteTwoBoundaryEnergy a :=
    summable_of_ne_finset_zero (s := {N}) fun k hk ↦ by simp [a, Finset.mem_singleton.not.mp hk]
  let b : ℝ → ℂ × ℂ := fun _ ↦ (0, 0)
  let i₀ : Fin (N + J) := ⟨N, by omega⟩
  have hex_ne : ∃ t > 0, sabraPerturbation N J ε hε a b t N ≠ 0 := by
    by_contra! hzero
    have h0mem : (0 : ℝ) ∈ Ici 0 := le_rfl
    have heq_on : EqOn (fun τ ↦ (sabraTruncatedFlowMap N J ε hε).flow τ a b N)
        (fun τ ↦ (sabraUnperturbedFlowMap N J).flow τ a b N) (Ici 0) := fun τ hτ ↦ by
      rcases eq_or_lt_of_le hτ with rfl | hpos
      · simp [(sabraTruncatedFlowMap N J ε hε).init, (sabraUnperturbedFlowMap N J).init]
      · exact sub_eq_zero.mp (hzero τ hpos)
    have hd₁ := hasDerivWithinAt_pi.mp ((sabraTruncatedFlowMap_odeSol N J ε hε ha (b := b)
      contDiffOn_const).hasDerivWithinAt h0mem) i₀
    have hd₂ := hasDerivWithinAt_pi.mp ((sabraTruncatedFlowMap_odeSol N J 0 (by norm_num) ha
      (b := b) contDiffOn_const).hasDerivWithinAt h0mem) i₀
    have hd₁' := hd₁.congr heq_on.symm (heq_on h0mem).symm
    rw [(sabraTruncatedFlowMap N J ε hε).init a b] at hd₁'
    rw [sabraTruncatedFlowMap_zero_eps, (sabraUnperturbedFlowMap N J).init a b] at hd₂
    have hderiv_eq := (uniqueDiffOn_Ici 0 0 h0mem).eq_deriv _ hd₁' hd₂
    simp only [twoBoundaryTruncField, i₀, twoBoundaryDamping_ge (i := i₀) le_rfl, a, ↓reduceIte,
      norm_one, mul_one, Complex.real_smul, add_zero, Complex.ofReal_one] at hderiv_eq
    have hpow : (((2 : ℝ) ^ (N + 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hsub := mul_left_cancel₀ hpow hderiv_eq
    have hcast : ((1 + ε : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_one]; linear_combination -hsub
    exact hε_ne (by linarith [Complex.ofReal_injective hcast])
  obtain ⟨t, ht, hne⟩ := hex_ne
  refine ⟨a, b, t, ha, contDiffOn_const, ht, Real.sqrt_pos.mpr ?_⟩
  exact (sq_pos_of_pos (norm_pos_iff.mpr hne)).trans_le
    ((summable_sabraPerturbation_sq N J ε hε ha (b := b) contDiffOn_const ht.le).le_tsum N
      fun _ _ ↦ sq_nonneg _)

/-- Regular real initial condition $\mathrm{IC}_1$: $a_n = 2^{-k_n} = 2^{-2^{k+1}}$. -/
@[expose] noncomputable def gledzerIC1 (k : ℕ) : ℝ := (2 : ℝ) ^ (-(2 : ℝ) ^ (k + 1))

/-- Rough real initial condition $\mathrm{IC}_2$: $a_n = k_n^{-1/4} (2 - \sin n)$. -/
@[expose] noncomputable def gledzerIC2 (k : ℕ) : ℝ :=
  ((2 : ℝ) ^ (k + 1)) ^ (-(1 / 4 : ℝ)) * (2 - Real.sin (k + 1))

/-- Gledzer oscillatory boundary condition $b(t) = (1, 2 + \sin t)$. -/
@[expose] noncomputable def gledzerBC (t : ℝ) : ℝ × ℝ := (1, 2 + Real.sin t)

/-- Regular complex Sabra initial condition $\mathrm{IC}_1$: $a_n = 2^{-k_n} e^{i\sqrt{n}}$. -/
@[expose] noncomputable def sabraIC1 (k : ℕ) : ℂ :=
  (((2 : ℝ) ^ (-(2 : ℝ) ^ (k + 1)) : ℝ) : ℂ) * Complex.exp (Complex.I * Real.sqrt (k + 1))

/-- Rough complex Sabra initial condition $\mathrm{IC}_2$: $a_n = k_n^{-1/4} e^{i\sqrt{n}}$. -/
@[expose] noncomputable def sabraIC2 (k : ℕ) : ℂ :=
  ((((2 : ℝ) ^ (k + 1)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * Real.sqrt (k + 1))

/-- Sabra oscillatory boundary condition $b(t) = (1/2, e^{-i t})$. -/
@[expose] noncomputable def sabraBC (t : ℝ) : ℂ × ℂ := (1 / 2, Complex.exp (-Complex.I * t))

theorem contDiff_gledzerBC : ContDiff ℝ ⊤ gledzerBC := by unfold gledzerBC; fun_prop
theorem contDiffOn_gledzerBC : ContDiffOn ℝ 1 gledzerBC (Ici 0) :=
  (contDiff_gledzerBC.of_le (mod_cast le_top)).contDiffOn
theorem continuousOn_gledzerBC : ContinuousOn gledzerBC (Ici 0) :=
  contDiff_gledzerBC.continuous.continuousOn
theorem contDiff_sabraBC : ContDiff ℝ ⊤ sabraBC :=
  contDiff_const.prodMk (Complex.contDiff_exp.comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff))
theorem contDiffOn_sabraBC : ContDiffOn ℝ 1 sabraBC (Ici 0) :=
  (contDiff_sabraBC.of_le (mod_cast le_top)).contDiffOn
theorem continuousOn_sabraBC : ContinuousOn sabraBC (Ici 0) :=
  contDiff_sabraBC.continuous.continuousOn

private lemma pow_ge_succ (k : ℕ) : (k + 1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ']; push_cast at ih ⊢
    linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) from one_le_pow₀ (by norm_num)]

/-- Finite $\ell^2$ energy (`Summable`) of the regular Sabra and Gledzer initial states. -/
theorem summable_sabraIC1_sq :
    Summable (fun k ↦ ‖sabraIC1 k‖ ^ 2) ∧ Summable (fun k ↦ ‖gledzerIC1 k‖ ^ 2) := by
  have hgeom : Summable (fun k : ℕ ↦ ((1 / 4 : ℝ)) ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hg : Summable (fun k ↦ ‖gledzerIC1 k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
      have hle : -(2 : ℝ) ^ (k + 1) ≤ -((k + 1 : ℕ) : ℝ) := by
        have := pow_ge_succ k; push_cast; linarith
      have hr1 : (2 : ℝ) ^ (-(2 : ℝ) ^ (k + 1)) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle).trans_eq <| by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
      simpa [gledzerIC1, Real.norm_eq_abs, sq_abs] using
        (pow_le_pow_left₀ (Real.rpow_pos_of_pos (by norm_num) _).le hr1 2).trans_eq
          (by rw [← pow_mul, mul_comm, pow_mul, show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num,
            ← inv_pow])) hgeom
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hg, hg⟩
  simp only [sabraIC1, gledzerIC1, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, le_rfl]

/-- Finite $\ell^2$ energy (`Summable`) of the rough power-law Sabra and Gledzer initial states. -/
theorem summable_sabraIC2_sq :
    Summable (fun k ↦ ‖sabraIC2 k‖ ^ 2) ∧ Summable (fun k ↦ ‖gledzerIC2 k‖ ^ 2) := by
  let r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hgeom : Summable (fun k : ℕ ↦ r ^ (k + 1)) := (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one hr0
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)))
  have hpow_eq (k : ℕ) : (((2 : ℝ) ^ (k + 1)) ^ (-(1 / 4 : ℝ))) ^ 2 = r ^ (k + 1) := by
    rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast r (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hs : Summable (fun k ↦ ‖sabraIC2 k‖ ^ 2) := hgeom.congr fun k ↦ by
    simp only [sabraIC2, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, hpow_eq k]
  refine ⟨hs, Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hgeom.mul_left 9)⟩
  simp only [gledzerIC2, Real.norm_eq_abs, sq_abs, mul_pow, hpow_eq k, mul_comm (9 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [Real.neg_one_le_sin (k + 1), Real.sin_le_one (k + 1)]) (pow_nonneg hr0 (k + 1))

end Papers.arxiv_2408_04659

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Frame and Aaron Towne, "Nonlinear space-time model reduction in the frequency domain",
arXiv:2411.13531 (2025-10-30), https://arxiv.org/abs/2411.13531. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2411_13531.AffineParametric

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Computational Scaling Analysis and Ginzburg–Landau Test Models

Formalization of Section 3.5 (`\S 3.5`) and Section 4 (`\S 4.1`–`\S 4.2`) of Frame and Towne
(arXiv:2411.13531, 2025-10-30):

1. **Online and offline computational cost scaling (§3.5)**: exact operation-count models and
   `Asymptotics.IsBigO` theorems (`Filter.atTop`) for the constant term, DEIM per-iteration and
   total online costs, sparse triadic per-iteration and total online costs
   (`Nint = ∑ k, nkCard k`), simplified `O(Nω * r^2)` and `O(Nint * r)` regimes, and offline
   cost bounds.
2. **Standard cubic complex Ginzburg–Landau equation (§4.1)**: exact local growth coefficient
   `Papers.arxiv_2411_13531.glGrowthCoeff`, active region theorem
   `Papers.arxiv_2411_13531.glGrowthCoeff_standard_pos_iff` with
   `x = 6.15` rounding witness, PDE solution predicate `Papers.arxiv_2411_13531.IsStandardGLSol`,
   affine
   `μ₀`-splitting matching §3.3 (`Papers.arxiv_2411_13531.glMatrixOp_eq_affineLinOp`), cubic
   dissipation
   `Papers.arxiv_2411_13531.glCubicOp_re_mul_conj_le_zero`, Gaussian-supported stochastic forcing
   kernel
   `Papers.arxiv_2411_13531.glForcingKernel` (including positivity at `xbar = 10 ∉ [-12, -8]` and
   PSD covariance via
   `fourierIntegral_gaussian`), and multi-trajectory test errors
   `Papers.arxiv_2411_13531.glTestTimeError`,
   `Papers.arxiv_2411_13531.glTestMeanError` (`\eqref{results:err_t}`) with exact projection
   optimality lower bounds.
3. **Quadratic Burgers–Ginzburg–Landau equation & triadic impact map (§4.2)**: Burgers–GL PDE
   predicate `Papers.arxiv_2411_13531.IsBurgersGLSol`, symmetric polarization recovery for $\kappa
   q \partial_x q$,
   triadic impact matrix `Papers.arxiv_2411_13531.triadicImpactMatrix` ($T_{kl}$),
   retention-cardinality
   monotonicity under $\varepsilon$, threshold boundary sharpness (`≥ ε` vs `> ε`), and a
   nontrivial joint finite witness (`Papers.arxiv_2411_13531.ginzburgLandau_joint_witness`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.13531`, 2025-10-30):
- Section `\label{sec:nonlinear:scaling}` (lines 664–729): online constant cost (line 673), DEIM
  iteration/total cost (`\eqref{eq:nonlinear:scaling:iter_deim}`, lines 680, 694, 705), triadic
  iteration/total cost (`\eqref{eq:nonlinear:scaling:iter_bil}`, lines 687, 698, 709), and offline
  scalings (lines 716, 720, 724).
- Section `\label{sec:results}` §4.1 (lines 733–850): `\eqref{eq:results:GL_standard}`
  (`Papers.arxiv_2411_13531.IsStandardGLSol`, `Papers.arxiv_2411_13531.glGrowthCoeff`,
  `Papers.arxiv_2411_13531.glGrowthCoeff_standard_pos_iff`,
  `Papers.arxiv_2411_13531.glGrowthCoeff_standard_at_6_15_neg`,
  `Papers.arxiv_2411_13531.glMatrixOp_eq_affineLinOp`,
  `Papers.arxiv_2411_13531.glCubicOp_re_mul_conj_le_zero`; line 738 writes `[-6.15, 6.15]` as a
  3-significant-digit
  rounding of `±√37.8 ≈ ±6.14817`), `\eqref{eq:results:stoch_forcing}`
  (`Papers.arxiv_2411_13531.glForcingKernel`,
  `Papers.arxiv_2411_13531.glForcingKernel_quadForm_nonneg`), and `\eqref{results:err_t}`
  (`Papers.arxiv_2411_13531.glTestTimeError`, `Papers.arxiv_2411_13531.glTestMeanError`,
  `Papers.arxiv_2411_13531.glTestTimeError_spod_lower_bound`,
  `Papers.arxiv_2411_13531.glTestMeanError_spod_lower_bound`).
- Section `\label{sec:results:quadratic}` §4.2 (lines 852–905): Burgers–GL equation
  (`Papers.arxiv_2411_13531.IsBurgersGLSol`,
  `Papers.arxiv_2411_13531.glBurgersQuad_bilinearPolarize`), `\eqref{eq:results:impact}`
  (`Papers.arxiv_2411_13531.triadicImpactMatrix`,
  `Papers.arxiv_2411_13531.triadicImpactMatrix_eq_spatial_wNormSq`,
  `Papers.arxiv_2411_13531.triadicImpactMatrix_nonneg`,
  `Papers.arxiv_2411_13531.triadicInclusionCount_anti`).

## Formalization Notes

- **Gaussian forcing peak outside support (§4.1, lines 741–745, 816–819)**: lines 741 and 819
  state that forcing is supported on $x \in [-12, -8]$ and strongest at $\overline{x} = 10$
  (`xbar = 10 ∉ [-12, -8]`, likely a sign typo for $\overline{x} = -10$; see
  `Papers.arxiv_2411_13531.glForcingKernel_ten_not_in_support`).
- **Triadic inclusion inequality (`≥ ε` vs `> ε`, §4.2 line 866 vs Algorithm 1 line 1106)**:
  line 866 retains pairs with $\|\boldsymbol{n}_{klmn}\|_x^2 \lambda_{lm} \lambda_{in} \ge
  \epsilon$, whereas line 538 / Algorithm 1 line 1106 use strict `>`;
  `Papers.arxiv_2411_13531.triadicInclusion_ge_vs_gt_witness`
  documents the boundary discrepancy when $\|\boldsymbol{n}_{klmn}\|_x^2 \lambda_{lm} \lambda_{in} =
  \epsilon$.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory PaperLib
open scoped BigOperators ComplexOrder Matrix MatrixOrder ZMod

namespace Papers.arxiv_2411_13531

/-! ### 1. Computational Cost Models and Big-O Scaling Analysis (§3.5) -/

section ScalingAnalysis

/-- Online constant-term operation count:
$N_\omega (N_f \log N_\omega + p_1 N_f + r N_f + r p_1) + p_1 N_x$. -/
noncomputable def onlineConstCost (Nω Nf Nx p1 r : ℕ) : ℝ :=
  (Nω : ℝ) * ((Nf : ℝ) * Real.log Nω + p1 * Nf + r * Nf + r * p1) + p1 * Nx

/-- Definitional formula for `Papers.arxiv_2411_13531.onlineConstCost`. -/
theorem onlineConstCost_def (Nω Nf Nx p1 r : ℕ) :
    onlineConstCost Nω Nf Nx p1 r =
      (Nω : ℝ) * ((Nf : ℝ) * Real.log Nω + p1 * Nf + r * Nf + r * p1) + p1 * Nx := rfl

/-- Exact asymptotic Big-O bound for `Papers.arxiv_2411_13531.onlineConstCost` as `Nω → ∞`:
`onlineConstCost Nω Nf Nx p1 r =O[atTop] (fun Nω ↦ (Nω : ℝ) * Real.log Nω)`. -/
theorem onlineConstCost_isBigO_mul_log (Nf Nx p1 r : ℕ) :
    (fun Nω : ℕ ↦ onlineConstCost Nω Nf Nx p1 r) =O[atTop]
      fun Nω : ℕ ↦ (Nω : ℝ) * Real.log Nω := by
  let C : ℝ := (Nf : ℝ) + 2 * (p1 * Nf + r * Nf + r * p1) + 2 * (p1 * Nx)
  refine IsBigO.of_bound C (eventually_atTop.mpr ⟨2, fun Nω hNω ↦ ?_⟩)
  have hNω1 : (1 : ℝ) < Nω := by exact_mod_cast (by omega : 1 < Nω)
  have hlog_pos : 0 < Real.log Nω := Real.log_pos hNω1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log Nω :=
    hlog2.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hNω))
  have hNω_ge : (2 : ℝ) ≤ Nω := by exact_mod_cast hNω
  have hNωlog : (1 : ℝ) ≤ (Nω : ℝ) * Real.log Nω := by nlinarith
  have h1 : (1 : ℝ) ≤ 2 * Real.log Nω := by linarith
  have hnonneg : (0 : ℝ) ≤ onlineConstCost Nω Nf Nx p1 r := by
    rw [onlineConstCost_def]; positivity
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_pos.le)]
  rw [onlineConstCost_def]
  have hpx : (p1 : ℝ) * Nx ≤ 2 * (p1 * Nx) * ((Nω : ℝ) * Real.log Nω) := by
    have hnn : (0 : ℝ) ≤ (p1 : ℝ) * Nx := by positivity
    nlinarith
  have hm : (Nω : ℝ) * ((Nf : ℝ) * Real.log Nω + p1 * Nf + r * Nf + r * p1) ≤
      ((Nf : ℝ) + 2 * (p1 * Nf + r * Nf + r * p1)) * ((Nω : ℝ) * Real.log Nω) := by
    have hnn : (0 : ℝ) ≤ p1 * Nf + r * Nf + r * p1 := by positivity
    have hmul1 : (p1 : ℝ) * Nf + r * Nf + r * p1 ≤
        (2 * (p1 * Nf + r * Nf + r * p1)) * Real.log Nω := by
      calc (p1 : ℝ) * Nf + r * Nf + r * p1
          = (p1 * Nf + r * Nf + r * p1) * 1 := by ring
        _ ≤ (p1 * Nf + r * Nf + r * p1) * (2 * Real.log Nω) :=
            mul_le_mul_of_nonneg_left h1 hnn
        _ = (2 * (p1 * Nf + r * Nf + r * p1)) * Real.log Nω := by ring
    have hsum : (Nf : ℝ) * Real.log Nω + p1 * Nf + r * Nf + r * p1 ≤
        ((Nf : ℝ) + 2 * (p1 * Nf + r * Nf + r * p1)) * Real.log Nω := by linarith
    have hmul2 := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg Nω)
    linarith
  dsimp only [C]; linarith

/-- DEIM per-iteration online operation count:
$N_\omega (r p_2 + p_2 \log N_\omega + p_1 p_2 + r p_1)$. -/
noncomputable def deimIterCost (Nω p1 p2 r : ℕ) : ℝ :=
  (Nω : ℝ) * (r * p2 + p2 * Real.log Nω + p1 * p2 + r * p1)

/-- Definitional formula for `Papers.arxiv_2411_13531.deimIterCost`. -/
theorem deimIterCost_def (Nω p1 p2 r : ℕ) :
    deimIterCost Nω p1 p2 r = (Nω : ℝ) * (r * p2 + p2 * Real.log Nω + p1 * p2 + r * p1) := rfl

/-- Total online DEIM operation count across `Niter` iterations. -/
noncomputable def deimTotalOnlineCost (Nω Nf Nx p1 p2 r Niter : ℕ) : ℝ :=
  onlineConstCost Nω Nf Nx p1 r + Niter * deimIterCost Nω p1 p2 r

/-- Definitional formula for `Papers.arxiv_2411_13531.deimTotalOnlineCost`. -/
theorem deimTotalOnlineCost_def (Nω Nf Nx p1 p2 r Niter : ℕ) :
    deimTotalOnlineCost Nω Nf Nx p1 p2 r Niter =
      (Nω : ℝ) * ((Nf : ℝ) * Real.log Nω + p1 * Nf + r * Nf +
        Niter * (r * p2 + p2 * Real.log Nω + p1 * p2 + r * p1)) +
        ((Nω : ℝ) * (r * p1) + p1 * Nx) := by
  simp only [deimTotalOnlineCost, onlineConstCost_def, deimIterCost_def]; ring

/-- Quadratic regime bound: when $p_1, p_2 \le C r$ and $\log N_\omega \le C r$,
`deimIterCost Nω p1 p2 r ≤ (2 C^2 + 2 C) * Nω * r^2`. -/
theorem deimIterCost_le_quadratic {Nω p1 p2 r : ℕ} {C : ℝ} (hC : 0 ≤ C) (hNω : 1 ≤ Nω)
    (hp1 : (p1 : ℝ) ≤ C * r) (hp2 : (p2 : ℝ) ≤ C * r) (hlog : Real.log Nω ≤ C * r) :
    deimIterCost Nω p1 p2 r ≤ (2 * C ^ 2 + 2 * C) * ((Nω : ℝ) * (r : ℝ) ^ 2) := by
  rw [deimIterCost_def]
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hp2_nn : (0 : ℝ) ≤ p2 := Nat.cast_nonneg p2
  have hNω_nn : (0 : ℝ) ≤ Nω := Nat.cast_nonneg Nω
  have hlog_nn : 0 ≤ Real.log Nω := Real.log_nonneg (by exact_mod_cast hNω)
  have h1 : (r : ℝ) * p2 ≤ C * (r : ℝ) ^ 2 := by nlinarith
  have h2 : (p2 : ℝ) * Real.log Nω ≤ C ^ 2 * (r : ℝ) ^ 2 := by
    calc (p2 : ℝ) * Real.log Nω ≤ (C * r) * (C * r) :=
          mul_le_mul hp2 hlog hlog_nn (mul_nonneg hC hr)
      _ = C ^ 2 * (r : ℝ) ^ 2 := by ring
  have h3 : (p1 : ℝ) * p2 ≤ C ^ 2 * (r : ℝ) ^ 2 := by
    calc (p1 : ℝ) * p2 ≤ (C * r) * (C * r) :=
          mul_le_mul hp1 hp2 hp2_nn (mul_nonneg hC hr)
      _ = C ^ 2 * (r : ℝ) ^ 2 := by ring
  have h4 : (r : ℝ) * p1 ≤ C * (r : ℝ) ^ 2 := by nlinarith
  have hsum : (r : ℝ) * p2 + p2 * Real.log Nω + p1 * p2 + r * p1 ≤
      (2 * C ^ 2 + 2 * C) * (r : ℝ) ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left hsum hNω_nn
  linarith

/-- Joint `IsBigO` bound for `Papers.arxiv_2411_13531.deimIterCost` along any filter where
`1 ≤ Nω`, `p1 ≤ C * r`, `p2 ≤ C * r`, and `log Nω ≤ C * r`. -/
theorem deimIterCost_isBigO_of_bounded {ι : Type*} (l : Filter ι)
    (Nω p1 p2 r : ι → ℕ) {C : ℝ} (hC : 0 ≤ C) (hNω : ∀ᶠ i in l, 1 ≤ Nω i)
    (hp1 : ∀ᶠ i in l, (p1 i : ℝ) ≤ C * r i)
    (hp2 : ∀ᶠ i in l, (p2 i : ℝ) ≤ C * r i)
    (hlog : ∀ᶠ i in l, Real.log (Nω i) ≤ C * r i) :
    (fun i ↦ deimIterCost (Nω i) (p1 i) (p2 i) (r i)) =O[l]
      fun i ↦ (Nω i : ℝ) * (r i : ℝ) ^ 2 := by
  refine IsBigO.of_bound (2 * C ^ 2 + 2 * C) ?_
  filter_upwards [hNω, hp1, hp2, hlog] with i hi1 hi2 hi3 hi4
  have hnn : 0 ≤ deimIterCost (Nω i) (p1 i) (p2 i) (r i) := by
    rw [deimIterCost_def]
    have := Real.log_nonneg (show (1 : ℝ) ≤ Nω i by exact_mod_cast hi1)
    positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
  exact deimIterCost_le_quadratic hC hi1 hi2 hi3 hi4

/-- Sparse triadic per-iteration online operation count:
$N_\omega p_1 r + \sum_k |\mathcal{N}_k| (r_k + p_1)$. -/
def triadicIterCost {Nω : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ) (p1 rAvg : ℕ)
    (nkCard : ZMod Nω → ℕ) : ℝ :=
  (Nω : ℝ) * p1 * rAvg + ∑ k : ZMod Nω, (nkCard k : ℝ) * (r k + p1)

/-- Definitional formula for `Papers.arxiv_2411_13531.triadicIterCost`. -/
theorem triadicIterCost_def {Nω : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ) (p1 rAvg : ℕ)
    (nkCard : ZMod Nω → ℕ) :
    triadicIterCost r p1 rAvg nkCard =
      (Nω : ℝ) * p1 * rAvg + ∑ k : ZMod Nω, (nkCard k : ℝ) * (r k + p1) := rfl

/-- Total number of retained triadic interactions $N_{\mathrm{int}} = \sum_k |\mathcal{N}_k|$. -/
def totalTriadicInteractions {Nω : ℕ} [NeZero Nω] (nkCard : ZMod Nω → ℕ) : ℕ :=
  ∑ k : ZMod Nω, nkCard k

/-- Definitional formula for `Papers.arxiv_2411_13531.totalTriadicInteractions`. -/
theorem totalTriadicInteractions_def {Nω : ℕ} [NeZero Nω] (nkCard : ZMod Nω → ℕ) :
    totalTriadicInteractions nkCard = ∑ k : ZMod Nω, nkCard k := rfl

/-- Total sparse triadic online operation count across `Niter` iterations. -/
noncomputable def triadicTotalOnlineCost (Nω Nf Nx p1 rAvg Niter : ℕ) [NeZero Nω]
    (r nkCard : ZMod Nω → ℕ) : ℝ :=
  (Nω : ℝ) * ((Nf : ℝ) * Real.log Nω + p1 * Nf + rAvg * Nf) +
    Niter * triadicIterCost r p1 rAvg nkCard + p1 * Nx

/-- Definitional formula for `Papers.arxiv_2411_13531.triadicTotalOnlineCost`. -/
theorem triadicTotalOnlineCost_def (Nω Nf Nx p1 rAvg Niter : ℕ) [NeZero Nω]
    (r nkCard : ZMod Nω → ℕ) :
    triadicTotalOnlineCost Nω Nf Nx p1 rAvg Niter r nkCard =
      (Nω : ℝ) * ((Nf : ℝ) * Real.log Nω + p1 * Nf + rAvg * Nf) +
        Niter * ((Nω : ℝ) * p1 * rAvg + ∑ k : ZMod Nω, (nkCard k : ℝ) * (r k + p1)) +
        p1 * Nx := rfl

/-- Dominant triadic regime bound: if `r k ≤ rMax`, `p1 ≤ rMax`, and `Nω * rAvg ≤ Nint`, then
`triadicIterCost r p1 rAvg nkCard ≤ 3 * Nint * rMax`. -/
theorem triadicIterCost_le_linear_interactions {Nω : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (p1 rAvg rMax : ℕ) (nkCard : ZMod Nω → ℕ) (hr : ∀ k, r k ≤ rMax) (hp1 : p1 ≤ rMax)
    (hdom : Nω * rAvg ≤ totalTriadicInteractions nkCard) :
    triadicIterCost r p1 rAvg nkCard ≤
      3 * (totalTriadicInteractions nkCard : ℝ) * rMax := by
  rw [triadicIterCost_def, totalTriadicInteractions_def]
  have h1 : (Nω : ℝ) * p1 * rAvg ≤ (∑ k : ZMod Nω, (nkCard k : ℝ)) * rMax := by
    have hdomR : ((Nω * rAvg : ℕ) : ℝ) ≤ ((∑ k : ZMod Nω, nkCard k : ℕ) : ℝ) :=
      Nat.cast_le.mpr hdom
    push_cast at hdomR
    have hp1R : (p1 : ℝ) ≤ rMax := Nat.cast_le.mpr hp1
    calc (Nω : ℝ) * p1 * rAvg = ((Nω : ℝ) * rAvg) * p1 := by ring
      _ ≤ (∑ k : ZMod Nω, (nkCard k : ℝ)) * rMax :=
          mul_le_mul hdomR hp1R (Nat.cast_nonneg _) (by positivity)
  have h2 : ∑ k : ZMod Nω, (nkCard k : ℝ) * (r k + p1) ≤
      2 * (∑ k : ZMod Nω, (nkCard k : ℝ)) * rMax := by
    have hterm : ∀ k : ZMod Nω, (nkCard k : ℝ) * (r k + p1) ≤ (nkCard k : ℝ) * (2 * rMax) := by
      intro k
      have hrk : (r k : ℝ) ≤ rMax := Nat.cast_le.mpr (hr k)
      have hp1R : (p1 : ℝ) ≤ rMax := Nat.cast_le.mpr hp1
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    calc ∑ k : ZMod Nω, (nkCard k : ℝ) * (r k + p1)
        ≤ ∑ k : ZMod Nω, (nkCard k : ℝ) * (2 * rMax) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = 2 * (∑ k : ZMod Nω, (nkCard k : ℝ)) * rMax := by
          rw [← Finset.sum_mul]; ring
  push_cast
  linarith

/-- `IsBigO` scaling for sparse triadic online iterations `Niter * triadicIterCost`. -/
theorem triadicIterTotal_isBigO_of_bounded {ι : Type*} (l : Filter ι)
    (Nω p1 rAvg rMax Niter : ι → ℕ) [∀ i, NeZero (Nω i)]
    (r nkCard : ∀ i, ZMod (Nω i) → ℕ)
    (hr : ∀ᶠ i in l, ∀ k, r i k ≤ rMax i) (hp1 : ∀ᶠ i in l, p1 i ≤ rMax i)
    (hdom : ∀ᶠ i in l, Nω i * rAvg i ≤ totalTriadicInteractions (nkCard i)) :
    (fun i ↦ (Niter i : ℝ) * triadicIterCost (r i) (p1 i) (rAvg i) (nkCard i)) =O[l]
      fun i ↦ (Niter i : ℝ) * (totalTriadicInteractions (nkCard i) : ℝ) * rMax i := by
  refine IsBigO.of_bound 3 ?_
  filter_upwards [hr, hp1, hdom] with i hri hp1i hdomi
  have hnn : 0 ≤ triadicIterCost (r i) (p1 i) (rAvg i) (nkCard i) := by
    rw [triadicIterCost_def]; positivity
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hnn),
    Real.norm_of_nonneg (by positivity)]
  have hbound := triadicIterCost_le_linear_interactions (r i) (p1 i) (rAvg i) (rMax i)
    (nkCard i) hri hp1i hdomi
  calc (Niter i : ℝ) * triadicIterCost (r i) (p1 i) (rAvg i) (nkCard i)
      ≤ (Niter i : ℝ) * (3 * (totalTriadicInteractions (nkCard i) : ℝ) * rMax i) :=
          mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
    _ = 3 * ((Niter i : ℝ) * (totalTriadicInteractions (nkCard i) : ℝ) * rMax i) := by ring

/-- Offline SPOD and constant-operator operation count $N_\omega N_d^2 N_x$. -/
def offlineConstCost (Nω Nd Nx : ℕ) : ℕ := Nω * Nd ^ 2 * Nx
/-- Offline DEIM operator-construction operation count $(r + p_1 + p_2) N_d N_x N_\omega$. -/
def offlineDeimCost (Nω Nd Nx p1 p2 r : ℕ) : ℕ := (r + p1 + p2) * Nd * Nx * Nω
/-- Offline triadic interaction-vector operation count $\sum_{k,l} r_l r_{k-l} r_k N_x$. -/
def offlineTriadicCost {Nω : ℕ} [NeZero Nω] (Nx : ℕ) (r : ZMod Nω → ℕ) : ℕ :=
  ∑ k : ZMod Nω, ∑ l : ZMod Nω, r l * r (k - l) * r k * Nx

/-- Definitional formula for `Papers.arxiv_2411_13531.offlineTriadicCost`. -/
theorem offlineTriadicCost_def {Nω : ℕ} [NeZero Nω] (Nx : ℕ) (r : ZMod Nω → ℕ) :
    offlineTriadicCost Nx r = ∑ k : ZMod Nω, ∑ l : ZMod Nω, r l * r (k - l) * r k * Nx := rfl

/-- When all mode counts satisfy `r k ≤ rMax`, `offlineTriadicCost` is bounded by
$N_\omega^2 r_{\max}^3 N_x$. -/
theorem offlineTriadicCost_le {Nω : ℕ} [NeZero Nω] (Nx rMax : ℕ) (r : ZMod Nω → ℕ)
    (hr : ∀ k, r k ≤ rMax) :
    offlineTriadicCost Nx r ≤ Nω ^ 2 * rMax ^ 3 * Nx := by
  rw [offlineTriadicCost_def]
  have hterm (k l : ZMod Nω) : r l * r (k - l) * r k * Nx ≤ rMax ^ 3 * Nx := by
    have h1 := Nat.mul_le_mul (hr l) (hr (k - l))
    have h2 := Nat.mul_le_mul h1 (hr k)
    have h3 := Nat.mul_le_mul_right Nx h2
    simpa [pow_three, mul_assoc] using h3
  calc ∑ k : ZMod Nω, ∑ l : ZMod Nω, r l * r (k - l) * r k * Nx
      ≤ ∑ _k : ZMod Nω, ∑ _l : ZMod Nω, rMax ^ 3 * Nx :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hterm k l
    _ = Nω ^ 2 * rMax ^ 3 * Nx := by
          simp [Finset.sum_const, Finset.card_univ, ZMod.card]; ring

end ScalingAnalysis

/-! ### 2. Standard Cubic Complex Ginzburg–Landau Equation and Test Errors (§4.1) -/

section StandardGinzburgLandau

/-- Local growth/decay coefficient $\mu_0 - c_\mu^2 + \frac{\mu_2}{2} x^2$ in the complex
Ginzburg–Landau equation. -/
noncomputable def glGrowthCoeff (μ₀ cμ μ₂ x : ℝ) : ℝ := μ₀ - cμ ^ 2 + (μ₂ / 2) * x ^ 2

/-- Definitional formula for `Papers.arxiv_2411_13531.glGrowthCoeff`. -/
theorem glGrowthCoeff_def (μ₀ cμ μ₂ x : ℝ) :
    glGrowthCoeff μ₀ cμ μ₂ x = μ₀ - cμ ^ 2 + (μ₂ / 2) * x ^ 2 := rfl

/-- Exact positivity characterization for the standard benchmark parameters
$\mu_0 = 0.229$, $c_\mu = 0.2$, $\mu_2 = -0.01$:
$\mu_0 - c_\mu^2 + \frac{\mu_2}{2} x^2 > 0 \iff |x| < \sqrt{37.8}$. -/
theorem glGrowthCoeff_standard_pos_iff (x : ℝ) :
    0 < glGrowthCoeff (0.229 : ℝ) 0.2 (-0.01) x ↔ |x| < Real.sqrt 37.8 := by
  rw [glGrowthCoeff_def, show (0.229 : ℝ) - (0.2 : ℝ) ^ 2 + (-0.01 / 2) * x ^ 2 =
    0.005 * (37.8 - x ^ 2) by ring_nf]
  have hpos : 0 < 0.005 * (37.8 - x ^ 2) ↔ x ^ 2 < 37.8 := by constructor <;> intro h <;> linarith
  rw [hpos]
  have hsq : x ^ 2 < 37.8 ↔ |x| ^ 2 < (Real.sqrt 37.8) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (by norm_num)]
  rw [hsq]
  constructor
  · intro h
    by_contra hle
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_not_gt hle) 2
    linarith
  · intro h
    exact sq_lt_sq' (by linarith [Real.sqrt_nonneg 37.8, abs_nonneg x]) h

/-- Endpoint rounding check: at $x = 6.15$ (3-significant-digit rounding of $\sqrt{37.8}$),
`glGrowthCoeff 0.229 0.2 (-0.01) 6.15 < 0`. -/
theorem glGrowthCoeff_standard_at_6_15_neg :
    glGrowthCoeff (0.229 : ℝ) 0.2 (-0.01) 6.15 < 0 := by
  rw [glGrowthCoeff_def]; norm_num

/-- Linear complex Ginzburg–Landau spatial operator applied to $u : \mathbb{R} \to \mathbb{C}$:
$-\nu \partial_x u + \gamma \partial_{xx} u + (\mu_0 - c_\mu^2 + \frac{\mu_2}{2} x^2) u$. -/
noncomputable def glLinOp (ν γ : ℂ) (μ₀ cμ μ₂ : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  -ν * deriv u x + γ * deriv (deriv u) x + (glGrowthCoeff μ₀ cμ μ₂ x : ℂ) * u x

/-- Definitional formula for `Papers.arxiv_2411_13531.glLinOp`. -/
theorem glLinOp_def (ν γ : ℂ) (μ₀ cμ μ₂ : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    glLinOp ν γ μ₀ cμ μ₂ u x =
      -ν * deriv u x + γ * deriv (deriv u) x + (glGrowthCoeff μ₀ cμ μ₂ x : ℂ) * u x := rfl

/-- Exact affine $\mu_0$-decomposition of the discrete Ginzburg–Landau matrix operator:
for any spatial derivative matrices $D_1, D_2$ and $X_2$, $A_{\mathrm{GL}}(\mu_0) = A_0 + \mu_0 I$
equals `Papers.arxiv_2411_13531.affineLinOp` with $\zeta_0(\mu_0) = 1$ and $\zeta_1(\mu_0) =
\mu_0$. -/
theorem glMatrixOp_eq_affineLinOp {Nx : ℕ} (ν γ : ℂ) (cμ μ₂ : ℝ)
    (D₁ D₂ X₂ : Matrix (Fin Nx) (Fin Nx) ℂ) (μ₀ : ℝ) :
    let A₀ : Matrix (Fin Nx) (Fin Nx) ℂ :=
      -ν • D₁ + γ • D₂ + (-(cμ ^ 2 : ℂ)) • 1 + ((μ₂ / 2 : ℂ)) • X₂
    let A : Fin 2 → Matrix (Fin Nx) (Fin Nx) ℂ := ![A₀, 1]
    let ζ : Fin 2 → ℝ → ℂ := ![fun _ ↦ 1, fun p ↦ (p : ℂ)]
    A₀ + (μ₀ : ℂ) • 1 = affineLinOp A ζ μ₀ := by
  intro A₀ A ζ
  rw [affineLinOp_def, Fin.sum_univ_two]
  simp [A, ζ]

/-- Standard cubic Ginzburg–Landau nonlinearity $n(q) = -\alpha q |q|^2$. -/
noncomputable def glCubicOp (α : ℝ) (z : ℂ) : ℂ := -(α : ℂ) * z * (Complex.normSq z : ℂ)

/-- Definitional formula for `Papers.arxiv_2411_13531.glCubicOp`. -/
theorem glCubicOp_def (α : ℝ) (z : ℂ) :
    glCubicOp α z = -(α : ℂ) * z * (Complex.normSq z : ℂ) := rfl

/-- Nonpositive energy dissipation of `Papers.arxiv_2411_13531.glCubicOp` when `0 ≤ α`:
$\mathrm{Re}(n(z) \overline{z}) = -\alpha |z|^4 \le 0$. -/
theorem glCubicOp_re_mul_conj_le_zero {α : ℝ} (hα : 0 ≤ α) (z : ℂ) :
    (glCubicOp α z * star z).re = -α * Complex.normSq z ^ 2 ∧
      (glCubicOp α z * star z).re ≤ 0 := by
  rw [glCubicOp_def]
  have hz : z * star z = (Complex.normSq z : ℂ) := Complex.mul_conj z
  have hmul : -(α : ℂ) * z * (Complex.normSq z : ℂ) * star z =
      (((-α * Complex.normSq z ^ 2 : ℝ)) : ℂ) := by
    calc -(α : ℂ) * z * (Complex.normSq z : ℂ) * star z
        = -(α : ℂ) * (Complex.normSq z : ℂ) * (z * star z) := by ring
      _ = -(α : ℂ) * (Complex.normSq z : ℂ) * (Complex.normSq z : ℂ) := by rw [hz]
      _ = (((-α * Complex.normSq z ^ 2 : ℝ)) : ℂ) := by push_cast; ring
  rw [hmul, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have := sq_nonneg (Complex.normSq z)
  nlinarith

/-- Space-time PDE solution predicate for the standard cubic complex Ginzburg–Landau equation:
$\partial_t q(x,t) = L_{\mathrm{GL}}(q(\cdot, t))(x) - \alpha q(x,t)|q(x,t)|^2 + f(x,t)$. -/
def IsStandardGLSol (ν γ : ℂ) (μ₀ cμ μ₂ α : ℝ) (f q : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, HasDerivAt (fun s ↦ q x s)
    (glLinOp ν γ μ₀ cμ μ₂ (fun y ↦ q y t) x + glCubicOp α (q x t) + f x t) t

/-- Definitional unfolding of `Papers.arxiv_2411_13531.IsStandardGLSol`. -/
theorem isStandardGLSol_def (ν γ : ℂ) (μ₀ cμ μ₂ α : ℝ) (f q : ℝ → ℝ → ℂ) :
    IsStandardGLSol ν γ μ₀ cμ μ₂ α f q ↔
      ∀ x t : ℝ, HasDerivAt (fun s ↦ q x s)
        (glLinOp ν γ μ₀ cμ μ₂ (fun y ↦ q y t) x + glCubicOp α (q x t) + f x t) t :=
  Iff.rfl

/-- Stochastic forcing correlation kernel with spatial support cutoff $x \in [-12, -8]$:
$K((x_1, t_1), (x_2, t_2)) = \mathbf{1}_{[-12,-8]}(x_1)\mathbf{1}_{[-12,-8]}(x_2)
\exp(-((x_1 - \bar{x})^2 + (x_2 - \bar{x})^2 + (x_2 - x_1)^2 + (0.3(t_2 - t_1))^2))$. -/
noncomputable def glForcingKernel (xbar : ℝ) (p₁ p₂ : ℝ × ℝ) : ℝ :=
  if p₁.1 ∈ Set.Icc (-12 : ℝ) (-8) ∧ p₂.1 ∈ Set.Icc (-12 : ℝ) (-8) then
    Real.exp (-((p₁.1 - xbar) ^ 2 + (p₂.1 - xbar) ^ 2 + (p₂.1 - p₁.1) ^ 2 +
      (0.3 * (p₂.2 - p₁.2)) ^ 2))
  else 0

/-- Definitional formula for `Papers.arxiv_2411_13531.glForcingKernel`. -/
theorem glForcingKernel_def (xbar : ℝ) (p₁ p₂ : ℝ × ℝ) :
    glForcingKernel xbar p₁ p₂ =
      if p₁.1 ∈ Set.Icc (-12 : ℝ) (-8) ∧ p₂.1 ∈ Set.Icc (-12 : ℝ) (-8) then
        Real.exp (-((p₁.1 - xbar) ^ 2 + (p₂.1 - xbar) ^ 2 + (p₂.1 - p₁.1) ^ 2 +
          (0.3 * (p₂.2 - p₁.2)) ^ 2))
      else 0 := rfl

/-- Support discrepancy witness: $\overline{x} = 10$ lies strictly outside $[-12, -8]$, so
`glForcingKernel 10 (10, t) (10, t) = 0`. -/
theorem glForcingKernel_ten_not_in_support (t : ℝ) :
    (10 : ℝ) ∉ Set.Icc (-12 : ℝ) (-8) ∧ glForcingKernel 10 (10, t) (10, t) = 0 := by
  have hnot : (10 : ℝ) ∉ Set.Icc (-12 : ℝ) (-8) := fun h ↦ by linarith [h.1, h.2]
  exact ⟨hnot, by simp [glForcingKernel_def, hnot]⟩

private lemma exp_neg_sq_diff_eq_integral {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    (Real.exp (-a * (u - v) ^ 2) : ℂ) =
      ((Real.sqrt (4 * Real.pi * a) : ℝ) : ℂ)⁻¹ *
        ∫ ξ : ℝ, Complex.exp (Complex.I * (u - v : ℂ) * ξ) *
          Complex.exp (-((1 / (4 * a) : ℝ) : ℂ) * (ξ : ℂ) ^ 2) := by
  let b : ℂ := ((1 / (4 * a) : ℝ) : ℂ)
  have hb : 0 < b.re := by dsimp only [b]; rw [Complex.ofReal_re]; positivity
  have hfi := fourierIntegral_gaussian hb (u - v : ℂ)
  have hscale : (Real.pi / b) ^ (1 / 2 : ℂ) = ((Real.sqrt (4 * Real.pi * a) : ℝ) : ℂ) := by
    have hrw : (Real.pi : ℂ) / b = (((4 * Real.pi * a : ℝ)) : ℂ) := by
      simp only [b]; push_cast; field_simp [ha.ne']
    rw [hrw, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi * a),
      ← Real.sqrt_eq_rpow]
  have hsqrt_ne : ((Real.sqrt (4 * Real.pi * a) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp_eq : Complex.exp (-(u - v : ℂ) ^ 2 / (4 * b)) =
      (Real.exp (-a * (u - v) ^ 2) : ℂ) := by
    have harg : -(u - v : ℂ) ^ 2 / (4 * b) = ((-a * (u - v) ^ 2 : ℝ) : ℂ) := by
      simp only [b]; push_cast; field_simp [ha.ne']
    rw [harg, Complex.ofReal_exp]
  rw [hscale, hexp_eq] at hfi
  calc (Real.exp (-a * (u - v) ^ 2) : ℂ)
      = ((Real.sqrt (4 * Real.pi * a) : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt (4 * Real.pi * a) : ℝ) : ℂ) * (Real.exp (-a * (u - v) ^ 2) : ℂ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
    _ = ((Real.sqrt (4 * Real.pi * a) : ℝ) : ℂ)⁻¹ *
          ∫ ξ : ℝ, Complex.exp (Complex.I * (u - v : ℂ) * ξ) *
            Complex.exp (-((1 / (4 * a) : ℝ) : ℂ) * (ξ : ℂ) ^ 2) := by
          change _ = _ * ∫ ξ : ℝ, Complex.exp (Complex.I * (u - v : ℂ) * ξ) *
            Complex.exp (-b * (ξ : ℂ) ^ 2)
          rw [← hfi]

private lemma integrable_gaussian_fourier_1d {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Integrable (fun ξ : ℝ ↦
      Complex.exp (Complex.I * (u : ℂ) * ξ) *
        Complex.exp (-((1 / (4 * a) : ℝ) : ℂ) * (ξ : ℂ) ^ 2)) := by
  let b : ℂ := ((1 / (4 * a) : ℝ) : ℂ)
  have hb : 0 < b.re := by
    dsimp only [b]; rw [Complex.ofReal_re]; positivity
  refine (integrable_cexp_quadratic hb (Complex.I * (u : ℂ)) 0).congr
    (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [add_zero, add_comm, Complex.exp_add]

private lemma integrable_gaussian_fourier_2d {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (u v : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦
      Complex.exp (Complex.I * (u : ℂ) * z.1 + Complex.I * (v : ℂ) * z.2) *
        Complex.exp (-((1 / (4 * a₁) : ℝ) : ℂ) * (z.1 : ℂ) ^ 2 -
          ((1 / (4 * a₂) : ℝ) : ℂ) * (z.2 : ℂ) ^ 2)) := by
  let b₁ : ℂ := ((1 / (4 * a₁) : ℝ) : ℂ)
  let b₂ : ℂ := ((1 / (4 * a₂) : ℝ) : ℂ)
  refine ((integrable_gaussian_fourier_1d ha₁ u).mul_prod
    (integrable_gaussian_fourier_1d ha₂ v)).congr (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  calc (Complex.exp (Complex.I * (u : ℂ) * z.1) * Complex.exp (-b₁ * (z.1 : ℂ) ^ 2)) *
        (Complex.exp (Complex.I * (v : ℂ) * z.2) * Complex.exp (-b₂ * (z.2 : ℂ) ^ 2))
      = (Complex.exp (Complex.I * (u : ℂ) * z.1) * Complex.exp (Complex.I * (v : ℂ) * z.2)) *
          (Complex.exp (-b₁ * (z.1 : ℂ) ^ 2) * Complex.exp (-b₂ * (z.2 : ℂ) ^ 2)) := by ring
    _ = Complex.exp (Complex.I * (u : ℂ) * z.1 + Complex.I * (v : ℂ) * z.2) *
          Complex.exp (-b₁ * (z.1 : ℂ) ^ 2 - b₂ * (z.2 : ℂ) ^ 2) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; ring

/-- **Positive semidefiniteness of `Papers.arxiv_2411_13531.glForcingKernel`**:
for every finite collection of space-time points `p : Fin M → ℝ × ℝ` and complex weights
`c : Fin M → ℂ`, $\mathrm{Re}\!\left(\sum_{i,j} \overline{c_i} c_j K(p_i, p_j)\right) \ge 0$,
and the sample covariance matrix $(K(p_i, p_j))_{i,j}$ is Hermitian positive semidefinite. -/
theorem glForcingKernel_quadForm_nonneg (xbar : ℝ) {M : ℕ} (p : Fin M → ℝ × ℝ) (c : Fin M → ℂ) :
    0 ≤ (∑ i : Fin M, ∑ j : Fin M,
      star (c i) * c j * (glForcingKernel xbar (p i) (p j) : ℂ)).re := by
  let a₁ : ℝ := 1
  let a₂ : ℝ := 0.3 ^ 2
  have ha₁ : 0 < a₁ := by norm_num [a₁]
  have ha₂ : 0 < a₂ := by norm_num [a₂]
  let b₁ : ℂ := ((1 / (4 * a₁) : ℝ) : ℂ)
  let b₂ : ℂ := ((1 / (4 * a₂) : ℝ) : ℂ)
  let w : Fin M → ℂ := fun i ↦
    if (p i).1 ∈ Set.Icc (-12 : ℝ) (-8) then
      c i * (Real.exp (-((p i).1 - xbar) ^ 2) : ℂ)
    else 0
  let s : ℝ := (Real.sqrt (4 * Real.pi * a₁))⁻¹ * (Real.sqrt (4 * Real.pi * a₂))⁻¹
  have hs_nn : 0 ≤ s := by positivity
  let phi : Fin M → ℝ × ℝ → ℂ := fun i z ↦
    w i * Complex.exp (-(Complex.I * ((p i).1 : ℂ) * z.1 + Complex.I * ((p i).2 : ℂ) * z.2))
  let kern : ℝ × ℝ → ℂ := fun z ↦
    Complex.exp (-b₁ * (z.1 : ℂ) ^ 2 - b₂ * (z.2 : ℂ) ^ 2)
  have hconj_phi (i j : Fin M) (z : ℝ × ℝ) :
      star (phi i z) * phi j z * kern z =
        (star (w i) * w j) *
          (Complex.exp (Complex.I * ((p i).1 - (p j).1 : ℂ) * z.1 +
            Complex.I * ((p i).2 - (p j).2 : ℂ) * z.2) * kern z) := by
    have hst : star (Complex.exp (-(Complex.I * ((p i).1 : ℂ) * z.1 +
        Complex.I * ((p i).2 : ℂ) * z.2))) =
        Complex.exp (Complex.I * ((p i).1 : ℂ) * z.1 + Complex.I * ((p i).2 : ℂ) * z.2) := by
      rw [RCLike.star_def, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_I]; ring
    simp only [phi, star_mul', hst]
    have hexp :
        Complex.exp (Complex.I * ((p i).1 : ℂ) * z.1 + Complex.I * ((p i).2 : ℂ) * z.2) *
          Complex.exp (-(Complex.I * ((p j).1 : ℂ) * z.1 +
            Complex.I * ((p j).2 : ℂ) * z.2)) =
          Complex.exp (Complex.I * ((p i).1 - (p j).1 : ℂ) * z.1 +
            Complex.I * ((p i).2 - (p j).2 : ℂ) * z.2) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc star (w i) *
          Complex.exp (Complex.I * ((p i).1 : ℂ) * z.1 + Complex.I * ((p i).2 : ℂ) * z.2) *
          (w j * Complex.exp (-(Complex.I * ((p j).1 : ℂ) * z.1 +
            Complex.I * ((p j).2 : ℂ) * z.2))) * kern z
        = (star (w i) * w j) *
            ((Complex.exp (Complex.I * ((p i).1 : ℂ) * z.1 + Complex.I * ((p i).2 : ℂ) * z.2) *
              Complex.exp (-(Complex.I * ((p j).1 : ℂ) * z.1 +
                Complex.I * ((p j).2 : ℂ) * z.2))) * kern z) := by ring
      _ = (star (w i) * w j) *
            (Complex.exp (Complex.I * ((p i).1 - (p j).1 : ℂ) * z.1 +
              Complex.I * ((p i).2 - (p j).2 : ℂ) * z.2) * kern z) := by rw [hexp]
  have hint (i j : Fin M) : Integrable (fun z : ℝ × ℝ ↦ star (phi i z) * phi j z * kern z) := by
    have hrew : (fun z : ℝ × ℝ ↦ star (phi i z) * phi j z * kern z) = fun z : ℝ × ℝ ↦
        (star (w i) * w j) *
          (Complex.exp (Complex.I * (((p i).1 - (p j).1 : ℝ) : ℂ) * z.1 +
            Complex.I * (((p i).2 - (p j).2 : ℝ) : ℂ) * z.2) * kern z) := by
      funext z; simpa using hconj_phi i j z
    rw [hrew]
    exact (integrable_gaussian_fourier_2d ha₁ ha₂ ((p i).1 - (p j).1)
      ((p i).2 - (p j).2)).const_mul _
  have hterm (i j : Fin M) :
      star (c i) * c j * (glForcingKernel xbar (p i) (p j) : ℂ) =
        (s : ℂ) * ∫ z : ℝ × ℝ, star (phi i z) * phi j z * kern z := by
    by_cases hi : (p i).1 ∈ Set.Icc (-12 : ℝ) (-8) <;>
      by_cases hj : (p j).1 ∈ Set.Icc (-12 : ℝ) (-8)
    · have hprod_exp :
          (glForcingKernel xbar (p i) (p j) : ℂ) =
            (Real.exp (-((p i).1 - xbar) ^ 2) : ℂ) * (Real.exp (-((p j).1 - xbar) ^ 2) : ℂ) *
              (Real.exp (-a₁ * ((p i).1 - (p j).1) ^ 2) : ℂ) *
              (Real.exp (-a₂ * ((p i).2 - (p j).2) ^ 2) : ℂ) := by
        rw [glForcingKernel_def]
        simp only [hi, hj, and_self, ↓reduceIte]
        norm_cast
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; simp only [a₁, a₂]; ring
      have hI1 := exp_neg_sq_diff_eq_integral ha₁ (p i).1 (p j).1
      have hI2 := exp_neg_sq_diff_eq_integral ha₂ (p i).2 (p j).2
      let F₁ : ℝ → ℂ := fun ξ ↦
        Complex.exp (Complex.I * ((p i).1 - (p j).1 : ℂ) * ξ) * Complex.exp (-b₁ * (ξ : ℂ) ^ 2)
      let F₂ : ℝ → ℂ := fun η ↦
        Complex.exp (Complex.I * ((p i).2 - (p j).2 : ℂ) * η) * Complex.exp (-b₂ * (η : ℂ) ^ 2)
      have hIprod :
          (∫ ξ : ℝ, F₁ ξ) * (∫ η : ℝ, F₂ η) =
            ∫ z : ℝ × ℝ, Complex.exp (Complex.I * ((p i).1 - (p j).1 : ℂ) * z.1 +
                Complex.I * ((p i).2 - (p j).2 : ℂ) * z.2) * kern z := by
        rw [← integral_prod_mul (f := F₁) (g := F₂)]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only [F₁, F₂, kern]
        calc (Complex.exp (Complex.I * ((p i).1 - (p j).1 : ℂ) * z.1) *
                Complex.exp (-b₁ * (z.1 : ℂ) ^ 2)) *
              (Complex.exp (Complex.I * ((p i).2 - (p j).2 : ℂ) * z.2) *
                Complex.exp (-b₂ * (z.2 : ℂ) ^ 2))
            = (Complex.exp (Complex.I * ((p i).1 - (p j).1 : ℂ) * z.1) *
                Complex.exp (Complex.I * ((p i).2 - (p j).2 : ℂ) * z.2)) *
                (Complex.exp (-b₁ * (z.1 : ℂ) ^ 2) * Complex.exp (-b₂ * (z.2 : ℂ) ^ 2)) := by ring
          _ = Complex.exp (Complex.I * ((p i).1 - (p j).1 : ℂ) * z.1 +
                Complex.I * ((p i).2 - (p j).2 : ℂ) * z.2) *
                Complex.exp (-b₁ * (z.1 : ℂ) ^ 2 - b₂ * (z.2 : ℂ) ^ 2) := by
                rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
      have hwi : w i = c i * (Real.exp (-((p i).1 - xbar) ^ 2) : ℂ) := by
        dsimp only [w]; split_ifs; rfl
      have hwj : w j = c j * (Real.exp (-((p j).1 - xbar) ^ 2) : ℂ) := by
        dsimp only [w]; split_ifs; rfl
      have hw_mul : star (w i) * w j =
          star (c i) * c j * (Real.exp (-((p i).1 - xbar) ^ 2) : ℂ) *
            (Real.exp (-((p j).1 - xbar) ^ 2) : ℂ) := by
        rw [hwi, hwj, star_mul', RCLike.star_def, Complex.conj_ofReal]; ring
      calc star (c i) * c j * (glForcingKernel xbar (p i) (p j) : ℂ)
          = (star (w i) * w j) *
              ((Real.exp (-a₁ * ((p i).1 - (p j).1) ^ 2) : ℂ) *
                (Real.exp (-a₂ * ((p i).2 - (p j).2) ^ 2) : ℂ)) := by
              rw [hprod_exp, hw_mul]; ring
        _ = (s : ℂ) * ((star (w i) * w j) *
              ((∫ ξ : ℝ, F₁ ξ) * (∫ η : ℝ, F₂ η))) := by
              rw [hI1, hI2]; dsimp only [s, F₁, F₂, b₁, b₂]; push_cast; ring
        _ = (s : ℂ) * ∫ z : ℝ × ℝ, (star (w i) * w j) *
              (Complex.exp (Complex.I * ((p i).1 - (p j).1 : ℂ) * z.1 +
                Complex.I * ((p i).2 - (p j).2 : ℂ) * z.2) * kern z) := by
              rw [hIprod, integral_const_mul]
        _ = (s : ℂ) * ∫ z : ℝ × ℝ, star (phi i z) * phi j z * kern z := by
              congr 1; exact integral_congr_ae (Eventually.of_forall fun z ↦ (hconj_phi i j z).symm)
    · have hwj : w j = 0 := by dsimp only [w]; split_ifs; rfl
      have hgl : glForcingKernel xbar (p i) (p j) = 0 := by simp [glForcingKernel_def, hi, hj]
      simp [hgl, phi, hwj]
    · have hwi : w i = 0 := by dsimp only [w]; split_ifs; rfl
      have hgl : glForcingKernel xbar (p i) (p j) = 0 := by simp [glForcingKernel_def, hi, hj]
      simp [hgl, phi, hwi]
    · have hwi : w i = 0 := by dsimp only [w]; split_ifs; rfl
      have hgl : glForcingKernel xbar (p i) (p j) = 0 := by simp [glForcingKernel_def, hi, hj]
      simp [hgl, phi, hwi]
  have hnorm_sum (z : ℝ × ℝ) :
      (Complex.normSq (∑ i : Fin M, phi i z) : ℂ) * kern z =
        ∑ i : Fin M, ∑ j : Fin M, star (phi i z) * phi j z * kern z := by
    have hnsq : (Complex.normSq (∑ i : Fin M, phi i z) : ℂ) =
        star (∑ i : Fin M, phi i z) * (∑ j : Fin M, phi j z) := by
      rw [mul_comm]; exact (Complex.mul_conj _).symm
    rw [hnsq, star_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    simp only [Finset.sum_mul, mul_assoc]
  have hsum_eq :
      (∑ i : Fin M, ∑ j : Fin M, star (c i) * c j * (glForcingKernel xbar (p i) (p j) : ℂ)) =
        (s : ℂ) * ∫ z : ℝ × ℝ, Complex.normSq (∑ i : Fin M, phi i z) * kern z := by
    calc ∑ i : Fin M, ∑ j : Fin M, star (c i) * c j * (glForcingKernel xbar (p i) (p j) : ℂ)
        = (s : ℂ) * ∑ i : Fin M, ∑ j : Fin M,
            ∫ z : ℝ × ℝ, star (phi i z) * phi j z * kern z := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ hterm i j
      _ = (s : ℂ) * ∫ z : ℝ × ℝ,
            ∑ i : Fin M, ∑ j : Fin M, star (phi i z) * phi j z * kern z := by
            congr 1
            calc ∑ i : Fin M, ∑ j : Fin M, ∫ z : ℝ × ℝ, star (phi i z) * phi j z * kern z
                = ∑ i : Fin M, ∫ z : ℝ × ℝ, ∑ j : Fin M, star (phi i z) * phi j z * kern z :=
                    Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm
              _ = ∫ z : ℝ × ℝ, ∑ i : Fin M, ∑ j : Fin M, star (phi i z) * phi j z * kern z :=
                    (integral_finsetSum _ fun i _ ↦
                      integrable_finsetSum _ fun j _ ↦ hint i j).symm
      _ = (s : ℂ) * ∫ z : ℝ × ℝ, (Complex.normSq (∑ i : Fin M, phi i z) : ℂ) * kern z := by
            congr 1; exact integral_congr_ae (Eventually.of_forall fun z ↦ (hnorm_sum z).symm)
  have hint_pos :
      0 ≤ (∫ z : ℝ × ℝ, (Complex.normSq (∑ i : Fin M, phi i z) : ℂ) * kern z).re := by
    have hkern_real (z : ℝ × ℝ) :
        kern z = (Real.exp (-b₁.re * z.1 ^ 2 - b₂.re * z.2 ^ 2) : ℂ) := by
      have hr : ((-b₁.re * z.1 ^ 2 - b₂.re * z.2 ^ 2 : ℝ) : ℂ) =
          -b₁ * (z.1 : ℂ) ^ 2 - b₂ * (z.2 : ℂ) ^ 2 := by
        simp only [b₁, b₂, Complex.ofReal_re]; push_cast; ring
      rw [Complex.ofReal_exp, hr]
    have hre : (∫ z : ℝ × ℝ, (Complex.normSq (∑ i : Fin M, phi i z) : ℂ) * kern z).re =
        ∫ z : ℝ × ℝ, Complex.normSq (∑ i : Fin M, phi i z) *
          Real.exp (-b₁.re * z.1 ^ 2 - b₂.re * z.2 ^ 2) := by
      have heq_f : (fun z : ℝ × ℝ ↦ (Complex.normSq (∑ i : Fin M, phi i z) : ℂ) * kern z) =
          fun z : ℝ × ℝ ↦ ((Complex.normSq (∑ i : Fin M, phi i z) *
            Real.exp (-b₁.re * z.1 ^ 2 - b₂.re * z.2 ^ 2) : ℝ) : ℂ) := by
        funext z; rw [hkern_real]; push_cast; rfl
      have hint_re : Integrable (fun z : ℝ × ℝ ↦ Complex.normSq (∑ i : Fin M, phi i z) *
          Real.exp (-b₁.re * z.1 ^ 2 - b₂.re * z.2 ^ 2)) := by
        have hint_c : Integrable (fun z : ℝ × ℝ ↦
            (Complex.normSq (∑ i : Fin M, phi i z) : ℂ) * kern z) := by
          rw [show (fun z : ℝ × ℝ ↦ (Complex.normSq (∑ i : Fin M, phi i z) : ℂ) * kern z) =
              fun z : ℝ × ℝ ↦ ∑ i : Fin M, ∑ j : Fin M, star (phi i z) * phi j z * kern z from
            funext hnorm_sum]
          exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j
        have hrw : (fun z : ℝ × ℝ ↦ ((Complex.normSq (∑ i : Fin M, phi i z) : ℂ) * kern z).re) =
            fun z : ℝ × ℝ ↦ Complex.normSq (∑ i : Fin M, phi i z) *
              Real.exp (-b₁.re * z.1 ^ 2 - b₂.re * z.2 ^ 2) := by
          funext z; rw [hkern_real, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [← hrw]; exact hint_c.re
      rw [heq_f]
      change (∫ z : ℝ × ℝ, Complex.ofRealCLM (Complex.normSq (∑ i : Fin M, phi i z) *
          Real.exp (-b₁.re * z.1 ^ 2 - b₂.re * z.2 ^ 2))).re = _
      rw [ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_re]
      rfl
    rw [hre]
    exact integral_nonneg fun z ↦ mul_nonneg (Complex.normSq_nonneg _) (Real.exp_pos _).le
  rw [hsum_eq, Complex.re_ofReal_mul]
  exact mul_nonneg hs_nn hint_pos

/-- Matrix positive-semidefinite corollary of
`Papers.arxiv_2411_13531.glForcingKernel_quadForm_nonneg`. -/
theorem glForcingKernel_matrix_posSemidef (xbar : ℝ) {M : ℕ} (p : Fin M → ℝ × ℝ) :
    (Matrix.of fun i j : Fin M ↦ (glForcingKernel xbar (p i) (p j) : ℂ)).PosSemidef := by
  let K : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.of fun i j : Fin M ↦ (glForcingKernel xbar (p i) (p j) : ℂ)
  have hherm : K.IsHermitian := by
    ext i j
    simp only [K, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      Complex.conj_ofReal]
    congr 1; simp only [glForcingKernel_def]
    by_cases h1 : (p j).1 ∈ Set.Icc (-12 : ℝ) (-8) <;>
      by_cases h2 : (p i).1 ∈ Set.Icc (-12 : ℝ) (-8)
    · simp only [h1, h2, and_self, ↓reduceIte]; congr 1; ring
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hherm, fun c ↦ ?_⟩
  have hre : 0 ≤ (star c ⬝ᵥ (K *ᵥ c)).re := by
    have hq := glForcingKernel_quadForm_nonneg xbar p c
    have heq : (star c ⬝ᵥ (K *ᵥ c)).re =
        (∑ i : Fin M, ∑ j : Fin M,
          star (c i) * c j * (glForcingKernel xbar (p i) (p j) : ℂ)).re := by
      congr 1
      simp only [K, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]; exact hq
  have him : (star c ⬝ᵥ (K *ᵥ c)).im = 0 := by
    have hconj : star (star c ⬝ᵥ (K *ᵥ c)) = star c ⬝ᵥ (K *ᵥ c) := by
      simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hKji : star (K j i) = K i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hherm.eq i) j
      rw [hKji]; ring
    have him' := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him'
    linarith
  exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

/-- Normalized relative error at time step `j` across `Ntest` test trajectories. -/
noncomputable def glTestTimeError {Nω Nx Ntest : ℕ} [NeZero Nω] (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (qFom qRom : Fin Ntest → ZMod Nω → (Fin Nx → ℂ)) (i : Fin Ntest) (j : ZMod Nω) : ℝ :=
  Matrix.wNormSq W (qRom i j - qFom i j) /
    (((Nω : ℝ) * Ntest)⁻¹ * ∑ m : Fin Ntest, SpectralPod.stNormSq W (qFom m))

/-- Definitional formula for `Papers.arxiv_2411_13531.glTestTimeError`. -/
theorem glTestTimeError_def {Nω Nx Ntest : ℕ} [NeZero Nω] (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (qFom qRom : Fin Ntest → ZMod Nω → (Fin Nx → ℂ)) (i : Fin Ntest) (j : ZMod Nω) :
    glTestTimeError W qFom qRom i j =
      Matrix.wNormSq W (qRom i j - qFom i j) /
        (((Nω : ℝ) * Ntest)⁻¹ * ∑ m : Fin Ntest, SpectralPod.stNormSq W (qFom m)) := rfl

/-- Normalized time-averaged relative error for trajectory `i`. -/
noncomputable def glTestMeanError {Nω Nx Ntest : ℕ} [NeZero Nω] (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (qFom qRom : Fin Ntest → ZMod Nω → (Fin Nx → ℂ)) (i : Fin Ntest) : ℝ :=
  SpectralPod.stNormSq W (qRom i - qFom i) /
    ((Ntest : ℝ)⁻¹ * ∑ m : Fin Ntest, SpectralPod.stNormSq W (qFom m))

/-- Definitional formula for `Papers.arxiv_2411_13531.glTestMeanError`. -/
theorem glTestMeanError_def {Nω Nx Ntest : ℕ} [NeZero Nω] (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (qFom qRom : Fin Ntest → ZMod Nω → (Fin Nx → ℂ)) (i : Fin Ntest) :
    glTestMeanError W qFom qRom i =
      SpectralPod.stNormSq W (qRom i - qFom i) /
        ((Ntest : ℝ)⁻¹ * ∑ m : Fin Ntest, SpectralPod.stNormSq W (qFom m)) := rfl

/-- Exact time-average relation: $(N_\omega)^{-1} \sum_j e_j = e$. -/
theorem avg_glTestTimeError_eq_glTestMeanError {Nω Nx Ntest : ℕ} [NeZero Nω]
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (qFom qRom : Fin Ntest → ZMod Nω → (Fin Nx → ℂ))
    (i : Fin Ntest) :
    (Nω : ℝ)⁻¹ * ∑ j : ZMod Nω, glTestTimeError W qFom qRom i j =
      glTestMeanError W qFom qRom i := by
  let D : ℝ := ∑ m : Fin Ntest, SpectralPod.stNormSq W (qFom m)
  rw [glTestMeanError_def, SpectralPod.stNormSq_def]
  simp_rw [glTestTimeError_def, Pi.sub_apply]
  have hrew : (Nω : ℝ)⁻¹ * ∑ j : ZMod Nω, Matrix.wNormSq W (qRom i j - qFom i j) /
        (((Nω : ℝ) * Ntest)⁻¹ * D) =
      (∑ j : ZMod Nω, Matrix.wNormSq W (qRom i j - qFom i j)) *
        ((Nω : ℝ)⁻¹ / (((Nω : ℝ) * Ntest)⁻¹ * D)) := by
    rw [← Finset.sum_div, mul_div_assoc', mul_comm (Nω : ℝ)⁻¹]
    simp only [mul_div_assoc', D]
  have hcoeff : (Nω : ℝ)⁻¹ / (((Nω : ℝ) * Ntest)⁻¹ * D) = ((Ntest : ℝ)⁻¹ * D)⁻¹ := by
    have hNω : (Nω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Nω)
    by_cases hD : D = 0
    · simp [hD]
    · by_cases hNt : (Ntest : ℝ) = 0
      · simp [hNt]
      · field_simp [hNω, hD, hNt]
  rw [hrew, hcoeff, div_eq_mul_inv]

/-- **POD time-step lower bound**: for any space-only reduced trajectory
$q_{\mathrm{POD}, i}(j) = \Phi a_j$, `Papers.arxiv_2411_13531.glTestTimeError` is bounded below by
the orthogonal spatial POD projection error. -/
theorem glTestTimeError_pod_lower_bound {Nω Nx Ntest p : ℕ} [NeZero Nω]
    {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosSemidef) {Φ : Matrix (Fin Nx) (Fin p) ℂ}
    (hΦ : Matrix.IsWOrthonormal W Φ) (qFom : Fin Ntest → ZMod Nω → (Fin Nx → ℂ))
    (a : Fin Ntest → ZMod Nω → (Fin p → ℂ)) (i : Fin Ntest) (j : ZMod Nω) :
    glTestTimeError W qFom (fun m t ↦ spatialDecoder Φ (spatialEncoder W Φ (qFom m t))) i j ≤
      glTestTimeError W qFom (fun m t ↦ spatialDecoder Φ (a m t)) i j := by
  rw [glTestTimeError_def, glTestTimeError_def]
  have hden : 0 ≤ (((Nω : ℝ) * Ntest)⁻¹ * ∑ m : Fin Ntest, SpectralPod.stNormSq W (qFom m)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ SpectralPod.stNormSq_nonneg hW _)
  refine div_le_div_of_nonneg_right ?_ hden
  simp_rw [spatialDecoder_spatialEncoder_eq_wOrthProj, spatialDecoder_apply]
  have hsq := pow_le_pow_left₀ (Matrix.wNorm_nonneg _ _)
    (hΦ.wNorm_sub_wOrthProj_le hW (qFom i j) (a i j)) 2
  rwa [Matrix.wNorm_sq hW, Matrix.wNorm_sq hW, ← neg_sub (Matrix.wOrthProj W Φ *ᵥ qFom i j),
    Matrix.wNormSq_neg, ← neg_sub (Φ *ᵥ a i j), Matrix.wNormSq_neg] at hsq

/-- **SPOD projection lower bound**: for any space-time reduced trajectory decoded from
coefficients `a` in an SPOD basis `Ψ`, `Papers.arxiv_2411_13531.glTestMeanError` is bounded below
by the SPOD projection error (and over the training ensemble by the excluded tail energy). -/
theorem glTestMeanError_spod_lower_bound {Nω Nx Ntest : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosSemidef)
    {Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ}
    (hΨ : ∀ k : ZMod Nω, Matrix.IsWOrthonormal W (Ψ k))
    {Δt T : ℝ} (hΔt : 0 < Δt) (hT : T = (Nω : ℝ) * Δt)
    (qFom : Fin Ntest → ZMod Nω → (Fin Nx → ℂ))
    (a : Fin Ntest → ∀ k : ZMod Nω, Fin (r k) → ℂ) (i : Fin Ntest) :
    glTestMeanError W qFom
        (fun m ↦ spodDecoder r Ψ Δt T (spodEncoder r W Ψ (qFom m))) i ≤
      glTestMeanError W qFom (fun m ↦ spodDecoder r Ψ Δt T (a m)) i := by
  rw [glTestMeanError_def, glTestMeanError_def]
  have hden : 0 ≤ ((Ntest : ℝ)⁻¹ * ∑ m : Fin Ntest, SpectralPod.stNormSq W (qFom m)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ SpectralPod.stNormSq_nonneg hW _)
  refine div_le_div_of_nonneg_right ?_ hden
  rw [spod_spaceTime_error_parseval r W Ψ hΔt hT, spod_spaceTime_error_parseval r W Ψ hΔt hT]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  rw [spodEncoder_eq_spatialEncoder_dft, ← spatialDecoder_apply,
    spatialDecoder_spatialEncoder_eq_wOrthProj]
  have hsq := pow_le_pow_left₀ (Matrix.wNorm_nonneg _ _)
    ((hΨ k).wNorm_sub_wOrthProj_le hW (𝓕 (qFom i) k) (a i k)) 2
  rwa [Matrix.wNorm_sq hW, Matrix.wNorm_sq hW, ← neg_sub (Matrix.wOrthProj W (Ψ k) *ᵥ 𝓕 (qFom i) k),
    Matrix.wNormSq_neg, ← neg_sub (Ψ k *ᵥ a i k), Matrix.wNormSq_neg] at hsq

end StandardGinzburgLandau

/-! ### 3. Quadratic Burgers–GL System and Triadic Impact Matrix (§4.2) -/

section QuadraticBurgersGL

/-- Quadratic Burgers nonlinearity $n_{\mathrm{B}}(u)(x) = \kappa u(x) \partial_x u(x)$. -/
noncomputable def glBurgersQuad (κ : ℂ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  κ * u x * deriv u x

/-- Definitional formula for `Papers.arxiv_2411_13531.glBurgersQuad`. -/
theorem glBurgersQuad_def (κ : ℂ) (u : ℝ → ℂ) (x : ℝ) :
    glBurgersQuad κ u x = κ * u x * deriv u x := rfl

/-- Symmetric bilinear form $b_{\mathrm{B}}(u, v)(x) =
\frac{\kappa}{2} (u(x) \partial_x v(x) + v(x) \partial_x u(x))$ associated with
`Papers.arxiv_2411_13531.glBurgersQuad`. -/
noncomputable def glBurgersBilinear (κ : ℂ) (u v : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ * κ * (u x * deriv v x + v x * deriv u x)

/-- Exact recovery of `Papers.arxiv_2411_13531.glBurgersBilinear` via
`Papers.arxiv_2411_13531.bilinearPolarize` on differentiable
spatial states. -/
theorem glBurgersQuad_bilinearPolarize (κ : ℂ) {u v : ℝ → ℂ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    bilinearPolarize (glBurgersQuad κ) u v = glBurgersBilinear κ u v := by
  ext x
  have hderiv : deriv (fun y ↦ u y + v y) x = deriv u x + deriv v x :=
    deriv_add (hu x) (hv x)
  simp only [bilinearPolarize_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply,
    glBurgersQuad_def, glBurgersBilinear]
  change (2 : ℂ)⁻¹ * (κ * (u x + v x) * deriv (fun y ↦ u y + v y) x -
    κ * u x * deriv u x - κ * v x * deriv v x) = _
  rw [hderiv]; ring

/-- Space-time PDE solution predicate for the quadratic Burgers–Ginzburg–Landau equation:
$\partial_t q = L_{\mathrm{GL}}(q) + \kappa q \partial_x q + f$. -/
def IsBurgersGLSol (ν γ : ℂ) (μ₀ cμ μ₂ : ℝ) (κ : ℂ) (f q : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, HasDerivAt (fun s ↦ q x s)
    (glLinOp ν γ μ₀ cμ μ₂ (fun y ↦ q y t) x + glBurgersQuad κ (fun y ↦ q y t) x + f x t) t

/-- Definitional unfolding of `Papers.arxiv_2411_13531.IsBurgersGLSol`. -/
theorem isBurgersGLSol_def (ν γ : ℂ) (μ₀ cμ μ₂ : ℝ) (κ : ℂ) (f q : ℝ → ℝ → ℂ) :
    IsBurgersGLSol ν γ μ₀ cμ μ₂ κ f q ↔
      ∀ x t : ℝ, HasDerivAt (fun s ↦ q x s)
        (glLinOp ν γ μ₀ cμ μ₂ (fun y ↦ q y t) x + glBurgersQuad κ (fun y ↦ q y t) x + f x t) t :=
  Iff.rfl

/-- Triadic impact matrix on reduced SPOD interaction vectors
`nklmn k l m n : Fin (r k) → ℂ`:
$T_{kl} = \sum_{m=1}^{r_l} \sum_{n=1}^{r_{k-l}}
\|\boldsymbol{n}_{klmn}\|_2^2 \lambda_{lm} \lambda_{k-l,n}$. -/
noncomputable def triadicImpactMatrix {Nω : ℕ} (r : ZMod Nω → ℕ)
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (lam : ∀ l : ZMod Nω, Fin (r l) → ℝ) (k l : ZMod Nω) : ℝ :=
  ∑ m : Fin (r l), ∑ n : Fin (r (k - l)),
    Matrix.wNormSq (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ) (nklmn k l m n) * lam l m *
      lam (k - l) n

/-- Definitional formula for `Papers.arxiv_2411_13531.triadicImpactMatrix`. -/
theorem triadicImpactMatrix_def {Nω : ℕ} (r : ZMod Nω → ℕ)
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (lam : ∀ l : ZMod Nω, Fin (r l) → ℝ) (k l : ZMod Nω) :
    triadicImpactMatrix r nklmn lam k l =
      ∑ m : Fin (r l), ∑ n : Fin (r (k - l)),
        Matrix.wNormSq (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ) (nklmn k l m n) * lam l m *
          lam (k - l) n := rfl

/-- Spatial $W$-norm lift identity for `Papers.arxiv_2411_13531.triadicImpactMatrix`: when
`Ψ k` is $W$-orthonormal, the coordinate squared norm of each reduced vector `nklmn k l m n`
equals the spatial energy norm `Matrix.wNormSq W (Ψ k *ᵥ nklmn k l m n)`. -/
theorem triadicImpactMatrix_eq_spatial_wNormSq {Nω Nx : ℕ} (r : ZMod Nω → ℕ)
    {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    {Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ} (k l : ZMod Nω)
    (hΨk : Matrix.IsWOrthonormal W (Ψ k))
    (nklmn : ∀ k' l' : ZMod Nω, Fin (r l') → Fin (r (k' - l')) → (Fin (r k') → ℂ))
    (lam : ∀ l' : ZMod Nω, Fin (r l') → ℝ) :
    triadicImpactMatrix r nklmn lam k l =
      ∑ m : Fin (r l), ∑ n : Fin (r (k - l)),
        Matrix.wNormSq W (Ψ k *ᵥ nklmn k l m n) * lam l m * lam (k - l) n := by
  rw [triadicImpactMatrix_def]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [wNormSq_mulVec_of_isWOrthonormal hΨk]

/-- Nonnegativity of `Papers.arxiv_2411_13531.triadicImpactMatrix` when SPOD energies are
nonnegative. -/
theorem triadicImpactMatrix_nonneg {Nω : ℕ} (r : ZMod Nω → ℕ)
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (lam : ∀ l : ZMod Nω, Fin (r l) → ℝ) (hlam : ∀ l m, 0 ≤ lam l m) (k l : ZMod Nω) :
    0 ≤ triadicImpactMatrix r nklmn lam k l := by
  rw [triadicImpactMatrix_def]
  refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦ ?_
  exact mul_nonneg
    (mul_nonneg (Matrix.wNormSq_nonneg Matrix.PosSemidef.one _) (hlam l m)) (hlam (k - l) n)

/-- Inclusive (`≥ ε`) triadic retention set (counterpart to strict `> ε` in
`Papers.arxiv_2411_13531.triadicInclusionSet`). -/
noncomputable def triadicInclusionSetGE {Nω : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (lam : ∀ l : ZMod Nω, Fin (r l) → ℝ) (ε : ℝ) (k : ZMod Nω) :
    Finset ((l : ZMod Nω) × Fin (r l) × Fin (r (k - l))) := by
  classical
  exact Finset.univ.filter fun t ↦
    ε ≤ Matrix.wNormSq (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ) (nklmn k t.1 t.2.1 t.2.2) *
      lam t.1 t.2.1 * lam (k - t.1) t.2.2

/-- Membership characterization for `Papers.arxiv_2411_13531.triadicInclusionSetGE`. -/
@[simp]
theorem mem_triadicInclusionSetGE_iff {Nω : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (lam : ∀ l : ZMod Nω, Fin (r l) → ℝ) (ε : ℝ) (k : ZMod Nω)
    (t : (l : ZMod Nω) × Fin (r l) × Fin (r (k - l))) :
    t ∈ triadicInclusionSetGE r nklmn lam ε k ↔
      ε ≤ Matrix.wNormSq (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ) (nklmn k t.1 t.2.1 t.2.2) *
        lam t.1 t.2.1 * lam (k - t.1) t.2.2 := by
  classical
  simp [triadicInclusionSetGE]

/-- Antitonicity of retained triadic interaction counts under threshold $\varepsilon$:
increasing $\varepsilon$ reduces or preserves the number of retained interactions. -/
theorem triadicInclusionCount_anti {Nω : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (lam : ∀ l : ZMod Nω, Fin (r l) → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (k : ZMod Nω) :
    (triadicInclusionSet r nklmn lam ε₂ k).card ≤
      (triadicInclusionSet r nklmn lam ε₁ k).card :=
  Finset.card_le_card (triadicInclusionSet_mono r nklmn lam hε k)

/-- Threshold boundary witness: when a triadic term attains exact energy
$\|\boldsymbol{n}_{klmn}\|_2^2 \lambda_{lm} \lambda_{k-l,n} = \epsilon$,
`Papers.arxiv_2411_13531.triadicInclusionSetGE` retains it whereas strict
`Papers.arxiv_2411_13531.triadicInclusionSet` discards it. -/
theorem triadicInclusion_ge_vs_gt_witness :
    (Sigma.mk (0 : ZMod 2) ((0 : Fin 1), (0 : Fin 1)) :
        (_l : ZMod 2) × Fin 1 × Fin 1) ∈
        triadicInclusionSetGE (fun _ : ZMod 2 ↦ 1)
          (fun _ _ _ _ ↦ (![2] : Fin 1 → ℂ)) (fun _ _ ↦ 1) 4 0 ∧
      (Sigma.mk (0 : ZMod 2) ((0 : Fin 1), (0 : Fin 1)) :
        (_l : ZMod 2) × Fin 1 × Fin 1) ∉
        triadicInclusionSet (fun _ : ZMod 2 ↦ 1)
          (fun _ _ _ _ ↦ (![2] : Fin 1 → ℂ)) (fun _ _ ↦ 1) 4 0 := by
  have hwn : Matrix.wNormSq (1 : Matrix (Fin 1) (Fin 1) ℂ) ![2] = 4 := by
    rw [Matrix.wNormSq_one, Fin.sum_univ_one]; norm_num
  rw [mem_triadicInclusionSetGE_iff, mem_triadicInclusionSet_iff]
  rw [hwn]
  norm_num

end QuadraticBurgersGL

/-! ### 4. Joint Finite Witness Combining Scaling, Standard GL, and Burgers–GL -/

section Witnesses

/-- **Nontrivial joint complexity, standard GL, and Burgers–GL witness**: exhibits (1) quadratic
DEIM cost domination, (2) a smooth nonzero time-harmonic PDE solution to both
`Papers.arxiv_2411_13531.IsStandardGLSol` (with exact `glCubicOp` dissipation) and
`Papers.arxiv_2411_13531.IsBurgersGLSol` under non-zero forcing, (3) non-degenerate
`Papers.arxiv_2411_13531.glForcingKernel` PSD covariance on $x \in [-12, -8]$, and (4) strict
positivity of `Papers.arxiv_2411_13531.triadicImpactMatrix` evaluated directly on
`Papers.arxiv_2411_13531.triadicVecN` with variable frequency rank `r = ![2, 1]` on
`W = diag(1, 4)`. -/
theorem ginzburgLandau_joint_witness :
    let u : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (Complex.I * t) * (x : ℂ)
    let fStd : ℝ → ℝ → ℂ := fun x t ↦
      Complex.I * Complex.exp (Complex.I * t) * x -
        glLinOp (2 + 0.4 * Complex.I) (1 - Complex.I) 0.229 0.2 (-0.01) (fun y ↦ u y t) x -
        glCubicOp 1 (u x t)
    let fBur : ℝ → ℝ → ℂ := fun x t ↦
      Complex.I * Complex.exp (Complex.I * t) * x -
        glLinOp (2 + 0.4 * Complex.I) (1 - Complex.I) 0.229 0.2 (-0.01) (fun y ↦ u y t) x -
        glBurgersQuad 5 (fun y ↦ u y t) x
    let rVar : ZMod 2 → ℕ := fun k ↦ if k = 0 then 2 else 1
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
    let Ψ : ∀ k : ZMod 2, Matrix (Fin 2) (Fin (rVar k)) ℂ := fun k ↦
      Matrix.of fun i (m : Fin (rVar k)) ↦ if i.val = m.val then if i = 0 then 1 else 1 / 2 else 0
    let bf : (Fin 2 → ℂ) → (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun x y ↦ coupledQuadrBilinearFin2 x y
    let nklmn := fun k l m n ↦
      triadicVecN rVar W k l (Ψ k) (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)
        bf (Ψ l) (Ψ (k - l)) m n
    IsStandardGLSol (2 + 0.4 * Complex.I) (1 - Complex.I) 0.229 0.2 (-0.01) 1 fStd u ∧
      IsBurgersGLSol (2 + 0.4 * Complex.I) (1 - Complex.I) 0.229 0.2 (-0.01) 5 fBur u ∧
      (0 < glForcingKernel (-10) (-10, 0) (-10, 0)) ∧
      (Matrix.of fun i j : Fin 2 ↦
        (glForcingKernel (-10) (![(-10, 0), (-9, 1)] i) (![(-10, 0), (-9, 1)] j) : ℂ)).PosSemidef ∧
      (0 < triadicImpactMatrix rVar nklmn (fun _ _ ↦ 2) 0 0) ∧
      (∀ Nω r : ℕ, 1 ≤ Nω → Real.log Nω ≤ r →
        deimIterCost Nω r r r ≤ 4 * ((Nω : ℝ) * (r : ℝ) ^ 2)) := by
  extract_lets u fStd fBur rVar W Ψ bf nklmn
  have hu_deriv (x t : ℝ) :
      HasDerivAt (fun s ↦ u x s) (Complex.I * Complex.exp (Complex.I * t) * x) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * s))
        (Complex.exp (Complex.I * t) * Complex.I) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) (Complex.I * 1) t :=
        HasDerivAt.const_mul Complex.I (Complex.ofRealCLM.hasDerivAt)
      simpa only [mul_one] using hlin.cexp
    simpa only [u, mul_comm, mul_assoc] using hexp.mul_const (x : ℂ)
  have hStd : IsStandardGLSol (2 + 0.4 * Complex.I) (1 - Complex.I) 0.229 0.2 (-0.01) 1 fStd u := by
    intro x t
    have h := hu_deriv x t
    have heq : glLinOp (2 + 0.4 * Complex.I) (1 - Complex.I) 0.229 0.2 (-0.01)
        (fun y ↦ u y t) x + glCubicOp 1 (u x t) + fStd x t =
        Complex.I * Complex.exp (Complex.I * t) * x := by
      dsimp only [fStd]; ring
    rwa [heq]
  have hBur : IsBurgersGLSol (2 + 0.4 * Complex.I) (1 - Complex.I) 0.229 0.2 (-0.01) 5 fBur u := by
    intro x t
    have h := hu_deriv x t
    have heq : glLinOp (2 + 0.4 * Complex.I) (1 - Complex.I) 0.229 0.2 (-0.01)
        (fun y ↦ u y t) x + glBurgersQuad 5 (fun y ↦ u y t) x + fBur x t =
        Complex.I * Complex.exp (Complex.I * t) * x := by
      dsimp only [fBur]; ring
    rwa [heq]
  have hKpos : 0 < glForcingKernel (-10) (-10, 0) (-10, 0) := by
    have hin : (-10 : ℝ) ∈ Set.Icc (-12 : ℝ) (-8) := by norm_num
    rw [glForcingKernel_def]
    simp only [hin, and_self, ↓reduceIte]
    exact Real.exp_pos _
  have hKpsd := glForcingKernel_matrix_posSemidef (-10) (![(-10, 0), (-9, 1)])
  have hTpos : 0 < triadicImpactMatrix rVar nklmn (fun _ _ ↦ 2) 0 0 := by
    let m0 : Fin (rVar 0) := ⟨0, by simp [rVar]⟩
    let i1 : Fin (rVar 0) := ⟨1, by simp [rVar]⟩
    have hPinv : Matrix.wPinv W (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [Matrix.wPinv_def]
      simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      exact Matrix.nonsing_inv_mul W (by simp [W, Matrix.det_diagonal])
    have hn1 : nklmn 0 0 m0 m0 i1 = 2 := by
      rw [show nklmn 0 0 m0 m0 =
          triadicVecN rVar W 0 0 (Ψ 0) 1 1 bf (Ψ 0) (Ψ 0) m0 m0 from rfl,
        triadicVecN_def, hPinv, Matrix.mul_one, Matrix.mul_one]
      simp [bf, Ψ, W, m0, i1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat]
      norm_num
    have hterm_pos : 0 < Matrix.wNormSq (1 : Matrix (Fin (rVar 0)) (Fin (rVar 0)) ℂ)
        (nklmn 0 0 m0 m0) * 2 * 2 := by
      rw [Matrix.wNormSq_one]
      have hval : ‖nklmn 0 0 m0 m0 i1‖ ^ 2 = 4 := by rw [hn1]; norm_num
      have hsum_ge : 4 ≤ ∑ idx : Fin (rVar 0), ‖nklmn 0 0 m0 m0 idx‖ ^ 2 := by
        rw [← hval]
        exact Finset.single_le_sum (f := fun idx : Fin (rVar 0) ↦ ‖nklmn 0 0 m0 m0 idx‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i1)
      linarith
    rw [triadicImpactMatrix_def]
    have hnn_term (m : Fin (rVar 0)) (n : Fin (rVar (0 - 0))) :
        0 ≤ Matrix.wNormSq (1 : Matrix (Fin (rVar 0)) (Fin (rVar 0)) ℂ) (nklmn 0 0 m n) * 2 * 2 :=
      mul_nonneg
        (mul_nonneg (Matrix.wNormSq_nonneg Matrix.PosSemidef.one _) (by norm_num)) (by norm_num)
    have hinner : Matrix.wNormSq (1 : Matrix (Fin (rVar 0)) (Fin (rVar 0)) ℂ)
        (nklmn 0 0 m0 m0) * 2 * 2 ≤
        ∑ n : Fin (rVar (0 - 0)),
          Matrix.wNormSq (1 : Matrix (Fin (rVar 0)) (Fin (rVar 0)) ℂ) (nklmn 0 0 m0 n) * 2 * 2 :=
      Finset.single_le_sum
        (f := fun n : Fin (rVar (0 - 0)) ↦
          Matrix.wNormSq (1 : Matrix (Fin (rVar 0)) (Fin (rVar 0)) ℂ) (nklmn 0 0 m0 n) * 2 * 2)
        (fun n _ ↦ hnn_term m0 n) (Finset.mem_univ m0)
    have houter : ∑ n : Fin (rVar (0 - 0)),
          Matrix.wNormSq (1 : Matrix (Fin (rVar 0)) (Fin (rVar 0)) ℂ) (nklmn 0 0 m0 n) * 2 * 2 ≤
        ∑ m : Fin (rVar 0), ∑ n : Fin (rVar (0 - 0)),
          Matrix.wNormSq (1 : Matrix (Fin (rVar 0)) (Fin (rVar 0)) ℂ) (nklmn 0 0 m n) * 2 * 2 :=
      Finset.single_le_sum
        (f := fun m : Fin (rVar 0) ↦ ∑ n : Fin (rVar (0 - 0)),
          Matrix.wNormSq (1 : Matrix (Fin (rVar 0)) (Fin (rVar 0)) ℂ) (nklmn 0 0 m n) * 2 * 2)
        (fun m _ ↦ Finset.sum_nonneg fun n _ ↦ hnn_term m n) (Finset.mem_univ m0)
    linarith
  have hScale : ∀ Nω r : ℕ, 1 ≤ Nω → Real.log Nω ≤ r →
      deimIterCost Nω r r r ≤ 4 * ((Nω : ℝ) * (r : ℝ) ^ 2) := by
    intro Nω r h1 hlog
    have hq := deimIterCost_le_quadratic (Nω := Nω) (p1 := r) (p2 := r) (r := r) (C := 1)
      zero_le_one h1 (by simp) (by simp) (by simpa using hlog)
    linarith
  exact ⟨hStd, hBur, hKpos, hKpsd, hTpos, hScale⟩

end Witnesses

end Papers.arxiv_2411_13531

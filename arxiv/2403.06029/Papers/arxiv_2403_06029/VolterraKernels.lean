module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Lihong Feng, Peter Benner,
   "Estimates of the Kolmogorov n-width for nonlinear transformations with application to
   distributed-parameter control systems", arXiv:2403.06029 (v1),
   https://arxiv.org/abs/2403.06029, DOI: https://doi.org/10.1109/LCSYS.2024.3418314. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Duhamel
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Volterra Series Kernels, Simplex Bounds, Convergence, and Duhamel Representation

Formalization of the Volterra series expansion for abstract bilinear control systems
$\dot{x}(t) = (A + u(t) B) x(t)$, $x(0) = x_0$ on a Banach/Hilbert space $H$, covering
Section `\ref{sec_bilinear}` (equations `\eqref{bilinear_cs}`, `\eqref{Volterra}`,
`\eqref{kernels}`, `\eqref{kernel_est}`, `\eqref{int_est}`, and the $L^2$-simplex term bounds)
of Alexander Zuyev, Lihong Feng, and Peter Benner (`arXiv:2403.06029v1`).

## Main declarations

* `Papers.«arxiv-2403.06029».volterraKernel`: $k$-fold Volterra kernel $w_k(t, \sigma_0, \dots,
  \sigma_{k-1}) = e^{(t-\sigma_{k-1})A} B \cdots B e^{\sigma_0 A} x_0$, with `volterraKernel_one`,
  `volterraKernel_congr`, `volterraKernel_add_right`, `volterraKernel_smul_right`,
  `continuous_volterraKernel`, `continuousOn_volterraKernel_simplex`, and `norm_volterraKernel_le`.
* `Papers.«arxiv-2403.06029».simplexIntegral`, `Papers.«arxiv-2403.06029».volterraTerm`: nested
  iterated interval integral and $k$-th Volterra series term $V_k(t; u)$, with
  `volterraTerm_def`, `volterraTerm_one`, `volterraTerm_succ_of_integrableOn`,
  `volterraTerm_succ`, `continuousOn_volterraTerm_of_integrableOn`, `continuousOn_volterraTerm`,
  `volterraTerm_congr_ae`, `volterraTerm_one_add`, and `volterraTerm_one_smul`.
* `Papers.«arxiv-2403.06029».integral_abs_le_sqrt_mul_eLpNorm`,
  `Papers.«arxiv-2403.06029».integral_abs_le_sqrt_mul_eLpNorm_top`: Cauchy–Schwarz $L^1$–$L^2$
  control bounds.
* `Papers.«arxiv-2403.06029».simplexIntegral_prod_eq_of_intervalIntegrable`,
  `Papers.«arxiv-2403.06029».simplexIntegral_abs_eq`,
  `Papers.«arxiv-2403.06029».simplexIntegral_abs_le_div_factorial`,
  `Papers.«arxiv-2403.06029».simplexIntegral_abs_le`: exact $1/k!$ simplex integral identity and
  $L^2$ simplex estimates.
* `Papers.«arxiv-2403.06029».norm_volterraTerm_le_integral_abs`,
  `Papers.«arxiv-2403.06029».norm_volterraTerm_le_Ioo`,
  `Papers.«arxiv-2403.06029».norm_volterraTerm_le`,
  `Papers.«arxiv-2403.06029».norm_volterraTerm_le_pow`: quantitative Volterra term estimates.
* `Papers.«arxiv-2403.06029».volterraTrajectory`: Volterra series trajectory
  $\sum_{k=0}^\infty V_k(t; u)$, with `volterraTrajectory_def`,
  `summable_norm_volterraTerm`, `summable_volterraTerm`,
  `volterraTrajectory_eq_realOperator_add_tsum`, `volterraTrajectory_congr_ae`,
  `continuousOn_volterraTrajectory`, `volterraTrajectory_eq_duhamel`,
  `eqOn_of_eq_duhamel`, `eqOn_volterraTrajectory_of_eq_duhamel`, and
  `isInhomogeneousMildSolution_volterraTrajectory`.

## Source correspondence

* `Kolmogorov-width-preprint_1_.tex` (`arXiv:2403.06029v1`,
  Section `\label{sec_bilinear}`):
  - `\label{kernels}` (lines 334–339): `volterraKernel`, `volterraKernel_one`,
    `volterraKernel_congr`, `volterraKernel_add_right`, `volterraKernel_smul_right`,
    `continuous_volterraKernel`, `continuousOn_volterraKernel_simplex`.
  - `\label{Volterra}` (lines 324–333): `simplexIntegral`, `volterraTerm`, `volterraTerm_def`,
    `volterraTerm_one`, `volterraTerm_succ_of_integrableOn`, `volterraTerm_succ`,
    `continuousOn_volterraTerm_of_integrableOn`, `continuousOn_volterraTerm`,
    `volterraTerm_congr_ae`, `volterraTerm_one_add`, `volterraTerm_one_smul`,
    `volterraTrajectory`, `volterraTrajectory_def`,
    `volterraTrajectory_eq_realOperator_add_tsum`, `volterraTrajectory_congr_ae`.
  - `\label{kernel_est}` (lines 405–408): `norm_volterraKernel_le`.
  - `\label{int_est}` (lines 409–419): `integral_abs_le_sqrt_mul_eLpNorm`,
    `integral_abs_le_sqrt_mul_eLpNorm_top`, `simplexIntegral_prod_eq_of_intervalIntegrable`,
    `simplexIntegral_abs_eq`, `simplexIntegral_abs_le_div_factorial`, `simplexIntegral_abs_le`.
  - Term bounds, unconditional convergence, continuity, and Duhamel mild formulation
    (lines 313–327, 420–424): `norm_volterraTerm_le_integral_abs`, `norm_volterraTerm_le_Ioo`,
    `norm_volterraTerm_le`, `norm_volterraTerm_le_pow`, `summable_norm_volterraTerm`,
    `summable_volterraTerm`, `continuousOn_volterraTrajectory`, `volterraTrajectory_eq_duhamel`,
    `eqOn_of_eq_duhamel`, `eqOn_volterraTrajectory_of_eq_duhamel`,
    `isInhomogeneousMildSolution_volterraTrajectory`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_06029

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Nat Topology

section KernelsAndTerms

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The `k`-th Volterra kernel $w_k(t, \sigma_0, \dots, \sigma_{k-1}) =
e^{(t - \sigma_{k-1}) A} B \cdots B e^{\sigma_0 A} x_0$ for a strongly continuous semigroup
`S` and bounded linear operator `B`, with base case `w₀ = S.realOperator t x₀`. -/
def volterraKernel (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H)
    (x₀ : H) : ℕ → ℝ → (ℕ → ℝ) → H
  | 0, t, _ => S.realOperator t x₀
  | k + 1, t, σ => S.realOperator (t - σ k) (B (volterraKernel S B x₀ k (σ k) σ))

@[simp]
theorem volterraKernel_zero (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H)
    (x₀ : H) (t : ℝ) (σ : ℕ → ℝ) :
    volterraKernel S B x₀ 0 t σ = S.realOperator t x₀ := rfl

/-- Explicit formula for the first-order Volterra kernel. -/
theorem volterraKernel_one (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H)
    (x₀ : H) (t : ℝ) (σ : ℕ → ℝ) :
    volterraKernel S B x₀ 1 t σ = S.realOperator (t - σ 0) (B (S.realOperator (σ 0) x₀)) := rfl

@[simp]
theorem volterraKernel_succ (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H)
    (x₀ : H) (k : ℕ) (t : ℝ) (σ : ℕ → ℝ) :
    volterraKernel S B x₀ (k + 1) t σ =
      S.realOperator (t - σ k) (B (volterraKernel S B x₀ k (σ k) σ)) := rfl

/-- The `k`-th Volterra kernel depends only on the first `k` time coordinates
`σ 0, ..., σ (k - 1)`. -/
theorem volterraKernel_congr (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H)
    (x₀ : H) {k : ℕ} (t : ℝ) {σ τ : ℕ → ℝ} (hστ : ∀ i < k, σ i = τ i) :
    volterraKernel S B x₀ k t σ = volterraKernel S B x₀ k t τ := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [volterraKernel_succ]
    rw [hστ k (Nat.lt_succ_self k), ih (τ k) fun i hi ↦ hστ i (Nat.lt_succ_of_lt hi)]

@[simp]
theorem volterraKernel_zero_right (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (k : ℕ) (t : ℝ) (σ : ℕ → ℝ) :
    volterraKernel S B 0 k t σ = 0 := by
  induction k generalizing t with
  | zero => simp
  | succ k ih => simp [ih]

/-- Additivity of the `k`-th Volterra kernel in the initial state. -/
theorem volterraKernel_add_right (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (x₀ y₀ : H) (k : ℕ) (t : ℝ) (σ : ℕ → ℝ) :
    volterraKernel S B (x₀ + y₀) k t σ =
      volterraKernel S B x₀ k t σ + volterraKernel S B y₀ k t σ := by
  induction k generalizing t with
  | zero => simp
  | succ k ih => simp [ih]

/-- Real scalar homogeneity of the `k`-th Volterra kernel in the initial state. -/
theorem volterraKernel_smul_right (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (c : ℝ) (x₀ : H) (k : ℕ) (t : ℝ) (σ : ℕ → ℝ) :
    volterraKernel S B (c • x₀) k t σ = c • volterraKernel S B x₀ k t σ := by
  induction k generalizing t with
  | zero => simp
  | succ k ih => simp [ih]

/-- Growth-bound estimate for the `k`-th Volterra kernel on the time simplex
$0 \le \sigma_0 \le \cdots \le \sigma_{k-1} \le t$. -/
theorem norm_volterraKernel_le {S : TauCeti.Semigroups.StronglyContinuousSemigroup H}
    {B : H →L[ℝ] H} {ω M : ℝ} (hb : S.HasGrowthBound ω M) (x₀ : H)
    {k : ℕ} {t : ℝ} (ht : 0 ≤ t) {σ : ℕ → ℝ} (hσ0 : 0 < k → 0 ≤ σ 0)
    (hmono : ∀ i, i + 1 < k → σ i ≤ σ (i + 1)) (hσt : 0 < k → σ (k - 1) ≤ t) :
    ‖volterraKernel S B x₀ k t σ‖ ≤ ‖B‖ ^ k * M ^ (k + 1) * ‖x₀‖ * Real.exp (ω * t) := by
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  induction k generalizing t with
  | zero =>
    rw [volterraKernel_zero, pow_zero, one_mul, pow_one]
    exact (((S.realOperator t).le_opNorm x₀).trans
      (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg x₀))).trans_eq (by ring)
  | succ k ih =>
    have hσ_nonneg : ∀ j ≤ k, 0 ≤ σ j := by
      intro j hj
      induction j with
      | zero => exact hσ0 (Nat.zero_lt_succ k)
      | succ j ihj =>
        exact (ihj (Nat.le_of_succ_le hj)).trans (hmono j (Nat.lt_succ_iff.mpr hj))
    have hσk_nonneg : 0 ≤ σ k := hσ_nonneg k le_rfl
    have hσk_le_t : σ k ≤ t := by simpa using hσt (Nat.zero_lt_succ k)
    have hih : ‖volterraKernel S B x₀ k (σ k) σ‖ ≤
        ‖B‖ ^ k * M ^ (k + 1) * ‖x₀‖ * Real.exp (ω * σ k) := by
      refine ih hσk_nonneg (fun hk ↦ hσ0 (Nat.lt_trans hk (Nat.lt_succ_self k)))
        (fun i hi ↦ hmono i (Nat.lt_succ_of_lt hi)) fun hk ↦ ?_
      have hk1 : (k - 1) + 1 < k + 1 := by omega
      have hsub : k - 1 + 1 = k := by omega
      simpa [hsub] using hmono (k - 1) hk1
    calc ‖volterraKernel S B x₀ (k + 1) t σ‖
        = ‖S.realOperator (t - σ k) (B (volterraKernel S B x₀ k (σ k) σ))‖ := rfl
      _ ≤ ‖S.realOperator (t - σ k)‖ * ‖B (volterraKernel S B x₀ k (σ k) σ)‖ :=
          (S.realOperator (t - σ k)).le_opNorm _
      _ ≤ (M * Real.exp (ω * (t - σ k))) * (‖B‖ * ‖volterraKernel S B x₀ k (σ k) σ‖) := by
          refine mul_le_mul (hb.bound (t - σ k) (sub_nonneg.mpr hσk_le_t))
            (B.le_opNorm _) (norm_nonneg _) (by positivity)
      _ ≤ (M * Real.exp (ω * (t - σ k))) *
            (‖B‖ * (‖B‖ ^ k * M ^ (k + 1) * ‖x₀‖ * Real.exp (ω * σ k))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hih (norm_nonneg B)) (by positivity)
      _ = ‖B‖ ^ (k + 1) * M ^ (k + 1 + 1) * ‖x₀‖ *
            (Real.exp (ω * (t - σ k)) * Real.exp (ω * σ k)) := by
          rw [pow_succ', pow_succ']; ring
      _ = ‖B‖ ^ (k + 1) * M ^ (k + 1 + 1) * ‖x₀‖ * Real.exp (ω * t) := by
          rw [← Real.exp_add, show ω * (t - σ k) + ω * σ k = ω * t by ring]

section CompleteKernel

variable [CompleteSpace H]

/-- Joint continuity of the `k`-th Volterra kernel in `(t, σ) ∈ ℝ × (ℕ → ℝ)`. -/
theorem continuous_volterraKernel (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (x₀ : H) (k : ℕ) :
    Continuous (fun p : ℝ × (ℕ → ℝ) ↦ volterraKernel S B x₀ k p.1 p.2) := by
  induction k with
  | zero =>
    exact (S.continuous_realOperator_apply x₀).comp continuous_fst
  | succ k ih =>
    have htime : Continuous (fun p : ℝ × (ℕ → ℝ) ↦ p.1 - p.2 k) :=
      continuous_fst.sub ((continuous_apply k).comp continuous_snd)
    have hproj : Continuous (fun p : ℝ × (ℕ → ℝ) ↦ (p.2 k, p.2)) :=
      Continuous.prodMk ((continuous_apply k).comp continuous_snd) continuous_snd
    have hkern_k : Continuous (fun p : ℝ × (ℕ → ℝ) ↦
        volterraKernel S B x₀ k (p.2 k) p.2) :=
      ih.comp hproj
    have harg : Continuous (fun p : ℝ × (ℕ → ℝ) ↦
        B (volterraKernel S B x₀ k (p.2 k) p.2)) :=
      B.continuous.comp hkern_k
    rw [← continuousOn_univ]
    exact S.continuousOn_realOperator_apply htime.continuousOn harg.continuousOn

/-- Continuity of the `k`-th Volterra kernel on the ordered time simplex
$0 \le \sigma_0 \le \cdots \le \sigma_{k-1} \le t$. -/
theorem continuousOn_volterraKernel_simplex (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (x₀ : H) (k : ℕ) :
    ContinuousOn (fun p : ℝ × (ℕ → ℝ) ↦ volterraKernel S B x₀ k p.1 p.2)
      {p : ℝ × (ℕ → ℝ) | 0 ≤ p.1 ∧ (∀ i < k, 0 ≤ p.2 i) ∧
        (∀ i, i + 1 < k → p.2 i ≤ p.2 (i + 1)) ∧ (∀ i < k, p.2 i ≤ p.1)} :=
  (continuous_volterraKernel S B x₀ k).continuousOn

end CompleteKernel

/-- Nested `k`-fold simplex interval integral over $0 \le \sigma_0 \le \cdots \le \sigma_{k-1}
\le t$. -/
def simplexIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℕ → ℝ → ((ℕ → ℝ) → E) → E
  | 0, _, g => g (fun _ ↦ 0)
  | k + 1, t, g =>
      ∫ s in (0 : ℝ)..t, simplexIntegral k s (fun σ ↦ g (Function.update σ k s))

@[simp]
theorem simplexIntegral_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (g : (ℕ → ℝ) → E) :
    simplexIntegral 0 t g = g (fun _ ↦ 0) := rfl

@[simp]
theorem simplexIntegral_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (t : ℝ) (g : (ℕ → ℝ) → E) :
    simplexIntegral (k + 1) t g =
      ∫ s in (0 : ℝ)..t, simplexIntegral k s (fun σ ↦ g (Function.update σ k s)) := rfl

/-- Evaluation of a positive-order simplex integral on the degenerate interval `[0, 0]`. -/
theorem simplexIntegral_apply_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (g : (ℕ → ℝ) → E) :
    simplexIntegral (k + 1) 0 g = 0 := by
  simp [intervalIntegral.integral_same]

@[simp]
theorem simplexIntegral_const_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (t : ℝ) :
    simplexIntegral k t (fun _ ↦ (0 : E)) = 0 := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simp [ih]

/-- The `k`-th Volterra series term $V_k(t; u)$ (with $V_0(t; u) = S(t) x_0$). -/
def volterraTerm (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H)
    (x₀ : H) (u : ℝ → ℝ) (k : ℕ) (t : ℝ) : H :=
  simplexIntegral k t fun σ ↦ (∏ i ∈ Finset.range k, u (σ i)) • volterraKernel S B x₀ k t σ

/-- Equational unfolding of `volterraTerm`. -/
theorem volterraTerm_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H)
    (x₀ : H) (u : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    volterraTerm S B x₀ u k t =
      simplexIntegral k t fun σ ↦
        (∏ i ∈ Finset.range k, u (σ i)) • volterraKernel S B x₀ k t σ := rfl

@[simp]
theorem volterraTerm_zero (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H)
    (x₀ : H) (u : ℝ → ℝ) (t : ℝ) :
    volterraTerm S B x₀ u 0 t = S.realOperator t x₀ := by
  simp [volterraTerm]

@[simp]
theorem volterraTerm_succ_zero
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H)
    (x₀ : H) (u : ℝ → ℝ) (k : ℕ) :
    volterraTerm S B x₀ u (k + 1) 0 = 0 := by
  simp [volterraTerm]

@[simp]
theorem volterraTerm_zero_right (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (u : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    volterraTerm S B 0 u k t = 0 := by
  simp [volterraTerm]

/-- Explicit interval-integral representation of the first-order Volterra term $V_1(t; u)$. -/
theorem volterraTerm_one (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H)
    (x₀ : H) (u : ℝ → ℝ) (t : ℝ) :
    volterraTerm S B x₀ u 1 t =
      ∫ s in (0 : ℝ)..t, u s • S.realOperator (t - s) (B (S.realOperator s x₀)) := by
  simp [volterraTerm]

private lemma prod_range_update {u : ℝ → ℝ} {k : ℕ} (σ : ℕ → ℝ) (s : ℝ) :
    (∏ i ∈ Finset.range (k + 1), u (Function.update σ k s i)) =
      u s * ∏ i ∈ Finset.range k, u (σ i) := by
  rw [Finset.prod_range_succ, Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.mem_range.mp hi).ne]

private lemma volterraKernel_succ_update (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (x₀ : H) (k : ℕ) (t s : ℝ) (σ : ℕ → ℝ) :
    volterraKernel S B x₀ (k + 1) t (Function.update σ k s) =
      S.realOperator (t - s) (B (volterraKernel S B x₀ k s σ)) := by
  rw [volterraKernel_succ, Function.update_self]
  congr 2
  refine volterraKernel_congr S B x₀ s fun i hi ↦ ?_
  rw [Function.update_of_ne hi.ne]

private lemma intervalIntegrable_abs_Ioo {T t : ℝ} {u : ℝ → ℝ}
    (hu : IntegrableOn u (Ioo 0 T) volume) (ht : 0 ≤ t) (htT : t ≤ T) :
    IntervalIntegrable (fun s ↦ |u s|) volume 0 t :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr
    (hu.mono_set (Ioo_subset_Ioo_right htT))).abs

private lemma continuousOn_duhamel_bilinear [CompleteSpace H]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H)
    {T : ℝ} {u : ℝ → ℝ} (hu : IntegrableOn u (Ioo 0 T) volume)
    {v : ℝ → H} (hv : ContinuousOn v (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, u s • S.realOperator (t - s) (B (v s)))
      (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty_of_lt hT]
  let Φ : ℝ × ℝ → H := fun p ↦ S.realOperator (p.1 - p.2) (B (v p.2))
  have hΦ_cont : ContinuousOn Φ (Icc 0 T ×ˢ Icc 0 T) :=
    S.continuousOn_realOperator_apply (continuous_fst.sub continuous_snd).continuousOn
      (B.continuous.comp_continuousOn (hv.comp continuous_snd.continuousOn fun _ hp ↦ hp.2))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hΦ_cont
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΦ_bound : ∀ p ∈ Icc 0 T ×ˢ Icc 0 T, ‖Φ p‖ ≤ M := fun p hp ↦
    (hM₀ p hp).trans (le_max_left _ _)
  have hΦ_uc : UniformContinuousOn Φ (Icc 0 T ×ˢ Icc 0 T) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hΦ_cont
  have hu_abs : IntervalIntegrable (fun s ↦ |u s|) volume 0 T :=
    intervalIntegrable_abs_Ioo hu hT le_rfl
  let Iabs : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, |u s|
  have hIabs_cont : ContinuousOn Iabs (Icc 0 T) := by
    have hu_abs_Icc : IntegrableOn (fun s ↦ |u s|) (Icc 0 T) volume := by
      rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
      exact hu.abs
    have hpr := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (uIcc_of_le hT ▸ hu_abs_Icc)
    rwa [uIcc_of_le hT] at hpr
  have hIabs_nonneg : 0 ≤ Iabs T :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let A : ℝ := Iabs T + 1
  have hA_pos : 0 < A := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.uniformContinuousOn_iff.mp hΦ_uc
    (ε / (2 * A)) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousWithinAt_iff.mp (hIabs_cont t₀ ht₀)
    (ε / (2 * M)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
  have hdist₁ : dist t t₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist₂ : dist t t₀ < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
  have hΦ_t_cont : ContinuousOn (fun s ↦ Φ (t, s)) (Icc 0 T) :=
    hΦ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩
  have hΦ_t₀_cont : ContinuousOn (fun s ↦ Φ (t₀, s)) (Icc 0 T) :=
    hΦ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht₀, hs⟩
  have hu_iiv : IntervalIntegrable u volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr hu
  have hiiv_t_0T : IntervalIntegrable (fun s ↦ u s • Φ (t, s)) volume 0 T :=
    hu_iiv.smul_continuousOn (uIcc_of_le hT ▸ hΦ_t_cont)
  have hiiv_t_0t₀ : IntervalIntegrable (fun s ↦ u s • Φ (t, s)) volume 0 t₀ :=
    hiiv_t_0T.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht₀))
  have hiiv_t_t₀t : IntervalIntegrable (fun s ↦ u s • Φ (t, s)) volume t₀ t :=
    hiiv_t_0T.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hT]; exact ht₀)
      (by rw [uIcc_of_le hT]; exact ht))
  have hiiv_t₀_0t₀ : IntervalIntegrable (fun s ↦ u s • Φ (t₀, s)) volume 0 t₀ :=
    (hu_iiv.smul_continuousOn (uIcc_of_le hT ▸ hΦ_t₀_cont)).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht₀))
  have hsplit : (∫ s in (0 : ℝ)..t, u s • Φ (t, s)) -
        (∫ s in (0 : ℝ)..t₀, u s • Φ (t₀, s)) =
      (∫ s in (0 : ℝ)..t₀, u s • (Φ (t, s) - Φ (t₀, s))) +
        ∫ s in t₀..t, u s • Φ (t, s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hiiv_t_0t₀ hiiv_t_t₀t,
      add_sub_right_comm, ← intervalIntegral.integral_sub hiiv_t_0t₀ hiiv_t₀_0t₀]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ (smul_sub _ _ _).symm
  have hterm1 : ‖∫ s in (0 : ℝ)..t₀, u s • (Φ (t, s) - Φ (t₀, s))‖ ≤
      Iabs t₀ * (ε / (2 * A)) := by
    have hpt : ∀ s ∈ Icc 0 t₀,
        ‖u s • (Φ (t, s) - Φ (t₀, s))‖ ≤ (ε / (2 * A)) * |u s| := fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht₀.2⟩
      have hdist_p : dist (t, s) (t₀, s) < δ₁ := by
        simpa [Prod.dist_eq, dist_self] using hdist₁
      have hdiff_le : ‖Φ (t, s) - Φ (t₀, s)‖ ≤ ε / (2 * A) := by
        rw [← dist_eq_norm]
        exact (hδ₁_spec (t, s) ⟨ht, hsT⟩ (t₀, s) ⟨ht₀, hsT⟩ hdist_p).le
      calc ‖u s • (Φ (t, s) - Φ (t₀, s))‖
          = |u s| * ‖Φ (t, s) - Φ (t₀, s)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |u s| * (ε / (2 * A)) := mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
        _ = (ε / (2 * A)) * |u s| := mul_comm _ _
    have hint1 : IntervalIntegrable (fun s ↦ (ε / (2 * A)) * |u s|) volume 0 t₀ :=
      (hu_abs.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht₀))).const_mul _
    calc ‖∫ s in (0 : ℝ)..t₀, u s • (Φ (t, s) - Φ (t₀, s))‖
        ≤ ∫ s in (0 : ℝ)..t₀, ‖u s • (Φ (t, s) - Φ (t₀, s))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht₀.1
      _ ≤ ∫ s in (0 : ℝ)..t₀, (ε / (2 * A)) * |u s| := by
          refine intervalIntegral.integral_mono_on ht₀.1
            ((hiiv_t_0t₀.sub hiiv_t₀_0t₀).congr (fun s _ ↦ (smul_sub _ _ _).symm)).norm
            hint1 fun s hs ↦ hpt s hs
      _ = Iabs t₀ * (ε / (2 * A)) := by
          rw [intervalIntegral.integral_const_mul, mul_comm]
  have hIabs_mono : Iabs t₀ ≤ Iabs T := by
    have hsub := hu_abs.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hT]; exact ht₀)
      (by rw [uIcc_of_le hT]; exact right_mem_Icc.mpr hT))
    have hnn : 0 ≤ ∫ s in t₀..T, |u s| :=
      intervalIntegral.integral_nonneg ht₀.2 fun _ _ ↦ abs_nonneg _
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hu_abs.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht₀))) hsub
    linarith
  have hterm1_lt : Iabs t₀ * (ε / (2 * A)) < ε / 2 := by
    have h1 : Iabs t₀ < A := by linarith
    calc Iabs t₀ * (ε / (2 * A)) < A * (ε / (2 * A)) :=
          mul_lt_mul_of_pos_right h1 (by positivity)
      _ = ε / 2 := by field_simp
  have hterm2_lt : ‖∫ s in t₀..t, u s • Φ (t, s)‖ < ε / 2 := by
    have hbound_pt : ∀ s ∈ uIoc t₀ t, ‖u s • Φ (t, s)‖ ≤ M * |u s| := fun s hs ↦ by
      have hs_Icc : s ∈ Icc 0 T := uIcc_subset_Icc ht₀ ht (uIoc_subset_uIcc hs)
      calc ‖u s • Φ (t, s)‖
          = |u s| * ‖Φ (t, s)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |u s| * M := mul_le_mul_of_nonneg_left (hΦ_bound (t, s) ⟨ht, hs_Icc⟩) (abs_nonneg _)
        _ = M * |u s| := mul_comm _ _
    have hu_abs_0t₀ : IntervalIntegrable (fun s ↦ |u s|) volume 0 t₀ :=
      hu_abs.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht₀))
    have hu_abs_t₀t : IntervalIntegrable (fun s ↦ |u s|) volume t₀ t :=
      hu_abs.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hT]; exact ht₀)
        (by rw [uIcc_of_le hT]; exact ht))
    have hnorm_le := intervalIntegral.norm_integral_le_abs_of_norm_le
      (ae_restrict_of_forall_mem measurableSet_uIoc hbound_pt) (hu_abs_t₀t.const_mul M)
    have hsub_eq : ∫ s in t₀..t, |u s| = Iabs t - Iabs t₀ := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals hu_abs_0t₀ hu_abs_t₀t
      exact eq_sub_of_add_eq' hadd
    have hdist_abs : |Iabs t - Iabs t₀| < ε / (2 * M) := by
      simpa [Real.dist_eq] using hδ₂_spec ht hdist₂
    calc ‖∫ s in t₀..t, u s • Φ (t, s)‖
        ≤ abs (∫ s in t₀..t, M * |u s|) := hnorm_le
      _ = M * |Iabs t - Iabs t₀| := by
          rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_pos hM_pos, hsub_eq]
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hdist_abs hM_pos
      _ = ε / 2 := by field_simp
  rw [dist_eq_norm, hsplit]
  exact (norm_add_le _ _).trans_lt
    ((add_lt_add (hterm1.trans_lt hterm1_lt) hterm2_lt).trans_eq (add_halves ε))

private lemma volterraTerm_continuousOn_and_simplex_of_integrableOn [CompleteSpace H]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H) (x₀ : H)
    {T : ℝ} {u : ℝ → ℝ} (hu : IntegrableOn u (Ioo 0 T) volume) (k : ℕ) :
    ContinuousOn (volterraTerm S B x₀ u k) (Icc 0 T) ∧
      ∀ (L : H →L[ℝ] H) (c : ℝ) {t : ℝ}, t ∈ Icc 0 T →
        simplexIntegral k t (fun σ ↦ (c * ∏ i ∈ Finset.range k, u (σ i)) •
          L (volterraKernel S B x₀ k t σ)) =
        c • L (volterraTerm S B x₀ u k t) := by
  induction k with
  | zero =>
    refine ⟨(S.continuous_realOperator_apply x₀).continuousOn.congr fun t _ ↦ ?_,
      fun L c t _ ↦ ?_⟩
    · simp
    · simp
  | succ k ih =>
    rcases ih with ⟨ih_cont, ih_simp⟩
    have h_step : ∀ (L : H →L[ℝ] H) (c : ℝ) {t : ℝ}, t ∈ Icc 0 T →
        simplexIntegral (k + 1) t (fun τ ↦ (c * ∏ i ∈ Finset.range (k + 1), u (τ i)) •
          L (volterraKernel S B x₀ (k + 1) t τ)) =
        c • L (∫ s in (0 : ℝ)..t,
          u s • S.realOperator (t - s) (B (volterraTerm S B x₀ u k s))) := by
      intro L c t ht
      let g : ℝ → H := fun s ↦ u s • S.realOperator (t - s) (B (volterraTerm S B x₀ u k s))
      have hu_t : IntervalIntegrable u volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
          (hu.mono_set (Ioo_subset_Ioo_right ht.2))
      have hg_cont : ContinuousOn
          (fun s ↦ S.realOperator (t - s) (B (volterraTerm S B x₀ u k s))) (uIcc 0 t) :=
        S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          (B.continuous.comp_continuousOn
            (ih_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)))
      have hg_iiv : IntervalIntegrable g volume 0 t := hu_t.smul_continuousOn hg_cont
      rw [simplexIntegral_succ]
      have hcongr : (∫ s in (0 : ℝ)..t, simplexIntegral k s fun σ ↦
            (c * ∏ i ∈ Finset.range (k + 1), u (Function.update σ k s i)) •
              L (volterraKernel S B x₀ (k + 1) t (Function.update σ k s))) =
          ∫ s in (0 : ℝ)..t, c • L (g s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs_Icc : s ∈ Icc 0 t := uIcc_of_le ht.1 ▸ hs
        have hs_T : s ∈ Icc 0 T := ⟨hs_Icc.1, hs_Icc.2.trans ht.2⟩
        have hker : ∀ σ : ℕ → ℝ,
            (c * ∏ i ∈ Finset.range (k + 1), u (Function.update σ k s i)) •
              L (volterraKernel S B x₀ (k + 1) t (Function.update σ k s)) =
            ((c * u s) * ∏ i ∈ Finset.range k, u (σ i)) •
              (L.comp ((S.realOperator (t - s)).comp B)) (volterraKernel S B x₀ k s σ) := by
          intro σ
          rw [prod_range_update, volterraKernel_succ_update, mul_assoc]
          rfl
        simp_rw [hker]
        rw [ih_simp (L.comp ((S.realOperator (t - s)).comp B)) (c * u s) hs_T]
        simp [g, mul_smul]
      rw [hcongr, intervalIntegral.integral_smul, L.intervalIntegral_comp_comm hg_iiv]
    have hterm_eq : EqOn (volterraTerm S B x₀ u (k + 1))
        (fun t ↦ ∫ s in (0 : ℝ)..t,
          u s • S.realOperator (t - s) (B (volterraTerm S B x₀ u k s))) (Icc 0 T) := by
      intro t ht
      simpa [volterraTerm] using h_step (ContinuousLinearMap.id ℝ H) 1 ht
    refine ⟨(continuousOn_duhamel_bilinear S B hu ih_cont).congr hterm_eq, fun L c t ht ↦ ?_⟩
    rw [h_step L c ht, hterm_eq ht]

section VolterraRecursion

variable [CompleteSpace H]

/-- Duhamel-style inductive recursion for `volterraTerm` under $L^1(0, T)$ controls. -/
theorem volterraTerm_succ_of_integrableOn (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (x₀ : H) {T : ℝ} {u : ℝ → ℝ} (hu : IntegrableOn u (Ioo 0 T) volume)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    volterraTerm S B x₀ u (k + 1) t =
      ∫ s in (0 : ℝ)..t, u s • S.realOperator (t - s) (B (volterraTerm S B x₀ u k s)) := by
  have h := (volterraTerm_continuousOn_and_simplex_of_integrableOn S B x₀ hu (k + 1)).2
    (ContinuousLinearMap.id ℝ H) 1 ht
  -- Note: extract the direct equation from `volterraTerm_continuousOn_and_simplex_of_integrableOn`
  -- by evaluating the recursion step via the `k`-th simplex identity.
  have hk := (volterraTerm_continuousOn_and_simplex_of_integrableOn S B x₀ hu k).2
  rw [volterraTerm_def, simplexIntegral_succ]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_Icc : s ∈ Icc 0 t := uIcc_of_le ht.1 ▸ hs
  have hs_T : s ∈ Icc 0 T := ⟨hs_Icc.1, hs_Icc.2.trans ht.2⟩
  have hker : ∀ σ : ℕ → ℝ,
      (∏ i ∈ Finset.range (k + 1), u (Function.update σ k s i)) •
        volterraKernel S B x₀ (k + 1) t (Function.update σ k s) =
      (u s * ∏ i ∈ Finset.range k, u (σ i)) •
        ((S.realOperator (t - s)).comp B) (volterraKernel S B x₀ k s σ) := by
    intro σ
    rw [prod_range_update, volterraKernel_succ_update]
    rfl
  simp_rw [hker]
  simpa using hk ((S.realOperator (t - s)).comp B) (u s) hs_T

/-- Duhamel-style inductive recursion for `volterraTerm` under $L^2(0, T)$ controls. -/
theorem volterraTerm_succ (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H)
    (x₀ : H) {T : ℝ} {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    volterraTerm S B x₀ u (k + 1) t =
      ∫ s in (0 : ℝ)..t, u s • S.realOperator (t - s) (B (volterraTerm S B x₀ u k s)) :=
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
  volterraTerm_succ_of_integrableOn S B x₀ (hu.integrable one_le_two) k ht

/-- Continuity of `t ↦ volterraTerm S B x₀ u k t` on `[0, T]` for $u \in L^1(0, T)$. -/
theorem continuousOn_volterraTerm_of_integrableOn
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H) (x₀ : H)
    {T : ℝ} {u : ℝ → ℝ} (hu : IntegrableOn u (Ioo 0 T) volume) (k : ℕ) :
    ContinuousOn (volterraTerm S B x₀ u k) (Icc 0 T) :=
  (volterraTerm_continuousOn_and_simplex_of_integrableOn S B x₀ hu k).1

/-- Continuity of `t ↦ volterraTerm S B x₀ u k t` on `[0, T]` for $u \in L^2(0, T)$. -/
theorem continuousOn_volterraTerm (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (x₀ : H) {T : ℝ} {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (k : ℕ) :
    ContinuousOn (volterraTerm S B x₀ u k) (Icc 0 T) :=
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
  continuousOn_volterraTerm_of_integrableOn S B x₀ (hu.integrable one_le_two) k

/-- Congruence of `volterraTerm` on `[0, T]` under almost-everywhere equality on `(0, T)`. -/
theorem volterraTerm_congr_ae (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (x₀ : H) {T : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IntegrableOn u₁ (Ioo 0 T) volume) (hu₂ : IntegrableOn u₂ (Ioo 0 T) volume)
    (hueq : u₁ =ᵐ[volume.restrict (Ioo 0 T)] u₂) (k : ℕ) :
    EqOn (volterraTerm S B x₀ u₁ k) (volterraTerm S B x₀ u₂ k) (Icc 0 T) := by
  induction k with
  | zero => intro t _; simp
  | succ k ih =>
    intro t ht
    rw [volterraTerm_succ_of_integrableOn S B x₀ hu₁ k ht,
      volterraTerm_succ_of_integrableOn S B x₀ hu₂ k ht]
    refine intervalIntegral.integral_congr_ae ?_
    have hae_Ioc : u₁ =ᵐ[volume.restrict (Ioc 0 t)] u₂ := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) hueq
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae_Ioc
    filter_upwards [hae_Ioc] with s hs hs_mem
    rw [uIoc_of_le ht.1] at hs_mem
    have hs_T : s ∈ Icc 0 T := ⟨hs_mem.1.le, hs_mem.2.trans ht.2⟩
    rw [hs hs_mem, ih hs_T]

/-- Additivity of the first-order Volterra term $V_1(t; u)$ in the control `u`. -/
theorem volterraTerm_one_add (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (x₀ : H) {T : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IntegrableOn u₁ (Ioo 0 T) volume) (hu₂ : IntegrableOn u₂ (Ioo 0 T) volume)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    volterraTerm S B x₀ (u₁ + u₂) 1 t =
      volterraTerm S B x₀ u₁ 1 t + volterraTerm S B x₀ u₂ 1 t := by
  rw [volterraTerm_one, volterraTerm_one, volterraTerm_one]
  have hker : ContinuousOn (fun s ↦ S.realOperator (t - s) (B (S.realOperator s x₀)))
      (uIcc 0 t) :=
    S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      (B.continuous.comp_continuousOn (S.continuous_realOperator_apply x₀).continuousOn)
  have hu₁_t : IntervalIntegrable u₁ volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      (hu₁.mono_set (Ioo_subset_Ioo_right ht.2))
  have hu₂_t : IntervalIntegrable u₂ volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      (hu₂.mono_set (Ioo_subset_Ioo_right ht.2))
  have hadd : (fun s ↦ (u₁ + u₂) s • S.realOperator (t - s) (B (S.realOperator s x₀))) =
      fun s ↦ u₁ s • S.realOperator (t - s) (B (S.realOperator s x₀)) +
        u₂ s • S.realOperator (t - s) (B (S.realOperator s x₀)) := by
    ext s; exact add_smul _ _ _
  rw [hadd]
  exact intervalIntegral.integral_add (hu₁_t.smul_continuousOn hker)
    (hu₂_t.smul_continuousOn hker)

omit [CompleteSpace H] in
/-- Scalar homogeneity of the first-order Volterra term $V_1(t; u)$ in the control `u`. -/
theorem volterraTerm_one_smul (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (x₀ : H) (c : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    volterraTerm S B x₀ (c • u) 1 t = c • volterraTerm S B x₀ u 1 t := by
  simp only [volterraTerm_one, Pi.smul_apply, smul_eq_mul, mul_smul]
  exact intervalIntegral.integral_smul c _

end VolterraRecursion

end KernelsAndTerms

section SimplexScalarBounds

/-- Cauchy–Schwarz $L^1$–$L^2$ control inequality on `(0, t)`:
$\int_0^t |u(\sigma)|\, d\sigma \le \sqrt{t} \, \|u\|_{L^2(0, t)}$. -/
theorem integral_abs_le_sqrt_mul_eLpNorm {T t : ℝ} {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (ht : 0 ≤ t) (htT : t ≤ T) :
    ∫ s in (0 : ℝ)..t, |u s| ≤
      Real.sqrt t * (eLpNorm u 2 (volume.restrict (Ioo 0 t))).toReal := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  have hu_t : MemLp u 2 μ :=
    hu.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right htT) le_rfl)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞))
    (by norm_num) hu_t.aestronglyMeasurable
  have hexp : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  have hmeas : μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
      ENNReal.ofReal (Real.sqrt t) := by
    rw [hexp, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_rpow_of_nonneg ht (by norm_num), Real.sqrt_eq_rpow]
  have hu1 : Integrable u μ := hu_t.integrable one_le_two
  have hlhs : eLpNorm u 1 μ = ENNReal.ofReal (∫ s in (0 : ℝ)..t, |u s|) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hu_t.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hu1, intervalIntegral.integral_of_le ht,
      integral_Ioc_eq_integral_Ioo]
    congr 1
  have hrhs : eLpNorm u 2 μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
      ENNReal.ofReal (Real.sqrt t * (eLpNorm u 2 μ).toReal) := by
    calc eLpNorm u 2 μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
        = ENNReal.ofReal (eLpNorm u 2 μ).toReal * ENNReal.ofReal (Real.sqrt t) := by
          rw [hmeas, ENNReal.ofReal_toReal hu_t.eLpNorm_lt_top.ne]
      _ = ENNReal.ofReal (Real.sqrt t * (eLpNorm u 2 μ).toReal) := by
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm]
  rw [hlhs, hrhs, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg t)
    ENNReal.toReal_nonneg)] at hle
  exact hle

/-- Cauchy–Schwarz $L^1$–$L^2$ control inequality bounded by the global $L^2(0, T)$ norm:
$\int_0^t |u(\sigma)|\, d\sigma \le \sqrt{t} \, \|u\|_{L^2(0, T)}$. -/
theorem integral_abs_le_sqrt_mul_eLpNorm_top {T t : ℝ} {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (ht : 0 ≤ t) (htT : t ≤ T) :
    ∫ s in (0 : ℝ)..t, |u s| ≤
      Real.sqrt t * (eLpNorm u 2 (volume.restrict (Ioo 0 T))).toReal := by
  have hmono : (eLpNorm u 2 (volume.restrict (Ioo 0 t))).toReal ≤
      (eLpNorm u 2 (volume.restrict (Ioo 0 T))).toReal :=
    ENNReal.toReal_mono hu.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure u (Measure.restrict_mono (Ioo_subset_Ioo_right htT) le_rfl))
  exact (integral_abs_le_sqrt_mul_eLpNorm hu ht htT).trans
    (mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg t))

private lemma intervalIntegral_primitive_pow_mul {f : ℝ → ℝ} {T t : ℝ}
    (hf : IntervalIntegrable f volume 0 T) (ht : 0 ≤ t) (htT : t ≤ T) (k : ℕ) :
    ∫ s in (0 : ℝ)..t, (∫ r in (0 : ℝ)..s, f r) ^ k * f s =
      (∫ r in (0 : ℝ)..t, f r) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  let F : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, f r
  have hf_t : IntervalIntegrable f volume 0 t :=
    hf.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (ht.trans htT)]; exact ⟨ht, htT⟩))
  have hF_ac : AbsolutelyContinuousOnInterval F 0 t :=
    hf_t.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hpow_ac : ∀ m : ℕ, AbsolutelyContinuousOnInterval (fun s ↦ F s ^ (m + 1)) 0 t := by
    intro m
    induction m with
    | zero => simpa using hF_ac
    | succ m ihm => simpa only [pow_succ] using ihm.fun_mul hF_ac
  have hderiv : ∀ᵐ s ∂volume, s ∈ uIoc 0 t →
      deriv (fun x ↦ F x ^ (k + 1)) s = ((k + 1 : ℕ) : ℝ) * F s ^ k * f s := by
    filter_upwards [hf_t.ae_hasDerivAt_integral] with s hs hs_mem
    have hs' : HasDerivAt F (f s) s := hs (uIoc_subset_uIcc hs_mem) 0 left_mem_uIcc
    exact (hs'.pow (k + 1)).deriv
  have hftc := (hpow_ac k).integral_deriv_eq_sub
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  rw [hF0, zero_pow (Nat.succ_ne_zero k), sub_zero] at hftc
  have hint_deriv : ∫ s in (0 : ℝ)..t, ((k + 1 : ℕ) : ℝ) * (F s ^ k * f s) = F t ^ (k + 1) := by
    rw [← hftc]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hderiv] with s hs hs_mem
    rw [hs hs_mem, mul_assoc]
  rw [intervalIntegral.integral_const_mul] at hint_deriv
  have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [eq_div_iff_mul_eq hne, mul_comm]
  exact hint_deriv

private lemma simplexIntegral_prod_mul_const_eq {f : ℝ → ℝ} {T : ℝ}
    (hf : IntervalIntegrable f volume 0 T) (k : ℕ) :
    ∀ (c : ℝ) {t : ℝ}, 0 ≤ t → t ≤ T →
      simplexIntegral k t (fun σ ↦ c * ∏ i ∈ Finset.range k, f (σ i)) =
        c * ((∫ s in (0 : ℝ)..t, f s) ^ k / (k ! : ℝ)) := by
  induction k with
  | zero =>
    intro c t _ _
    simp
  | succ k ih =>
    intro c t ht htT
    rw [simplexIntegral_succ]
    have hcongr : (∫ s in (0 : ℝ)..t, simplexIntegral k s fun σ ↦
          c * ∏ i ∈ Finset.range (k + 1), f (Function.update σ k s i)) =
        ∫ s in (0 : ℝ)..t, (c / (k ! : ℝ)) * ((∫ r in (0 : ℝ)..s, f r) ^ k * f s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_Icc : s ∈ Icc 0 t := uIcc_of_le ht ▸ hs
      have hupd : ∀ σ : ℕ → ℝ,
          c * ∏ i ∈ Finset.range (k + 1), f (Function.update σ k s i) =
            (c * f s) * ∏ i ∈ Finset.range k, f (σ i) := fun σ ↦ by
        rw [prod_range_update]; ring
      simp_rw [hupd]
      rw [ih (c * f s) hs_Icc.1 (hs_Icc.2.trans htT)]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral_primitive_pow_mul hf ht htT k]
    rw [Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Exact simplex integral identity: for any interval-integrable function `f` on `[0, T]` and
$0 \le t \le T$, the $k$-fold simplex integral of $f(\sigma_0)\cdots f(\sigma_{k-1})$ equals
$(\int_0^t f(s)\,ds)^k / k!$. -/
theorem simplexIntegral_prod_eq_of_intervalIntegrable {f : ℝ → ℝ} {T t : ℝ}
    (hf : IntervalIntegrable f volume 0 T) (k : ℕ) (ht : 0 ≤ t) (htT : t ≤ T) :
    simplexIntegral k t (fun σ ↦ ∏ i ∈ Finset.range k, f (σ i)) =
      (∫ s in (0 : ℝ)..t, f s) ^ k / (k ! : ℝ) := by
  simpa using simplexIntegral_prod_mul_const_eq hf k 1 ht htT

/-- Exact $1 / k!$ simplex integral identity for $|u|$ when $u \in L^2(0, T)$ and
$0 \le t \le T$. -/
theorem simplexIntegral_abs_eq {T t : ℝ} {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (k : ℕ) (ht : 0 ≤ t) (htT : t ≤ T) :
    simplexIntegral k t (fun σ ↦ ∏ i ∈ Finset.range k, |u (σ i)|) =
      (∫ s in (0 : ℝ)..t, |u s|) ^ k / (k ! : ℝ) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
  have hu_abs : IntervalIntegrable (fun s ↦ |u s|) volume 0 T :=
    intervalIntegrable_abs_Ioo (hu.integrable one_le_two) (ht.trans htT) le_rfl
  exact simplexIntegral_prod_eq_of_intervalIntegrable hu_abs k ht htT

/-- Sharp $1 / k!$ $L^2$-simplex integral estimate on `[0, t]`. -/
theorem simplexIntegral_abs_le_div_factorial {T t : ℝ} {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (k : ℕ) (ht : 0 ≤ t) (htT : t ≤ T) :
    simplexIntegral k t (fun σ ↦ ∏ i ∈ Finset.range k, |u (σ i)|) ≤
      (Real.sqrt t * (eLpNorm u 2 (volume.restrict (Ioo 0 t))).toReal) ^ k / (k ! : ℝ) := by
  rw [simplexIntegral_abs_eq hu k ht htT]
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, |u s| :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ abs_nonneg _
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hnonneg (integral_abs_le_sqrt_mul_eLpNorm hu ht htT) k) (by positivity)

/-- Iterated scalar integral estimate $\int_0^t \cdots \int_0^{\sigma_1} |u(\sigma_0)\cdots
u(\sigma_{k-1})|\, d\sigma_0\cdots d\sigma_{k-1} \le t^{k/2} \|u\|_{L^2(0,t)}^k$. -/
theorem simplexIntegral_abs_le {T t : ℝ} {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (k : ℕ) (ht : 0 ≤ t) (htT : t ≤ T) :
    simplexIntegral k t (fun σ ↦ ∏ i ∈ Finset.range k, |u (σ i)|) ≤
      t ^ ((k : ℝ) / 2) * (eLpNorm u 2 (volume.restrict (Ioo 0 t))).toReal ^ k := by
  have hsqrt : (Real.sqrt t) ^ k = t ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
    congr 1; ring
  refine (simplexIntegral_abs_le_div_factorial hu k ht htT).trans ?_
  calc (Real.sqrt t * (eLpNorm u 2 (volume.restrict (Ioo 0 t))).toReal) ^ k / (k ! : ℝ)
      ≤ (Real.sqrt t * (eLpNorm u 2 (volume.restrict (Ioo 0 t))).toReal) ^ k :=
        div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos k))
    _ = t ^ ((k : ℝ) / 2) * (eLpNorm u 2 (volume.restrict (Ioo 0 t))).toReal ^ k := by
        rw [mul_pow, hsqrt]

end SimplexScalarBounds

section ConvergenceAndDuhamel

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

private lemma norm_volterraTerm_le_integral_abs_of_integrableOn
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup H} {B : H →L[ℝ] H}
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) (x₀ : H)
    {T : ℝ} {u : ℝ → ℝ} (hu : IntegrableOn u (Ioo 0 T) volume) (k : ℕ) :
    ∀ {t : ℝ}, t ∈ Icc 0 T →
      ‖volterraTerm S B x₀ u k t‖ ≤
        M * Real.exp (ω * t) * ‖x₀‖ * (M * ‖B‖ * ∫ s in (0 : ℝ)..t, |u s|) ^ k / (k ! : ℝ) := by
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  induction k with
  | zero =>
    intro t ht
    rw [volterraTerm_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    exact (((S.realOperator t).le_opNorm x₀).trans
      (mul_le_mul_of_nonneg_right (hb.bound t ht.1) (norm_nonneg x₀))).trans_eq (by ring)
  | succ k ih =>
    intro t ht
    rw [volterraTerm_succ_of_integrableOn S B x₀ hu k ht]
    have hu_t : IntervalIntegrable u volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        (hu.mono_set (Ioo_subset_Ioo_right ht.2))
    have hu_abs_t : IntervalIntegrable (fun s ↦ |u s|) volume 0 t :=
      intervalIntegrable_abs_Ioo hu ht.1 ht.2
    have hcont_arg : ContinuousOn (fun s ↦ S.realOperator (t - s) (B (volterraTerm S B x₀ u k s)))
        (uIcc 0 t) :=
      S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
        (B.continuous.comp_continuousOn
          ((continuousOn_volterraTerm_of_integrableOn S B x₀ hu k).mono
            (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)))
    have hg_iiv : IntervalIntegrable
        (fun s ↦ u s • S.realOperator (t - s) (B (volterraTerm S B x₀ u k s))) volume 0 t :=
      hu_t.smul_continuousOn hcont_arg
    let F : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, |u r|
    have hF_cont : ContinuousOn F (Icc 0 t) := by
      have hu_abs_Icc : IntegrableOn (fun s ↦ |u s|) (Icc 0 t) volume := by
        rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
        exact (hu.mono_set (Ioo_subset_Ioo_right ht.2)).abs
      have hpr := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (uIcc_of_le ht.1 ▸ hu_abs_Icc)
      rwa [uIcc_of_le ht.1] at hpr
    have hF_pow_cont : ContinuousOn (fun s ↦ F s ^ k) (uIcc 0 t) :=
      (hF_cont.pow k).mono (uIcc_of_le ht.1 ▸ subset_rfl)
    let C : ℝ := M * Real.exp (ω * t) * ‖x₀‖ * (M * ‖B‖) ^ (k + 1) / (k ! : ℝ)
    have hC_iiv : IntervalIntegrable (fun s ↦ C * (F s ^ k * |u s|)) volume 0 t :=
      (hu_abs_t.continuousOn_mul hF_pow_cont).const_mul C
    have hpt : ∀ s ∈ Icc 0 t,
        ‖u s • S.realOperator (t - s) (B (volterraTerm S B x₀ u k s))‖ ≤
          C * (F s ^ k * |u s|) := fun s hs ↦ by
      have hs_T : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hih := ih hs_T
      have hS := hb.bound (t - s) (sub_nonneg.mpr hs.2)
      calc ‖u s • S.realOperator (t - s) (B (volterraTerm S B x₀ u k s))‖
          = |u s| * ‖S.realOperator (t - s) (B (volterraTerm S B x₀ u k s))‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |u s| * (‖S.realOperator (t - s)‖ * (‖B‖ * ‖volterraTerm S B x₀ u k s‖)) :=
            mul_le_mul_of_nonneg_left
              (((S.realOperator (t - s)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)))
              (abs_nonneg _)
        _ ≤ |u s| * ((M * Real.exp (ω * (t - s))) *
              (‖B‖ * (M * Real.exp (ω * s) * ‖x₀‖ * (M * ‖B‖ * F s) ^ k / (k ! : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hS
              (mul_le_mul_of_nonneg_left hih (norm_nonneg B))
              (by positivity) (by positivity)) (abs_nonneg _)
        _ = M * (Real.exp (ω * (t - s)) * Real.exp (ω * s)) * ‖x₀‖ *
              (M * ‖B‖) ^ (k + 1) / (k ! : ℝ) * (F s ^ k * |u s|) := by
            rw [mul_pow, pow_succ']; ring
        _ = C * (F s ^ k * |u s|) := by
            rw [← Real.exp_add, show ω * (t - s) + ω * s = ω * t by ring]
    calc ‖∫ s in (0 : ℝ)..t, u s • S.realOperator (t - s) (B (volterraTerm S B x₀ u k s))‖
        ≤ ∫ s in (0 : ℝ)..t,
            ‖u s • S.realOperator (t - s) (B (volterraTerm S B x₀ u k s))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, C * (F s ^ k * |u s|) :=
          intervalIntegral.integral_mono_on ht.1 hg_iiv.norm hC_iiv hpt
      _ = C * ∫ s in (0 : ℝ)..t, F s ^ k * |u s| := intervalIntegral.integral_const_mul C _
      _ = C * (F t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
          rw [intervalIntegral_primitive_pow_mul hu_abs_t ht.1 le_rfl k]
      _ = M * Real.exp (ω * t) * ‖x₀‖ * (M * ‖B‖ * F t) ^ (k + 1) / ((k + 1)! : ℝ) := by
          simp only [C, Nat.factorial_succ, Nat.cast_mul, mul_pow]
          ring

/-- Sharp $L^1$-integral factorial estimate for `volterraTerm` on `[0, T]`. -/
theorem norm_volterraTerm_le_integral_abs {S : TauCeti.Semigroups.StronglyContinuousSemigroup H}
    {B : H →L[ℝ] H} {ω M : ℝ} (hb : S.HasGrowthBound ω M) (x₀ : H)
    {T : ℝ} {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖volterraTerm S B x₀ u k t‖ ≤
      M * Real.exp (ω * t) * ‖x₀‖ * (M * ‖B‖ * ∫ s in (0 : ℝ)..t, |u s|) ^ k / (k ! : ℝ) :=
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
  norm_volterraTerm_le_integral_abs_of_integrableOn hb x₀ (hu.integrable one_le_two) k ht

/-- Sharp $1 / k!$ $L^2(0, t)$ estimate for `volterraTerm` on `[0, T]`. -/
theorem norm_volterraTerm_le_Ioo {S : TauCeti.Semigroups.StronglyContinuousSemigroup H}
    {B : H →L[ℝ] H} {ω M : ℝ} (hb : S.HasGrowthBound ω M) (x₀ : H)
    {T : ℝ} {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖volterraTerm S B x₀ u k t‖ ≤
      M * Real.exp (ω * t) * ‖x₀‖ *
        (M * ‖B‖ * Real.sqrt t * (eLpNorm u 2 (volume.restrict (Ioo 0 t))).toReal) ^ k /
        (k ! : ℝ) := by
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  refine (norm_volterraTerm_le_integral_abs hb x₀ hu k ht).trans ?_
  have hcs := integral_abs_le_sqrt_mul_eLpNorm hu ht.1 ht.2
  have hnn : 0 ≤ M * ‖B‖ * ∫ s in (0 : ℝ)..t, |u s| :=
    mul_nonneg (mul_nonneg hM (norm_nonneg B))
      (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ abs_nonneg _)
  have hpow : (M * ‖B‖ * ∫ s in (0 : ℝ)..t, |u s|) ^ k ≤
      (M * ‖B‖ * Real.sqrt t * (eLpNorm u 2 (volume.restrict (Ioo 0 t))).toReal) ^ k :=
    pow_le_pow_left₀ hnn (by
      rw [mul_assoc (M * ‖B‖)]
      exact mul_le_mul_of_nonneg_left hcs (mul_nonneg hM (norm_nonneg B))) k
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)

/-- Sharp $1 / k!$ $L^2(0, T)$ estimate for `volterraTerm` on `[0, T]`. -/
theorem norm_volterraTerm_le {S : TauCeti.Semigroups.StronglyContinuousSemigroup H}
    {B : H →L[ℝ] H} {ω M : ℝ} (hb : S.HasGrowthBound ω M) (x₀ : H)
    {T : ℝ} {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖volterraTerm S B x₀ u k t‖ ≤
      M * Real.exp (ω * t) * ‖x₀‖ *
        (M * ‖B‖ * Real.sqrt t * (eLpNorm u 2 (volume.restrict (Ioo 0 T))).toReal) ^ k /
        (k ! : ℝ) := by
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  refine (norm_volterraTerm_le_Ioo hb x₀ hu k ht).trans ?_
  have hmono : (eLpNorm u 2 (volume.restrict (Ioo 0 t))).toReal ≤
      (eLpNorm u 2 (volume.restrict (Ioo 0 T))).toReal :=
    ENNReal.toReal_mono hu.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure u (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have hpow : (M * ‖B‖ * Real.sqrt t * (eLpNorm u 2 (volume.restrict (Ioo 0 t))).toReal) ^ k ≤
      (M * ‖B‖ * Real.sqrt t * (eLpNorm u 2 (volume.restrict (Ioo 0 T))).toReal) ^ k :=
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hmono (by positivity)) k
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)

/-- Polynomial-in-$k$ bound without $1 / k!$ for `volterraTerm` on `[0, T]`:
$\|V_k(t; u)\| \le M e^{\omega t} \|x_0\| (M \|B\| \sqrt{t} \|u\|_{L^2(0, T)})^k$. -/
theorem norm_volterraTerm_le_pow {S : TauCeti.Semigroups.StronglyContinuousSemigroup H}
    {B : H →L[ℝ] H} {ω M : ℝ} (hb : S.HasGrowthBound ω M) (x₀ : H)
    {T : ℝ} {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖volterraTerm S B x₀ u k t‖ ≤
      M * Real.exp (ω * t) * ‖x₀‖ *
        (M * ‖B‖ * Real.sqrt t * (eLpNorm u 2 (volume.restrict (Ioo 0 T))).toReal) ^ k := by
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  exact (norm_volterraTerm_le hb x₀ hu k ht).trans
    (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos k)))

/-- The Volterra series trajectory $x(t) = \sum_{k=0}^\infty V_k(t; u)$. -/
def volterraTrajectory (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H)
    (x₀ : H) (u : ℝ → ℝ) (t : ℝ) : H :=
  ∑' k : ℕ, volterraTerm S B x₀ u k t

omit [CompleteSpace H] in
/-- Equational unfolding of `volterraTrajectory`. -/
theorem volterraTrajectory_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (x₀ : H) (u : ℝ → ℝ) (t : ℝ) :
    volterraTrajectory S B x₀ u t = ∑' k : ℕ, volterraTerm S B x₀ u k t := rfl

omit [CompleteSpace H] in
@[simp]
theorem volterraTrajectory_apply_zero (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (x₀ : H) (u : ℝ → ℝ) :
    volterraTrajectory S B x₀ u 0 = x₀ := by
  have hterm : (fun k : ℕ ↦ volterraTerm S B x₀ u k 0) = fun k ↦ if k = 0 then x₀ else 0 := by
    ext k
    cases k with
    | zero => simp
    | succ k => simp
  rw [volterraTrajectory_def, hterm, tsum_ite_eq]

omit [CompleteSpace H] in
@[simp]
theorem volterraTrajectory_zero_initial (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (u : ℝ → ℝ) (t : ℝ) :
    volterraTrajectory S B 0 u t = 0 := by
  simp [volterraTrajectory]

private lemma summable_norm_volterraTerm_of_integrableOn
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H) (x₀ : H)
    {T : ℝ} {u : ℝ → ℝ} (hu : IntegrableOn u (Ioo 0 T) volume) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Summable fun k : ℕ ↦ ‖volterraTerm S B x₀ u k t‖ := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  let C : ℝ := M * Real.exp (ω * t) * ‖x₀‖
  let R : ℝ := M * ‖B‖ * ∫ s in (0 : ℝ)..t, |u s|
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_volterraTerm_le_integral_abs_of_integrableOn hb x₀ hu k ht)
    (((Real.summable_pow_div_factorial R).mul_left C).congr fun k ↦ (mul_div_assoc _ _ _).symm)

/-- Unconditional norm summability of the Volterra series for every $u \in L^2(0, T)$ and
$t \in [0, T]$. -/
theorem summable_norm_volterraTerm (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (x₀ : H) {T : ℝ} {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Summable fun k : ℕ ↦ ‖volterraTerm S B x₀ u k t‖ :=
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
  summable_norm_volterraTerm_of_integrableOn S B x₀ (hu.integrable one_le_two) ht

/-- Unconditional summability of the Volterra series for every $u \in L^2(0, T)$ and
$t \in [0, T]$. -/
theorem summable_volterraTerm (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (x₀ : H) {T : ℝ} {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Summable fun k : ℕ ↦ volterraTerm S B x₀ u k t :=
  (summable_norm_volterraTerm S B x₀ hu ht).of_norm

/-- Expansion $x(t) = S(t) x_0 + \sum_{k=0}^\infty V_{k+1}(t; u)$ matching the paper's
1-indexed Volterra series. -/
theorem volterraTrajectory_eq_realOperator_add_tsum
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H) (x₀ : H)
    {T : ℝ} {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    volterraTrajectory S B x₀ u t =
      S.realOperator t x₀ + ∑' k : ℕ, volterraTerm S B x₀ u (k + 1) t := by
  rw [volterraTrajectory_def, (summable_volterraTerm S B x₀ hu ht).tsum_eq_zero_add,
    volterraTerm_zero]

private lemma continuousOn_volterraTrajectory_of_integrableOn
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H) (x₀ : H)
    {T : ℝ} {u : ℝ → ℝ} (hu : IntegrableOn u (Ioo 0 T) volume) :
    ContinuousOn (volterraTrajectory S B x₀ u) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty_of_lt hT]
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  let IabsT : ℝ := ∫ s in (0 : ℝ)..T, |u s|
  have hIabsT : 0 ≤ IabsT := intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _
  let C₀ : ℝ := M * Real.exp (max ω 0 * T) * ‖x₀‖
  let R₀ : ℝ := M * ‖B‖ * IabsT
  let maj : ℕ → ℝ := fun k ↦ C₀ * R₀ ^ k / (k ! : ℝ)
  have hmaj_sum : Summable maj :=
    ((Real.summable_pow_div_factorial R₀).mul_left C₀).congr fun k ↦ (mul_div_assoc _ _ _).symm
  have hbound : ∀ k t, t ∈ Icc 0 T → ‖volterraTerm S B x₀ u k t‖ ≤ maj k := by
    intro k t ht
    have hexp : Real.exp (ω * t) ≤ Real.exp (max ω 0 * T) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left ω 0) ht.1).trans
        (mul_le_mul_of_nonneg_left ht.2 (le_max_right ω 0)))
    have hint_le : ∫ s in (0 : ℝ)..t, |u s| ≤ IabsT :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_of_all _ fun _ ↦ abs_nonneg _) (intervalIntegrable_abs_Ioo hu hT le_rfl)
    have hnn_int : 0 ≤ ∫ s in (0 : ℝ)..t, |u s| :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ abs_nonneg _
    have hpow : (M * ‖B‖ * ∫ s in (0 : ℝ)..t, |u s|) ^ k ≤ R₀ ^ k :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hint_le (mul_nonneg hM (norm_nonneg B))) k
    refine (norm_volterraTerm_le_integral_abs_of_integrableOn hb x₀ hu k ht).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hM) (norm_nonneg x₀))
        hpow (by positivity) (by positivity)) (by positivity)
  exact continuousOn_tsum (fun k ↦ continuousOn_volterraTerm_of_integrableOn S B x₀ hu k)
    hmaj_sum hbound

/-- Continuity of the Volterra series trajectory on `[0, T]` for every $u \in L^2(0, T)$. -/
theorem continuousOn_volterraTrajectory (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (x₀ : H) {T : ℝ} {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) :
    ContinuousOn (volterraTrajectory S B x₀ u) (Icc 0 T) :=
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
  continuousOn_volterraTrajectory_of_integrableOn S B x₀ (hu.integrable one_le_two)

/-- Congruence of `volterraTrajectory` on `[0, T]` under almost-everywhere equality on `(0, T)`. -/
theorem volterraTrajectory_congr_ae (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (x₀ : H) {T : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IntegrableOn u₁ (Ioo 0 T) volume) (hu₂ : IntegrableOn u₂ (Ioo 0 T) volume)
    (hueq : u₁ =ᵐ[volume.restrict (Ioo 0 T)] u₂) :
    EqOn (volterraTrajectory S B x₀ u₁) (volterraTrajectory S B x₀ u₂) (Icc 0 T) := by
  intro t ht
  simp only [volterraTrajectory_def]
  exact tsum_congr fun k ↦ volterraTerm_congr_ae S B x₀ hu₁ hu₂ hueq k ht

private lemma volterraTrajectory_eq_duhamel_of_integrableOn
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H) (x₀ : H)
    {T : ℝ} {u : ℝ → ℝ} (hu : IntegrableOn u (Ioo 0 T) volume) {t : ℝ} (ht : t ∈ Icc 0 T) :
    volterraTrajectory S B x₀ u t = S.realOperator t x₀ +
      ∫ s in (0 : ℝ)..t, u s • S.realOperator (t - s) (B (volterraTrajectory S B x₀ u s)) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  have hsum_t : Summable fun k : ℕ ↦ volterraTerm S B x₀ u k t :=
    (summable_norm_volterraTerm_of_integrableOn S B x₀ hu ht).of_norm
  rw [volterraTrajectory_def, hsum_t.tsum_eq_zero_add, volterraTerm_zero]
  congr 1
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  let F : ℕ → ℝ → H := fun k s ↦ u s • S.realOperator (t - s) (B (volterraTerm S B x₀ u k s))
  have hterm_eq : ∀ k : ℕ, volterraTerm S B x₀ u (k + 1) t = ∫ s, F k s ∂μ := fun k ↦ by
    rw [volterraTerm_succ_of_integrableOn S B x₀ hu k ht, intervalIntegral.integral_of_le ht.1]
  simp_rw [hterm_eq]
  have hu_t : IntervalIntegrable u volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      (hu.mono_set (Ioo_subset_Ioo_right ht.2))
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦ by
    have hcont : ContinuousOn
        (fun s ↦ S.realOperator (t - s) (B (volterraTerm S B x₀ u k s))) (uIcc 0 t) :=
      S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
        (B.continuous.comp_continuousOn
          ((continuousOn_volterraTerm_of_integrableOn S B x₀ hu k).mono
            (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)))
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
      (hu_t.smul_continuousOn hcont))
  have hu_abs_int : Integrable (fun s ↦ |u s|) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
      (intervalIntegrable_abs_Ioo hu ht.1 ht.2))
  let C₁ : ℝ := M * Real.exp (max ω 0 * T) * ‖B‖ * (M * Real.exp (max ω 0 * T) * ‖x₀‖)
  let R₀ : ℝ := M * ‖B‖ * ∫ s in (0 : ℝ)..T, |u s|
  have hF_sum : Summable fun k : ℕ ↦ ∫ s, ‖F k s‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_)
      (((Real.summable_pow_div_factorial R₀).mul_left ((∫ s, |u s| ∂μ) * C₁)).congr
        fun k ↦ (mul_div_assoc _ _ _).symm)
    have hint_pt : ∀ s ∈ Ioc 0 t,
        ‖F k s‖ ≤ |u s| * (C₁ * R₀ ^ k / (k ! : ℝ)) := fun s hs ↦ by
      have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hts_le : t - s ≤ T := by linarith [hs.1, ht.2]
      have hS := hb.norm_le_mul_exp_max_zero_mul_of_le hts_nn hts_le
      have hexp_s : Real.exp (ω * s) ≤ Real.exp (max ω 0 * T) :=
        Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left ω 0) hs.1.le).trans
          (mul_le_mul_of_nonneg_left hs_Icc.2 (le_max_right ω 0)))
      have hint_s : ∫ r in (0 : ℝ)..s, |u r| ≤ ∫ r in (0 : ℝ)..T, |u r| :=
        intervalIntegral.integral_mono_interval le_rfl hs.1.le hs_Icc.2
          (ae_of_all _ fun _ ↦ abs_nonneg _)
          (intervalIntegrable_abs_Ioo hu (ht.1.trans ht.2) le_rfl)
      have hnn_s : 0 ≤ ∫ r in (0 : ℝ)..s, |u r| :=
        intervalIntegral.integral_nonneg hs.1.le fun _ _ ↦ abs_nonneg _
      have hterm_s : ‖volterraTerm S B x₀ u k s‖ ≤
          M * Real.exp (max ω 0 * T) * ‖x₀‖ * R₀ ^ k / (k ! : ℝ) := by
        refine (norm_volterraTerm_le_integral_abs_of_integrableOn hb x₀ hu k hs_Icc).trans ?_
        exact div_le_div_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_s hM) (norm_nonneg x₀))
          (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hint_s (mul_nonneg hM (norm_nonneg B))) k)
          (by positivity) (by positivity)) (by positivity)
      calc ‖F k s‖
          = |u s| * ‖S.realOperator (t - s) (B (volterraTerm S B x₀ u k s))‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |u s| * (‖S.realOperator (t - s)‖ * (‖B‖ * ‖volterraTerm S B x₀ u k s‖)) :=
            mul_le_mul_of_nonneg_left
              (((S.realOperator (t - s)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)))
              (abs_nonneg _)
        _ ≤ |u s| * (M * Real.exp (max ω 0 * T) * (‖B‖ *
              (M * Real.exp (max ω 0 * T) * ‖x₀‖ * R₀ ^ k / (k ! : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hS (mul_le_mul_of_nonneg_left hterm_s (norm_nonneg B))
                (by positivity) (by positivity))
              (abs_nonneg _)
        _ = |u s| * (C₁ * R₀ ^ k / (k ! : ℝ)) := by simp only [C₁]; ring
    have hle := setIntegral_mono_ae_restrict (hF_int k).norm
      (hu_abs_int.mul_const (C₁ * R₀ ^ k / (k ! : ℝ)))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hint_pt))
    refine hle.trans_eq ?_
    rw [integral_mul_const]
    ring
  rw [integral_tsum_of_summable_integral_norm hF_int hF_sum, intervalIntegral.integral_of_le ht.1]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
  have hsum_s : Summable fun k : ℕ ↦ volterraTerm S B x₀ u k s :=
    (summable_norm_volterraTerm_of_integrableOn S B x₀ hu hs_Icc).of_norm
  let L : H →L[ℝ] H := (u s) • ((S.realOperator (t - s)).comp B)
  have hL : HasSum (fun k : ℕ ↦ L (volterraTerm S B x₀ u k s))
      (L (volterraTrajectory S B x₀ u s)) :=
    L.hasSum hsum_s.hasSum
  exact hL.tsum_eq

/-- Duhamel integral equation satisfied by the Volterra trajectory for every $u \in L^2(0, T)$ and
$t \in [0, T]$:
$x(t) = S(t) x_0 + \int_0^t u(s)\, S(t - s) B x(s)\, ds$. -/
theorem volterraTrajectory_eq_duhamel (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (B : H →L[ℝ] H) (x₀ : H) {T : ℝ} {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    volterraTrajectory S B x₀ u t = S.realOperator t x₀ +
      ∫ s in (0 : ℝ)..t, u s • S.realOperator (t - s) (B (volterraTrajectory S B x₀ u s)) :=
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
  volterraTrajectory_eq_duhamel_of_integrableOn S B x₀ (hu.integrable one_le_two) ht

/-- Uniqueness of continuous solutions on `[0, T]` to the bilinear Duhamel integral equation
for any $u \in L^1(0, T)$. -/
theorem eqOn_of_eq_duhamel (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H)
    (x₀ : H) {T : ℝ} {u : ℝ → ℝ} (hu : IntegrableOn u (Ioo 0 T) volume)
    {x y : ℝ → H} (hx_cont : ContinuousOn x (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hx_eq : ∀ t ∈ Icc 0 T, x t = S.realOperator t x₀ +
      ∫ s in (0 : ℝ)..t, u s • S.realOperator (t - s) (B (x s)))
    (hy_eq : ∀ t ∈ Icc 0 T, y t = S.realOperator t x₀ +
      ∫ s in (0 : ℝ)..t, u s • S.realOperator (t - s) (B (y s))) :
    EqOn x y (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · intro t ht; simp [Icc_eq_empty_of_lt hT] at ht
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  let z : ℝ → H := fun t ↦ x t - y t
  have hz_cont : ContinuousOn z (Icc 0 T) := hx_cont.sub hy_cont
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0 (left_mem_Icc.mpr hT))
  let K : ℝ := M * Real.exp (max ω 0 * T) * ‖B‖
  let F : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, |u r|
  have hu_abs : IntervalIntegrable (fun s ↦ |u s|) volume 0 T :=
    intervalIntegrable_abs_Ioo hu hT le_rfl
  have hF_cont : ContinuousOn F (Icc 0 T) := by
    have hu_abs_Icc : IntegrableOn (fun s ↦ |u s|) (Icc 0 T) volume := by
      rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
      exact hu.abs
    have hpr := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (uIcc_of_le hT ▸ hu_abs_Icc)
    rwa [uIcc_of_le hT] at hpr
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖z t‖ ≤ C₀ * (K * F t) ^ n / (n ! : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simpa using hC₀ t ht
    | succ n ih =>
      intro t ht
      have hu_t : IntervalIntegrable u volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
          (hu.mono_set (Ioo_subset_Ioo_right ht.2))
      have hcont_x : ContinuousOn (fun s ↦ S.realOperator (t - s) (B (x s))) (uIcc 0 t) :=
        S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          (B.continuous.comp_continuousOn
            (hx_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)))
      have hcont_y : ContinuousOn (fun s ↦ S.realOperator (t - s) (B (y s))) (uIcc 0 t) :=
        S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          (B.continuous.comp_continuousOn
            (hy_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)))
      have hiiv_x := hu_t.smul_continuousOn hcont_x
      have hiiv_y := hu_t.smul_continuousOn hcont_y
      have hz_int : z t = ∫ s in (0 : ℝ)..t, u s • S.realOperator (t - s) (B (z s)) := by
        dsimp only [z]
        rw [hx_eq t ht, hy_eq t ht, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub hiiv_x hiiv_y]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [← smul_sub, ← map_sub, ← map_sub]
      have hu_abs_t : IntervalIntegrable (fun s ↦ |u s|) volume 0 t :=
        intervalIntegrable_abs_Ioo hu ht.1 ht.2
      let A : ℝ := C₀ * K ^ (n + 1) / (n ! : ℝ)
      have hA_iiv : IntervalIntegrable (fun s ↦ A * (F s ^ n * |u s|)) volume 0 t :=
        (hu_abs_t.continuousOn_mul
          ((hF_cont.pow n).mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2))).const_mul A
      have hpt : ∀ s ∈ Icc 0 t,
          ‖u s • S.realOperator (t - s) (B (z s))‖ ≤ A * (F s ^ n * |u s|) := fun s hs ↦ by
        have hS := hb.norm_le_mul_exp_max_zero_mul_of_le (t₀ := T) (sub_nonneg.mpr hs.2)
          (by linarith [hs.1, ht.2])
        have hzs := ih s ⟨hs.1, hs.2.trans ht.2⟩
        calc ‖u s • S.realOperator (t - s) (B (z s))‖
            = |u s| * ‖S.realOperator (t - s) (B (z s))‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ |u s| * (‖S.realOperator (t - s)‖ * (‖B‖ * ‖z s‖)) :=
              mul_le_mul_of_nonneg_left
                (((S.realOperator (t - s)).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)))
                (abs_nonneg _)
          _ ≤ |u s| * (M * Real.exp (max ω 0 * T) * (‖B‖ * (C₀ * (K * F s) ^ n / (n ! : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hS (mul_le_mul_of_nonneg_left hzs (norm_nonneg B))
                  (by positivity) (by positivity))
                (abs_nonneg _)
          _ = A * (F s ^ n * |u s|) := by
              simp only [A, K, mul_pow, pow_succ']; ring
      have hiiv_z : IntervalIntegrable (fun s ↦ u s • S.realOperator (t - s) (B (z s)))
          volume 0 t :=
        (hiiv_x.sub hiiv_y).congr fun s _ ↦ by
          simp only [z, ← smul_sub, ← map_sub]
      calc ‖z t‖
          = ‖∫ s in (0 : ℝ)..t, u s • S.realOperator (t - s) (B (z s))‖ := congrArg norm hz_int
        _ ≤ ∫ s in (0 : ℝ)..t, ‖u s • S.realOperator (t - s) (B (z s))‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, A * (F s ^ n * |u s|) :=
            intervalIntegral.integral_mono_on ht.1 hiiv_z.norm hA_iiv hpt
        _ = A * ∫ s in (0 : ℝ)..t, F s ^ n * |u s| := intervalIntegral.integral_const_mul A _
        _ = A * (F t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
            rw [intervalIntegral_primitive_pow_mul hu_abs ht.1 ht.2 n]
        _ = C₀ * (K * F t) ^ (n + 1) / ((n + 1)! : ℝ) := by
            simp only [A, Nat.factorial_succ, Nat.cast_mul, mul_pow]; ring
  intro t ht
  have htend : Tendsto (fun n : ℕ ↦ C₀ * (K * F t) ^ n / (n ! : ℝ)) atTop (𝓝 0) := by
    have h0 := (Real.summable_pow_div_factorial (K * F t)).tendsto_atTop_zero.const_mul C₀
    simpa only [mul_zero, mul_div_assoc] using h0
  have hle0 : ‖z t‖ ≤ 0 := ge_of_tendsto htend (Eventually.of_forall fun n ↦ hiter n t ht)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

/-- Any continuous solution on `[0, T]` to the bilinear Duhamel equation coincides with
`volterraTrajectory` on `[0, T]`. -/
theorem eqOn_volterraTrajectory_of_eq_duhamel
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H) (x₀ : H)
    {T : ℝ} {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    {x : ℝ → H} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_eq : ∀ t ∈ Icc 0 T, x t = S.realOperator t x₀ +
      ∫ s in (0 : ℝ)..t, u s • S.realOperator (t - s) (B (x s))) :
    EqOn x (volterraTrajectory S B x₀ u) (Icc 0 T) :=
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
  eqOn_of_eq_duhamel S B x₀ (hu.integrable one_le_two) hx_cont
    (continuousOn_volterraTrajectory S B x₀ hu) hx_eq
    fun _ ht ↦ volterraTrajectory_eq_duhamel S B x₀ hu ht

/-- When `u` is continuous on `[0, ∞)`, `volterraTrajectory S B x₀ u` is an inhomogeneous mild
solution of `x'(t) = A x(t) + u(t) B x(t)` with initial state `x₀` in the sense of
`TauCeti.Semigroups.IsInhomogeneousMildSolution`. -/
theorem isInhomogeneousMildSolution_volterraTrajectory
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (B : H →L[ℝ] H) (x₀ : H)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici 0)) :
    TauCeti.Semigroups.IsInhomogeneousMildSolution S.generator
      (fun s ↦ u s • B (volterraTrajectory S B x₀ u s)) x₀ (volterraTrajectory S B x₀ u) := by
  have hu_int : ∀ T : ℝ, 0 ≤ T → IntegrableOn u (Ioo 0 T) volume := fun T _ ↦
    ((hu.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hcont_Ici : ContinuousOn (volterraTrajectory S B x₀ u) (Set.Ici 0) := by
    intro t₀ ht₀
    have hT : 0 ≤ t₀ + 1 := by linarith [mem_Ici.mp ht₀]
    have hcont_Icc := continuousOn_volterraTrajectory_of_integrableOn S B x₀ (hu_int (t₀ + 1) hT)
      t₀ ⟨mem_Ici.mp ht₀, by linarith⟩
    refine hcont_Icc.mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio (t₀ + 1), Iio_mem_nhds (by linarith), fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
  have hf_cont : ContinuousOn (fun s ↦ u s • B (volterraTrajectory S B x₀ u s)) (Set.Ici 0) :=
    hu.smul (B.continuous.comp_continuousOn hcont_Ici)
  refine (TauCeti.Semigroups.isInhomogeneousMildSolution_iff_eqOn_duhamel hf_cont).mpr
    ⟨hcont_Ici, fun t ht ↦ ?_⟩
  rw [volterraTrajectory_eq_duhamel_of_integrableOn S B x₀ (hu_int t ht) ⟨ht, le_rfl⟩,
    S.duhamel_eq_add_intervalIntegral _ x₀ ht]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  exact ((S.realOperator (t - s)).map_smul (u s) (B (volterraTrajectory S B x₀ u s))).symm

end ConvergenceAndDuhamel

end Papers.arxiv_2403_06029

end

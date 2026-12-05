module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Bonet, "Ces\`aro operators on the
   space of analytic functions with logarithmic growth", arXiv:2409.11371,
   https://arxiv.org/abs/2409.11371v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11371.CesaroLogContinuity
public import Papers.arxiv_2409_11371.CesaroOperator
public import Papers.arxiv_2409_11371.DiscHolomorphic
public import Papers.arxiv_2409_11371.InductiveLimits
public import Papers.arxiv_2409_11371.LogGrowthSpace
public import Papers.arxiv_2409_11371.WeightedSpaces

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2409_11371.CesaroIntegrals
import Papers.arxiv_2409_11371.CesaroResolvent

/-!
# Point Spectrum and Right Half-Plane Spectrum of $\mathsf{C}$ on $VH(\mathbb{D})$

This module formalizes the point spectrum of the classical Cesàro operator $\mathsf{C}$ on
$H(\mathbb{D})$ and $VH(\mathbb{D})$ (Theorem 2.4(i): $\sigma_{\mathrm{pt}}(\mathsf{C};
VH(\mathbb{D})) = \emptyset$) as well as the spectral inclusion
$\{0\} \cup \{1/(n+1) : n \in \mathbb{N}\} \cup
\{\lambda \in \mathbb{C} : \mathrm{Re}\,\lambda > 0\} \subseteq \sigma(\mathsf{C}; VH(\mathbb{D}))$
from Section 2 of José Bonet's *Cesàro operators on the space of analytic functions with
logarithmic growth* (`arXiv:2409.11371`) under standard Lean axioms.

## Main declarations

* `cesaroEigenvector`, `cesaroHolomorphicCLM_cesaroEigenvector`,
  `pointSpectrum_cesaroHolomorphicCLM`, `cesaroEigenvector_notMem_korenblumInfty`:
  the eigenvectors $e_n(z) = z^n (1 - z)^{-(n+1)}$ of $\mathsf{C}$ on $H(\mathbb{D})$ with
  eigenvalues $1/(n+1)$ and their failure to belong to $A^{-1/2}$ or $VH(\mathbb{D})$.
* `pointSpectrum_cesaroLogCLM`:
  Theorem 2.4(i) ($\sigma_{\mathrm{pt}}(\mathsf{C}; VH(\mathbb{D})) = \emptyset$).
* `zero_mem_lchsSpectrum_cesaroLogCLM`, `inv_nat_succ_mem_lchsSpectrum_cesaroLogCLM`,
  `mem_lchsSpectrum_cesaroLogCLM_of_re_pos`:
  membership of $0$, $1/(n+1)$, and $\{\mathrm{Re}\,\lambda > 0\}$ in
  $\sigma(\mathsf{C}; VH(\mathbb{D}))$ via explicit inverse failure and Beta-integral asymptotics.

## Source correspondence

* `main.tex`, Section 2 (lines 308–328):
  Theorem `spectrumCesaro` part `(i)` (`pointSpectrum_cesaroLogCLM`) and the spectrum inclusion
  $\{0\} \cup \{\mathrm{Re}\,\lambda > 0\} \subseteq \sigma(\mathsf{C}; VH(\mathbb{D}))$ in part
  `(ii)` (`zero_mem_lchsSpectrum_cesaroLogCLM`, `inv_nat_succ_mem_lchsSpectrum_cesaroLogCLM`,
  `mem_lchsSpectrum_cesaroLogCLM_of_re_pos`).

## Formalization Notes

* `main.tex`, line 327:
  1. For $\mathrm{Re}\,\lambda > 0$ with $\lambda \notin \{1/(n+1) : n \in \mathbb{N}\}$, the
     resolvent equation for $\lambda I - \mathsf{C}$ is $(\lambda I - \mathsf{C}) e_\lambda = 1$
     (equivalently $(\lambda \mathsf{C} - I) e_\lambda = -1$, rather than
     $(\lambda \mathsf{C} - I) e_\lambda = 1$).
  2. The integer $m \in \mathbb{N}$ satisfies $m \le \mathrm{Re}(1/\lambda) < m + 1$ rather than
     $m < \mathrm{Re}(1/\lambda) < m + 1$.
  See `Papers/arxiv_2409_11371/ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2409_11371

open Bornology Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped BigOperators ComplexOrder Interval NNReal Real

private lemma taylorCoeff_sub_cesaro (lam : ℂ) (f : HolomorphicOnDisc) (k : ℕ) :
    taylorCoeff (lam • f - cesaroHolomorphicCLM f) k =
      lam * taylorCoeff f k -
        (∑ j ∈ Finset.range k, taylorCoeff f j + taylorCoeff f k) / (((k + 1 : ℕ) : ℂ)) := by
  rw [← taylorCoeffCLM_apply, map_sub, map_smul, smul_eq_mul, taylorCoeffCLM_apply,
    taylorCoeffCLM_apply, taylorCoeff_cesaroHolomorphicCLM, Finset.sum_range_succ]

private lemma inv_nat_succ_ne_inv_nat_succ {m n : ℕ} (hmn : m ≠ n) :
    (1 / (((m + 1 : ℕ) : ℂ))) - (1 / (((n + 1 : ℕ) : ℂ))) ≠ 0 := by
  intro hsub
  have heq : (((m + 1 : ℕ) : ℂ)) = (((n + 1 : ℕ) : ℂ)) := by
    simpa using congrArg Inv.inv (sub_eq_zero.mp hsub)
  have : m + 1 = n + 1 := Nat.cast_injective heq
  exact hmn (by omega)

private lemma norm_ofReal_lt_one_of_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖(r : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1

/-! ### Part 1: Eigenvectors on $H(\mathbb{D})$ and Theorem 2.4(i) -/

section CesaroPointSpectrum

/-- The $n$-th eigenvector $e_n(z) = z^n (1 - z)^{-(n+1)}$ ($n \in \mathbb{N}$) of the classical
Cesàro operator on $H(\mathbb{D})$, corresponding to eigenvalue $1 / (n + 1)$. -/
noncomputable def cesaroEigenvector (n : ℕ) : HolomorphicOnDisc :=
  ofHolomorphicOn (fun z : ℂ ↦ z ^ n * (1 - z)⁻¹ ^ (n + 1)) fun _ hz ↦ by
    have hinv : DifferentiableAt ℂ (fun w : ℂ ↦ ((1 : ℂ) - w)⁻¹) _ :=
      ((differentiableAt_const 1).sub differentiableAt_id).inv
        (one_sub_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz))
    exact ((differentiableAt_id.pow n).mul (hinv.pow (n + 1))).differentiableWithinAt

/-- Pointwise evaluation of `cesaroEigenvector n` on $\mathbb{D}$. -/
@[simp, grind =]
theorem toFunC_cesaroEigenvector (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC (cesaroEigenvector n) z = z ^ n * (1 - z)⁻¹ ^ (n + 1) :=
  toFunC_ofHolomorphicOn _ _ hz

/-- `cesaroEigenvector n` is nonzero in $H(\mathbb{D})$. -/
theorem cesaroEigenvector_ne_zero (n : ℕ) : cesaroEigenvector n ≠ 0 := by
  intro hzero
  have hval := congrArg (fun f ↦ toFunC f ((1 / 2 : ℝ) : ℂ)) hzero
  have hhalf : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 :=
    norm_ofReal_lt_one_of_nonneg (by norm_num) (by norm_num)
  rw [toFunC_cesaroEigenvector n hhalf, toFunC_zero] at hval
  exact mul_ne_zero (pow_ne_zero n (Complex.ofReal_ne_zero.mpr (by norm_num)))
    (pow_ne_zero (n + 1) (inv_ne_zero (one_sub_ne_zero_of_norm_lt_one hhalf))) hval

/-- Eigenvalue equation $\mathsf{C}(e_n) = \frac{1}{n+1} e_n$ in $H(\mathbb{D})$. -/
theorem cesaroHolomorphicCLM_cesaroEigenvector (n : ℕ) :
    cesaroHolomorphicCLM (cesaroEigenvector n) =
      (1 / (((n + 1 : ℕ) : ℂ))) • cesaroEigenvector n := by
  let c : ℂ := 1 / (((n + 1 : ℕ) : ℂ))
  have hn1 : (((n + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  let D : ℂ → ℂ := fun w ↦
    w * toFunC (cesaroHolomorphicCLM (cesaroEigenvector n)) w -
      c * (w * toFunC (cesaroEigenvector n) w)
  have hD_diff : DifferentiableOn ℂ D (ball (0 : ℂ) 1) :=
    (differentiable_id.differentiableOn.mul
      (differentiableOn_toFunC (cesaroHolomorphicCLM (cesaroEigenvector n)))).sub
      ((differentiableOn_const c).mul
        (differentiable_id.differentiableOn.mul (differentiableOn_toFunC (cesaroEigenvector n))))
  have hD_deriv : ∀ w ∈ ball (0 : ℂ) 1, deriv D w = 0 := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1w0 : 1 - w ≠ 0 := one_sub_ne_zero_of_norm_lt_one hw1
    have hc_lhs := hasDerivAt_mul_toFunC_cesaroHolomorphicCLM (cesaroEigenvector n) hw1
    rw [toFunC_cesaroEigenvector n hw1] at hc_lhs
    have heq_rhs : (fun u : ℂ ↦ u * toFunC (cesaroEigenvector n) u) =ᶠ[𝓝 w]
        fun u : ℂ ↦ u ^ (n + 1) * (1 - u)⁻¹ ^ (n + 1) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      rw [toFunC_cesaroEigenvector n (mem_ball_zero_iff.mp hu), pow_succ']; ring
    have h1u : HasDerivAt (fun u : ℂ ↦ (1 : ℂ) - u) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub (1 : ℂ)
    have hpow1 : HasDerivAt (fun u : ℂ ↦ u ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * w ^ n) w :=
      hasDerivAt_pow (n + 1) w
    have hmul_deriv : HasDerivAt (fun u : ℂ ↦ u ^ (n + 1) * (1 - u)⁻¹ ^ (n + 1)) _ w :=
      hpow1.mul ((h1u.inv h1w0).pow (n + 1))
    have hrhs_at : HasDerivAt (fun u : ℂ ↦ u * toFunC (cesaroEigenvector n) u)
        (((n + 1 : ℕ) : ℂ) * (w ^ n * (1 - w)⁻¹ ^ (n + 1) / (1 - w))) w := by
      refine (hmul_deriv.congr_of_eventuallyEq heq_rhs).congr_deriv ?_
      rw [Pi.inv_apply, Nat.add_sub_cancel, pow_succ ((1 - w)⁻¹) n]; field_simp [h1w0]; ring
    have hrhs_c : HasDerivAt (fun u : ℂ ↦ c * (u * toFunC (cesaroEigenvector n) u))
        (w ^ n * (1 - w)⁻¹ ^ (n + 1) / (1 - w)) w := by
      refine (hrhs_at.const_mul c).congr_deriv ?_; dsimp [c]; field_simp [hn1, h1w0]
    exact (hc_lhs.sub hrhs_c).deriv.trans (sub_self _)
  ext z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [toFunC_cesaroHolomorphicCLM_zero, toFunC_smul]
    rcases n with _ | k
    · dsimp [c]; rw [toFunC_cesaroEigenvector 0 (by simp)]; simp
    · rw [toFunC_cesaroEigenvector (k + 1) (by simp)]; simp
  · have hDz := eq_zero_of_deriv_eq_zero_on_ball hD_diff hD_deriv (by dsimp [D]; simp) hz
    have hmul : z * toFunC (cesaroHolomorphicCLM (cesaroEigenvector n)) z =
        z * toFunC (c • cesaroEigenvector n) z := by
      rw [toFunC_smul, sub_eq_zero.mp hDz]; ring
    exact mul_left_cancel₀ hz0 hmul

/-- If $\lambda \notin \{1/(n+1) : n \in \mathbb{N}\}$, then $\lambda I - \mathsf{C}$ is
injective on $H(\mathbb{D})$. -/
theorem injective_sub_cesaroHolomorphicCLM {lam : ℂ}
    (hlam : ∀ n : ℕ, lam ≠ 1 / (((n + 1 : ℕ) : ℂ))) :
    Function.Injective
      (lam • ContinuousLinearMap.id ℂ HolomorphicOnDisc - cesaroHolomorphicCLM) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply ext_taylorCoeff
  intro n
  rw [taylorCoeff_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hcoeff := congrArg (fun g ↦ taylorCoeff g n) hf
    change taylorCoeff (lam • f - cesaroHolomorphicCLM f) n = taylorCoeff 0 n at hcoeff
    rw [taylorCoeff_sub_cesaro, taylorCoeff_zero,
      Finset.sum_eq_zero fun k hk ↦ ih k (Finset.mem_range.mp hk), zero_add] at hcoeff
    have hfac : (lam - 1 / (((n + 1 : ℕ) : ℂ))) * taylorCoeff f n = 0 := by
      calc (lam - 1 / (((n + 1 : ℕ) : ℂ))) * taylorCoeff f n
          = lam * taylorCoeff f n - taylorCoeff f n / (((n + 1 : ℕ) : ℂ)) := by ring
        _ = 0 := hcoeff
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (hlam n))

/-- Every eigenvector of $\mathsf{C}$ on $H(\mathbb{D})$ for eigenvalue $1/(n+1)$ is a scalar
multiple of `cesaroEigenvector n`. -/
theorem exists_smul_cesaroEigenvector_of_eq {n : ℕ} {f : HolomorphicOnDisc}
    (hf : cesaroHolomorphicCLM f = (1 / (((n + 1 : ℕ) : ℂ))) • f) :
    ∃ c : ℂ, c • cesaroEigenvector n = f := by
  have hvanish : ∀ g : HolomorphicOnDisc,
      cesaroHolomorphicCLM g = (1 / (((n + 1 : ℕ) : ℂ))) • g →
      taylorCoeff g n = 0 → g = 0 := by
    intro g hg hgn
    apply ext_taylorCoeff; intro m; rw [taylorCoeff_zero]
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hmn : m = n
      · exact hmn ▸ hgn
      · have heig := congrArg (fun u ↦ taylorCoeff u m) hg
        rw [taylorCoeff_cesaroHolomorphicCLM, taylorCoeff_smul, Finset.sum_range_succ,
          Finset.sum_eq_zero fun k hk ↦ ih k (Finset.mem_range.mp hk), zero_add] at heig
        have hprod : ((1 / (((m + 1 : ℕ) : ℂ))) - (1 / (((n + 1 : ℕ) : ℂ)))) *
            taylorCoeff g m = 0 := by
          calc ((1 / (((m + 1 : ℕ) : ℂ))) - (1 / (((n + 1 : ℕ) : ℂ)))) * taylorCoeff g m
              = taylorCoeff g m / (((m + 1 : ℕ) : ℂ)) -
                  (1 / (((n + 1 : ℕ) : ℂ))) * taylorCoeff g m := by ring
            _ = 0 := sub_eq_zero.mpr heig
        exact (mul_eq_zero.mp hprod).resolve_left (inv_nat_succ_ne_inv_nat_succ hmn)
  have hen_coeff : taylorCoeff (cesaroEigenvector n) n ≠ 0 :=
    fun h0 ↦ cesaroEigenvector_ne_zero n (hvanish _ (cesaroHolomorphicCLM_cesaroEigenvector n) h0)
  let c : ℂ := taylorCoeff f n / taylorCoeff (cesaroEigenvector n) n
  let h : HolomorphicOnDisc := f - c • cesaroEigenvector n
  have hh_eig : cesaroHolomorphicCLM h = (1 / (((n + 1 : ℕ) : ℂ))) • h := by
    dsimp [h]
    rw [map_sub, map_smul, hf, cesaroHolomorphicCLM_cesaroEigenvector, smul_sub, smul_comm]
  have hh_n : taylorCoeff h n = 0 := by
    dsimp [h, c]
    rw [← taylorCoeffCLM_apply, map_sub, map_smul, smul_eq_mul, taylorCoeffCLM_apply,
      taylorCoeffCLM_apply, div_mul_cancel₀ _ hen_coeff, sub_self]
  exact ⟨c, (sub_eq_zero.mp (hvanish h hh_eig hh_n)).symm⟩

/-- Point spectrum of $\mathsf{C}$ on $H(\mathbb{D})$:
$\sigma_{\mathrm{pt}}(\mathsf{C}; H(\mathbb{D})) = \{1/(n+1) : n \in \mathbb{N}\}$. -/
theorem pointSpectrum_cesaroHolomorphicCLM :
    pointSpectrum cesaroHolomorphicCLM = {lam : ℂ | ∃ n : ℕ, lam = 1 / (((n + 1 : ℕ) : ℂ))} := by
  ext lam; rw [mem_pointSpectrum_iff_exists_ne_zero]; simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf0, hfeig⟩; by_contra! hall
    exact hf0 (injective_sub_cesaroHolomorphicCLM hall (by simp [hfeig]))
  · rintro ⟨n, rfl⟩
    exact ⟨cesaroEigenvector n, cesaroEigenvector_ne_zero n,
      cesaroHolomorphicCLM_cesaroEigenvector n⟩

/-- None of the eigenvectors $e_n(z) = z^n(1-z)^{-(n+1)}$ belong to the Korenblum space
$A^{-1/2}$. -/
theorem cesaroEigenvector_notMem_korenblumInfty (n : ℕ) :
    ¬ MemWeightedInfty (korenblumWeight (1 / 2)) (cesaroEigenvector n) := by
  intro hmem
  obtain ⟨C, hC⟩ := memWeightedInfty_iff.mp hmem
  let M : ℝ := max C 0 + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min (1 / 2) ((2 ^ n * M)⁻¹ ^ 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  let r : ℝ := 1 - δ
  have hr_half : 1 / 2 ≤ r := by dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr_norm : ‖(r : ℂ)‖ < 1 := norm_ofReal_lt_one_of_nonneg hr_pos.le hr1
  have hbd := hC (r : ℂ) hr_norm
  have h1rc : (1 : ℂ) - (r : ℂ) = (δ : ℂ) := by dsimp [r]; push_cast; ring
  rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le, korenblumWeight_apply,
    toFunC_cesaroEigenvector n hr_norm, show 1 - r = δ by dsimp [r]; ring, norm_mul, norm_pow,
    norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, h1rc,
    Complex.norm_real, Real.norm_of_nonneg hδ_pos.le] at hbd
  have hδ_half_pow : (1 / 2 : ℝ) ^ n ≤ r ^ n := pow_le_pow_left₀ (by norm_num) hr_half n
  have hδ_pow_ge : δ⁻¹ ^ 1 ≤ δ⁻¹ ^ (n + 1) :=
    pow_le_pow_right₀ ((one_le_inv₀ hδ_pos).mpr (by linarith)) (by omega)
  have hsqrt : δ ^ (1 / 2 : ℝ) * δ⁻¹ = (δ ^ (1 / 2 : ℝ))⁻¹ := by
    have hsq : δ ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) = δ := by rw [← Real.rpow_add hδ_pos]; norm_num
    have hs0 : δ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hδ_pos _).ne'
    have hinv_eq : δ⁻¹ = (δ ^ (1 / 2 : ℝ))⁻¹ * (δ ^ (1 / 2 : ℝ))⁻¹ := by
      conv_lhs => rw [← hsq]
      rw [mul_inv_rev]
    rw [hinv_eq, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  have hsqrt_le : δ ^ (1 / 2 : ℝ) ≤ (2 ^ n * M)⁻¹ := by
    have hrpow := Real.rpow_le_rpow hδ_pos.le (min_le_right _ _ : δ ≤ (2 ^ n * M)⁻¹ ^ 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hsq : ((2 ^ n * M)⁻¹ ^ 2) ^ (1 / 2 : ℝ) = (2 ^ n * M)⁻¹ := by
      rw [← Real.rpow_natCast ((2 ^ n * M)⁻¹) 2, ← Real.rpow_mul (by positivity)]; norm_num
    rwa [hsq] at hrpow
  have hinv_ge : 2 ^ n * M ≤ (δ ^ (1 / 2 : ℝ))⁻¹ := by
    have h1 := inv_anti₀ (Real.rpow_pos_of_pos hδ_pos _) hsqrt_le; rwa [inv_inv] at h1
  have hlow : M ≤ δ ^ (1 / 2 : ℝ) * (r ^ n * δ⁻¹ ^ (n + 1)) := by
    calc M = (1 / 2 : ℝ) ^ n * (2 ^ n * M) := by
          rw [one_div, inv_pow, inv_mul_cancel_left₀ (by positivity)]
      _ ≤ r ^ n * (δ ^ (1 / 2 : ℝ))⁻¹ :=
          mul_le_mul hδ_half_pow hinv_ge (by positivity) (pow_nonneg hr_pos.le n)
      _ = (δ ^ (1 / 2 : ℝ) * δ⁻¹) * r ^ n := by rw [hsqrt, mul_comm]
      _ ≤ (δ ^ (1 / 2 : ℝ) * δ⁻¹ ^ (n + 1)) * r ^ n := by gcongr; simpa using hδ_pow_ge
      _ = δ ^ (1 / 2 : ℝ) * (r ^ n * δ⁻¹ ^ (n + 1)) := by ring
  have hC_lt : C < M := lt_of_le_of_lt (le_max_left C 0) (by dsimp [M]; linarith)
  linarith

/-- The point spectrum of the classical Cesàro operator $\mathsf{C}$ on $VH(\mathbb{D})$ is
empty: $\sigma_{\mathrm{pt}}(\mathsf{C}; VH(\mathbb{D})) = \emptyset$. -/
theorem pointSpectrum_cesaroLogCLM : pointSpectrum cesaroLogCLM = ∅ := by
  ext lam; simp only [mem_empty_iff_false, iff_false]; rw [mem_pointSpectrum_iff_exists_ne_zero]
  rintro ⟨f, hf0, hfeig⟩
  have hf_hol : f.toHolomorphic ≠ 0 := fun h ↦ hf0 (LogGrowthHolomorphic.ext h)
  have heig_hol : cesaroHolomorphicCLM f.toHolomorphic = lam • f.toHolomorphic := by
    simpa [toHolomorphic_cesaroLogCLM] using congrArg LogGrowthHolomorphic.toHolomorphic hfeig
  have hlam_pt : lam ∈ pointSpectrum cesaroHolomorphicCLM :=
    mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨f.toHolomorphic, hf_hol, heig_hol⟩
  rw [pointSpectrum_cesaroHolomorphicCLM] at hlam_pt
  obtain ⟨n, rfl⟩ := hlam_pt
  obtain ⟨c, hc⟩ := exists_smul_cesaroEigenvector_of_eq heig_hol
  have hc0 : c ≠ 0 := by rintro rfl; exact hf_hol (by rw [← hc, zero_smul])
  have hf_mem := memWeightedInfty_korenblum_of_mem_logGrowth (by norm_num : (0 : ℝ) < 1 / 2) f
  rw [← hc] at hf_mem
  obtain ⟨C, hC⟩ := memWeightedInfty_iff.mp hf_mem
  refine cesaroEigenvector_notMem_korenblumInfty n
    (memWeightedInfty_iff.mpr ⟨C / ‖c‖, fun z hz ↦ ?_⟩)
  have hz_bd := hC z hz; rw [toFunC_smul, norm_mul] at hz_bd
  rw [le_div_iff₀' (norm_pos_iff.mpr hc0)]
  linarith [show ‖c‖ * (korenblumWeight (1 / 2) ‖z‖ * ‖toFunC (cesaroEigenvector n) z‖) =
    korenblumWeight (1 / 2) ‖z‖ * (‖c‖ * ‖toFunC (cesaroEigenvector n) z‖) by ring]

end CesaroPointSpectrum

/-! ### Part 2: Spectral membership of $0$, $1/(n+1)$, and $\{\mathrm{Re}\,\lambda > 0\}$ -/

section RightHalfPlaneSpectrum

private lemma one_add_mem_slitPlane_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    (1 : ℂ) + z ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hre : -‖z‖ ≤ z.re := neg_le_of_abs_le (Complex.abs_re_le_norm z)
  rw [Complex.add_re, Complex.one_re]; linarith

private noncomputable def logOneAddHolomorphic : HolomorphicOnDisc :=
  ofHolomorphicOn (fun z : ℂ ↦ Complex.log (1 + z)) fun _ hz ↦
    (((differentiableAt_const 1).add differentiableAt_id).clog
      (one_add_mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.mp hz))).differentiableWithinAt

private lemma toFunC_logOneAddHolomorphic {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC logOneAddHolomorphic z = Complex.log (1 + z) :=
  toFunC_ofHolomorphicOn _ _ hz

private lemma memWeightedInfty_logOneAddHolomorphic :
    MemWeightedInfty (logWeight 0) logOneAddHolomorphic := by
  let C₀ : ℝ := Real.log 2 + Real.pi
  have hC₀ : 0 ≤ C₀ := add_nonneg (Real.log_nonneg (by norm_num)) Real.pi_pos.le
  refine memWeightedInfty_iff.mpr ⟨1 + C₀, fun z hz ↦ ?_⟩
  rw [logWeight_zero, toFunC_logOneAddHolomorphic hz]
  have h1z_pos : 0 < 1 - ‖z‖ := by linarith
  have h1z_le : 1 - ‖z‖ ≤ ‖(1 : ℂ) + z‖ := by
    simpa [sub_neg_eq_add] using norm_sub_norm_le (1 : ℂ) (-z)
  have hnorm_lt2 : ‖(1 : ℂ) + z‖ ≤ 2 := (norm_add_le 1 z).trans (by rw [norm_one]; linarith)
  have hlog_bd : |Real.log ‖(1 : ℂ) + z‖| ≤ -Real.log (1 - ‖z‖) + Real.log 2 := by
    have hlow := Real.log_le_log h1z_pos h1z_le
    have hhigh := Real.log_le_log (h1z_pos.trans_le h1z_le) hnorm_lt2
    have hneg_nn : 0 ≤ -Real.log (1 - ‖z‖) := by
      have := Real.log_nonpos h1z_pos.le (by linarith [norm_nonneg z]); linarith
    rw [abs_le]; exact ⟨by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)], by linarith⟩
  have hclog_bd : ‖Complex.log (1 + z)‖ ≤ -Real.log (1 - ‖z‖) + C₀ := by
    have hdecomp : Complex.log (1 + z) =
        (Real.log ‖1 + z‖ : ℂ) + (Complex.arg (1 + z) : ℂ) * Complex.I := rfl
    calc ‖Complex.log (1 + z)‖
        ≤ ‖(Real.log ‖1 + z‖ : ℂ)‖ + ‖(Complex.arg (1 + z) : ℂ) * Complex.I‖ := by
          rw [hdecomp]; exact norm_add_le _ _
      _ = |Real.log ‖1 + z‖| + |Complex.arg (1 + z)| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_I, mul_one]
      _ ≤ (-Real.log (1 - ‖z‖) + Real.log 2) + Real.pi :=
          add_le_add hlog_bd (Complex.abs_arg_le_pi _)
      _ = -Real.log (1 - ‖z‖) + C₀ := by dsimp [C₀]; ring
  rcases le_or_gt ‖z‖ (1 - Real.exp (-1)) with hle | hgt
  · rw [logBaseWeight_eq_one_of_le hle, one_mul]
    have := Real.log_le_log (Real.exp_pos (-1)) (by linarith : Real.exp (-1) ≤ 1 - ‖z‖)
    rw [Real.log_exp] at this; linarith
  · rw [logBaseWeight_eq_inv_neg_log_of_ge hgt.le hz]
    have hlog_ge1 : 1 ≤ -Real.log (1 - ‖z‖) := by
      have := Real.log_le_log h1z_pos (by linarith : 1 - ‖z‖ ≤ Real.exp (-1))
      rw [Real.log_exp] at this; linarith
    calc (-Real.log (1 - ‖z‖))⁻¹ * ‖Complex.log (1 + z)‖
        ≤ (-Real.log (1 - ‖z‖))⁻¹ * (-Real.log (1 - ‖z‖) + C₀) :=
          mul_le_mul_of_nonneg_left hclog_bd (by positivity)
      _ = 1 + (-Real.log (1 - ‖z‖))⁻¹ * C₀ := by rw [mul_add, inv_mul_cancel₀ (by linarith)]
      _ ≤ 1 + 1 * C₀ := by gcongr; exact inv_le_one_of_one_le₀ hlog_ge1
      _ = 1 + C₀ := by rw [one_mul]

private lemma toFunC_cesaroHolomorphicInvMap_logOneAdd {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC (cesaroHolomorphicInvMap logOneAddHolomorphic) z =
      (1 - z) * Complex.log (1 + z) + z * (1 - z) / (1 + z) := by
  rw [toFunC_cesaroHolomorphicInvMap _ hz]
  have heq : (fun w : ℂ ↦ w * toFunC logOneAddHolomorphic w) =ᶠ[𝓝 z]
      fun w : ℂ ↦ w * Complex.log (1 + w) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    rw [toFunC_logOneAddHolomorphic (mem_ball_zero_iff.mp hw)]
  have h1z := one_add_mem_slitPlane_of_norm_lt_one hz
  have h1z0 : (1 : ℂ) + z ≠ 0 := Complex.slitPlane_ne_zero h1z
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w)) ((1 : ℂ) / (1 + z)) z := by
    simpa using ((hasDerivAt_id z).const_add (1 : ℂ)).clog h1z
  rw [((hasDerivAt_id z).mul hlog |>.congr_of_eventuallyEq heq).deriv]
  simp only [id_eq]; field_simp [h1z0]

/-- $0 \in \sigma(\mathsf{C}; VH(\mathbb{D}))$: $\log(1 + z) \in VH(\mathbb{D})$, whereas
$\mathsf{C}^{-1}(\log(1 + z)) = (1 - z)\log(1 + z) + z\frac{1 - z}{1 + z} \notin VH(\mathbb{D})$. -/
theorem zero_mem_lchsSpectrum_cesaroLogCLM : (0 : ℂ) ∈ lchsSpectrum cesaroLogCLM := by
  rw [mem_lchsSpectrum_iff, mem_lchsResolventSet_iff_exists_inv]
  rintro ⟨R, hR1, _⟩
  let h : LogGrowthHolomorphic :=
    ⟨⟨logOneAddHolomorphic,
      mem_logGrowthSubmodule_iff.mpr ⟨0, memWeightedInfty_logOneAddHolomorphic⟩⟩⟩
  have hRh := DFunLike.congr_fun hR1 h
  simp only [ContinuousLinearMap.comp_apply, zero_smul, zero_sub,
    ContinuousLinearMap.id_apply] at hRh
  have hinv_eq : (-R h).toHolomorphic = cesaroHolomorphicInvMap logOneAddHolomorphic := by
    apply bijective_cesaroHolomorphicCLM.injective
    have hc := congrArg LogGrowthHolomorphic.toHolomorphic hRh
    simp only [neg_apply, LogGrowthHolomorphic.toHolomorphic_neg, toHolomorphic_cesaroLogCLM] at hc
    rw [LogGrowthHolomorphic.toHolomorphic_neg, map_neg, hc,
      cesaroHolomorphicCLM_cesaroHolomorphicInvMap]
    rfl
  obtain ⟨k, C, hC⟩ : ∃ k : ℕ, ∃ C : ℝ, ∀ z : ℂ, ‖z‖ < 1 →
      logWeight k ‖z‖ * ‖toFunC (cesaroHolomorphicInvMap logOneAddHolomorphic) z‖ ≤ C := by
    obtain ⟨k, hk⟩ := exists_step_of_mem (-R h); rw [hinv_eq] at hk
    exact ⟨k, memWeightedInfty_iff.mp hk⟩
  let C_log : ℝ := (1 + (Real.log 2 + Real.pi)) * 2
  let M : ℝ := ((k + 2).factorial : ℝ) * (2 * max (C + C_log) 0 + 2)
  have hfac_ge1 : (1 : ℝ) ≤ ((k + 2).factorial : ℝ) :=
    Nat.one_le_cast.mpr (Nat.factorial_pos (k + 2))
  have hfac_pos : (0 : ℝ) < ((k + 2).factorial : ℝ) := by linarith
  have hM2 : 2 ≤ M := by have := le_max_right (C + C_log) 0; dsimp [M]; nlinarith
  have hM_pos : 0 < M := by linarith
  let r : ℝ := -(1 - Real.exp (-M))
  have hexp_pos : 0 < Real.exp (-M) := Real.exp_pos (-M)
  have hexp_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_lt : Real.exp (-M) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
  have hr_neg : r < 0 := by dsimp [r]; linarith
  have hr_norm_eq : ‖(r : ℂ)‖ = 1 - Real.exp (-M) := by
    rw [Complex.norm_real, Real.norm_of_nonpos hr_neg.le]; dsimp [r]; ring
  have hr_norm_lt : ‖(r : ℂ)‖ < 1 := by rw [hr_norm_eq]; linarith
  have hr_norm_ge : 1 - Real.exp (-1) ≤ ‖(r : ℂ)‖ := by rw [hr_norm_eq]; linarith
  have hbd := hC (r : ℂ) hr_norm_lt
  rw [logWeight_apply, logBaseWeight_eq_inv_neg_log_of_ge hr_norm_ge hr_norm_lt,
    hr_norm_eq, show -Real.log (1 - (1 - Real.exp (-M))) = M by
      rw [show 1 - (1 - Real.exp (-M)) = Real.exp (-M) by ring, Real.log_exp]; ring,
    toFunC_cesaroHolomorphicInvMap_logOneAdd hr_norm_lt] at hbd
  have h1plus : (1 : ℂ) + (r : ℂ) = ((Real.exp (-M) : ℝ) : ℂ) := by dsimp [r]; push_cast; ring
  have hlog_term : (M⁻¹) ^ (k + 1) * ‖(1 - (r : ℂ)) * Complex.log (1 + (r : ℂ))‖ ≤ C_log := by
    have hlog_r : (M⁻¹) * ‖Complex.log (1 + (r : ℂ))‖ ≤ 1 + (Real.log 2 + Real.pi) := by
      have hclog : Complex.log (1 + (r : ℂ)) = ((-M : ℝ) : ℂ) := by
        rw [h1plus, ← Complex.ofReal_log hexp_pos.le, Real.log_exp]
      rw [hclog, Complex.norm_real, Real.norm_of_nonpos (by linarith), neg_neg,
        inv_mul_cancel₀ hM_pos.ne']
      linarith [add_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) Real.pi_pos.le]
    have hpow_le : (M⁻¹) ^ (k + 1) ≤ M⁻¹ :=
      pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (Nat.succ_ne_zero k)
    have h1r_le2 : ‖(1 : ℂ) - (r : ℂ)‖ ≤ 2 :=
      (norm_sub_le 1 (r : ℂ)).trans (by rw [norm_one]; linarith)
    rw [norm_mul]
    calc (M⁻¹) ^ (k + 1) * (‖(1 : ℂ) - (r : ℂ)‖ * ‖Complex.log (1 + (r : ℂ))‖)
        = (M⁻¹) ^ (k + 1) * ‖Complex.log (1 + (r : ℂ))‖ * ‖(1 : ℂ) - (r : ℂ)‖ := by ring
      _ ≤ (M⁻¹ * ‖Complex.log (1 + (r : ℂ))‖) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)) h1r_le2
            (norm_nonneg _) (by positivity)
      _ ≤ C_log := mul_le_mul_of_nonneg_right hlog_r (by norm_num)
  have hrat_norm : ‖(r : ℂ) * (1 - (r : ℂ)) / (1 + (r : ℂ))‖ =
      (1 - Real.exp (-M)) * (2 - Real.exp (-M)) * Real.exp M := by
    have h1minus : (1 : ℂ) - (r : ℂ) = ((2 - Real.exp (-M) : ℝ) : ℂ) := by
      dsimp [r]; push_cast; ring
    rw [norm_div, norm_mul, hr_norm_eq, h1minus, h1plus, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hexp_pos.le, Real.exp_neg,
      div_inv_eq_mul]
  have hrat_low : (M⁻¹) ^ (k + 1) * ‖(r : ℂ) * (1 - (r : ℂ)) / (1 + (r : ℂ))‖ ≤ C + C_log := by
    have htri := norm_sub_le
      ((1 - (r : ℂ)) * Complex.log (1 + (r : ℂ)) + (r : ℂ) * (1 - (r : ℂ)) / (1 + (r : ℂ)))
      ((1 - (r : ℂ)) * Complex.log (1 + (r : ℂ)))
    rw [add_sub_cancel_left] at htri
    calc (M⁻¹) ^ (k + 1) * ‖(r : ℂ) * (1 - (r : ℂ)) / (1 + (r : ℂ))‖
        ≤ (M⁻¹) ^ (k + 1) *
            ‖(1 - (r : ℂ)) * Complex.log (1 + (r : ℂ)) + (r : ℂ) * (1 - (r : ℂ)) / (1 + (r : ℂ))‖ +
            (M⁻¹) ^ (k + 1) * ‖(1 - (r : ℂ)) * Complex.log (1 + (r : ℂ))‖ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri (by positivity)
      _ ≤ C + C_log := add_le_add hbd hlog_term
  have hexp_big : (M ^ (k + 1) * M) / ((k + 2).factorial : ℝ) ≤ Real.exp M := by
    simpa [pow_succ] using Real.pow_div_factorial_le_exp (x := M) hM_pos.le (k + 2)
  have hpre_ge : (1 / 2 : ℝ) ≤ (1 - Real.exp (-M)) * (2 - Real.exp (-M)) := by
    have hexp_le_half : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  have hcontra : max (C + C_log) 0 + 1 ≤ C + C_log := by
    have hmp : 0 < M ^ (k + 1) := pow_pos hM_pos (k + 1)
    calc max (C + C_log) 0 + 1
        = M / (2 * ((k + 2).factorial : ℝ)) := by
          dsimp [M]; field_simp [hfac_pos.ne']
      _ = (M⁻¹) ^ (k + 1) * ((1 / 2) * ((M ^ (k + 1) * M) / ((k + 2).factorial : ℝ))) := by
          rw [inv_pow]; field_simp [hmp.ne', hfac_pos.ne']
      _ ≤ (M⁻¹) ^ (k + 1) * ((1 - Real.exp (-M)) * (2 - Real.exp (-M)) * Real.exp M) := by gcongr
      _ ≤ C + C_log := by rwa [hrat_norm] at hrat_low
  linarith [le_max_left (C + C_log) 0]

/-- $1 / (n + 1) \in \sigma(\mathsf{C}; VH(\mathbb{D}))$ for every $n \in \mathbb{N}$: the
monomial $z^n$ is not in the range of $\frac{1}{n+1} I - \mathsf{C}$ on $H(\mathbb{D})$ or
$VH(\mathbb{D})$. -/
theorem inv_nat_succ_mem_lchsSpectrum_cesaroLogCLM (n : ℕ) :
    (1 / (((n + 1 : ℕ) : ℂ))) ∈ lchsSpectrum cesaroLogCLM := by
  rw [mem_lchsSpectrum_iff, mem_lchsResolventSet_iff_exists_inv]
  rintro ⟨R, hR1, _⟩
  let p : LogGrowthHolomorphic := LogGrowthHolomorphic.ofPolynomial (Polynomial.X ^ n)
  have hRp := DFunLike.congr_fun hR1 p
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hRp
  let f : HolomorphicOnDisc := (R p).toHolomorphic
  have hf_eq : (1 / (((n + 1 : ℕ) : ℂ))) • f - cesaroHolomorphicCLM f =
      ofPolynomial (Polynomial.X ^ n) := by
    simpa [f, p, toHolomorphic_cesaroLogCLM] using congrArg LogGrowthHolomorphic.toHolomorphic hRp
  have hf_lt : ∀ k < n, taylorCoeff f k = 0 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hcoeff := congrArg (fun g ↦ taylorCoeff g k) hf_eq
      rw [taylorCoeff_sub_cesaro, taylorCoeff_ofPolynomial, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne,
        Finset.sum_eq_zero fun j hj ↦ ih j (Finset.mem_range.mp hj)
          (Nat.lt_trans (Finset.mem_range.mp hj) hk),
        zero_add] at hcoeff
      have hprod : ((1 / (((n + 1 : ℕ) : ℂ))) - (1 / (((k + 1 : ℕ) : ℂ)))) *
          taylorCoeff f k = 0 := by
        calc ((1 / (((n + 1 : ℕ) : ℂ))) - (1 / (((k + 1 : ℕ) : ℂ)))) * taylorCoeff f k
            = (1 / (((n + 1 : ℕ) : ℂ))) * taylorCoeff f k -
                taylorCoeff f k / (((k + 1 : ℕ) : ℂ)) := by ring
          _ = 0 := hcoeff
      exact (mul_eq_zero.mp hprod).resolve_left (inv_nat_succ_ne_inv_nat_succ hk.ne')
  have hcoeff_n := congrArg (fun g ↦ taylorCoeff g n) hf_eq
  rw [taylorCoeff_sub_cesaro, taylorCoeff_ofPolynomial, Polynomial.coeff_X_pow,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    Finset.sum_eq_zero fun j hj ↦ hf_lt j (Finset.mem_range.mp hj), zero_add] at hcoeff_n
  have hzero_n : (1 / (((n + 1 : ℕ) : ℂ))) * taylorCoeff f n -
      taylorCoeff f n / (((n + 1 : ℕ) : ℂ)) = 0 := by ring
  rw [hzero_n] at hcoeff_n
  exact zero_ne_one hcoeff_n

private noncomputable def resPolyS (μ : ℂ) (k : ℕ) : ℂ :=
  ((k.factorial : ℕ) : ℂ) * μ / ∏ j ∈ Finset.range k, (((j + 1 : ℕ) : ℂ) - μ)

private noncomputable def resPolyCoeff (μ : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then μ / (1 - μ) else (μ / (((k + 1 : ℕ) : ℂ) - μ)) * resPolyS μ k

private lemma resPolyS_ne_zero {μ : ℂ} (hμ0 : μ ≠ 0)
    (hμ_nat : ∀ n : ℕ, (((n + 1 : ℕ) : ℂ) - μ) ≠ 0) (k : ℕ) : resPolyS μ k ≠ 0 :=
  div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) hμ0)
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hμ_nat j)

private lemma resPolyS_succ {μ : ℂ} (hμ_nat : ∀ n : ℕ, (((n + 1 : ℕ) : ℂ) - μ) ≠ 0) (k : ℕ) :
    resPolyS μ (k + 1) = (((k + 1 : ℕ) : ℂ) / (((k + 1 : ℕ) : ℂ) - μ)) * resPolyS μ k := by
  dsimp [resPolyS]; rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
  have hden := Finset.prod_ne_zero_iff.mpr fun j (_ : j ∈ Finset.range k) ↦ hμ_nat j
  have hk := hμ_nat k
  field_simp [hden, hk]

private lemma resPolyCoeff_succ {μ : ℂ} (k : ℕ) :
    resPolyCoeff μ (k + 1) = (μ / (((k + 1 + 1 : ℕ) : ℂ) - μ)) * resPolyS μ (k + 1) := by
  simp [resPolyCoeff]

private lemma sum_resPolyCoeff_eq_resPolyS {μ : ℂ}
    (hμ_nat : ∀ n : ℕ, (((n + 1 : ℕ) : ℂ) - μ) ≠ 0) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), resPolyCoeff μ j = resPolyS μ (k + 1) := by
  induction k with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton]; dsimp [resPolyCoeff, resPolyS]; simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, resPolyCoeff_succ, resPolyS_succ hμ_nat (k + 1)]
    conv_lhs => arg 1; rw [← one_mul (resPolyS μ (k + 1))]
    rw [← add_mul]
    congr 1
    have hk := hμ_nat (k + 1)
    push_cast at hk ⊢; field_simp [hk]; ring

private noncomputable def resPoly (μ : ℂ) (m : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range m, Polynomial.C (resPolyCoeff μ j) * Polynomial.X ^ j

private lemma coeff_resPoly (μ : ℂ) (m j : ℕ) :
    (resPoly μ m).coeff j = if j < m then resPolyCoeff μ j else 0 := by
  dsimp [resPoly]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ih]
    by_cases hjm : j < m
    · have h1 : j < m + 1 := Nat.lt_succ_of_lt hjm
      simp [hjm, h1, show j ≠ m by omega]
    · by_cases hjeq : j = m
      · subst hjeq; simp
      · have h1 : ¬ j < m + 1 := by omega
        simp [hjm, h1, show j ≠ m by omega]

private lemma resPoly_ode_identity {lam : ℂ} (hlam0 : lam ≠ 0)
    (hμ_nat : ∀ n : ℕ, (((n + 1 : ℕ) : ℂ) - (1 / lam)) ≠ 0) {m : ℕ} (hm : 1 ≤ m) (w : ℂ) :
    lam * (1 - w) * deriv (fun u : ℂ ↦ u * (resPoly (1 / lam) m).eval u) w -
      (resPoly (1 / lam) m).eval w =
      (1 - w) - resPolyS (1 / lam) m * w ^ m := by
  let μ : ℂ := 1 / lam
  have hμ0 : μ ≠ 0 := one_div_ne_zero hlam0
  have hlam_eq : lam = 1 / μ := by dsimp [μ]; rw [one_div_one_div]
  have h1μ : 1 - μ ≠ 0 := by simpa [μ] using hμ_nat 0
  have heval_mul : (fun u : ℂ ↦ u * (resPoly μ m).eval u) =
      fun u : ℂ ↦ ∑ j ∈ Finset.range m, resPolyCoeff μ j * u ^ (j + 1) := by
    ext u; dsimp [resPoly]; rw [Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [pow_succ']; ring
  have hderiv_mul : deriv (fun u : ℂ ↦ u * (resPoly μ m).eval u) w =
      ∑ j ∈ Finset.range m, resPolyCoeff μ j * (((j + 1 : ℕ) : ℂ) * w ^ j) := by
    rw [heval_mul]
    have hd : HasDerivAt (fun u : ℂ ↦ ∑ j ∈ Finset.range m, resPolyCoeff μ j * u ^ (j + 1))
        (∑ j ∈ Finset.range m, resPolyCoeff μ j * (((j + 1 : ℕ) : ℂ) * w ^ j)) w := by
      have hterm : ∀ j ∈ Finset.range m,
          HasDerivAt (fun u : ℂ ↦ resPolyCoeff μ j * u ^ (j + 1))
            (resPolyCoeff μ j * (((j + 1 : ℕ) : ℂ) * w ^ j)) w := fun j _ ↦ by
        simpa using ((hasDerivAt_id w).pow (j + 1)).const_mul (resPolyCoeff μ j)
      convert HasDerivAt.sum hterm using 1; ext u; simp
    exact hd.deriv
  rw [hderiv_mul]
  change lam * (1 - w) *
      (∑ j ∈ Finset.range m, resPolyCoeff μ j * (((j + 1 : ℕ) : ℂ) * w ^ j)) -
      (resPoly μ m).eval w = (1 - w) - resPolyS μ m * w ^ m
  dsimp [resPoly]; rw [Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  let g : ℕ → ℂ := fun j ↦ lam * (((j + 1 : ℕ) : ℂ) * resPolyCoeff μ j)
  have hg0 : g 0 = 1 + resPolyCoeff μ 0 := by
    dsimp [g, resPolyCoeff]; rw [hlam_eq]; simp only [Nat.cast_one]; field_simp [h1μ, hμ0]; ring
  have hg_succ : ∀ j : ℕ, g (j + 1) = resPolyS μ (j + 2) := by
    intro j; dsimp [g]; rw [resPolyCoeff_succ, resPolyS_succ hμ_nat (j + 1), hlam_eq]
    have hj := hμ_nat (j + 1); push_cast at hj ⊢; field_simp [hj, hμ0]
  have hg_step : ∀ j : ℕ, g (j + 1) - g j = resPolyCoeff μ (j + 1) - (if j = 0 then 1 else 0) := by
    intro j
    rcases j with _ | j'
    · rw [hg_succ 0, hg0, ← sum_resPolyCoeff_eq_resPolyS hμ_nat 1, Finset.sum_range_succ,
        Finset.range_one, Finset.sum_singleton]
      simp only [↓reduceIte]; ring
    · rw [hg_succ (j' + 1), hg_succ j', ← sum_resPolyCoeff_eq_resPolyS hμ_nat (j' + 2),
        Finset.sum_range_succ, sum_resPolyCoeff_eq_resPolyS hμ_nat (j' + 1)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]; ring
  have hsplit1 : lam * (1 - w) *
      (∑ j ∈ Finset.range m, resPolyCoeff μ j * (((j + 1 : ℕ) : ℂ) * w ^ j)) =
      (∑ j ∈ Finset.range m, g j * w ^ j) - ∑ j ∈ Finset.range m, g j * w ^ (j + 1) := by
    have h1 : lam * (∑ j ∈ Finset.range m, resPolyCoeff μ j * (((j + 1 : ℕ) : ℂ) * w ^ j)) =
        ∑ j ∈ Finset.range m, g j * w ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [g]; ring
    have h2 : w * (∑ j ∈ Finset.range m, g j * w ^ j) =
        ∑ j ∈ Finset.range m, g j * w ^ (j + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ']; ring
    calc lam * (1 - w) *
          (∑ j ∈ Finset.range m, resPolyCoeff μ j * (((j + 1 : ℕ) : ℂ) * w ^ j))
        = (1 - w) * (lam *
            (∑ j ∈ Finset.range m, resPolyCoeff μ j * (((j + 1 : ℕ) : ℂ) * w ^ j))) := by ring
      _ = (∑ j ∈ Finset.range m, g j * w ^ j) - w * (∑ j ∈ Finset.range m, g j * w ^ j) := by
          rw [h1]; ring
      _ = (∑ j ∈ Finset.range m, g j * w ^ j) - ∑ j ∈ Finset.range m, g j * w ^ (j + 1) := by
          rw [h2]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rcases k with _ | k'
  · rw [hsplit1, Finset.range_one, Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_singleton, hg0]
    have hs1_eq : resPolyS μ 1 = resPolyCoeff μ 0 := by
      rw [← sum_resPolyCoeff_eq_resPolyS hμ_nat 0, Finset.range_one, Finset.sum_singleton]
    rw [hs1_eq]; simp only [pow_zero, mul_one]; ring
  · have hgk : g (k' + 1) = resPolyS μ (k' + 2) := hg_succ k'
    have hs1 : ∑ j ∈ Finset.range (k' + 2), g j * w ^ j =
        (∑ j ∈ Finset.range (k' + 1), g (j + 1) * w ^ (j + 1)) + g 0 := by
      rw [Finset.sum_range_succ']; simp
    have hs2 : ∑ j ∈ Finset.range (k' + 2), g j * w ^ (j + 1) =
        (∑ j ∈ Finset.range (k' + 1), g j * w ^ (j + 1)) + g (k' + 1) * w ^ (k' + 2) :=
      Finset.sum_range_succ _ (k' + 1)
    have hs3 : ∑ j ∈ Finset.range (k' + 2), resPolyCoeff μ j * w ^ j =
        (∑ j ∈ Finset.range (k' + 1), resPolyCoeff μ (j + 1) * w ^ (j + 1)) +
          resPolyCoeff μ 0 := by
      rw [Finset.sum_range_succ']; simp
    have hshift : (∑ j ∈ Finset.range (k' + 1), g (j + 1) * w ^ (j + 1)) -
        (∑ j ∈ Finset.range (k' + 1), g j * w ^ (j + 1)) =
        (∑ j ∈ Finset.range (k' + 1), resPolyCoeff μ (j + 1) * w ^ (j + 1)) - w := by
      have hind :
          ∑ j ∈ Finset.range (k' + 1), (if j = 0 then (1 : ℂ) else 0) * w ^ (j + 1) = w := by
        rw [Finset.sum_range_succ']; simp
      have hsub : (∑ j ∈ Finset.range (k' + 1), g (j + 1) * w ^ (j + 1)) -
          (∑ j ∈ Finset.range (k' + 1), g j * w ^ (j + 1)) =
          (∑ j ∈ Finset.range (k' + 1), resPolyCoeff μ (j + 1) * w ^ (j + 1)) -
            ∑ j ∈ Finset.range (k' + 1), (if j = 0 then (1 : ℂ) else 0) * w ^ (j + 1) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← sub_mul, hg_step j, sub_mul]
      rwa [hind] at hsub
    rw [hsplit1, hs1, hs2, hs3, hgk, hg0]
    linear_combination hshift

/-- $\{\lambda \in \mathbb{C} : \mathrm{Re}\,\lambda > 0\} \subseteq
\sigma(\mathsf{C}; VH(\mathbb{D}))$. -/
theorem mem_lchsSpectrum_cesaroLogCLM_of_re_pos {lam : ℂ} (hre : 0 < lam.re) :
    lam ∈ lchsSpectrum cesaroLogCLM := by
  by_cases hnat : ∃ n : ℕ, lam = 1 / (((n + 1 : ℕ) : ℂ))
  · obtain ⟨n, rfl⟩ := hnat; exact inv_nat_succ_mem_lchsSpectrum_cesaroLogCLM n
  · push Not at hnat
    have hlam0 : lam ≠ 0 := fun h ↦ by simp [h] at hre
    let μ : ℂ := 1 / lam
    have hμ0 : μ ≠ 0 := one_div_ne_zero hlam0
    have hlam_eq : lam = 1 / μ := (one_div_one_div lam).symm
    have hμ_re : 0 < μ.re := by
      dsimp [μ]; rw [one_div, Complex.inv_re]; exact div_pos hre (Complex.normSq_pos.mpr hlam0)
    have hμ_nat : ∀ n : ℕ, (((n + 1 : ℕ) : ℂ) - μ) ≠ 0 := fun n hzero ↦ by
      have heq : (((n + 1 : ℕ) : ℂ)) = μ := sub_eq_zero.mp hzero
      apply hnat n; dsimp [μ] at heq; simpa using (congrArg (fun z : ℂ ↦ 1 / z) heq).symm
    let m : ℕ := Int.toNat ⌊μ.re⌋ + 1
    have hm_pos : 1 ≤ m := Nat.le_add_left 1 _
    have hm_gt_re : μ.re < (m : ℝ) := by
      have hcast : ((Int.toNat ⌊μ.re⌋ : ℕ) : ℝ) = (⌊μ.re⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hμ_re.le)
      dsimp [m]; push_cast; linarith [Int.lt_floor_add_one μ.re]
    let Pm : HolomorphicOnDisc := ofPolynomial (resPoly μ m)
    let h : HolomorphicOnDisc := 1 - (lam • Pm - cesaroHolomorphicCLM Pm)
    have hh_coeff_lt : ∀ k < m, taylorCoeff h k = 0 := by
      intro k hk
      change taylorCoeff (1 - (lam • Pm - cesaroHolomorphicCLM Pm)) k = 0
      rw [← taylorCoeffCLM_apply, map_sub, map_sub, map_smul, smul_eq_mul, taylorCoeffCLM_apply,
        taylorCoeffCLM_apply, taylorCoeffCLM_apply, taylorCoeff_cesaroHolomorphicCLM,
        ← map_one ofPolynomial, taylorCoeff_ofPolynomial]
      dsimp only [Pm]
      rw [taylorCoeff_ofPolynomial, coeff_resPoly,
        ite_eq_left_iff.mpr fun h' ↦ absurd hk h']
      rcases k with _ | k'
      · simp only [AddMonoidAlgebra.coeff_one_zero, Finset.range_one, Finset.sum_singleton,
          taylorCoeff_ofPolynomial, coeff_resPoly, ite_eq_left_iff.mpr fun h' ↦ absurd hk h',
          zero_add, Nat.cast_one, div_one]
        have h1μ := hμ_nat 0; simp only [zero_add, Nat.cast_one] at h1μ
        dsimp only [resPolyCoeff]; simp only [↓reduceIte]
        rw [hlam_eq]; field_simp [hμ0, h1μ]; ring
      · rw [Polynomial.coeff_one,
          ite_eq_right_iff.mpr fun h' ↦ absurd h' (Nat.succ_ne_zero k')]
        have hsum : ∑ j ∈ Finset.range (k' + 2), taylorCoeff (ofPolynomial (resPoly μ m)) j =
            resPolyS μ (k' + 2) := by
          rw [← sum_resPolyCoeff_eq_resPolyS hμ_nat (k' + 1)]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [taylorCoeff_ofPolynomial, coeff_resPoly,
            ite_eq_left_iff.mpr fun h' ↦
              absurd (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hk) h']
        rw [hsum, hlam_eq, resPolyCoeff_succ, resPolyS_succ hμ_nat (k' + 1)]
        have hk1 := hμ_nat (k' + 1)
        have hk2 : (((k' + 1 + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hμ0, hk1, hk2]; ring
    have hh_coeff_m : taylorCoeff h m = resPolyS μ m / (((m + 1 : ℕ) : ℂ)) := by
      change taylorCoeff (1 - (lam • Pm - cesaroHolomorphicCLM Pm)) m = _
      rw [← taylorCoeffCLM_apply, map_sub, map_sub, map_smul, smul_eq_mul, taylorCoeffCLM_apply,
        taylorCoeffCLM_apply, taylorCoeffCLM_apply, taylorCoeff_cesaroHolomorphicCLM,
        ← map_one ofPolynomial, taylorCoeff_ofPolynomial, Polynomial.coeff_one,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' (by dsimp [m]; omega)]
      dsimp only [Pm]
      rw [taylorCoeff_ofPolynomial, coeff_resPoly,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' (lt_irrefl m), mul_zero, zero_sub]
      have hsum : ∑ j ∈ Finset.range (m + 1), taylorCoeff (ofPolynomial (resPoly μ m)) j =
          resPolyS μ m := by
        rw [Finset.sum_range_succ, taylorCoeff_ofPolynomial, coeff_resPoly,
          ite_eq_right_iff.mpr fun h' ↦ absurd h' (lt_irrefl m),
          add_zero, ← sum_resPolyCoeff_eq_resPolyS hμ_nat (Int.toNat ⌊μ.re⌋)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [taylorCoeff_ofPolynomial, coeff_resPoly,
          ite_eq_left_iff.mpr fun h' ↦ absurd (Finset.mem_range.mp hj) h']
      rw [hsum]; ring
    have hh_ne_zero : h ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun g ↦ taylorCoeff g m) h0
      rw [hh_coeff_m, taylorCoeff_zero] at hc
      exact div_ne_zero (resPolyS_ne_zero hμ0 hμ_nat m)
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hc
    have hmult_le : ∀ {f : HolomorphicOnDisc}, f ≠ 0 → (∀ k < m, taylorCoeff f k = 0) →
        m ≤ zeroMultiplicityAtOrigin f := by
      intro f hf0 hfk
      have hle_ord : (m : ℕ∞) ≤ analyticOrderAt (toFunC f) 0 :=
        (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
          (analyticAt_toFunC f (by simp))).mpr fun k hk ↦ by
            have hc := hfk k hk; rw [taylorCoeff_def, div_eq_zero_iff] at hc
            exact hc.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      rw [← natCast_zeroMultiplicityAtOrigin hf0] at hle_ord; exact Nat.cast_le.mp hle_ord
    have hm_res : ((zeroMultiplicityAtOrigin h : ℕ) : ℝ) > (1 / lam).re - 1 := by
      have h1 : (m : ℝ) ≤ (zeroMultiplicityAtOrigin h : ℕ) :=
        Nat.cast_le.mpr (hmult_le hh_ne_zero hh_coeff_lt)
      dsimp [μ] at hm_gt_re; linarith
    let fm : HolomorphicOnDisc := cesaroResolventFormula h lam hlam0 hm_res
    let elam : HolomorphicOnDisc := Pm + fm
    have helam_eq : lam • elam - cesaroHolomorphicCLM elam = 1 := by
      dsimp [elam, fm]; rw [smul_add, map_add]
      have hres := cesaroResolventFormula_eq h lam hlam0 hm_res
      calc lam • Pm + lam • cesaroResolventFormula h lam hlam0 hm_res -
            (cesaroHolomorphicCLM Pm +
              cesaroHolomorphicCLM (cesaroResolventFormula h lam hlam0 hm_res))
          = (lam • Pm - cesaroHolomorphicCLM Pm) +
              (lam • cesaroResolventFormula h lam hlam0 hm_res -
                cesaroHolomorphicCLM (cesaroResolventFormula h lam hlam0 hm_res)) := by abel
        _ = (lam • Pm - cesaroHolomorphicCLM Pm) + h := by rw [hres]
        _ = 1 := by dsimp [h]; abel
    have hfm_coeff_lt : ∀ k < m, taylorCoeff fm k = 0 := by
      have hfm_eq := cesaroResolventFormula_eq h lam hlam0 hm_res
      intro k hk
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        have hc := congrArg (fun g ↦ taylorCoeff g k) hfm_eq
        rw [taylorCoeff_sub_cesaro, hh_coeff_lt k hk,
          Finset.sum_eq_zero fun j hj ↦ ih j (Finset.mem_range.mp hj)
            (Nat.lt_trans (Finset.mem_range.mp hj) hk),
          zero_add] at hc
        have hprod : (lam - 1 / (((k + 1 : ℕ) : ℂ))) * taylorCoeff fm k = 0 := by
          calc (lam - 1 / (((k + 1 : ℕ) : ℂ))) * taylorCoeff fm k
              = lam * taylorCoeff fm k - taylorCoeff fm k / (((k + 1 : ℕ) : ℂ)) := by ring
            _ = 0 := hc
        exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (hnat k))
    have hfm_ode : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ ((1 : ℂ) - μ) * (1 - (s : ℂ)) ^ μ * toFunC fm (s : ℂ))
          (μ * resPolyS μ m * (x : ℂ) ^ ((m : ℂ) - μ) * (1 - (x : ℂ)) ^ (μ - 1)) x := by
      intro x hx
      have hx_norm : ‖(x : ℂ)‖ < 1 := norm_ofReal_lt_one_of_nonneg hx.1.le hx.2
      have hxc0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
      have h1xc0 : (1 : ℂ) - (x : ℂ) ≠ 0 := one_sub_ne_zero_of_norm_lt_one hx_norm
      have hinv_at := congrArg (fun g ↦ toFunC (cesaroHolomorphicInvMap g) (x : ℂ)) helam_eq
      have hinv_lhs : toFunC (cesaroHolomorphicInvMap (lam • elam - cesaroHolomorphicCLM elam))
          (x : ℂ) =
          lam * toFunC (cesaroHolomorphicInvMap elam) (x : ℂ) - toFunC elam (x : ℂ) := by
        rw [toFunC_cesaroHolomorphicInvMap _ hx_norm, toFunC_cesaroHolomorphicInvMap _ hx_norm]
        have heq : (fun w : ℂ ↦ w * toFunC (lam • elam - cesaroHolomorphicCLM elam) w) =
            (fun w : ℂ ↦ lam * (w * toFunC elam w)) -
              (fun w : ℂ ↦ w * toFunC (cesaroHolomorphicCLM elam) w) := funext fun w ↦ by
          rw [Pi.sub_apply, toFunC_sub, toFunC_smul]; ring
        have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ w * toFunC elam w) (x : ℂ) :=
          (differentiable_id.differentiableOn.mul (differentiableOn_toFunC elam)).differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx_norm))
        have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ w * toFunC (cesaroHolomorphicCLM elam) w)
            (x : ℂ) :=
          (differentiable_id.differentiableOn.mul
            (differentiableOn_toFunC (cesaroHolomorphicCLM elam))).differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx_norm))
        rw [heq, deriv_sub (hd1.const_mul lam) hd2, deriv_const_mul lam hd1,
          (hasDerivAt_mul_toFunC_cesaroHolomorphicCLM elam hx_norm).deriv,
          mul_sub, mul_div_cancel₀ _ h1xc0]; ring
      rw [hinv_lhs, toFunC_cesaroHolomorphicInvMap _ hx_norm,
        toFunC_cesaroHolomorphicInvMap _ hx_norm] at hinv_at
      have h1_deriv : deriv (fun w : ℂ ↦ w * toFunC 1 w) (x : ℂ) = 1 := by
        have heq : (fun w : ℂ ↦ w * toFunC 1 w) =ᶠ[𝓝 (x : ℂ)] fun w : ℂ ↦ w := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx_norm)] with w hw
          rw [toFunC_one (mem_ball_zero_iff.mp hw), mul_one]
        exact ((hasDerivAt_id (x : ℂ)).congr_of_eventuallyEq heq).deriv
      rw [h1_deriv, mul_one] at hinv_at
      have hfm_c : lam * (1 - (x : ℂ)) *
          deriv (fun w : ℂ ↦ w * toFunC fm w) (x : ℂ) - toFunC fm (x : ℂ) =
          resPolyS μ m * (x : ℂ) ^ m := by
        have hPm_heq : (fun w : ℂ ↦ w * toFunC Pm w) =ᶠ[𝓝 (x : ℂ)]
            fun w : ℂ ↦ w * (resPoly μ m).eval w := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx_norm)] with w hw
          dsimp [Pm]; rw [toFunC_ofPolynomial _ (mem_ball_zero_iff.mp hw)]
        have helam_heq : (fun w : ℂ ↦ w * toFunC elam w) =
            (fun w : ℂ ↦ w * toFunC Pm w) + (fun w : ℂ ↦ w * toFunC fm w) := funext fun w ↦ by
          dsimp [elam]; rw [toFunC_add]; ring
        have hd_Pm : DifferentiableAt ℂ (fun w : ℂ ↦ w * toFunC Pm w) (x : ℂ) :=
          (differentiable_id.differentiableOn.mul (differentiableOn_toFunC Pm)).differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx_norm))
        have hd_fm : DifferentiableAt ℂ (fun w : ℂ ↦ w * toFunC fm w) (x : ℂ) :=
          (differentiable_id.differentiableOn.mul (differentiableOn_toFunC fm)).differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx_norm))
        rw [helam_heq, deriv_add hd_Pm hd_fm, hPm_heq.deriv_eq] at hinv_at
        have helam_val : toFunC elam (x : ℂ) = (resPoly μ m).eval (x : ℂ) + toFunC fm (x : ℂ) := by
          dsimp [elam]; rw [toFunC_add, toFunC_ofPolynomial _ hx_norm]
        rw [helam_val] at hinv_at
        have hode_P := resPoly_ode_identity hlam0 hμ_nat hm_pos (x : ℂ)
        dsimp [μ] at hode_P ⊢; linear_combination hinv_at - hode_P
      have hfm_at : HasDerivAt (fun s : ℝ ↦ toFunC fm (s : ℂ)) (deriv (toFunC fm) (x : ℂ)) x :=
        ((differentiableOn_toFunC fm).differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx_norm))).hasDerivAt.comp_ofReal
      have hxfm_deriv : deriv (fun w : ℂ ↦ w * toFunC fm w) (x : ℂ) =
          toFunC fm (x : ℂ) + (x : ℂ) * deriv (toFunC fm) (x : ℂ) := by
        have hp : HasDerivAt (fun w : ℂ ↦ w * toFunC fm w)
            (1 * toFunC fm (x : ℂ) + (x : ℂ) * deriv (toFunC fm) (x : ℂ)) (x : ℂ) :=
          (hasDerivAt_id (x : ℂ)).mul
            ((differentiableOn_toFunC fm).differentiableAt
              (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx_norm))).hasDerivAt
        simpa using hp.deriv
      rw [hxfm_deriv] at hfm_c
      have h1_at : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ ((1 : ℂ) - μ))
          (((1 : ℂ) - μ) * (x : ℂ) ^ (((1 : ℂ) - μ) - 1)) x :=
        (((hasDerivAt_id (x : ℂ)).cpow_const (c := (1 : ℂ) - μ)
          (Or.inl (by simp [hx.1]))).congr_deriv (mul_one _)).comp_ofReal
      have h2_at : HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ)) ^ μ)
          (μ * (1 - (x : ℂ)) ^ (μ - 1) * (-1)) x := by
        have hsub : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - w) (-1) (x : ℂ) := by
          simpa using (hasDerivAt_id (x : ℂ)).const_sub (1 : ℂ)
        simpa using (hsub.cpow_const (Or.inl (by simp; linarith [hx.2]))).comp_ofReal
      refine ((h1_at.mul h2_at).mul hfm_at).congr_deriv ?_
      have hxp1 : (x : ℂ) ^ ((1 : ℂ) - μ) = (x : ℂ) * (x : ℂ) ^ (((1 : ℂ) - μ) - 1) := by
        calc (x : ℂ) ^ ((1 : ℂ) - μ) = (x : ℂ) ^ ((1 : ℂ) + (((1 : ℂ) - μ) - 1)) := by ring_nf
          _ = (x : ℂ) * (x : ℂ) ^ (((1 : ℂ) - μ) - 1) := by
              rw [Complex.cpow_add _ _ hxc0, Complex.cpow_one]
      have h1xp : (1 - (x : ℂ)) ^ μ = (1 - (x : ℂ)) * (1 - (x : ℂ)) ^ (μ - 1) := by
        calc (1 - (x : ℂ)) ^ μ = (1 - (x : ℂ)) ^ ((1 : ℂ) + (μ - 1)) := by ring_nf
          _ = (1 - (x : ℂ)) * (1 - (x : ℂ)) ^ (μ - 1) := by
              rw [Complex.cpow_add _ _ h1xc0, Complex.cpow_one]
      have hxm : (x : ℂ) ^ ((m : ℂ) - μ) = (x : ℂ) ^ (((1 : ℂ) - μ) - 1) * (x : ℂ) ^ m := by
        calc (x : ℂ) ^ ((m : ℂ) - μ) = (x : ℂ) ^ ((((1 : ℂ) - μ) - 1) + (m : ℂ)) := by ring_nf
          _ = (x : ℂ) ^ (((1 : ℂ) - μ) - 1) * (x : ℂ) ^ m := by
              rw [Complex.cpow_add _ _ hxc0, Complex.cpow_natCast]
      have hlam_mul : μ * lam = 1 := by dsimp [μ]; exact one_div_mul_cancel hlam0
      have hode_mul : (x : ℂ) * (1 - (x : ℂ)) * deriv (toFunC fm) (x : ℂ) +
          ((1 : ℂ) - μ - (x : ℂ)) * toFunC fm (x : ℂ) = μ * resPolyS μ m * (x : ℂ) ^ m := by
        have hmul := congrArg (fun z : ℂ ↦ μ * z) hfm_c
        calc (x : ℂ) * (1 - (x : ℂ)) * deriv (toFunC fm) (x : ℂ) +
              ((1 : ℂ) - μ - (x : ℂ)) * toFunC fm (x : ℂ)
            = (μ * lam) * ((1 - (x : ℂ)) * (toFunC fm (x : ℂ) +
                (x : ℂ) * deriv (toFunC fm) (x : ℂ))) - μ * toFunC fm (x : ℂ) := by
              rw [hlam_mul]; ring
          _ = μ * (lam * ((1 - (x : ℂ)) * (toFunC fm (x : ℂ) +
                (x : ℂ) * deriv (toFunC fm) (x : ℂ))) - toFunC fm (x : ℂ)) := by ring
          _ = μ * resPolyS μ m * (x : ℂ) ^ m := by linear_combination hmul
      calc (((1 : ℂ) - μ) * (x : ℂ) ^ (((1 : ℂ) - μ) - 1) * (1 - (x : ℂ)) ^ μ +
              (x : ℂ) ^ ((1 : ℂ) - μ) * (μ * (1 - (x : ℂ)) ^ (μ - 1) * (-1))) *
            toFunC fm (x : ℂ) +
            (x : ℂ) ^ ((1 : ℂ) - μ) * (1 - (x : ℂ)) ^ μ * deriv (toFunC fm) (x : ℂ)
          = (x : ℂ) ^ (((1 : ℂ) - μ) - 1) * (1 - (x : ℂ)) ^ (μ - 1) *
              ((x : ℂ) * (1 - (x : ℂ)) * deriv (toFunC fm) (x : ℂ) +
                ((1 : ℂ) - μ - (x : ℂ)) * toFunC fm (x : ℂ)) := by rw [hxp1, h1xp]; ring
        _ = (x : ℂ) ^ (((1 : ℂ) - μ) - 1) * (1 - (x : ℂ)) ^ (μ - 1) *
              (μ * resPolyS μ m * (x : ℂ) ^ m) := by rw [hode_mul]
        _ = μ * resPolyS μ m * (x : ℂ) ^ ((m : ℂ) - μ) * (1 - (x : ℂ)) ^ (μ - 1) := by
              rw [hxm]; ring
    let Φ : ℝ → ℂ := fun s ↦ μ * resPolyS μ m * (s : ℂ) ^ ((m : ℂ) - μ) * (1 - (s : ℂ)) ^ (μ - 1)
    have hΦ_int : IntervalIntegrable Φ volume 0 1 := by
      refine ((Complex.betaIntegral_convergent (u := (m : ℂ) + 1 - μ) (v := μ)
        (by simp; linarith) hμ_re).const_mul (μ * resPolyS μ m)).congr fun s _ ↦ ?_
      dsimp [Φ]; rw [show ((m : ℂ) + 1 - μ - 1) = (m : ℂ) - μ by ring]; ring
    let G : ℝ → ℂ := fun s ↦ (s : ℂ) ^ ((1 : ℂ) - μ) * (1 - (s : ℂ)) ^ μ * toFunC fm (s : ℂ)
    have hG_zero : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      by_cases hfm0 : fm = 0
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s _; simp [G, hfm0]
      · obtain ⟨g, _, hg_eq⟩ := exists_factor_zeroMultiplicityAtOrigin fm hfm0
        let d := zeroMultiplicityAtOrigin fm
        have hre_pow : 0 < ((d : ℂ) + 1 - μ).re := by
          have hd : (m : ℝ) ≤ (d : ℕ) := Nat.cast_le.mpr (hmult_le hfm0 hfm_coeff_lt)
          simp; linarith
        have hpow_lim : Tendsto (fun s : ℝ ↦ (s : ℂ) ^ ((d : ℂ) + 1 - μ))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h1 : Tendsto (fun s : ℝ ↦ s ^ ((d : ℂ) + 1 - μ).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have hc := (Real.continuous_rpow_const hre_pow.le).tendsto 0
            rw [Real.zero_rpow hre_pow.ne'] at hc; exact hc.mono_left nhdsWithin_le_nhds
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hs]
        have hrest_lim : Tendsto (fun s : ℝ ↦ (1 - (s : ℂ)) ^ μ * toFunC g (s : ℂ))
            (𝓝[>] (0 : ℝ)) (𝓝 ((1 - (0 : ℂ)) ^ μ * toFunC g 0)) := by
          have hg_cont : ContinuousAt (fun s : ℝ ↦ toFunC g (s : ℂ)) (0 : ℝ) :=
            ((differentiableOn_toFunC g).continuousOn.continuousAt
              (isOpen_ball.mem_nhds (by simp : (0 : ℂ) ∈ ball 0 1))).tendsto.comp
              (Complex.continuous_ofReal.tendsto 0)
          have hpow_cont : ContinuousAt (fun s : ℝ ↦ (1 - (s : ℂ)) ^ μ) (0 : ℝ) :=
            ContinuousAt.cpow (by fun_prop) continuousAt_const (by norm_num)
          exact (hpow_cont.mul hg_cont).tendsto.mono_left nhdsWithin_le_nhds
        have hmul_lim := hpow_lim.mul hrest_lim
        rw [zero_mul] at hmul_lim
        refine hmul_lim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
        have hsc0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.1.ne'
        dsimp [G]
        rw [hg_eq (s : ℂ) (norm_ofReal_lt_one_of_nonneg hs.1.le hs.2),
          ← Complex.cpow_natCast (s : ℂ) d]
        calc (s : ℂ) ^ ((d : ℂ) + 1 - μ) * ((1 - (s : ℂ)) ^ μ * toFunC g (s : ℂ))
            = ((s : ℂ) ^ ((1 : ℂ) - μ) * (s : ℂ) ^ (d : ℂ)) *
                ((1 - (s : ℂ)) ^ μ * toFunC g (s : ℂ)) := by
              rw [← Complex.cpow_add _ _ hsc0]; congr 2; ring
          _ = (s : ℂ) ^ ((1 : ℂ) - μ) * (1 - (s : ℂ)) ^ μ *
                ((s : ℂ) ^ (d : ℂ) * toFunC g (s : ℂ)) := by
              ring
    have hG_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, G x = ∫ s in (0 : ℝ)..x, Φ s := fun x hx ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx.1
        (fun s hs ↦ hfm_ode s ⟨hs.1, hs.2.trans hx.2⟩)
        (hΦ_int.mono_set (by
          rw [uIcc_of_le hx.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2.le))
        hG_zero ((hfm_ode x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      simpa using hftc.symm
    let L : ℂ := μ * resPolyS μ m * Complex.betaIntegral ((m : ℂ) + 1 - μ) μ
    have hL_ne : L ≠ 0 := by
      dsimp [L]; refine mul_ne_zero (mul_ne_zero hμ0 (resPolyS_ne_zero hμ0 hμ_nat m)) ?_
      rw [Complex.betaIntegral_eq_Gamma_mul_div ((m : ℂ) + 1 - μ) μ (by simp; linarith) hμ_re]
      exact div_ne_zero
        (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
          (Complex.Gamma_ne_zero_of_re_pos hμ_re))
        (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
    have ht1 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ 1 - x) 1 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_elam : Tendsto (fun x : ℝ ↦ (1 - (x : ℂ)) ^ μ * toFunC elam (x : ℂ))
        (𝓝[<] (1 : ℝ)) (𝓝 L) := by
      have hint_lim : Tendsto (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, Φ s) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
        have hL_val : ∫ s in (0 : ℝ)..1, Φ s = L := by
          dsimp [Φ, L, Complex.betaIntegral]
          have hrew : (fun s : ℝ ↦ μ * resPolyS μ m * (s : ℂ) ^ ((m : ℂ) - μ) *
              (1 - (s : ℂ)) ^ (μ - 1)) =
              fun s : ℝ ↦ (μ * resPolyS μ m) *
                ((s : ℂ) ^ ((m : ℂ) + 1 - μ - 1) * (1 - (s : ℂ)) ^ (μ - 1)) := funext fun s ↦ by
            rw [show ((m : ℂ) + 1 - μ - 1) = (m : ℂ) - μ by ring]; ring
          rw [hrew, intervalIntegral.integral_const_mul]
        rw [← hL_val]
        refine (((intervalIntegral.continuousOn_primitive_interval' hΦ_int
          left_mem_uIcc).continuousWithinAt right_mem_uIcc).tendsto).comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
        rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, hx.2.le⟩
      have hG_lim : Tendsto G (𝓝[<] (1 : ℝ)) (𝓝 L) := by
        refine hint_lim.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx; exact (hG_eq x hx).symm
      have hpow_lim : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (μ - 1)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
        have hc : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (μ - 1)) (1 : ℝ) :=
          ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const (by norm_num)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hPm_lim : Tendsto (fun x : ℝ ↦ (1 - (x : ℂ)) ^ μ * toFunC Pm (x : ℂ))
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have hpow0 : Tendsto (fun x : ℝ ↦ (1 - (x : ℂ)) ^ μ) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ ↦ (1 - x) ^ μ.re) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
            have hc := (Real.continuous_rpow_const hμ_re.le).tendsto 0
            rw [Real.zero_rpow hμ_re.ne'] at hc; exact hc.comp ht1
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine h1.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
            Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2)]
        have hP_lim : Tendsto (fun x : ℝ ↦ toFunC Pm (x : ℂ)) (𝓝[<] (1 : ℝ))
            (𝓝 ((resPoly μ m).eval 1)) := by
          have hc : Continuous (fun x : ℝ ↦ (resPoly μ m).eval (x : ℂ)) := by
            dsimp [resPoly]
            simp_rw [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X]
            fun_prop
          refine (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
          dsimp [Pm]; rw [toFunC_ofPolynomial _ (norm_ofReal_lt_one_of_nonneg hx.1.le hx.2)]
        simpa using hpow0.mul hP_lim
      have htot := hPm_lim.add (hpow_lim.mul hG_lim)
      rw [zero_add, one_mul] at htot
      refine htot.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      have hxc0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
      dsimp [elam, G]; rw [toFunC_add, mul_add]
      congr 1
      calc (x : ℂ) ^ (μ - 1) * ((x : ℂ) ^ ((1 : ℂ) - μ) * (1 - (x : ℂ)) ^ μ * toFunC fm (x : ℂ))
          = ((x : ℂ) ^ (μ - 1) * (x : ℂ) ^ ((1 : ℂ) - μ)) *
              ((1 - (x : ℂ)) ^ μ * toFunC fm (x : ℂ)) := by ring
        _ = (1 - (x : ℂ)) ^ μ * toFunC fm (x : ℂ) := by
              rw [← Complex.cpow_add _ _ hxc0,
                show (μ - 1) + ((1 : ℂ) - μ) = 0 by ring, Complex.cpow_zero, one_mul]
    have helam_notMem : ¬ MemWeightedInfty (korenblumWeight (μ.re / 2)) elam := by
      intro hmem; obtain ⟨C, hC⟩ := memWeightedInfty_iff.mp hmem
      have hlim_zero : Tendsto (fun x : ℝ ↦ (1 - x) ^ μ.re * ‖toFunC elam (x : ℂ)‖)
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have hhalf : Tendsto (fun x : ℝ ↦ (1 - x) ^ (μ.re / 2)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          have hc := (Real.continuous_rpow_const (half_pos hμ_re).le).tendsto 0
          rw [Real.zero_rpow (half_pos hμ_re).ne'] at hc; exact hc.comp ht1
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' ?_ ?_
          (by simpa [zero_mul] using hhalf.mul_const (max C 0)))
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
            (norm_nonneg _))]
          exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le _) (norm_nonneg _)
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
          have h1x : 0 < 1 - x := sub_pos.mpr hx.2
          have hbd := hC (x : ℂ) (norm_ofReal_lt_one_of_nonneg hx.1.le hx.2)
          rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le, korenblumWeight_apply] at hbd
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1x.le _) (norm_nonneg _))]
          have hsplit : (1 - x) ^ μ.re = (1 - x) ^ (μ.re / 2) * (1 - x) ^ (μ.re / 2) := by
            rw [← Real.rpow_add h1x]; ring_nf
          calc (1 - x) ^ μ.re * ‖toFunC elam (x : ℂ)‖
              = (1 - x) ^ (μ.re / 2) * ((1 - x) ^ (μ.re / 2) * ‖toFunC elam (x : ℂ)‖) := by
                rw [hsplit]; ring
            _ ≤ (1 - x) ^ (μ.re / 2) * max C 0 :=
                mul_le_mul_of_nonneg_left (hbd.trans (le_max_left C 0))
                  (Real.rpow_nonneg h1x.le _)
      have heq_norm : (fun x : ℝ ↦ ‖(1 - (x : ℂ)) ^ μ * toFunC elam (x : ℂ)‖) =ᶠ[𝓝[<] (1 : ℝ)]
          fun x : ℝ ↦ (1 - x) ^ μ.re * ‖toFunC elam (x : ℂ)‖ := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
        rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2)]
      exact hL_ne (norm_eq_zero.mp (tendsto_nhds_unique (hlim_elam.norm.congr' heq_norm) hlim_zero))
    rw [mem_lchsSpectrum_iff, mem_lchsResolventSet_iff_exists_inv]
    rintro ⟨R, hR1, _⟩
    let oneLog : LogGrowthHolomorphic := LogGrowthHolomorphic.ofPolynomial 1
    have hRone := DFunLike.congr_fun hR1 oneLog
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hRone
    have hsol : (lam • ContinuousLinearMap.id ℂ HolomorphicOnDisc - cesaroHolomorphicCLM)
        (R oneLog).toHolomorphic = 1 := by
      simpa [oneLog, toHolomorphic_cesaroLogCLM] using
        congrArg LogGrowthHolomorphic.toHolomorphic hRone
    have heq_elam : (R oneLog).toHolomorphic = elam :=
      injective_sub_cesaroHolomorphicCLM hnat (hsol.trans helam_eq.symm)
    have hmem_kor := memWeightedInfty_korenblum_of_mem_logGrowth (half_pos hμ_re) (R oneLog)
    rw [heq_elam] at hmem_kor; exact helam_notMem hmem_kor

end RightHalfPlaneSpectrum

end Papers.arxiv_2409_11371

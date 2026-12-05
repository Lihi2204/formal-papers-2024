/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import PaperLib.Analysis.HarmonicMapping.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum

/-!
# Complex-Valued Kernel $\alpha$-Harmonic Mappings: Operators, Kernels, and Classes

This module defines the fundamental operators, kernels, series conditions, and function classes from
Section 1 of Boyong Long, *"Some coefficient estimates on complex valued kernel $\alpha$-harmonic
mappings"* (`arXiv:2401.10434`):

- `alphaWeight`, `alphaWeightInv`, `alphaLaplacian`, `IsAlphaHarmonic`: the standard weight
  $\omega_\alpha(z) = (1 - |z|^2)^\alpha$, weighted Laplace operator
  $\Delta_{\alpha,z} u = \partial_z ((1 - |z|^2)^{-\alpha} \partial_{\bar z} u)$, and
  complex-valued kernel $\alpha$-harmonic mappings on `Complex.openUnitDisk` for $\alpha > -1$.
- `kernelP`, `poissonKernelAlpha`: the hypergeometric radial factor
  $P_{\alpha,k}(x) = \int_0^1 t^{k-1}(1 - t x)^\alpha\,dt$ and the Olofsson--Wittsten Poisson-type
  kernel $\mathcal{P}_\alpha(z) = (1 - |z|^2)^{\alpha+1} / ((1 - z)(1 - \bar z)^{\alpha+1})$.
- `HasUnitConvergenceRadius`, `HasAlphaSeries`: convergent power series expansions of the form
  (1.5) with Cauchy--Hadamard radius condition $\limsup_{|k|\to\infty} |c_k|^{1/|k|} \le 1$.
- `IsAlphaSensePreservingAt`, `IsAlphaSensePreservingOnDisk`: sense-preserving mappings via the
  dilation quotient $\omega = \overline{u}_z / u_z$ (allowing isolated removable zeros of $u_z$).
- `HAlpha`, `SHAlpha`, `SOHAlpha`, `TSHAlpha`, `TSOHAlpha`: the canonical subclasses
  $H_\alpha$, $S_{H_\alpha}$, $S^o_{H_\alpha}$, $TS_{H_\alpha}$, and $TS^o_{H_\alpha}$.

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2401_10434

/-! ### Standard Weights, Weighted Laplacian, and $\alpha$-Harmonicity -/

/-- The standard weight $\omega_\alpha(z) = (1 - |z|^2)^\alpha$ on the unit disk. -/
def alphaWeight (α : ℝ) (z : ℂ) : ℝ :=
  (1 - ‖z‖ ^ 2) ^ α

/-- Pointwise evaluation of `alphaWeight`. -/
@[simp, grind =]
lemma alphaWeight_apply (α : ℝ) (z : ℂ) :
    alphaWeight α z = (1 - ‖z‖ ^ 2) ^ α := by rfl

/-- Function-level unfolding of `alphaWeight`. -/
lemma alphaWeight_def (α : ℝ) :
    alphaWeight α = fun z ↦ (1 - ‖z‖ ^ 2) ^ α := by rfl

/-- The reciprocal standard weight $(1 - |z|^2)^{-\alpha}$ viewed as a complex scalar function. -/
def alphaWeightInv (α : ℝ) (z : ℂ) : ℂ :=
  (((1 - ‖z‖ ^ 2) ^ (-α) : ℝ) : ℂ)

/-- Pointwise evaluation of `alphaWeightInv`. -/
@[simp, grind =]
lemma alphaWeightInv_apply (α : ℝ) (z : ℂ) :
    alphaWeightInv α z = (((1 - ‖z‖ ^ 2) ^ (-α) : ℝ) : ℂ) := by rfl

/-- Function-level unfolding of `alphaWeightInv`. -/
lemma alphaWeightInv_def (α : ℝ) :
    alphaWeightInv α = fun z ↦ (((1 - ‖z‖ ^ 2) ^ (-α) : ℝ) : ℂ) := by rfl

/-- The weighted Laplace operator
$\Delta_{\alpha,z}(u)(z) = \frac{\partial}{\partial z}
  \left((1 - |z|^2)^{-\alpha} \frac{\partial u}{\partial \bar z}\right)$. -/
def alphaLaplacian (α : ℝ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.planarWirtingerDeriv
    (fun w ↦ alphaWeightInv α w * Complex.planarWirtingerDerivBar u w) z

/-- Pointwise evaluation of `alphaLaplacian`. -/
@[simp, grind =]
lemma alphaLaplacian_apply (α : ℝ) (u : ℂ → ℂ) (z : ℂ) :
    alphaLaplacian α u z =
      Complex.planarWirtingerDeriv
        (fun w ↦ alphaWeightInv α w * Complex.planarWirtingerDerivBar u w) z := by rfl

/-- Function-level unfolding of `alphaLaplacian`. -/
lemma alphaLaplacian_def (α : ℝ) (u : ℂ → ℂ) :
    alphaLaplacian α u =
      fun z ↦ Complex.planarWirtingerDeriv
        (fun w ↦ alphaWeightInv α w * Complex.planarWirtingerDerivBar u w) z := by rfl

/-- A complex-valued kernel $\alpha$-harmonic mapping on `Complex.openUnitDisk`:
$\alpha > -1$, $u \in \mathcal{C}^2(\mathbb{D})$, and $\Delta_{\alpha,z}(u) = 0$ on $\mathbb{D}$. -/
def IsAlphaHarmonic (α : ℝ) (u : ℂ → ℂ) : Prop :=
  -1 < α ∧ ContDiffOn ℝ 2 u Complex.openUnitDisk ∧
    ∀ z ∈ Complex.openUnitDisk, alphaLaplacian α u z = 0

/-- Characterization of `IsAlphaHarmonic`. -/
@[simp, grind =]
lemma isAlphaHarmonic_iff {α : ℝ} {u : ℂ → ℂ} :
    IsAlphaHarmonic α u ↔
      -1 < α ∧ ContDiffOn ℝ 2 u Complex.openUnitDisk ∧
        ∀ z ∈ Complex.openUnitDisk, alphaLaplacian α u z = 0 := by rfl

/-- Function-level unfolding of `IsAlphaHarmonic`. -/
lemma isAlphaHarmonic_def :
    IsAlphaHarmonic = fun α u ↦ -1 < α ∧ ContDiffOn ℝ 2 u Complex.openUnitDisk ∧
      ∀ z ∈ Complex.openUnitDisk, alphaLaplacian α u z = 0 := by rfl

lemma IsAlphaHarmonic.alpha_gt_neg_one {α : ℝ} {u : ℂ → ℂ} (hu : IsAlphaHarmonic α u) :
    -1 < α := (isAlphaHarmonic_iff.mp hu).1

lemma IsAlphaHarmonic.contDiffOn {α : ℝ} {u : ℂ → ℂ} (hu : IsAlphaHarmonic α u) :
    ContDiffOn ℝ 2 u Complex.openUnitDisk := (isAlphaHarmonic_iff.mp hu).2.1

lemma IsAlphaHarmonic.laplacian_eq_zero {α : ℝ} {u : ℂ → ℂ} (hu : IsAlphaHarmonic α u)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) : alphaLaplacian α u z = 0 :=
  (isAlphaHarmonic_iff.mp hu).2.2 z hz

lemma IsAlphaHarmonic.differentiableAt {α : ℝ} {u : ℂ → ℂ} (hu : IsAlphaHarmonic α u)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) : DifferentiableAt ℝ u z :=
  (hu.contDiffOn.contDiffAt (Complex.isOpen_openUnitDisk.mem_nhds hz)).differentiableAt
    (by decide)

/-! ### The Radial Factor $P_{\alpha,k}(x)$ and Kernel $\mathcal{P}_\alpha(z)$ -/

/-- The radial kernel coefficient $P_{\alpha,k}(x) = \int_0^1 t^{k-1}(1 - t x)^\alpha\,dt$
for $k \ge 1$ and $x \in (-1, 1]$ (with $P_{\alpha,k}(1) = B(k, \alpha+1)$ for $\alpha > -1$). -/
def kernelP (α : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ (k - 1) * (1 - t * x) ^ α

/-- Pointwise evaluation of `kernelP`. -/
@[simp, grind =]
lemma kernelP_apply (α : ℝ) (k : ℕ) (x : ℝ) :
    kernelP α k x = ∫ t in (0 : ℝ)..1, t ^ (k - 1) * (1 - t * x) ^ α := by rfl

/-- Function-level unfolding of `kernelP`. -/
lemma kernelP_def (α : ℝ) (k : ℕ) :
    kernelP α k = fun x ↦ ∫ t in (0 : ℝ)..1, t ^ (k - 1) * (1 - t * x) ^ α := by rfl

/-- The complex-valued Poisson-type kernel
$\mathcal{P}_\alpha(z) = \frac{(1 - |z|^2)^{\alpha + 1}}{(1 - z)(1 - \bar z)^{\alpha + 1}}$. -/
def poissonKernelAlpha (α : ℝ) (z : ℂ) : ℂ :=
  (((1 - ‖z‖ ^ 2) ^ (α + 1) : ℝ) : ℂ) / ((1 - z) * (1 - star z) ^ ((α + 1 : ℝ) : ℂ))

/-- Pointwise evaluation of `poissonKernelAlpha`. -/
@[simp, grind =]
lemma poissonKernelAlpha_apply (α : ℝ) (z : ℂ) :
    poissonKernelAlpha α z =
      (((1 - ‖z‖ ^ 2) ^ (α + 1) : ℝ) : ℂ) /
        ((1 - z) * (1 - star z) ^ ((α + 1 : ℝ) : ℂ)) := by rfl

/-- Function-level unfolding of `poissonKernelAlpha`. -/
lemma poissonKernelAlpha_def (α : ℝ) :
    poissonKernelAlpha α = fun z ↦
      (((1 - ‖z‖ ^ 2) ^ (α + 1) : ℝ) : ℂ) /
        ((1 - z) * (1 - star z) ^ ((α + 1 : ℝ) : ℂ)) := by rfl

/-- Boundary limit evaluation $P_{\alpha,k}(1) = B(k, \alpha + 1) =
\frac{\Gamma(\alpha+1)\Gamma(k)}{\Gamma(k+\alpha+1)}$ for $k \ge 1$ and $\alpha > -1$. -/
theorem kernelP_one_eq_beta {α : ℝ} (hα : -1 < α) {k : ℕ} (hk : 1 ≤ k) :
    kernelP α k 1 = Real.Gamma (α + 1) * Real.Gamma (k : ℝ) / Real.Gamma ((k : ℝ) + α + 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hα_pos : 0 < α + 1 := by linarith
  have hIoo := Real.betaIntegral_eq_gamma_div hk_pos hα_pos
  rw [add_assoc ((k : ℝ)) α 1, mul_comm (Real.Gamma (α + 1)) (Real.Gamma (k : ℝ)), ← hIoo,
    kernelP_apply, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have htp : 0 < t := ht.1
  have hpow : t ^ ((k : ℝ) - 1) = t ^ (k - 1) := by
    rw [← Real.rpow_natCast t (k - 1), Nat.cast_sub hk, Nat.cast_one]
  have hpow2 : (1 - t) ^ (α + 1 - 1) = (1 - t) ^ α := by ring_nf
  simp only [mul_one, hpow, hpow2]

/-- At $x = 0$, $P_{\alpha,k}(0) = 1 / k$ for $k \ge 1$. -/
theorem kernelP_zero (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    kernelP α k 0 = (k : ℝ)⁻¹ := by
  rw [kernelP_apply]
  simp only [mul_zero, sub_zero, Real.one_rpow, mul_one, integral_pow]
  rw [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, ← Nat.cast_add_one,
    Nat.sub_add_cancel hk]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk0]

/-! ### Power Series Expansion (1.5) and Convergence Condition -/

/-- The Cauchy--Hadamard root-test growth bound $\limsup_{|k|\to\infty} |c_k|^{1/|k|} \le 1$,
expressed equivalently without `limsup` truncation pathologies as: for every $r > 1$,
$|c_k|^{1/|k|} \le r$ for all but finitely many $k \in \mathbb{Z}$. -/
def HasUnitConvergenceRadius (c : ℤ → ℂ) : Prop :=
  ∀ r : ℝ, 1 < r → ∀ᶠ k : ℤ in Filter.cofinite, ‖c k‖ ^ ((k.natAbs : ℝ)⁻¹) ≤ r

/-- Characterization of `HasUnitConvergenceRadius`. -/
@[simp, grind =]
lemma hasUnitConvergenceRadius_iff {c : ℤ → ℂ} :
    HasUnitConvergenceRadius c ↔
      ∀ r : ℝ, 1 < r → ∀ᶠ k : ℤ in Filter.cofinite, ‖c k‖ ^ ((k.natAbs : ℝ)⁻¹) ≤ r := by rfl

/-- Bridge from `Filter.limsup ≤ 1` (with boundedness above) to `HasUnitConvergenceRadius`. -/
theorem hasUnitConvergenceRadius_of_limsup_le_one {c : ℤ → ℂ}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.cofinite
      (fun k : ℤ ↦ ‖c k‖ ^ ((k.natAbs : ℝ)⁻¹)))
    (hle : Filter.limsup (fun k : ℤ ↦ ‖c k‖ ^ ((k.natAbs : ℝ)⁻¹)) Filter.cofinite ≤ 1) :
    HasUnitConvergenceRadius c := by
  intro r hr
  exact (Filter.eventually_lt_of_limsup_lt (hle.trans_lt hr) hbdd).mono fun k hk ↦ hk.le

/-- Conversely, `HasUnitConvergenceRadius` implies boundedness above and `limsup ≤ 1`. -/
theorem HasUnitConvergenceRadius.limsup_le_one {c : ℤ → ℂ} (hc : HasUnitConvergenceRadius c) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.cofinite
        (fun k : ℤ ↦ ‖c k‖ ^ ((k.natAbs : ℝ)⁻¹)) ∧
      Filter.limsup (fun k : ℤ ↦ ‖c k‖ ^ ((k.natAbs : ℝ)⁻¹)) Filter.cofinite ≤ 1 := by
  have h2 : Filter.IsBoundedUnder (· ≤ ·) Filter.cofinite
      (fun k : ℤ ↦ ‖c k‖ ^ ((k.natAbs : ℝ)⁻¹)) :=
    ⟨2, by simpa only [Filter.eventually_map] using hc 2 one_lt_two⟩
  refine ⟨h2, le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_⟩
  exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le Filter.cofinite
    (Filter.Eventually.of_forall fun k : ℤ ↦ Real.rpow_nonneg (norm_nonneg (c k)) _)) (hc r hr)

/-- Power series representation (1.5) for $u$ on `Complex.openUnitDisk` with coefficient sequence
$c : \mathbb{Z} \to \mathbb{C}$ satisfying `HasUnitConvergenceRadius c`. -/
def HasAlphaSeries (α : ℝ) (u : ℂ → ℂ) (c : ℤ → ℂ) : Prop :=
  HasUnitConvergenceRadius c ∧
    ∀ z ∈ Complex.openUnitDisk,
      Summable (fun k : ℕ ↦ c (k : ℤ) * z ^ k) ∧
      Summable (fun k : ℕ ↦
        c (-(k + 1 : ℤ)) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) ∧
      u z = (∑' k : ℕ, c (k : ℤ) * z ^ k) +
        ∑' k : ℕ, c (-(k + 1 : ℤ)) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)

/-- Characterization of `HasAlphaSeries`. -/
@[simp, grind =]
lemma hasAlphaSeries_iff {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℂ} :
    HasAlphaSeries α u c ↔
      HasUnitConvergenceRadius c ∧
      ∀ z ∈ Complex.openUnitDisk,
        Summable (fun k : ℕ ↦ c (k : ℤ) * z ^ k) ∧
        Summable (fun k : ℕ ↦
          c (-(k + 1 : ℤ)) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) ∧
        u z = (∑' k : ℕ, c (k : ℤ) * z ^ k) +
          ∑' k : ℕ, c (-(k + 1 : ℤ)) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) *
            (star z) ^ (k + 1) := by rfl

/-- Evaluation of $c_0$ from an $\alpha$-harmonic series at $z = 0$. -/
theorem HasAlphaSeries.coeff_zero {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℂ}
    (hu : HasAlphaSeries α u c) : c 0 = u 0 := by
  have h0 := (hasAlphaSeries_iff.mp hu).2 0 (by simp)
  rw [h0.2.2]
  have s1 : (∑' k : ℕ, c (k : ℤ) * (0 : ℂ) ^ k) = c 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [hk]
  have s2 : (∑' k : ℕ,
      c (-(k + 1 : ℤ)) * (kernelP α (k + 1) (‖(0 : ℂ)‖ ^ 2) : ℂ) * (star (0 : ℂ)) ^ (k + 1)) =
      0 := by
    simp
  rw [s1, s2, add_zero]

/-! ### Sense-Preserving Mappings and Canonical Subclasses -/

/-- A complex-valued mapping $u : \mathbb{C} \to \mathbb{C}$ is *sense-preserving at $z_0$* in the
sense of Duren--Long (Section 1, p. 3): $\partial_z u \not\equiv 0$ on $\mathbb{D}$, $z_0$ is not
an accumulation point of zeros of $\partial_z u$, and the dilatation
$\omega(z) = \partial_z(\bar u)(z) / \partial_z u(z)$ extends continuously (possibly with a
removable singularity) to $z_0$ with value $w$ satisfying $|w| < 1$. -/
def IsAlphaSensePreservingAt (u : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  (∃ z ∈ Complex.openUnitDisk, Complex.planarWirtingerDeriv u z ≠ 0) ∧
    (∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, Complex.planarWirtingerDeriv u z ≠ 0) ∧
    ∃ w : ℂ, ‖w‖ < 1 ∧
      Tendsto (fun z ↦ Complex.planarWirtingerDeriv (star ∘ u) z /
          Complex.planarWirtingerDeriv u z)
        (nhdsWithin z₀ {z₀}ᶜ) (𝓝 w)

/-- Pointwise characterization of `IsAlphaSensePreservingAt`. -/
@[simp, grind =]
lemma isAlphaSensePreservingAt_iff {u : ℂ → ℂ} {z₀ : ℂ} :
    IsAlphaSensePreservingAt u z₀ ↔
      (∃ z ∈ Complex.openUnitDisk, Complex.planarWirtingerDeriv u z ≠ 0) ∧
      (∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, Complex.planarWirtingerDeriv u z ≠ 0) ∧
      ∃ w : ℂ, ‖w‖ < 1 ∧
        Tendsto (fun z ↦ Complex.planarWirtingerDeriv (star ∘ u) z /
            Complex.planarWirtingerDeriv u z)
          (nhdsWithin z₀ {z₀}ᶜ) (𝓝 w) := by rfl

/-- A mapping $u$ is sense-preserving on the unit disk $\mathbb{D}$ if it is sense-preserving at
every $z_0 \in \mathbb{D}$. -/
def IsAlphaSensePreservingOnDisk (u : ℂ → ℂ) : Prop :=
  ∀ z₀ ∈ Complex.openUnitDisk, IsAlphaSensePreservingAt u z₀

/-- Characterization of `IsAlphaSensePreservingOnDisk`. -/
@[simp, grind =]
lemma isAlphaSensePreservingOnDisk_iff {u : ℂ → ℂ} :
    IsAlphaSensePreservingOnDisk u ↔
      ∀ z₀ ∈ Complex.openUnitDisk, IsAlphaSensePreservingAt u z₀ := by rfl

/-- Wirtinger derivative of the conjugate map `star ∘ u`:
$\partial_z (\bar u)(z) = \overline{\partial_{\bar z} u(z)}$. -/
theorem planarWirtingerDeriv_star_comp {u : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z) :
    Complex.planarWirtingerDeriv (star ∘ u) z = star (Complex.planarWirtingerDerivBar u z) := by
  have hconj : DifferentiableAt ℝ (star : ℂ → ℂ) (u z) :=
    Complex.conjCLE.differentiableAt
  rw [Complex.planarWirtingerDeriv_comp hconj hu]
  change Complex.planarWirtingerDeriv conj (u z) * Complex.planarWirtingerDeriv u z +
      Complex.planarWirtingerDerivBar conj (u z) * conj (Complex.planarWirtingerDerivBar u z) =
    star (Complex.planarWirtingerDerivBar u z)
  rw [Complex.planarWirtingerDeriv_conj, Complex.planarWirtingerDerivBar_conj,
    zero_mul, zero_add, one_mul]
  rfl

private lemma continuousAt_planarWirtingerDeriv {u : ℂ → ℂ} {z₀ : ℂ}
    (hu : ContDiffAt ℝ 1 u z₀) :
    ContinuousAt (Complex.planarWirtingerDeriv u) z₀ := by
  have hf : ContinuousAt (fderiv ℝ u) z₀ := hu.continuousAt_fderiv (by decide)
  have h1 : ContinuousAt (fun z ↦ fderiv ℝ u z 1) z₀ :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.continuousAt.comp hf
  have hI : ContinuousAt (fun z ↦ fderiv ℝ u z Complex.I) z₀ :=
    (ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.continuousAt.comp hf
  have heq : Complex.planarWirtingerDeriv u =
      fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ u z 1 - Complex.I * fderiv ℝ u z Complex.I) :=
    funext (Complex.planarWirtingerDeriv_eq_fderiv u)
  rw [heq]
  exact continuousAt_const.mul (h1.sub (continuousAt_const.mul hI))

private lemma continuousAt_planarWirtingerDerivBar {u : ℂ → ℂ} {z₀ : ℂ}
    (hu : ContDiffAt ℝ 1 u z₀) :
    ContinuousAt (Complex.planarWirtingerDerivBar u) z₀ := by
  have hf : ContinuousAt (fderiv ℝ u) z₀ := hu.continuousAt_fderiv (by decide)
  have h1 : ContinuousAt (fun z ↦ fderiv ℝ u z 1) z₀ :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.continuousAt.comp hf
  have hI : ContinuousAt (fun z ↦ fderiv ℝ u z Complex.I) z₀ :=
    (ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.continuousAt.comp hf
  have heq : Complex.planarWirtingerDerivBar u =
      fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ u z 1 + Complex.I * fderiv ℝ u z Complex.I) :=
    funext (Complex.planarWirtingerDerivBar_eq_fderiv u)
  rw [heq]
  exact continuousAt_const.mul (h1.add (continuousAt_const.mul hI))

/-- At any point $z_0 \in \mathbb{D}$ where $u$ is $C^1$ on a neighborhood and sense-preserving,
$\|\partial_{\bar z} u(z_0)\| \le \|\partial_z u(z_0)\|$, hence $0 \le J_u(z_0)$. -/
theorem norm_planarWirtingerDerivBar_le_of_sensePreservingAt {u : ℂ → ℂ} {z₀ : ℂ}
    (hu : ContDiffAt ℝ 1 u z₀) (hsp : IsAlphaSensePreservingAt u z₀) :
    ‖Complex.planarWirtingerDerivBar u z₀‖ ≤ ‖Complex.planarWirtingerDeriv u z₀‖ := by
  obtain ⟨_, hne, w, hw, ht⟩ := isAlphaSensePreservingAt_iff.mp hsp
  have hd_u : ContinuousAt (Complex.planarWirtingerDeriv u) z₀ :=
    continuousAt_planarWirtingerDeriv hu
  have hd_bar : ContinuousAt (Complex.planarWirtingerDerivBar u) z₀ :=
    continuousAt_planarWirtingerDerivBar hu
  have hstar_lim : Tendsto (fun z ↦ star (Complex.planarWirtingerDerivBar u z))
      (nhdsWithin z₀ {z₀}ᶜ) (𝓝 (star (Complex.planarWirtingerDerivBar u z₀))) :=
    (continuous_star.continuousAt.comp hd_bar).tendsto.mono_left nhdsWithin_le_nhds
  have hu_lim : Tendsto (Complex.planarWirtingerDeriv u)
      (nhdsWithin z₀ {z₀}ᶜ) (𝓝 (Complex.planarWirtingerDeriv u z₀)) :=
    hd_u.tendsto.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun z ↦ (Complex.planarWirtingerDeriv (star ∘ u) z /
      Complex.planarWirtingerDeriv u z) * Complex.planarWirtingerDeriv u z)
      (nhdsWithin z₀ {z₀}ᶜ) (𝓝 (w * Complex.planarWirtingerDeriv u z₀)) :=
    ht.mul hu_lim
  have hev_eq : (fun z ↦ (Complex.planarWirtingerDeriv (star ∘ u) z /
      Complex.planarWirtingerDeriv u z) * Complex.planarWirtingerDeriv u z) =ᶠ[nhdsWithin z₀ {z₀}ᶜ]
      fun z ↦ star (Complex.planarWirtingerDerivBar u z) := by
    have hdiff_nhds : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ u z :=
      (hu.eventually (by decide)).mono fun z hz ↦ hz.differentiableAt (by decide)
    filter_upwards [hne, hdiff_nhds.filter_mono nhdsWithin_le_nhds] with z hzn hzd
    rw [div_mul_cancel₀ _ hzn, planarWirtingerDeriv_star_comp hzd]
  have hlim_eq : star (Complex.planarWirtingerDerivBar u z₀) =
      w * Complex.planarWirtingerDeriv u z₀ :=
    tendsto_nhds_unique hstar_lim (hmul.congr' hev_eq)
  have hnorm : ‖Complex.planarWirtingerDerivBar u z₀‖ =
      ‖w‖ * ‖Complex.planarWirtingerDeriv u z₀‖ := by
    calc ‖Complex.planarWirtingerDerivBar u z₀‖
        = ‖star (Complex.planarWirtingerDerivBar u z₀)‖ := (norm_star _).symm
      _ = ‖w * Complex.planarWirtingerDeriv u z₀‖ := by rw [hlim_eq]
      _ = ‖w‖ * ‖Complex.planarWirtingerDeriv u z₀‖ := norm_mul _ _
  rw [hnorm]
  exact mul_le_of_le_one_left (norm_nonneg _) hw.le

/-- If $u$ is $C^1$ at $z_0$, sense-preserving at $z_0$, and $\partial_z u(z_0) \ne 0$, then
strictly $\|\partial_{\bar z} u(z_0)\| < \|\partial_z u(z_0)\|$ and $0 < J_u(z_0)$. -/
theorem complexJacobian_pos_of_sensePreservingAt_ne_zero {u : ℂ → ℂ} {z₀ : ℂ}
    (hu : ContDiffAt ℝ 1 u z₀) (hsp : IsAlphaSensePreservingAt u z₀)
    (hne0 : Complex.planarWirtingerDeriv u z₀ ≠ 0) :
    0 < Complex.complexJacobian u z₀ := by
  obtain ⟨_, _, w, hw, ht⟩ := isAlphaSensePreservingAt_iff.mp hsp
  have hd_u : ContinuousAt (Complex.planarWirtingerDeriv u) z₀ :=
    continuousAt_planarWirtingerDeriv hu
  have hd_bar : ContinuousAt (Complex.planarWirtingerDerivBar u) z₀ :=
    continuousAt_planarWirtingerDerivBar hu
  have hdiv : Tendsto (fun z ↦ star (Complex.planarWirtingerDerivBar u z) /
      Complex.planarWirtingerDeriv u z)
      (nhdsWithin z₀ {z₀}ᶜ)
      (𝓝 (star (Complex.planarWirtingerDerivBar u z₀) / Complex.planarWirtingerDeriv u z₀)) :=
    ((continuous_star.continuousAt.comp hd_bar).div hd_u hne0).tendsto.mono_left
      nhdsWithin_le_nhds
  have hev : (fun z ↦ star (Complex.planarWirtingerDerivBar u z) /
      Complex.planarWirtingerDeriv u z) =ᶠ[nhdsWithin z₀ {z₀}ᶜ]
      fun z ↦ Complex.planarWirtingerDeriv (star ∘ u) z / Complex.planarWirtingerDeriv u z := by
    have hdiff_nhds : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ u z :=
      (hu.eventually (by decide)).mono fun z hz ↦ hz.differentiableAt (by decide)
    filter_upwards [hdiff_nhds.filter_mono nhdsWithin_le_nhds] with z hzd
    rw [planarWirtingerDeriv_star_comp hzd]
  have hw_eq : w =
      star (Complex.planarWirtingerDerivBar u z₀) / Complex.planarWirtingerDeriv u z₀ :=
    tendsto_nhds_unique ht (hdiv.congr' hev)
  rw [hw_eq, norm_div, norm_star, div_lt_one (norm_pos_iff.mpr hne0)] at hw
  exact (Complex.complexJacobian_pos_iff_norm_lt u z₀).mpr hw

/-- Nonnegative Jacobian $0 \le J_u(z_0)$ at any $C^1$ sense-preserving point $z_0$. -/
theorem complexJacobian_nonneg_of_sensePreservingAt {u : ℂ → ℂ} {z₀ : ℂ}
    (hu : ContDiffAt ℝ 1 u z₀) (hsp : IsAlphaSensePreservingAt u z₀) :
    0 ≤ Complex.complexJacobian u z₀ := by
  rw [Complex.complexJacobian_apply, sub_nonneg]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_planarWirtingerDerivBar_le_of_sensePreservingAt hu hsp) 2

/-- Identity map is sense-preserving on `Complex.openUnitDisk`. -/
theorem isAlphaSensePreservingOnDisk_id : IsAlphaSensePreservingOnDisk (id : ℂ → ℂ) := by
  intro z₀ _
  refine ⟨⟨0, by simp, by simp⟩, Eventually.of_forall (fun _ ↦ by simp), 0, by simp, ?_⟩
  have hfun : (fun z : ℂ ↦ Complex.planarWirtingerDeriv (star ∘ id) z /
      Complex.planarWirtingerDeriv id z) = fun _ ↦ 0 := by
    ext z
    change Complex.planarWirtingerDeriv (conj : ℂ → ℂ) z /
      Complex.planarWirtingerDeriv (id : ℂ → ℂ) z = 0
    simp
  rw [hfun]
  exact tendsto_const_nhds

/-- The family $H_\alpha$ of all complex-valued kernel $\alpha$-harmonic mappings on
$\mathbb{D}$. -/
def HAlpha (α : ℝ) : Set (ℂ → ℂ) :=
  { u | IsAlphaHarmonic α u }

/-- Membership in `HAlpha`. -/
@[simp, grind =]
lemma mem_HAlpha_iff {α : ℝ} {u : ℂ → ℂ} :
    u ∈ HAlpha α ↔ IsAlphaHarmonic α u := by rfl

/-- The normalized univalent sense-preserving subclass $S_{H_\alpha}$: mappings $u \in H_\alpha$
that are univalent and sense-preserving in $\mathbb{D}$ with $u(0) = 0$ and $c_1 = u_z(0) = 1$. -/
def SHAlpha (α : ℝ) : Set (ℂ → ℂ) :=
  { u | IsAlphaHarmonic α u ∧ Set.InjOn u Complex.openUnitDisk ∧
    IsAlphaSensePreservingOnDisk u ∧ u 0 = 0 ∧ Complex.planarWirtingerDeriv u 0 = 1 }

/-- Membership in `SHAlpha`. -/
@[simp, grind =]
lemma mem_SHAlpha_iff {α : ℝ} {u : ℂ → ℂ} :
    u ∈ SHAlpha α ↔
      IsAlphaHarmonic α u ∧ Set.InjOn u Complex.openUnitDisk ∧
      IsAlphaSensePreservingOnDisk u ∧ u 0 = 0 ∧ Complex.planarWirtingerDeriv u 0 = 1 := by
  rfl

/-- For any $u \in S_{H_\alpha}$, $J_u(0) > 0$ implies $|c_{-1}| = |u_{\bar z}(0)| < 1$. -/
theorem norm_planarWirtingerDerivBar_zero_lt_one_of_mem_SHAlpha {α : ℝ} {u : ℂ → ℂ}
    (hu : u ∈ SHAlpha α) :
    ‖Complex.planarWirtingerDerivBar u 0‖ < 1 := by
  obtain ⟨hharm, _, hsp, _, hc1⟩ := mem_SHAlpha_iff.mp hu
  have h1 : ContDiffAt ℝ 1 u 0 :=
    (hharm.contDiffOn.contDiffAt (Complex.isOpen_openUnitDisk.mem_nhds (by simp))).of_le
      (by decide)
  have hJ : 0 < Complex.complexJacobian u 0 :=
    complexJacobian_pos_of_sensePreservingAt_ne_zero h1 (hsp 0 (by simp))
      (by rw [hc1]; exact one_ne_zero)
  have hlt := (Complex.complexJacobian_pos_iff_norm_lt u 0).mp hJ
  rwa [hc1, norm_one] at hlt

/-- The subclass $S^o_{H_\alpha}$ of $S_{H_\alpha}$ satisfying $c_{-1} = u_{\bar z}(0) = 0$. -/
def SOHAlpha (α : ℝ) : Set (ℂ → ℂ) :=
  { u ∈ SHAlpha α | Complex.planarWirtingerDerivBar u 0 = 0 }

/-- Membership in `SOHAlpha`. -/
@[simp, grind =]
lemma mem_SOHAlpha_iff {α : ℝ} {u : ℂ → ℂ} :
    u ∈ SOHAlpha α ↔ u ∈ SHAlpha α ∧ Complex.planarWirtingerDerivBar u 0 = 0 := by rfl

/-- The typically real subclass $TS_{H_\alpha}$ of $S_{H_\alpha}$ consisting of mappings whose
power series coefficients $c_k$ ($k \in \mathbb{Z}$) are all real numbers. -/
def TSHAlpha (α : ℝ) : Set (ℂ → ℂ) :=
  { u ∈ SHAlpha α | ∃ c : ℤ → ℝ, HasAlphaSeries α u (fun k ↦ (c k : ℂ)) }

/-- Membership in `TSHAlpha`. -/
@[simp, grind =]
lemma mem_TSHAlpha_iff {α : ℝ} {u : ℂ → ℂ} :
    u ∈ TSHAlpha α ↔
      u ∈ SHAlpha α ∧ ∃ c : ℤ → ℝ, HasAlphaSeries α u (fun k ↦ (c k : ℂ)) := by rfl

/-- The subclass $TS^o_{H_\alpha}$ of $TS_{H_\alpha}$ satisfying $c_{-1} = u_{\bar z}(0) = 0$. -/
def TSOHAlpha (α : ℝ) : Set (ℂ → ℂ) :=
  { u ∈ TSHAlpha α | Complex.planarWirtingerDerivBar u 0 = 0 }

/-- Membership in `TSOHAlpha`. -/
@[simp, grind =]
lemma mem_TSOHAlpha_iff {α : ℝ} {u : ℂ → ℂ} :
    u ∈ TSOHAlpha α ↔ u ∈ TSHAlpha α ∧ Complex.planarWirtingerDerivBar u 0 = 0 := by rfl

end Papers.arxiv_2401_10434

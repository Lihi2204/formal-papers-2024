module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Lev, "Completeness of uniformly
   discrete translates in $L^p(\mathbb{R})$", arXiv:2401.15588,
   https://arxiv.org/abs/2401.15588. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.SchwartzSpace.FlatSubmodule
public import PaperLib.Analysis.Fourier.LandauExponentials
public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Topology.Baire.CompleteMetrizable

import PaperLib.Analysis.Distribution.OneDimDistribution
import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
import PaperLib.Analysis.Distribution.TemperedSupport
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Metrizable.Basic
import TauCeti.Analysis.Distribution.Regularization
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Convolution

/-!
# Compactly Supported Tempered Distributions and the Flat Schwartz Space $I_0(\mathbb{R})$

This module formalizes the distributional preliminaries, the uniqueness theorem for compactly
supported tempered distributions on Landau multi-interval domains, the flat Schwartz subspace
$I_0(\mathbb{R})$ and its dense subspace $J_0(\mathbb{R})$, and the zero-free entire approximation
step from Nir Lev, *Completeness of uniformly discrete translates in $L^p(\mathbb{R})$*
(`arXiv:2401.15588v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_15588.expBasis`: the complex exponential function
  $e_x(t) = e^{2\pi i x t}$ on $\mathbb{R}$, together with temperate growth and Fourier shift
  properties (`expBasis_hasTemperateGrowth`, `fourier_smulLeftCLM_expBasis`).
* `Papers.arxiv_2401_15588.schwartzMul`: pointwise multiplication of Schwartz functions on
  $\mathbb{R}$.
* `Papers.arxiv_2401_15588.compactFourierEval`: evaluation $\widehat{\alpha}(x) = \alpha(e_{-x})$
  of the Fourier transform of a compactly supported tempered distribution
  $\alpha \in \mathcal{S}'(\mathbb{R})$, cutoff-independent on neighborhoods of
  $\mathrm{supp}(\alpha)$ and representing $\widehat{\alpha}$ by integration
  (`fourier_apply_eq_integral_compactFourierEval`).
* `Papers.arxiv_2401_15588.landau_temperedDistribution_eq_zero`: uniqueness of a tempered
  distribution supported in a Landau multi-interval domain $\Omega_{h, K}$ whose Fourier transform
  vanishes at $\{-\lambda_n\}_{n > N}$.
* `Papers.arxiv_2401_15588.I0`: the closed subspace
  $I_0(\mathbb{R}) \subseteq \mathcal{S}(\mathbb{R})$ of Schwartz functions flat on $\mathbb{Z}$,
  equipped with Fréchet, complete metrizable, second-countable, separable, and Baire space
  structure.
* `Papers.arxiv_2401_15588.J0`, `Papers.arxiv_2401_15588.dense_J0_I0`: the subspace
  $J_0(\mathbb{R})$ of compactly supported smooth functions vanishing on a neighborhood of
  $\mathbb{Z}$, and its density in $I_0(\mathbb{R})$.
* `Papers.arxiv_2401_15588.exists_schwartz_ne_zero_on_Icc`: approximation of compactly supported
  Schwartz functions by Schwartz functions without zeros on $[-R, R]$ via vertically shifted
  Paley–Wiener entire functions.
-/

public section

noncomputable section

open Complex Filter FourierTransform MeasureTheory Metric Real Set TopologicalSpace Topology
open scoped BigOperators ComplexConjugate ContDiff Convolution Distributions
  FourierTransform LineDeriv Pointwise SchwartzMap TemperedDistribution TestFunction Topology

namespace Papers.arxiv_2401_15588

/-! ### Exponentials, Schwartz multiplication, and compactly supported Fourier evaluation -/

/-- The complex exponential function `e_x(t) = exp(2π i x t)` on `ℝ`. -/
def expBasis (x t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (t : ℂ))

/-- Unapplied definitional equality for `expBasis`. -/
theorem expBasis_def (x : ℝ) :
    expBasis x = fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) := by rfl

@[simp, grind =]
theorem expBasis_apply (x t : ℝ) :
    expBasis x t = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) := by rfl

theorem expBasis_zero (t : ℝ) : expBasis 0 t = 1 := by simp
theorem expBasis_apply_zero (x : ℝ) : expBasis x 0 = 1 := by simp

theorem expBasis_add_left (x y t : ℝ) :
    expBasis (x + y) t = expBasis x t * expBasis y t := by
  simp only [expBasis_apply, Complex.ofReal_add, ← Complex.exp_add]; congr 1; ring

theorem expBasis_sub_right (x t s : ℝ) :
    expBasis x (t - s) = expBasis x t * expBasis (-x) s := by
  simp only [expBasis_apply, Complex.ofReal_sub, Complex.ofReal_neg, ← Complex.exp_add]
  congr 1; ring

theorem norm_expBasis (x t : ℝ) : ‖expBasis x t‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * (x : ℂ) * (t : ℂ) = ((2 * Real.pi * x * t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [expBasis_apply, h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x * t)

/-- For every frequency `x : ℝ`, `expBasis x` has temperate growth on `ℝ`. -/
theorem expBasis_hasTemperateGrowth (x : ℝ) : (expBasis x).HasTemperateGrowth := by
  have hcomp := Complex.hasTemperateGrowth_exp_mul_I.comp
    (((2 * Real.pi * x) • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth)
  convert hcomp using 1
  ext t
  simp only [expBasis_apply, Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul]
  congr 1; push_cast; ring

/-- Multiplying a Schwartz function by `expBasis lam` shifts its Fourier transform by `lam`. -/
theorem fourier_smulLeftCLM_expBasis (lam : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    𝓕 (SchwartzMap.smulLeftCLM ℂ (expBasis lam) φ) x = (𝓕 φ) (x - lam) := by
  change 𝓕 ((SchwartzMap.smulLeftCLM ℂ (expBasis lam) φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x =
    𝓕 (φ : ℝ → ℂ) (x - lam)
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply (expBasis_hasTemperateGrowth lam)]
  simp only [expBasis_apply, smul_eq_mul, ← mul_assoc]
  congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Pointwise product of two Schwartz functions on `ℝ`. -/
def schwartzMul (g φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (g : ℝ → ℂ) φ

/-- Unapplied definitional equality for `schwartzMul`. -/
theorem schwartzMul_def (g φ : 𝓢(ℝ, ℂ)) :
    schwartzMul g φ = SchwartzMap.smulLeftCLM ℂ (g : ℝ → ℂ) φ := by rfl

@[simp, grind =]
theorem schwartzMul_apply (g φ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    schwartzMul g φ t = g t * φ t := by
  rw [schwartzMul_def, SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth]; rfl

theorem schwartzMul_comm (g φ : 𝓢(ℝ, ℂ)) : schwartzMul g φ = schwartzMul φ g := by
  ext t; simp [mul_comm]

/-- Left multiplication in `schwartzMul` is continuous in the first argument. -/
theorem continuous_schwartzMul_left (η : 𝓢(ℝ, ℂ)) :
    Continuous fun q : 𝓢(ℝ, ℂ) ↦ schwartzMul q η := by
  have h : (fun q : 𝓢(ℝ, ℂ) ↦ schwartzMul q η) = SchwartzMap.smulLeftCLM ℂ (η : ℝ → ℂ) := by
    ext q t; rw [schwartzMul_comm, schwartzMul_def]
  rw [h]
  exact (SchwartzMap.smulLeftCLM ℂ (η : ℝ → ℂ)).continuous

/-- Right multiplication in `schwartzMul` is continuous in the second argument. -/
theorem continuous_schwartzMul_right (g : 𝓢(ℝ, ℂ)) :
    Continuous fun φ : 𝓢(ℝ, ℂ) ↦ schwartzMul g φ :=
  (SchwartzMap.smulLeftCLM ℂ (g : ℝ → ℂ)).continuous

/-- Topological support of a pointwise product of Schwartz functions lies in the intersection of
their topological supports. -/
theorem tsupport_schwartzMul_subset (g φ : 𝓢(ℝ, ℂ)) :
    tsupport (schwartzMul g φ : ℝ → ℂ) ⊆ tsupport (g : ℝ → ℂ) ∩ tsupport (φ : ℝ → ℂ) := by
  have hcoe : (schwartzMul g φ : ℝ → ℂ) = (g : ℝ → ℂ) * (φ : ℝ → ℂ) :=
    funext (schwartzMul_apply g φ)
  rw [hcoe]
  exact Set.subset_inter tsupport_mul_subset_left tsupport_mul_subset_right

/-- Multiplying a tempered distribution by a function `g` of temperate growth restricts its
distribution support to `tsupport g ∩ dsupport α`. -/
theorem dsupport_tempered_smulLeftCLM_subset_inter {g : ℝ → ℂ} (hg : g.HasTemperateGrowth)
    (α : 𝓢'(ℝ, ℂ)) :
    Distribution.dsupport (TemperedDistribution.smulLeftCLM ℂ g α) ⊆
      tsupport g ∩ Distribution.dsupport α := by
  refine Set.subset_inter ?_ (Distribution.TemperedDistribution.dsupport_smulLeftCLM_subset hg)
  have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
  have hvan :
      Distribution.IsVanishingOn (TemperedDistribution.smulLeftCLM ℂ g α) (tsupport g)ᶜ := by
    intro φ hφ
    rw [TemperedDistribution.smulLeftCLM_apply_apply]
    have hzero : SchwartzMap.smulLeftCLM ℂ g φ = 0 := by
      ext t
      rw [SchwartzMap.smulLeftCLM_apply_apply hg, zero_apply, smul_eq_mul]
      by_cases ht : t ∈ tsupport (φ : ℝ → ℂ)
      · rw [image_eq_zero_of_notMem_tsupport (hφ ht), zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport ht, mul_zero]
    rw [hzero, map_zero]
  have hdisj := (TemperedDistribution.isVanishingOn_iff_disjoint_dsupport _ hopen).mp hvan
  exact fun x hx ↦ by by_contra hxg; exact Set.disjoint_left.mp hdisj hxg hx

private def cutoffBump (R : ℝ) : ContDiffBump (0 : ℝ) :=
  ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩

private theorem hasCompactSupport_ofReal_cutoffBump (R : ℝ) :
    HasCompactSupport (fun t : ℝ ↦ ((cutoffBump R t : ℝ) : ℂ)) :=
  (cutoffBump R).hasCompactSupport.comp_left Complex.ofReal_zero

private def cutoffSchwartz (R : ℝ) : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_ofReal_cutoffBump R).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (cutoffBump R).contDiff)

private theorem cutoffSchwartz_apply (R t : ℝ) :
    cutoffSchwartz R t = ((cutoffBump R t : ℝ) : ℂ) := by rfl

private theorem cutoffSchwartz_eq_one_of_abs_le {R t : ℝ} (ht : |t| ≤ max R 0 + 1) :
    cutoffSchwartz R t = 1 := by
  rw [cutoffSchwartz_apply]
  have hmem : t ∈ Metric.closedBall (0 : ℝ) (cutoffBump R).rIn := by
    simpa [cutoffBump, Real.dist_eq] using ht
  rw [(cutoffBump R).one_of_mem_closedBall hmem, Complex.ofReal_one]

/-- Pointwise evaluation `α̂(x) = α(e_{-x})` of the Fourier transform of a compactly supported
tempered distribution `α ∈ 𝓢'(ℝ, ℂ)` (returning `0` when `dsupport α` is not compact). -/
def compactFourierEval (α : 𝓢'(ℝ, ℂ)) (x : ℝ) : ℂ := by
  classical
  exact if IsCompact (Distribution.dsupport α) then
    α (SchwartzMap.smulLeftCLM ℂ (expBasis (-x))
      (cutoffSchwartz (sSup ((fun t : ℝ ↦ |t|) '' Distribution.dsupport α))))
  else 0

/-- Outside compactly supported tempered distributions, `compactFourierEval` takes the value `0`. -/
theorem compactFourierEval_eq_zero_of_not_isCompact {α : 𝓢'(ℝ, ℂ)}
    (h : ¬ IsCompact (Distribution.dsupport α)) (x : ℝ) :
    compactFourierEval α x = 0 := by
  classical
  unfold compactFourierEval
  exact ite_eq_right_iff.mpr fun hc ↦ (h hc).elim

/-- Cutoff independence of `compactFourierEval`: if `dsupport α` is compact and `χ ∈ 𝓢(ℝ, ℂ)`
equals `1` on a neighborhood of `dsupport α`, then `compactFourierEval α x = α(e_{-x} · χ)`. -/
theorem compactFourierEval_eq_of_eventuallyEq_one {α : 𝓢'(ℝ, ℂ)}
    (hcomp : IsCompact (Distribution.dsupport α)) {χ : 𝓢(ℝ, ℂ)}
    (hχ : (χ : ℝ → ℂ) =ᶠ[𝓝ˢ (Distribution.dsupport α)] 1) (x : ℝ) :
    compactFourierEval α x = α (SchwartzMap.smulLeftCLM ℂ (expBasis (-x)) χ) := by
  classical
  unfold compactFourierEval
  rw [ite_eq_left_iff.mpr fun hnc ↦ (hnc hcomp).elim]
  set S : Set ℝ := (fun t : ℝ ↦ |t|) '' Distribution.dsupport α
  set R₀ : ℝ := sSup S
  have hS_bdd : BddAbove S := (hcomp.image continuous_abs).bddAbove
  have hcut : (cutoffSchwartz R₀ : ℝ → ℂ) =ᶠ[𝓝ˢ (Distribution.dsupport α)] 1 := by
    let U : Set ℝ := {t : ℝ | |t| < max R₀ 0 + 1}
    have hU_open : IsOpen U := isOpen_lt continuous_abs continuous_const
    have hsub : Distribution.dsupport α ⊆ U := fun t ht ↦
      lt_of_le_of_lt ((le_csSup hS_bdd ⟨t, ht, rfl⟩).trans (le_max_left R₀ 0)) (by linarith)
    exact Filter.eventually_of_mem (hU_open.mem_nhdsSet.mpr hsub) fun _ ht ↦
      cutoffSchwartz_eq_one_of_abs_le (le_of_lt ht)
  apply TemperedDistribution.apply_eq_apply_of_eventuallyEq
  filter_upwards [hcut, hχ] with t ht₁ ht₂
  rw [SchwartzMap.smulLeftCLM_apply_apply (expBasis_hasTemperateGrowth (-x)),
    SchwartzMap.smulLeftCLM_apply_apply (expBasis_hasTemperateGrowth (-x)), ht₁, ht₂]

/-- Explicit interval-cutoff formula for `compactFourierEval`: if `dsupport α ⊆ [-R, R]` and
`χ ∈ 𝓢(ℝ, ℂ)` equals `1` on `[-R - 1, R + 1]`, then `compactFourierEval α x = α(e_{-x} · χ)`. -/
theorem compactFourierEval_eq_of_dsupport_subset_Icc {α : 𝓢'(ℝ, ℂ)} {R : ℝ}
    (hsupp : Distribution.dsupport α ⊆ Set.Icc (-R) R) {χ : 𝓢(ℝ, ℂ)}
    (hχ : ∀ t ∈ Set.Icc (-R - 1) (R + 1), χ t = 1) (x : ℝ) :
    compactFourierEval α x = α (SchwartzMap.smulLeftCLM ℂ (expBasis (-x)) χ) := by
  have hcomp : IsCompact (Distribution.dsupport α) :=
    IsCompact.of_isClosed_subset isCompact_Icc Distribution.isClosed_dsupport hsupp
  apply compactFourierEval_eq_of_eventuallyEq_one hcomp _ x
  have hsub : Distribution.dsupport α ⊆ Set.Ioo (-R - 1) (R + 1) := fun t ht ↦
    ⟨by linarith [(hsupp ht).1], by linarith [(hsupp ht).2]⟩
  exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhdsSet.mpr hsub) fun t ht ↦
    hχ t ⟨ht.1.le, ht.2.le⟩

/-- For a compactly supported Schwartz function `φ`, the Fourier evaluation of the product
distribution `φ · β` at `x` is `β(e_{-x} · φ)`. -/
theorem compactFourierEval_smulLeftCLM_of_hasCompactSupport {φ : 𝓢(ℝ, ℂ)}
    (hφ : HasCompactSupport (φ : ℝ → ℂ)) (β : 𝓢'(ℝ, ℂ)) (x : ℝ) :
    compactFourierEval (TemperedDistribution.smulLeftCLM ℂ (φ : ℝ → ℂ) β) x =
      β (SchwartzMap.smulLeftCLM ℂ (expBasis (-x)) φ) := by
  obtain ⟨R, hR⟩ := hφ.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hR_Icc : tsupport (φ : ℝ → ℂ) ⊆ Set.Icc (-|R|) |R| := fun t ht ↦ by
    have hmem := hR ht
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact abs_le.mp (hmem.trans (le_abs_self R))
  have hsupp : Distribution.dsupport (TemperedDistribution.smulLeftCLM ℂ (φ : ℝ → ℂ) β) ⊆
      Set.Icc (-|R|) |R| :=
    (dsupport_tempered_smulLeftCLM_subset_inter φ.hasTemperateGrowth β).trans
      (Set.inter_subset_left.trans hR_Icc)
  let χ : 𝓢(ℝ, ℂ) := cutoffSchwartz |R|
  have hχ : ∀ t ∈ Set.Icc (-|R| - 1) (|R| + 1), χ t = 1 := fun t ht ↦ by
    apply cutoffSchwartz_eq_one_of_abs_le
    rw [max_eq_left (abs_nonneg R)]
    exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  rw [compactFourierEval_eq_of_dsupport_subset_Icc hsupp hχ x,
    TemperedDistribution.smulLeftCLM_apply_apply]
  congr 1; ext t
  rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (expBasis_hasTemperateGrowth (-x)),
    SchwartzMap.smulLeftCLM_apply_apply (expBasis_hasTemperateGrowth (-x))]
  simp only [smul_eq_mul]
  by_cases ht : t ∈ tsupport (φ : ℝ → ℂ)
  · have ht' := hR_Icc ht
    rw [hχ t ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, mul_one, mul_comm]
  · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, mul_zero]

/-! ### The flat Schwartz subspace $I_0(\mathbb{R})$ and its topological properties -/

/-- The closed subspace `I_0(ℝ) ⊆ 𝓢(ℝ, ℂ)` of Schwartz functions flat at every integer. -/
def I0 : Submodule ℂ 𝓢(ℝ, ℂ) :=
  SchwartzMap.flatSubmodule ℂ (Set.range (Int.cast : ℤ → ℝ))

/-- Unapplied definitional equality for `I0`. -/
theorem I0_def : I0 = SchwartzMap.flatSubmodule ℂ (Set.range (Int.cast : ℤ → ℝ)) := by rfl

@[simp, grind =]
theorem mem_I0_iff (φ : 𝓢(ℝ, ℂ)) :
    φ ∈ I0 ↔ ∀ (n : ℤ) (j : ℕ), iteratedDeriv j φ n = 0 := by
  rw [I0_def, SchwartzMap.mem_flatSubmodule_iff]
  refine ⟨fun h n j ↦ by rw [iteratedDeriv_eq_iteratedFDeriv, h j (n : ℝ) ⟨n, rfl⟩]; simp, ?_⟩
  rintro h j _ ⟨n, rfl⟩
  apply ContinuousMultilinearMap.ext; intro v
  have hv : v = fun i : Fin j ↦ (v i) • (1 : ℝ) := funext fun i ↦ by simp
  rw [hv, ContinuousMultilinearMap.map_smul_univ, ← iteratedDeriv_eq_iteratedFDeriv, h n j,
    smul_zero, zero_apply]

/-- `I0` is a closed subspace of `𝓢(ℝ, ℂ)`. -/
theorem isClosed_I0 : IsClosed (I0 : Set 𝓢(ℝ, ℂ)) :=
  SchwartzMap.isClosed_flatSubmodule (Set.range (Int.cast : ℤ → ℝ))

/-- Multiplication by any function of temperate growth preserves `I0`. -/
theorem smulLeftCLM_mem_I0 (g : ℝ → ℂ) {φ : 𝓢(ℝ, ℂ)} (hφ : φ ∈ I0) :
    SchwartzMap.smulLeftCLM ℂ g φ ∈ I0 :=
  SchwartzMap.smulLeftCLM_mem_flatSubmodule g hφ

/-- Pointwise multiplication on the left by any Schwartz function preserves `I0`. -/
theorem schwartzMul_mem_I0_right (g : 𝓢(ℝ, ℂ)) {φ : 𝓢(ℝ, ℂ)} (hφ : φ ∈ I0) :
    schwartzMul g φ ∈ I0 :=
  smulLeftCLM_mem_I0 (g : ℝ → ℂ) hφ

/-- Pointwise multiplication on the right by any Schwartz function preserves `I0`. -/
theorem schwartzMul_mem_I0_left {g : 𝓢(ℝ, ℂ)} (hg : g ∈ I0) (φ : 𝓢(ℝ, ℂ)) :
    schwartzMul g φ ∈ I0 := by
  rw [schwartzMul_comm]; exact schwartzMul_mem_I0_right φ hg

/-- `I0` is a complete uniform space. -/
theorem completeSpace_I0 : CompleteSpace I0 := isClosed_I0.completeSpace_coe

scoped instance instCompleteSpaceI0 : CompleteSpace I0 := completeSpace_I0

/-- `I0` is a Fréchet space over `ℂ`. -/
theorem isFrechetSpace_I0 : IsFrechetSpace ℂ I0 :=
  @IsFrechetSpace.submodule_of_isClosed ℂ 𝓢(ℝ, ℂ) _ _ _ _
    (SchwartzMap.isFrechetSpace (𝕜 := ℂ) (E := ℝ) (F := ℂ)) I0 isClosed_I0

scoped instance instIsFrechetSpaceI0 : IsFrechetSpace ℂ I0 := isFrechetSpace_I0

/-- `I0` is completely metrizable. -/
theorem isCompletelyMetrizableSpace_I0 : TopologicalSpace.IsCompletelyMetrizableSpace I0 :=
  @IsFrechetSpace.isCompletelyMetrizableSpace ℂ I0 _ _ _ _ isFrechetSpace_I0

scoped instance instIsCompletelyMetrizableSpaceI0 :
    TopologicalSpace.IsCompletelyMetrizableSpace I0 := isCompletelyMetrizableSpace_I0

scoped instance instIsCompletelyPseudoMetrizableSpaceI0 :
    TopologicalSpace.IsCompletelyPseudoMetrizableSpace I0 :=
  TopologicalSpace.IsCompletelyMetrizableSpace.toIsCompletelyPseudoMetrizableSpace

/-- `I0` is a Baire space. -/
theorem baireSpace_I0 : BaireSpace I0 := BaireSpace.of_completelyPseudoMetrizable

scoped instance instBaireSpaceI0 : BaireSpace I0 := baireSpace_I0

private def ratGaussian (q : ℚ × ℚ) : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I

private theorem denseRange_ratGaussian : DenseRange ratGaussian := by
  intro z; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨q₁, hq₁⟩ := exists_rat_btwn (sub_lt_self z.re (half_pos hε))
  obtain ⟨q₂, hq₂⟩ := exists_rat_btwn (sub_lt_self z.im (half_pos hε))
  refine ⟨ratGaussian (q₁, q₂), ⟨(q₁, q₂), rfl⟩, ?_⟩
  have hdiff : z - ratGaussian (q₁, q₂) =
      ((z.re - (q₁ : ℝ) : ℝ) : ℂ) + ((z.im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [ratGaussian]
  rw [dist_eq_norm, hdiff]
  have h1 : |z.re - (q₁ : ℝ)| < ε / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h2 : |z.im - (q₂ : ℝ)| < ε / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  refine (norm_add_le _ _).trans_lt ?_
  rw [Complex.norm_real, Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

private theorem separableSpace_schwartz_fin1 :
    TopologicalSpace.SeparableSpace 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := by
  let evalList : List ((ℚ × ℚ) × (Fin 1 → ℕ)) → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    fun L ↦ (L.map fun p ↦ ratGaussian p.1 • SchwartzMap.hermitePiSchwartz 1 p.2).sum
  refine ⟨⟨Set.range evalList, Set.countable_range evalList, fun f ↦ ?_⟩⟩
  rw [← isClosed_closure.closure_eq]
  refine mem_closure_of_tendsto (SchwartzMap.hasSum_hermite_expansion (d := 1) f)
    (Filter.Eventually.of_forall fun s ↦ ?_)
  let Φ : (s → ℂ) → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    fun c ↦ ∑ α : s, c α • SchwartzMap.hermitePiSchwartz 1 α.1
  have hcont : Continuous Φ := by fun_prop
  have hdense_pi : DenseRange (fun g : s → ℚ × ℚ ↦ fun α : s ↦ ratGaussian (g α)) := fun c ↦ by
    rw [mem_closure_iff_nhds]; intro U hU; rw [nhds_pi, Filter.mem_pi] at hU
    obtain ⟨_, _, t, ht, hsub⟩ := hU
    have hchoose : ∀ α : s, ∃ q : ℚ × ℚ, ratGaussian q ∈ t α := fun α ↦ by
      obtain ⟨w, hw_t, ⟨q, rfl⟩⟩ :=
        mem_closure_iff_nhds.mp (denseRange_ratGaussian (c α)) (t α) (ht α)
      exact ⟨q, hw_t⟩
    choose g hg using hchoose
    exact ⟨fun α ↦ ratGaussian (g α), hsub fun α _ ↦ hg α, g, rfl⟩
  have hmem : Φ (fun α : s ↦ SchwartzMap.hermiteCoeffCLM 1 α.1 f) ∈
      closure (Set.range (Φ ∘ fun g : s → ℚ × ℚ ↦ fun α : s ↦ ratGaussian (g α))) := by
    rw [Set.range_comp]
    exact image_closure_subset_closure_image hcont ⟨_, hdense_pi _, rfl⟩
  have hsub : Set.range (Φ ∘ fun g : s → ℚ × ℚ ↦ fun α : s ↦ ratGaussian (g α)) ⊆
      Set.range evalList := by
    rintro _ ⟨g, rfl⟩; refine ⟨s.attach.toList.map fun α ↦ (g α, α.1), ?_⟩
    simp [Φ, evalList, List.map_map, Function.comp_def]
  rw [← Finset.sum_attach s]; exact closure_mono hsub hmem

private theorem secondCountableTopology_schwartz_real : SecondCountableTopology 𝓢(ℝ, ℂ) := by
  have : TopologicalSpace.IsCompletelyMetrizableSpace 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    @IsFrechetSpace.isCompletelyMetrizableSpace ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) _ _ _ _
      (SchwartzMap.isFrechetSpace (𝕜 := ℂ) (E := EuclideanSpace ℝ (Fin 1)) (F := ℂ))
  obtain ⟨s, hsc, hsd⟩ := separableSpace_schwartz_fin1.exists_countable_dense
  have hsep : TopologicalSpace.IsSeparable (Set.univ : Set 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :=
    ⟨s, hsc, fun x _ ↦ hsd x⟩
  have : SecondCountableTopology (Set.univ : Set 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :=
    hsep.secondCountableTopology
  have : SecondCountableTopology 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    (Homeomorph.Set.univ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)).symm.secondCountableTopology
  exact (SchwartzMap.realToFin1CLE (F := ℂ)).toHomeomorph.secondCountableTopology

/-- `I0` has a second-countable topology. -/
theorem secondCountableTopology_I0 : SecondCountableTopology I0 := by
  have : SecondCountableTopology 𝓢(ℝ, ℂ) := secondCountableTopology_schwartz_real
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

scoped instance instSecondCountableTopologyI0 : SecondCountableTopology I0 :=
  secondCountableTopology_I0

/-- `I0` is a separable topological space. -/
theorem separableSpace_I0 : TopologicalSpace.SeparableSpace I0 :=
  TopologicalSpace.SecondCountableTopology.to_separableSpace

scoped instance instSeparableSpaceI0 : TopologicalSpace.SeparableSpace I0 := separableSpace_I0

/-! ### The subspace $J_0(\mathbb{R})$ and its density in $I_0(\mathbb{R})$ -/

/-- The subset `ℤ ⊆ ℝ` is closed. -/
theorem isClosed_range_intCast : IsClosed (Set.range (Int.cast : ℤ → ℝ)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro x hx
  by_cases hdist : |x - (⌊x⌋ : ℝ)| ≤ |(⌊x⌋ : ℝ) + 1 - x|
  · have hpos : 0 < x - (⌊x⌋ : ℝ) :=
      lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le x)) fun heq ↦ hx ⟨⌊x⌋, by linarith⟩
    refine ⟨x - (⌊x⌋ : ℝ), hpos, fun y hy ⟨k, hk⟩ ↦ ?_⟩
    subst hk; rw [Metric.mem_ball, Real.dist_eq] at hy
    rcases le_or_gt k ⌊x⌋ with hk_le | hk_gt
    · linarith [abs_lt.mp hy, (by exact_mod_cast hk_le : (k : ℝ) ≤ (⌊x⌋ : ℝ))]
    · rw [abs_of_pos hpos, abs_of_nonneg (by linarith [Int.lt_floor_add_one x])] at hdist
      linarith [abs_lt.mp hy, (by exact_mod_cast hk_gt : (⌊x⌋ : ℝ) + 1 ≤ (k : ℝ))]
  · push Not at hdist
    have hpos : 0 < (⌊x⌋ : ℝ) + 1 - x := sub_pos.mpr (Int.lt_floor_add_one x)
    refine ⟨(⌊x⌋ : ℝ) + 1 - x, hpos, fun y hy ⟨k, hk⟩ ↦ ?_⟩
    subst hk; rw [Metric.mem_ball, Real.dist_eq] at hy
    rcases le_or_gt k ⌊x⌋ with hk_le | hk_gt
    · rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x)), abs_of_pos hpos] at hdist
      linarith [abs_lt.mp hy, (by exact_mod_cast hk_le : (k : ℝ) ≤ (⌊x⌋ : ℝ))]
    · linarith [abs_lt.mp hy, (by exact_mod_cast hk_gt : (⌊x⌋ : ℝ) + 1 ≤ (k : ℝ))]

/-- The set `J_0(ℝ)` of compactly supported Schwartz functions vanishing on a neighborhood of `ℤ`
(equivalently, having topological support disjoint from `ℤ`). -/
def J0 : Set 𝓢(ℝ, ℂ) :=
  {φ : 𝓢(ℝ, ℂ) |
    HasCompactSupport (φ : ℝ → ℂ) ∧ Disjoint (tsupport (φ : ℝ → ℂ)) (Set.range (Int.cast : ℤ → ℝ))}

/-- Unapplied definitional equality for `J0`. -/
theorem J0_def :
    J0 = {φ : 𝓢(ℝ, ℂ) | HasCompactSupport (φ : ℝ → ℂ) ∧
      Disjoint (tsupport (φ : ℝ → ℂ)) (Set.range (Int.cast : ℤ → ℝ))} := by rfl

@[simp, grind =]
theorem mem_J0_iff (φ : 𝓢(ℝ, ℂ)) :
    φ ∈ J0 ↔ HasCompactSupport (φ : ℝ → ℂ) ∧
      Disjoint (tsupport (φ : ℝ → ℂ)) (Set.range (Int.cast : ℤ → ℝ)) := by rfl

/-- Every function in `J0` belongs to `I0`. -/
theorem J0_subset_I0 : J0 ⊆ (I0 : Set 𝓢(ℝ, ℂ)) :=
  fun _ hφ ↦ SchwartzMap.mem_flatSubmodule_of_disjoint_tsupport hφ.2

/-- `J0` is dense in `I0` with the subspace topology inherited from `𝓢(ℝ, ℂ)`. -/
theorem dense_J0_I0 : Dense {φ : I0 | φ.1 ∈ J0} := fun φ ↦ by
  rw [mem_closure_iff_nhds]; intro U hU; rw [nhds_induced, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  have hmem := SchwartzMap.dense_hasCompactSupport_disjoint_tsupport_flatSubmodule
    (Set.range (Int.cast : ℤ → ℝ)) φ.2
  rw [isClosed_range_intCast.closure_eq] at hmem
  obtain ⟨ψ, hψV, hψJ⟩ := mem_closure_iff_nhds.mp hmem V hV
  exact ⟨⟨ψ, J0_subset_I0 hψJ⟩, hVU hψV, hψJ⟩

/-! ### Zero-free Schwartz approximation via Paley–Wiener entire extensions -/

private theorem hasDerivAt_cexp_const_mul (c : ℂ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) (c * Complex.exp (c * (u : ℂ))) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) (c * 1) u :=
    (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
  rw [mul_one] at h1; simpa [mul_comm] using h1.cexp

private theorem iteratedDeriv_cexp_const_mul (c : ℂ) (m : ℕ) :
    iteratedDeriv m (fun u : ℝ ↦ Complex.exp (c * (u : ℂ))) =
      fun u : ℝ ↦ c ^ m * Complex.exp (c * (u : ℂ)) := by
  induction m with
  | zero => ext u; simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]; ext u
    rw [((hasDerivAt_cexp_const_mul c u).const_mul (c ^ m)).deriv]; ring

private theorem iteratedDeriv_cexp_const_mul_sub_one_succ (c : ℂ) (m : ℕ) :
    iteratedDeriv (m + 1) (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) - 1) =
      fun u : ℝ ↦ c ^ (m + 1) * Complex.exp (c * (u : ℂ)) := by
  rw [iteratedDeriv_succ', show deriv (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) - 1) =
      deriv (fun u : ℝ ↦ Complex.exp (c * (u : ℂ))) from
    funext fun _ ↦ deriv_sub_const (f := fun u : ℝ ↦ Complex.exp (c * (u : ℂ))) (1 : ℂ),
    ← iteratedDeriv_succ']
  exact iteratedDeriv_cexp_const_mul c (m + 1)

private theorem norm_iteratedFDeriv_cexp_sub_one_le {B : ℝ} (hB : 0 < B) {c : ℂ}
    (hc1 : ‖c‖ ≤ 1) (hcB : ‖c‖ ≤ B⁻¹) (i : ℕ) {u : ℝ} (hu : |u| ≤ B) :
    ‖iteratedFDeriv ℝ i (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) - 1) u‖ ≤
      max (2 * B) (Real.exp 1) * ‖c‖ := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hcu_norm : ‖c * (u : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hcB hu (abs_nonneg u) (inv_nonneg.mpr hB.le)).trans_eq
      (inv_mul_cancel₀ hB.ne')
  cases i with
  | zero =>
    rw [iteratedDeriv_zero]
    refine (Complex.norm_exp_sub_one_le hcu_norm).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (show 2 * (‖c‖ * |u|) ≤ (2 * B) * ‖c‖ by nlinarith [norm_nonneg c]).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg c))
  | succ m =>
    rw [iteratedDeriv_cexp_const_mul_sub_one_succ, norm_mul, norm_pow, Complex.norm_exp]
    have hpow : ‖c‖ ^ (m + 1) ≤ ‖c‖ := by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg c) hc1) (norm_nonneg c)).trans_eq
        (one_mul _)
    have hexp : Real.exp (c * (u : ℂ)).re ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hcu_norm)
    exact (mul_le_mul hpow hexp (Real.exp_nonneg _) (norm_nonneg c)).trans
      ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg c)))

private def expMulSchwartz {φ : 𝓢(ℝ, ℂ)} (hφ : HasCompactSupport (φ : ℝ → ℂ)) (c : ℂ) :
    𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) * φ u)
    (hφ.mul_left (f := fun u : ℝ ↦ Complex.exp (c * (u : ℂ))))
    ((Complex.contDiff_exp.comp
      ((contDiff_const (c := c)).mul Complex.ofRealCLM.contDiff)).mul (φ.smooth ⊤))

private theorem expMulSchwartz_apply {φ : 𝓢(ℝ, ℂ)} (hφ : HasCompactSupport (φ : ℝ → ℂ))
    (c : ℂ) (u : ℝ) :
    expMulSchwartz hφ c u = Complex.exp (c * (u : ℂ)) * φ u := by rfl

private theorem tendsto_expMulSchwartz {φ : 𝓢(ℝ, ℂ)} (hφ : HasCompactSupport (φ : ℝ → ℂ)) :
    Tendsto (expMulSchwartz hφ) (𝓝 0) (𝓝 φ) := by
  rw [(schwartz_withSeminorms ℂ ℝ ℂ).tendsto_nhds]
  intro ⟨k, n⟩ ε hε
  obtain ⟨R, hR⟩ := hφ.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let B : ℝ := max R 0 + 1
  have hB : 0 < B := by positivity
  let M_const : ℝ :=
    (∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * max (2 * B) (Real.exp 1) * SchwartzMap.seminorm ℝ k (n - i) φ) + 1
  have hM_pos : 0 < M_const := by
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * max (2 * B) (Real.exp 1) * SchwartzMap.seminorm ℝ k (n - i) φ :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_trans (by positivity) (le_max_right _ _)))
          (apply_nonneg (SchwartzMap.seminorm ℝ k (n - i)) φ)
    linarith
  let δ : ℝ := min (min 1 B⁻¹) (ε / M_const)
  have hδ : 0 < δ := lt_min (lt_min zero_lt_one (inv_pos.mpr hB)) (div_pos hε hM_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with c hc
  rw [Metric.mem_ball, dist_zero_right] at hc
  have hc1 : ‖c‖ ≤ 1 := le_of_lt ((hc.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
  have hcB : ‖c‖ ≤ B⁻¹ := le_of_lt ((hc.trans_le (min_le_left _ _)).trans_le (min_le_right _ _))
  have hcε : ‖c‖ * M_const < ε := (lt_div_iff₀ hM_pos).mp (hc.trans_le (min_le_right _ _))
  refine lt_of_le_of_lt
    (SchwartzMap.seminorm_le_bound ℂ k n (expMulSchwartz hφ c - φ)
      (mul_nonneg (norm_nonneg c) hM_pos.le) fun u ↦ ?_) hcε
  by_cases hu : u ∈ tsupport (φ : ℝ → ℂ)
  · have huB : |u| ≤ B := by
      have hmem := hR hu; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      exact hmem.trans ((le_max_left R 0).trans (by linarith))
    have hfn : ((expMulSchwartz hφ c - φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
        fun x : ℝ ↦ (Complex.exp (c * (x : ℂ)) - 1) • (φ x : ℂ) := by
      ext x; simp only [sub_apply, expMulSchwartz_apply, smul_eq_mul, sub_mul, one_mul]
    rw [hfn]
    have hcd_e : ContDiff ℝ ∞ (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) - 1) :=
      (Complex.contDiff_exp.comp ((contDiff_const (c := c)).mul Complex.ofRealCLM.contDiff)).sub
        contDiff_const
    have hle := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (𝕜' := ℂ) (n := n) hcd_e (φ.smooth ⊤) u
      (by exact_mod_cast le_top)
    calc ‖u‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : ℝ ↦ (Complex.exp (c * (x : ℂ)) - 1) • φ x) u‖
        ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) - 1) u‖ *
            (‖u‖ ^ k * ‖iteratedFDeriv ℝ (n - i) (φ : ℝ → ℂ) u‖) := by
          refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            (max (2 * B) (Real.exp 1) * ‖c‖) * SchwartzMap.seminorm ℝ k (n - i) φ := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul
            (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_cexp_sub_one_le hB hc1 hcB i huB)
              (Nat.cast_nonneg _))
            (SchwartzMap.le_seminorm ℝ k (n - i) φ u) (by positivity)
            (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (le_trans (by positivity) (le_max_right _ _)) (norm_nonneg c)))
      _ = ‖c‖ * ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * max (2 * B) (Real.exp 1) * SchwartzMap.seminorm ℝ k (n - i) φ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ‖c‖ * M_const := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg c)
  · have hev : ((expMulSchwartz hφ c - φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =ᶠ[𝓝 u] (0 : ℝ → ℂ) :=
      Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hu) fun y hy ↦ by
        simp [expMulSchwartz_apply, image_eq_zero_of_notMem_tsupport hy]
    have hzero : iteratedFDeriv ℝ n ((expMulSchwartz hφ c - φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) u = 0 := by
      simpa using (hev.iteratedFDeriv ℝ n).eq_of_nhds
    rw [hzero, norm_zero, mul_zero]; exact mul_nonneg (norm_nonneg c) hM_pos.le

private theorem fourierInv_schwartz_apply (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (𝓕⁻ f) t = ∫ u : ℝ, f u * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ)) := by
  rw [SchwartzMap.fourierInv_apply_eq, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  change (𝓕 (f : ℝ → ℂ)) (-t) = _; rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [smul_eq_mul]; rw [mul_comm]; congr 1; congr 1; push_cast; ring

private def paleyWienerEntire (ĥ : 𝓢(ℝ, ℂ)) (z : ℂ) : ℂ :=
  ∫ u : ℝ, ĥ u * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * z)

private theorem differentiable_paleyWienerEntire {ĥ : 𝓢(ℝ, ℂ)}
    (hĥ : HasCompactSupport (ĥ : ℝ → ℂ)) :
    Differentiable ℂ (paleyWienerEntire ĥ) := fun z₀ ↦ by
  obtain ⟨R, hR⟩ := hĥ.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let B : ℝ := max R 0 + 1
  let F : ℂ → ℝ → ℂ := fun z u ↦ ĥ u * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * z)
  let F' : ℂ → ℝ → ℂ := fun z u ↦
    ĥ u * ((2 * Real.pi * Complex.I * (u : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * z))
  let C_bd : ℝ := 2 * Real.pi * B * Real.exp (2 * Real.pi * B * (‖z₀‖ + 1))
  have hF_int : ∀ z : ℂ, Integrable (F z) := fun z ↦
    (by fun_prop : Continuous (F z)).integrable_of_hasCompactSupport hĥ.mul_right
  have hF'_meas : AEStronglyMeasurable (F' z₀) :=
    (by fun_prop : Continuous (F' z₀)).aestronglyMeasurable
  have h_deriv : ∀ᵐ u : ℝ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w ↦ F w u) (F' z u) z := by
    refine Filter.Eventually.of_forall fun u z _ ↦ ?_
    have hlin := (hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * (u : ℂ))
    rw [mul_one] at hlin
    simpa [F, F', mul_comm, mul_left_comm, mul_assoc] using hlin.cexp.const_mul (ĥ u)
  have h_le : ∀ᵐ u : ℝ, ∀ z ∈ Metric.ball z₀ 1, ‖F' z u‖ ≤ ‖ĥ u‖ * C_bd := by
    refine Filter.Eventually.of_forall fun u z hz ↦ ?_
    by_cases hu : u ∈ tsupport (ĥ : ℝ → ℂ)
    · have huB : |u| ≤ B := by
        have hmem := hR hu; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
        exact hmem.trans ((le_max_left R 0).trans (by linarith))
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        linarith [show ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ by simpa using norm_add_le (z - z₀) z₀]
      have hexp_le : ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * z)‖ ≤
          Real.exp (2 * Real.pi * B * (‖z₀‖ + 1)) := by
        rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
        refine (Complex.re_le_norm _).trans ?_
        rw [show ‖2 * Real.pi * Complex.I * (u : ℂ) * z‖ = 2 * Real.pi * |u| * ‖z‖ by
          simp [abs_of_pos Real.pi_pos]]
        gcongr
      have hfactor : ‖2 * Real.pi * Complex.I * (u : ℂ)‖ ≤ 2 * Real.pi * B := by
        rw [show ‖2 * Real.pi * Complex.I * (u : ℂ)‖ = 2 * Real.pi * |u| by
          simp [abs_of_pos Real.pi_pos]]
        gcongr
      dsimp only [F', C_bd]; rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (mul_le_mul hfactor hexp_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · simp [F', image_eq_zero_of_notMem_tsupport hu]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Filter.Eventually.of_forall fun z ↦ (hF_int z).aestronglyMeasurable) (hF_int z₀) hF'_meas
    h_le (ĥ.integrable.norm.mul_const C_bd) h_deriv).2.differentiableAt

private theorem exists_schwartz_ne_zero_on_Icc_nhds (f₀ : 𝓢(ℝ, ℂ)) (R : ℝ)
    {V : Set 𝓢(ℝ, ℂ)} (hV : V ∈ 𝓝 f₀) :
    ∃ q : 𝓢(ℝ, ℂ), q ∈ V ∧ ∀ t ∈ Set.Icc (-R) R, q t ≠ 0 := by
  let R' : ℝ := max R 0
  by_cases hf₀ : f₀ = 0
  · subst hf₀
    let G₀ : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (by simp : (0 : ℝ) < (1 : ℂ).re)
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    obtain ⟨n, hn⟩ := ((by simpa using hinv.smul_const G₀ :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • G₀) atTop (𝓝 0)).eventually hV).exists
    refine ⟨((n : ℝ) + 1)⁻¹ • G₀, hn, fun t _ ↦ ?_⟩
    rw [smul_apply, SchwartzMap.gaussian_apply]
    exact smul_ne_zero (inv_ne_zero (by positivity)) (Complex.exp_ne_zero _)
  · obtain ⟨W, hWV, hW_open, hfW⟩ := mem_nhds_iff.mp hV
    have hW0 : W ∩ {0}ᶜ ∈ 𝓝 f₀ :=
      Filter.inter_mem (hW_open.mem_nhds hfW) (isClosed_singleton.isOpen_compl.mem_nhds hf₀)
    let B₀ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    have htend_g : Tendsto
        (fun N : ℕ ↦ 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ
          (fun ξ : ℝ ↦ ((B₀ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℝ) : ℂ)) (𝓕 f₀)))
        atTop (𝓝 f₀) := by
      have hinv := (ContinuousFourierInv.continuous_fourierInv (E := 𝓢(ℝ, ℂ))
        (F := 𝓢(ℝ, ℂ))).tendsto (𝓕 f₀)
      rw [fourierInv_fourier_eq] at hinv
      exact hinv.comp (SchwartzMap.tendsto_smulLeftCLM_contDiffBump_two_pow B₀ (𝓕 f₀))
    obtain ⟨N, hNg, hNg0⟩ := (htend_g.eventually hW0).exists
    let ĥ : 𝓢(ℝ, ℂ) :=
      SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ ↦ ((B₀ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℝ) : ℂ)) (𝓕 f₀)
    let g : 𝓢(ℝ, ℂ) := 𝓕⁻ ĥ
    have hĥ : HasCompactSupport (ĥ : ℝ → ℂ) := by
      let m : ℝ → ℂ := fun ξ ↦ ((B₀ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℝ) : ℂ)
      have hm_cd : ContDiff ℝ ∞ m :=
        Complex.ofRealCLM.contDiff.comp (B₀.contDiff.comp (contDiff_const_smul ((2 : ℝ) ^ N)⁻¹))
      have hm_cs : HasCompactSupport m := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : ℝ) (2 * (2 : ℝ) ^ N)) fun ξ hξ ↦ ?_
        rw [Function.mem_support] at hξ; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        by_contra hgt; push Not at hgt; apply hξ
        have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        have hdist : B₀.rOut ≤ dist (((2 : ℝ) ^ N)⁻¹ • ξ) 0 := by
          rw [Real.dist_eq, sub_zero, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr h2N_pos)]
          change 2 ≤ ((2 : ℝ) ^ N)⁻¹ * |ξ|; rw [le_inv_mul_iff₀ h2N_pos, mul_comm]; exact hgt.le
        dsimp only [m]; rw [B₀.zero_of_le_dist hdist, Complex.ofReal_zero]
      have hcoe : (ĥ : ℝ → ℂ) = fun ξ ↦ m ξ * (𝓕 f₀) ξ :=
        funext (SchwartzMap.smulLeftCLM_apply_apply (hm_cs.hasTemperateGrowth hm_cd) (𝓕 f₀))
      rw [hcoe]; exact hm_cs.mul_right
    let G : ℂ → ℂ := paleyWienerEntire ĥ
    have hG_ana : AnalyticOnNhd ℂ G Set.univ :=
      (differentiable_paleyWienerEntire hĥ).differentiableOn.analyticOnNhd isOpen_univ
    have hG_not_zero : ¬ Set.EqOn G 0 Set.univ := fun heq ↦ hNg0 <| by
      ext t; rw [fourierInv_schwartz_apply ĥ t]; exact (heq (Set.mem_univ (t : ℂ))).trans (by simp)
    have hcodisc : ∀ᶠ z : ℂ in codiscreteWithin Set.univ, G z ≠ 0 :=
      (hG_ana.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
        hG_not_zero
    let K_disk : Set ℂ := Metric.closedBall (0 : ℂ) (R' + 2)
    have hcodisc_K : ∀ᶠ z : ℂ in codiscreteWithin K_disk, G z ≠ 0 :=
      hcodisc.filter_mono (Filter.codiscreteWithin_mono (Set.subset_univ K_disk))
    rw [(isCompact_closedBall (0 : ℂ) (R' + 2)).codiscreteWithin_eq,
      Filter.eventually_inf_principal, Filter.eventually_cofinite] at hcodisc_K
    have hZ_fin : {z : ℂ | z ∈ K_disk ∧ G z = 0}.Finite :=
      hcodisc_K.subset fun z hz himp ↦ himp hz.1 hz.2
    let q_fam : ℝ → 𝓢(ℝ, ℂ) := fun σ ↦ 𝓕⁻ (expMulSchwartz hĥ (-2 * Real.pi * (σ : ℂ)))
    have hq_tendsto : Tendsto q_fam (𝓝 0) (𝓝 g) := by
      have hlin0 : Tendsto (fun σ : ℝ ↦ (-2 * (Real.pi : ℂ) * (σ : ℂ))) (𝓝 0) (𝓝 0) := by
        simpa using (by fun_prop : Continuous fun σ : ℝ ↦ -2 * (Real.pi : ℂ) * (σ : ℂ)).tendsto 0
      exact ((ContinuousFourierInv.continuous_fourierInv (E := 𝓢(ℝ, ℂ))
        (F := 𝓢(ℝ, ℂ))).tendsto ĥ).comp ((tendsto_expMulSchwartz hĥ).comp hlin0)
    obtain ⟨δ_q, hδ_q, hball_q⟩ := Metric.mem_nhds_iff.mp (hq_tendsto (hW_open.mem_nhds hNg))
    obtain ⟨σ, hσ_Ioo, hσ_not_im⟩ :=
      ((Set.Ioo_infinite (lt_min hδ_q zero_lt_one)).sdiff (hZ_fin.image Complex.im)).nonempty
    have hσ_ball : σ ∈ Metric.ball (0 : ℝ) δ_q := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hσ_Ioo.1]
      exact lt_of_lt_of_le hσ_Ioo.2 (min_le_left _ _)
    refine ⟨q_fam σ, hWV (hball_q hσ_ball), fun t ht ↦ ?_⟩
    have hq_eval : q_fam σ t = G ((t : ℂ) + (σ : ℂ) * Complex.I) := by
      dsimp only [q_fam, G, paleyWienerEntire]; rw [fourierInv_schwartz_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); dsimp only
      rw [expMulSchwartz_apply, mul_assoc, mul_comm (ĥ u), ← mul_assoc, mul_comm _ (ĥ u),
        ← Complex.exp_add]
      congr 1; congr 1
      linear_combination -2 * (Real.pi : ℂ) * (u : ℂ) * (σ : ℂ) * (Complex.I_mul_I : I * I = -1)
    rw [hq_eval]; intro hzero; apply hσ_not_im
    refine ⟨(t : ℂ) + (σ : ℂ) * Complex.I, ⟨?_, hzero⟩, by simp⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have ht_abs : |t| ≤ R' := (abs_le.mpr ht).trans (le_max_left R 0)
    have hσ1 : σ ≤ 1 := (lt_of_lt_of_le hσ_Ioo.2 (min_le_right _ _)).le
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hσ_Ioo.1]
    linarith

/-- Zero-free Schwartz approximation: if `f₀` is supported in `[-R, R]` and disjoint from
`ℤ + (-2h, 2h)`, and `η ∈ 𝓢(ℝ, ℂ)` equals `1` on `[-R, R] \ (ℤ + (-2h, 2h))`, then every
neighborhood `U` of `f₀` in `𝓢(ℝ, ℂ)` contains `schwartzMul q η` for a Schwartz function `q`
having no zeros on `[-R, R]`. -/
theorem exists_schwartz_ne_zero_on_Icc {f₀ η : 𝓢(ℝ, ℂ)} {R h : ℝ}
    (hsupp : tsupport (f₀ : ℝ → ℂ) ⊆ Set.Icc (-R) R)
    (hdisj : Disjoint (tsupport (f₀ : ℝ → ℂ))
      (⋃ k : ℤ, Set.Ioo ((k : ℝ) - 2 * h) ((k : ℝ) + 2 * h)))
    (hη : ∀ t ∈ Set.Icc (-R) R \
      (⋃ k : ℤ, Set.Ioo ((k : ℝ) - 2 * h) ((k : ℝ) + 2 * h)), η t = 1)
    {U : Set 𝓢(ℝ, ℂ)} (hU : U ∈ 𝓝 f₀) :
    ∃ q : 𝓢(ℝ, ℂ), schwartzMul q η ∈ U ∧ ∀ t ∈ Set.Icc (-R) R, q t ≠ 0 := by
  have hmul_eq : schwartzMul f₀ η = f₀ := by
    ext t; rw [schwartzMul_apply]
    by_cases ht : t ∈ tsupport (f₀ : ℝ → ℂ)
    · rw [hη t ⟨hsupp ht, Set.disjoint_left.mp hdisj ht⟩, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  have hcont := (continuous_schwartzMul_left η).tendsto f₀
  rw [hmul_eq] at hcont
  exact exists_schwartz_ne_zero_on_Icc_nhds f₀ R (hcont hU)

/-! ### Mollification, Fourier integral representation, and Landau distribution uniqueness -/

/-- For any `α ∈ 𝓢'(ℝ, ℂ)`, `compactFourierEval α` is continuous on `ℝ`. -/
theorem continuous_compactFourierEval (α : 𝓢'(ℝ, ℂ)) : Continuous (compactFourierEval α) := by
  by_cases hcomp : IsCompact (Distribution.dsupport α)
  · rw [continuous_iff_continuousAt]; intro x₀
    let χ : 𝓢(ℝ, ℂ) := cutoffSchwartz (sSup ((fun t : ℝ ↦ |t|) '' Distribution.dsupport α))
    have hχ : HasCompactSupport (χ : ℝ → ℂ) := hasCompactSupport_ofReal_cutoffBump _
    let χ₀ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (expBasis (-x₀)) χ
    have hχ₀ : HasCompactSupport (χ₀ : ℝ → ℂ) := by
      have hcoe : (χ₀ : ℝ → ℂ) = fun t ↦ expBasis (-x₀) t * χ t :=
        funext (SchwartzMap.smulLeftCLM_apply_apply (expBasis_hasTemperateGrowth (-x₀)) χ)
      rw [hcoe]; exact hχ.mul_left
    have heq_eval : ∀ x : ℝ, compactFourierEval α x =
        α (expMulSchwartz hχ₀ (-2 * (Real.pi : ℂ) * Complex.I * ((x - x₀ : ℝ) : ℂ))) := by
      intro x; classical
      have hc : compactFourierEval α x = α (SchwartzMap.smulLeftCLM ℂ (expBasis (-x)) χ) := by
        unfold compactFourierEval; exact ite_eq_left_iff.mpr fun hnc ↦ (hnc hcomp).elim
      rw [hc]; congr 1; ext t
      rw [SchwartzMap.smulLeftCLM_apply_apply (expBasis_hasTemperateGrowth (-x)),
        expMulSchwartz_apply,
        SchwartzMap.smulLeftCLM_apply_apply (expBasis_hasTemperateGrowth (-x₀))]
      simp only [expBasis_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have h_at_x₀ : compactFourierEval α x₀ = α χ₀ := by
      rw [heq_eval x₀]; congr 1; ext t; simp [expMulSchwartz_apply]
    change Tendsto (compactFourierEval α) (𝓝 x₀) (𝓝 (compactFourierEval α x₀))
    rw [h_at_x₀, funext heq_eval]
    have hlin0 : Tendsto (fun x : ℝ ↦ -2 * (Real.pi : ℂ) * Complex.I * ((x - x₀ : ℝ) : ℂ))
        (𝓝 x₀) (𝓝 0) := by
      simpa using (by fun_prop :
        Continuous fun x : ℝ ↦ -2 * (Real.pi : ℂ) * Complex.I * ((x - x₀ : ℝ) : ℂ)).tendsto x₀
    exact (α.continuous.tendsto χ₀).comp ((tendsto_expMulSchwartz hχ₀).comp hlin0)
  · rw [funext (compactFourierEval_eq_zero_of_not_isCompact hcomp)]; exact continuous_const

private theorem seminorm_finset_sup_le_sum {ι : Type*} (s : Finset ι)
    (p : ι → Seminorm ℂ 𝓢(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) :
    (s.sup p) φ ≤ ∑ i ∈ s, p i φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Seminorm.sup_apply, Finset.sum_insert ha]
    exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ apply_nonneg (p i) φ))
      (ih.trans (le_add_of_nonneg_left (apply_nonneg (p a) φ)))

private theorem seminorm_smulLeftCLM_expBasis_le (χ : 𝓢(ℝ, ℂ)) (k n : ℕ) (x : ℝ) :
    SchwartzMap.seminorm ℂ k n (SchwartzMap.smulLeftCLM ℂ (expBasis (-x)) χ) ≤
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (2 * Real.pi) ^ i * SchwartzMap.seminorm ℝ k (n - i) χ) *
        (1 + |x|) ^ n := by
  let C_kn : ℝ := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * (2 * Real.pi) ^ i * SchwartzMap.seminorm ℝ k (n - i) χ
  have hC_nonneg : 0 ≤ C_kn := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      (apply_nonneg (SchwartzMap.seminorm ℝ k (n - i)) χ)
  have h1x : 1 ≤ 1 + |x| := le_add_of_nonneg_right (abs_nonneg x)
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (mul_nonneg hC_nonneg (by positivity)) fun u ↦ ?_
  let c : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)
  have hfn : ((SchwartzMap.smulLeftCLM ℂ (expBasis (-x)) χ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
      fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) • χ t := by
    ext t; rw [SchwartzMap.smulLeftCLM_apply_apply (expBasis_hasTemperateGrowth (-x))]
    simp only [expBasis_apply, smul_eq_mul, c]; congr 2; push_cast; ring
  rw [hfn]
  have hcd_e : ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) :=
    Complex.contDiff_exp.comp ((contDiff_const (c := c)).mul Complex.ofRealCLM.contDiff)
  have hle := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (𝕜' := ℂ) (n := n) hcd_e (χ.smooth ⊤) u
    (by exact_mod_cast le_top)
  calc ‖u‖ ^ k * ‖iteratedFDeriv ℝ n (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) • χ t) u‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) u‖ *
          (‖u‖ ^ k * ‖iteratedFDeriv ℝ (n - i) (χ : ℝ → ℂ) u‖) := by
        refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ((2 * Real.pi) ^ i * (1 + |x|) ^ n) * SchwartzMap.seminorm ℝ k (n - i) χ := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hderiv_norm :
            ‖iteratedFDeriv ℝ i (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) u‖ ≤
              (2 * Real.pi) ^ i * (1 + |x|) ^ n := by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp_const_mul,
            norm_mul, norm_pow, show ‖c‖ = 2 * Real.pi * |x| by simp [c, abs_of_pos Real.pi_pos],
            show c * (u : ℂ) = ((-2 * Real.pi * x * u : ℝ) : ℂ) * Complex.I by
              dsimp only [c]; push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow]
          exact mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (abs_nonneg x) (by linarith) i).trans
              (pow_le_pow_right₀ h1x hi_le)) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hderiv_norm (Nat.cast_nonneg _))
          (SchwartzMap.le_seminorm ℝ k (n - i) χ u) (by positivity) (by positivity)
    _ = C_kn * (1 + |x|) ^ n := by
        dsimp only [C_kn]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem exists_norm_compactFourierEval_le (α : 𝓢'(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ x : ℝ, ‖compactFourierEval α x‖ ≤ C * (1 + |x|) ^ N := by
  by_cases hcomp : IsCompact (Distribution.dsupport α)
  · let χ : 𝓢(ℝ, ℂ) := cutoffSchwartz (sSup ((fun t : ℝ ↦ |t|) '' Distribution.dsupport α))
    let q : Seminorm ℂ 𝓢(ℝ, ℂ) := (normSeminorm ℂ ℂ).comp α.toLinearMap
    obtain ⟨s, C₀, _, hq_le⟩ :=
      Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) q
        (continuous_norm.comp α.continuous)
    let N : ℕ := s.sup Prod.snd
    let B_s : ℝ := ∑ kn ∈ s, ∑ i ∈ Finset.range (kn.2 + 1),
      (kn.2.choose i : ℝ) * (2 * Real.pi) ^ i * SchwartzMap.seminorm ℝ kn.1 (kn.2 - i) χ
    have hB_nonneg : 0 ≤ B_s := Finset.sum_nonneg fun kn _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
        (apply_nonneg (SchwartzMap.seminorm ℝ kn.1 (kn.2 - i)) χ)
    refine ⟨(C₀ : ℝ) * B_s, mul_nonneg C₀.2 hB_nonneg, N, fun x ↦ ?_⟩
    classical
    have hc : compactFourierEval α x = α (SchwartzMap.smulLeftCLM ℂ (expBasis (-x)) χ) := by
      unfold compactFourierEval; exact ite_eq_left_iff.mpr fun hnc ↦ (hnc hcomp).elim
    rw [hc]
    let φ_x : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (expBasis (-x)) χ
    have h1x : 1 ≤ 1 + |x| := le_add_of_nonneg_right (abs_nonneg x)
    have h3 : ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 φ_x ≤ B_s * (1 + |x|) ^ N := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun kn hkn ↦ ?_
      exact (seminorm_smulLeftCLM_expBasis_le χ kn.1 kn.2 x).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1x (Finset.le_sup (f := Prod.snd) hkn))
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
            (apply_nonneg (SchwartzMap.seminorm ℝ kn.1 (kn.2 - i)) χ)))
    have h2 := seminorm_finset_sup_le_sum s (schwartzSeminormFamily ℂ ℝ ℂ) φ_x
    exact (hq_le φ_x).trans
      ((mul_le_mul_of_nonneg_left (h2.trans h3) C₀.2).trans_eq (mul_assoc _ _ _).symm)
  · exact ⟨0, le_rfl, 0, fun x ↦ by simp [compactFourierEval_eq_zero_of_not_isCompact hcomp]⟩

/-- For any `α ∈ 𝓢'(ℝ, ℂ)` and `ψ ∈ 𝓢(ℝ, ℂ)`, `x ↦ compactFourierEval α x * ψ x` is integrable. -/
theorem integrable_compactFourierEval_mul (α : 𝓢'(ℝ, ℂ)) (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ compactFourierEval α x * ψ x) := by
  obtain ⟨C, hC0, N, hbd⟩ := exists_norm_compactFourierEval_le α
  have hpow_bd : ∀ m : ℕ, ∃ B_m : ℝ, ∀ x : ℝ,
      ‖x‖ ^ m * ‖compactFourierEval α x * ψ x‖ ≤ B_m := fun m ↦ by
    refine ⟨C * ∑ j ∈ Finset.range (N + 1),
      (N.choose j : ℝ) * SchwartzMap.seminorm ℝ (m + j) 0 ψ, fun x ↦ ?_⟩
    rw [norm_mul]
    calc ‖x‖ ^ m * (‖compactFourierEval α x‖ * ‖ψ x‖)
        ≤ ‖x‖ ^ m * ((C * (1 + |x|) ^ N) * ‖ψ x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)) (by positivity)
      _ = C * ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (‖x‖ ^ (m + j) * ‖ψ x‖) := by
          rw [show ‖x‖ ^ m * ((C * (1 + |x|) ^ N) * ‖ψ x‖) =
            C * ((‖x‖ + 1) ^ N * (‖x‖ ^ m * ‖ψ x‖)) by rw [Real.norm_eq_abs]; ring,
            add_pow, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, pow_add]; ring
      _ ≤ C * ∑ j ∈ Finset.range (N + 1),
            (N.choose j : ℝ) * SchwartzMap.seminorm ℝ (m + j) 0 ψ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hC0
          have hsem := SchwartzMap.le_seminorm ℝ (m + j) 0 ψ x
          rw [norm_iteratedFDeriv_zero] at hsem
          exact mul_le_mul_of_nonneg_left hsem (Nat.cast_nonneg _)
  obtain ⟨C₁, hC₁⟩ := hpow_bd 0
  obtain ⟨C₂, hC₂⟩ := hpow_bd (0 + (volume : Measure ℝ).integrablePower)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ compactFourierEval α x * ψ x) volume :=
    ((continuous_compactFourierEval α).mul ψ.continuous).aestronglyMeasurable
  exact (integrable_of_le_of_pow_mul_le (μ := (volume : Measure ℝ)) (k := 0)
    (fun x ↦ by simpa using hC₁ x) hC₂ hmeas).mono' hmeas
    (Filter.Eventually.of_forall fun _ ↦ by simp)

private def mollifierBump {δ : ℝ} (hδ : 0 < δ) : ContDiffBump (0 : ℝ) :=
  ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩

private def mollifierTest {δ : ℝ} (hδ : 0 < δ) : 𝓓((⊤ : Opens ℝ), ℝ) :=
  ⟨(mollifierBump hδ).normed volume, (mollifierBump hδ).contDiff_normed,
    (mollifierBump hδ).hasCompactSupport_normed, Set.subset_univ _⟩

private theorem coe_mollifierTest {δ : ℝ} (hδ : 0 < δ) :
    (mollifierTest hδ : ℝ → ℝ) = (mollifierBump hδ).normed volume := by rfl

private theorem tsupport_mollifierTest_subset {δ : ℝ} (hδ : 0 < δ) :
    tsupport (mollifierTest hδ : ℝ → ℝ) ⊆ Set.Icc (-δ) δ := fun z hz ↦ by
  rw [coe_mollifierTest, tsupport, (mollifierBump hδ).support_normed_eq] at hz
  have hcb := Metric.closure_ball_subset_closedBall hz
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hcb
  exact abs_le.mp hcb

private theorem convolution_lsmul_real_comm (f g : ℝ → ℝ) (x : ℝ) :
    (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x =
      (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  change (∫ y : ℝ, g y • f (x - y)) = ∫ y : ℝ, f y • g (x - y)
  refine (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)).trans
    ((integral_sub_left_eq_self (fun y : ℝ ↦ g (x - y) • f y) volume x).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)))
  · rw [sub_sub_cancel]
  · simp [smul_eq_mul, mul_comm]

private theorem contDiff_translatePairing_mollifier (α : 𝓢'(ℝ, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞
      ((TemperedDistribution.toDistributionLM α).translatePairing (mollifierTest hδ)) := by
  have hcd := Distribution.contDiffOn_translatePairing (TemperedDistribution.toDistributionLM α)
    (mollifierTest hδ)
  have huniv :
      {x : ℝ | MapsTo (· + x) (tsupport (mollifierTest hδ)) (⊤ : Opens ℝ)} = Set.univ := by
    ext x; simp [MapsTo]
  rwa [huniv, contDiffOn_univ] at hcd

private theorem translatePairing_eq_zero_of_forall_abs_sub_gt (α : 𝓢'(ℝ, ℂ)) {δ : ℝ}
    (hδ : 0 < δ) {y : ℝ} (hy : ∀ z ∈ Distribution.dsupport α, δ < |z - y|) :
    (TemperedDistribution.toDistributionLM α).translatePairing (mollifierTest hδ) y = 0 := by
  have hsupp_sub : Function.support (fun z : ℝ ↦ mollifierTest hδ (z - y)) ⊆
      Set.Icc (y - δ) (y + δ) := fun z hz ↦ by
    have hIcc := tsupport_mollifierTest_subset hδ (subset_tsupport _ (Function.mem_support.mpr hz))
    exact ⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩
  let φ_y : 𝓓((⊤ : Opens ℝ), ℝ) :=
    ⟨fun z ↦ mollifierTest hδ (z - y),
      (mollifierTest hδ).contDiff.comp (contDiff_id.sub contDiff_const),
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_sub, Set.subset_univ _⟩
  rw [Distribution.translatePairing_eq (TemperedDistribution.toDistributionLM α) (φ := φ_y)
    (fun _ ↦ rfl)]
  apply Distribution.map_eq_zero_of_disjoint_dsupport
  rw [← TemperedDistribution.dsupport_eq_dsupport_toDistributionLM α, Set.disjoint_left]
  intro z hz_φ hz_α
  have hcoe : (φ_y : ℝ → ℝ) = fun w ↦ mollifierTest hδ (w - y) := rfl
  rw [hcoe] at hz_φ
  have hz_Icc : z ∈ Set.Icc (y - δ) (y + δ) := closure_minimal hsupp_sub isClosed_Icc hz_φ
  exact not_lt_of_ge (abs_le.mpr ⟨by linarith [hz_Icc.1], by linarith [hz_Icc.2]⟩) (hy z hz_α)

private theorem translatePairing_eq_zero_outside_Icc {α : 𝓢'(ℝ, ℂ)} {R : ℝ}
    (hsupp : Distribution.dsupport α ⊆ Set.Icc (-R) R) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {y : ℝ} (hy : y ∉ Set.Icc (-R - 1) (R + 1)) :
    (TemperedDistribution.toDistributionLM α).translatePairing (mollifierTest hδ0) y = 0 := by
  apply translatePairing_eq_zero_of_forall_abs_sub_gt α hδ0; intro z hz
  have hzR := hsupp hz
  by_contra hle; push Not at hle; have habs := abs_le.mp hle
  exact hy ⟨by linarith [hzR.1, habs.1, hδ1], by linarith [hzR.2, habs.2, hδ1]⟩

private def cutoffTest (R : ℝ) : 𝓓((⊤ : Opens ℝ), ℝ) :=
  ⟨cutoffBump R, (cutoffBump R).contDiff, (cutoffBump R).hasCompactSupport, Set.subset_univ _⟩

private theorem cutoffTest_eq_one_of_abs_le {R y : ℝ} (hR : 0 ≤ R) (hy : |y| ≤ R + 1) :
    (cutoffTest R y : ℝ) = 1 := by
  have hmem : y ∈ Metric.closedBall (0 : ℝ) (cutoffBump R).rIn := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    change |y| ≤ max R 0 + 1; rwa [max_eq_left hR]
  exact (cutoffBump R).one_of_mem_closedBall hmem

private theorem postcomp_mollify_eq_conv (L : ℂ →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ)
    (Φ : 𝓓((⊤ : Opens ℝ), ℂ)) :
    ⇑(TestFunction.postcompCLM L
      (TestFunction.mollify Φ volume (mollifierBump hδ) (Set.subset_univ _))) =
      (fun y : ℝ ↦ L (Φ y)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (mollifierTest hδ : ℝ → ℝ) := by
  ext x
  rw [TestFunction.postcompCLM_apply, Function.comp_apply, TestFunction.mollify_apply,
    ← convolution_lsmul_real_comm, coe_mollifierTest]
  change L (∫ y : ℝ, (ContinuousLinearMap.lsmul ℝ ℝ ((mollifierBump hδ).normed volume y))
      (Φ (x - y))) =
    ∫ y : ℝ, (mollifierBump hδ).normed volume y • L (Φ (x - y))
  rw [← L.integral_comp_comm
    (Φ.hasCompactSupport.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (mollifierBump hδ).continuous_normed.locallyIntegrable Φ.continuous x)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only [Function.comp_apply, ContinuousLinearMap.lsmul_apply]; rw [map_smul])

private theorem complexPairing_mollify_eq_integral (α : 𝓢'(ℝ, ℂ)) {δ : ℝ} (hδ : 0 < δ)
    (Φ : 𝓓((⊤ : Opens ℝ), ℂ)) :
    (TemperedDistribution.toDistributionLM α).complexPairing
        (TestFunction.mollify Φ volume (mollifierBump hδ) (Set.subset_univ _)) =
      ∫ y : ℝ, Φ y *
        (TemperedDistribution.toDistributionLM α).translatePairing (mollifierTest hδ) y := by
  let T : 𝓓'((⊤ : Opens ℝ), ℂ) := TemperedDistribution.toDistributionLM α
  let g_δ : ℝ → ℂ := T.translatePairing (mollifierTest hδ)
  have hg_cont : Continuous g_δ := (contDiff_translatePairing_mollifier α hδ).continuous
  rw [Distribution.complexPairing_apply]
  let f_re : ℝ → ℝ := fun y ↦ Complex.reCLM (Φ y)
  let f_im : ℝ → ℝ := fun y ↦ Complex.imCLM (Φ y)
  have hre_cs : HasCompactSupport f_re := Φ.hasCompactSupport.comp_left (map_zero _)
  have him_cs : HasCompactSupport f_im := Φ.hasCompactSupport.comp_left (map_zero _)
  have hre_int : Integrable f_re :=
    (Complex.reCLM.continuous.comp Φ.continuous).integrable_of_hasCompactSupport hre_cs
  have him_int : Integrable f_im :=
    (Complex.imCLM.continuous.comp Φ.continuous).integrable_of_hasCompactSupport him_cs
  rw [Distribution.apply_eq_integral_smul_translatePairing T (mollifierTest hδ) hre_int hre_cs
      (fun _ _ _ _ ↦ trivial) (postcomp_mollify_eq_conv Complex.reCLM hδ Φ),
    Distribution.apply_eq_integral_smul_translatePairing T (mollifierTest hδ) him_int him_cs
      (fun _ _ _ _ ↦ trivial) (postcomp_mollify_eq_conv Complex.imCLM hδ Φ)]
  have hint_re : Integrable (fun y : ℝ ↦ (f_re y : ℂ) * g_δ y) :=
    ((Complex.continuous_ofReal.comp (Complex.reCLM.continuous.comp Φ.continuous)).mul
      hg_cont).integrable_of_hasCompactSupport ((hre_cs.comp_left Complex.ofReal_zero).mul_right)
  have hint_im : Integrable (fun y : ℝ ↦ (f_im y : ℂ) * g_δ y) :=
    ((Complex.continuous_ofReal.comp (Complex.imCLM.continuous.comp Φ.continuous)).mul
      hg_cont).integrable_of_hasCompactSupport ((him_cs.comp_left Complex.ofReal_zero).mul_right)
  have hre_eq : (∫ y : ℝ, f_re y • g_δ y) = ∫ y : ℝ, (f_re y : ℂ) * g_δ y :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [Complex.real_smul])
  have him_eq : (∫ y : ℝ, f_im y • g_δ y) = ∫ y : ℝ, (f_im y : ℂ) * g_δ y :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [Complex.real_smul])
  change (∫ y : ℝ, f_re y • g_δ y) + Complex.I * (∫ y : ℝ, f_im y • g_δ y) = ∫ y : ℝ, Φ y * g_δ y
  rw [hre_eq, him_eq, ← integral_const_mul, ← integral_add hint_re (hint_im.const_mul Complex.I)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [f_re, f_im, Complex.reCLM_apply, Complex.imCLM_apply]
  rw [← mul_assoc, show ((Φ y).re : ℂ) * g_δ y + Complex.I * ((Φ y).im : ℂ) * g_δ y =
    ((Φ y).re + (Φ y).im * Complex.I) * g_δ y by ring, Complex.re_add_im]

private theorem integral_expBasis_mul_translatePairing {α : 𝓢'(ℝ, ℂ)} {R : ℝ} (hR : 0 ≤ R)
    (hsupp : Distribution.dsupport α ⊆ Set.Icc (-R) R) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (lam : ℝ) :
    (∫ y : ℝ, expBasis lam y *
        (TemperedDistribution.toDistributionLM α).translatePairing (mollifierTest hδ0) y) =
      (∫ z : ℝ, expBasis (-lam) z * ((mollifierTest hδ0 z : ℝ) : ℂ)) *
        compactFourierEval α (-lam) := by
  let g_δ : ℝ → ℂ :=
    (TemperedDistribution.toDistributionLM α).translatePairing (mollifierTest hδ0)
  let Φ : 𝓓((⊤ : Opens ℝ), ℂ) := SchwartzMap.smulCutoffToTestFunctionCLM (cutoffTest (R + 2))
    (SchwartzMap.smulLeftCLM ℂ (expBasis lam) (cutoffSchwartz (R + 3)))
  have hΦ_eq_on : ∀ y : ℝ, |y| ≤ R + 3 → Φ y = expBasis lam y := fun y hy ↦ by
    rw [SchwartzMap.smulCutoffToTestFunctionCLM_apply,
      cutoffTest_eq_one_of_abs_le (by linarith) (by linarith), Complex.ofReal_one, one_mul,
      SchwartzMap.smulLeftCLM_apply_apply (expBasis_hasTemperateGrowth lam)]
    have hcut1 : cutoffSchwartz (R + 3) y = 1 := by
      apply cutoffSchwartz_eq_one_of_abs_le; rw [max_eq_left (by linarith)]; linarith
    rw [hcut1, smul_eq_mul, mul_one]
  have hint_eq : (∫ y : ℝ, expBasis lam y * g_δ y) = ∫ y : ℝ, Φ y * g_δ y := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [g_δ]
    by_cases hy : y ∈ Set.Icc (-R - 1) (R + 1)
    · rw [hΦ_eq_on y (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)]
    · rw [translatePairing_eq_zero_outside_Icc hsupp hδ0 hδ1 hy, mul_zero, mul_zero]
  rw [hint_eq, ← complexPairing_mollify_eq_integral α hδ0 Φ,
    TemperedDistribution.complexPairing_toDistributionLM]
  let χ_cut : 𝓢(ℝ, ℂ) := cutoffSchwartz R
  have hχ_cut : ∀ t ∈ Set.Icc (-R - 1) (R + 1), χ_cut t = 1 := fun t ht ↦ by
    apply cutoffSchwartz_eq_one_of_abs_le
    rw [max_eq_left hR]; exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  rw [compactFourierEval_eq_of_dsupport_subset_Icc hsupp hχ_cut (-lam), neg_neg, ← smul_eq_mul,
    ← map_smul]
  apply TemperedDistribution.apply_eq_apply_of_eventuallyEq
  have hsub : Distribution.dsupport α ⊆ Set.Ioo (-R - 1) (R + 1) := fun t ht ↦
    ⟨by linarith [(hsupp ht).1], by linarith [(hsupp ht).2]⟩
  refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhdsSet.mpr hsub) fun x hx ↦ ?_
  simp only [TestFunction.toSchwartzMapCLM_apply_one_dim_distribution, TestFunction.mollify_apply,
    ← coe_mollifierTest, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (expBasis_hasTemperateGrowth lam),
    hχ_cut x ⟨hx.1.le, hx.2.le⟩, smul_eq_mul, mul_one]
  change (∫ z : ℝ, (mollifierTest hδ0 z : ℝ) • Φ (x - z)) =
    (∫ z : ℝ, expBasis (-lam) z * ((mollifierTest hδ0 z : ℝ) : ℂ)) * expBasis lam x
  have h_integrand : ∀ z : ℝ, (mollifierTest hδ0 z : ℝ) • Φ (x - z) =
      (expBasis (-lam) z * ((mollifierTest hδ0 z : ℝ) : ℂ)) * expBasis lam x := fun z ↦ by
    by_cases hz : z ∈ tsupport (mollifierTest hδ0 : ℝ → ℝ)
    · have hz_abs : |z| ≤ δ := abs_le.mpr (tsupport_mollifierTest_subset hδ0 hz)
      have hxz : |x - z| ≤ R + 3 :=
        (abs_sub _ _).trans ((add_le_add (abs_le.mpr ⟨by linarith [hx.1.le], hx.2.le⟩)
          hz_abs).trans (by linarith))
      rw [hΦ_eq_on (x - z) hxz, expBasis_sub_right, Complex.real_smul]; ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  simp_rw [h_integrand]
  exact integral_mul_const (expBasis lam x) _

/-- For a compactly supported tempered distribution `α ∈ 𝓢'(ℝ, ℂ)`, its distributional Fourier
transform `𝓕 α` is represented against every `ψ ∈ 𝓢(ℝ, ℂ)` by integration against the smooth
function `compactFourierEval α`. -/
theorem fourier_apply_eq_integral_compactFourierEval {α : 𝓢'(ℝ, ℂ)}
    (hcomp : IsCompact (Distribution.dsupport α)) (ψ : 𝓢(ℝ, ℂ)) :
    (𝓕 α) ψ = ∫ x : ℝ, compactFourierEval α x * ψ x := by
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  have hsupp : Distribution.dsupport α ⊆ Set.Icc (-R) R := fun t ht ↦ by
    have hmem := hR₀ ht; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact abs_le.mp (hmem.trans (le_max_left R₀ 0))
  let Φ : 𝓓((⊤ : Opens ℝ), ℂ) := SchwartzMap.smulCutoffToTestFunctionCLM (cutoffTest (R + 2)) (𝓕 ψ)
  let T : 𝓓'((⊤ : Opens ℝ), ℂ) := TemperedDistribution.toDistributionLM α
  have hΦ_apply : T.complexPairing Φ = (𝓕 α) ψ := by
    rw [TemperedDistribution.complexPairing_toDistributionLM, TemperedDistribution.fourier_apply]
    apply TemperedDistribution.apply_eq_apply_of_eventuallyEq
    have hsub : Distribution.dsupport α ⊆ Set.Ioo (-R - 1) (R + 1) := fun t ht ↦
      ⟨by linarith [(hsupp ht).1], by linarith [(hsupp ht).2]⟩
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhdsSet.mpr hsub) fun y hy ↦ ?_
    rw [TestFunction.toSchwartzMapCLM_apply_one_dim_distribution,
      SchwartzMap.smulCutoffToTestFunctionCLM_apply,
      cutoffTest_eq_one_of_abs_le (by linarith)
        (abs_le.mpr ⟨by linarith [hy.1.le], by linarith [hy.2.le]⟩),
      Complex.ofReal_one, one_mul]
  let δ_seq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
  have hδ_pos : ∀ m : ℕ, 0 < δ_seq m := fun _ ↦ by positivity
  have hδ_lt1 : ∀ m : ℕ, δ_seq m < 1 := fun _ ↦ by rw [div_lt_one (by positivity)]; linarith
  have hδ_tendsto : Tendsto δ_seq atTop (𝓝 0) := by
    simpa [δ_seq, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have hlhs_tendsto : Tendsto
      (fun m : ℕ ↦ T.complexPairing
        (TestFunction.mollify Φ volume (mollifierBump (hδ_pos m)) (Set.subset_univ _)))
      atTop (𝓝 ((𝓕 α) ψ)) := by
    rw [← hΦ_apply]
    exact (T.complexPairing.continuous.tendsto Φ).comp
      (TestFunction.tendsto_mollify Φ volume (ρ := fun m ↦ mollifierBump (hδ_pos m))
        (by simpa [mollifierBump] using hδ_tendsto) (fun _ ↦ Set.subset_univ _))
  let c_m : ℕ → ℝ → ℂ := fun m x ↦
    ∫ z : ℝ, expBasis x z * ((mollifierTest (hδ_pos m) z : ℝ) : ℂ)
  have hstep_eq : ∀ m : ℕ,
      T.complexPairing
        (TestFunction.mollify Φ volume (mollifierBump (hδ_pos m)) (Set.subset_univ _)) =
      ∫ x : ℝ, c_m m x * (compactFourierEval α x * ψ x) := fun m ↦ by
    rw [complexPairing_mollify_eq_integral α (hδ_pos m) Φ]
    let g_m : ℝ → ℂ := T.translatePairing (mollifierTest (hδ_pos m))
    have hg_cont : Continuous g_m := (contDiff_translatePairing_mollifier α (hδ_pos m)).continuous
    have hg_zero : ∀ y ∉ Set.Icc (-R - 1) (R + 1), g_m y = 0 := fun _ hy ↦
      translatePairing_eq_zero_outside_Icc hsupp (hδ_pos m) (hδ_lt1 m) hy
    have hg_int : Integrable g_m := hg_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun y hy ↦ by
        by_contra hnot; exact hy (hg_zero y hnot))
    have hΦ_gm : (∫ y : ℝ, Φ y * g_m y) = ∫ y : ℝ, (𝓕 ψ) y * g_m y := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hy : y ∈ Set.Icc (-R - 1) (R + 1)
      · change SchwartzMap.smulCutoffToTestFunctionCLM (cutoffTest (R + 2)) (𝓕 ψ) y * g_m y = _
        rw [SchwartzMap.smulCutoffToTestFunctionCLM_apply,
          cutoffTest_eq_one_of_abs_le (by linarith)
            (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩),
          Complex.ofReal_one, one_mul]
      · rw [hg_zero y hy, mul_zero, mul_zero]
    have hfub_eq : (∫ y : ℝ, (𝓕 ψ) y * g_m y) =
        ∫ y : ℝ, ∫ x : ℝ, (expBasis (-x) y * g_m y) * ψ x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      change (𝓕 (ψ : ℝ → ℂ)) y * g_m y = _
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; simp only [expBasis_apply, smul_eq_mul]
      rw [show Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-x : ℝ) : ℂ) * (y : ℂ)) by
        congr 1; push_cast; ring]
      ring
    have hprod_int : Integrable
        (Function.uncurry fun y x : ℝ ↦ (expBasis (-x) y * g_m y) * ψ x)
        (volume.prod volume) := by
      have hc1 : Continuous (fun p : ℝ × ℝ ↦ expBasis (-p.2) p.1) := by
        simp only [expBasis_apply]; fun_prop
      have hcont_p : Continuous (fun p : ℝ × ℝ ↦ (expBasis (-p.2) p.1 * g_m p.1) * ψ p.2) :=
        (hc1.mul (hg_cont.comp continuous_fst)).mul (ψ.continuous.comp continuous_snd)
      exact (hg_int.norm.mul_prod ψ.integrable.norm).mono' hcont_p.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          dsimp only [Function.uncurry]; rw [norm_mul, norm_mul, norm_expBasis, one_mul])
    rw [hΦ_gm, hfub_eq, integral_integral_swap hprod_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [integral_mul_const, integral_expBasis_mul_translatePairing hR hsupp (hδ_pos m)
      (hδ_lt1 m) (-x), neg_neg]
    dsimp only [c_m]; ring
  have hrhs_tendsto : Tendsto
      (fun m : ℕ ↦ ∫ x : ℝ, c_m m x * (compactFourierEval α x * ψ x))
      atTop (𝓝 (∫ x : ℝ, compactFourierEval α x * ψ x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x : ℝ ↦ ‖compactFourierEval α x * ψ x‖)
      (fun m ↦ ?_) (integrable_compactFourierEval_mul α ψ).norm (fun m ↦ ?_) ?_
    · let χ_m : 𝓢(ℝ, ℂ) := ((mollifierTest (hδ_pos m)).hasCompactSupport.comp_left
        Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp (mollifierTest (hδ_pos m)).contDiff)
      have hcm_eq : c_m m = fun x : ℝ ↦ (𝓕 χ_m) (-x) := by
        ext x; change (∫ z : ℝ, expBasis x z * χ_m z) = 𝓕 (χ_m : ℝ → ℂ) (-x)
        rw [Real.fourier_real_eq_integral_exp_smul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only; simp only [expBasis_apply, smul_eq_mul]; congr 1; congr 1; push_cast; ring
      rw [hcm_eq]
      exact (((𝓕 χ_m).continuous.comp continuous_neg).mul
        ((continuous_compactFourierEval α).mul ψ.continuous)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [norm_mul]
      have hcm_le : ‖c_m m x‖ ≤ 1 :=
        (norm_integral_le_integral_norm _).trans_eq <|
          (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
            rw [norm_mul, norm_expBasis, one_mul, Complex.norm_real, Real.norm_eq_abs,
              coe_mollifierTest]
            exact abs_of_nonneg ((mollifierBump (hδ_pos m)).nonneg_normed z))).trans
            (mollifierBump (hδ_pos m)).integral_normed
      exact (mul_le_mul_of_nonneg_right hcm_le (norm_nonneg _)).trans_eq (one_mul _)
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have hcm_lim : Tendsto (fun m : ℕ ↦ c_m m x) atTop (𝓝 1) := by
        have hbd_zero : Tendsto (fun m : ℕ ↦ (4 * Real.pi * |x|) * δ_seq m) atTop (𝓝 0) := by
          simpa using hδ_tendsto.const_mul (4 * Real.pi * |x|)
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [hδ_tendsto.eventually (gt_mem_nhds (one_div_pos.mpr
          (by positivity : 0 < 2 * Real.pi * |x| + 1))),
          Metric.tendsto_nhds.mp hbd_zero ε hε] with m hm1 hm2
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm2
        rw [dist_eq_norm]
        have h1_int : (1 : ℂ) = ∫ z : ℝ, ((mollifierTest (hδ_pos m) z : ℝ) : ℂ) := by
          have hint_c := Complex.ofRealCLM.integral_comp_comm (μ := (volume : Measure ℝ))
            ((mollifierTest (hδ_pos m)).continuous.integrable_of_hasCompactSupport
              (mollifierTest (hδ_pos m)).hasCompactSupport)
          simpa [coe_mollifierTest, (mollifierBump (hδ_pos m)).integral_normed] using hint_c.symm
        have hmoll_cs : HasCompactSupport (fun z : ℝ ↦ ((mollifierTest (hδ_pos m) z : ℝ) : ℂ)) :=
          (mollifierTest (hδ_pos m)).hasCompactSupport.comp_left Complex.ofReal_zero
        have hmoll_cont : Continuous (fun z : ℝ ↦ ((mollifierTest (hδ_pos m) z : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (mollifierTest (hδ_pos m)).continuous
        have hint1 : Integrable (fun z : ℝ ↦
            expBasis x z * ((mollifierTest (hδ_pos m) z : ℝ) : ℂ)) :=
          ((by rw [expBasis_def]; fun_prop : Continuous (expBasis x)).mul
            hmoll_cont).integrable_of_hasCompactSupport hmoll_cs.mul_left
        have hint2 : Integrable (fun z : ℝ ↦ ((mollifierTest (hδ_pos m) z : ℝ) : ℂ)) :=
          hmoll_cont.integrable_of_hasCompactSupport hmoll_cs
        have hcongr_sub : (fun z : ℝ ↦ expBasis x z * ((mollifierTest (hδ_pos m) z : ℝ) : ℂ)) -
            (fun z : ℝ ↦ ((mollifierTest (hδ_pos m) z : ℝ) : ℂ)) =
            fun z : ℝ ↦ (expBasis x z - 1) * ((mollifierTest (hδ_pos m) z : ℝ) : ℂ) :=
          funext fun _ ↦ by dsimp only [Pi.sub_apply]; ring
        have hdiff : c_m m x - 1 = ∫ z : ℝ,
            (expBasis x z - 1) * ((mollifierTest (hδ_pos m) z : ℝ) : ℂ) := by
          calc c_m m x - 1
              = (∫ z : ℝ, expBasis x z * ((mollifierTest (hδ_pos m) z : ℝ) : ℂ)) -
                  ∫ z : ℝ, ((mollifierTest (hδ_pos m) z : ℝ) : ℂ) := by rw [← h1_int]
            _ = ∫ z : ℝ, (expBasis x z - 1) * ((mollifierTest (hδ_pos m) z : ℝ) : ℂ) := by
                rw [← integral_sub hint1 hint2]; exact congrArg (integral volume) hcongr_sub
        have hpt : ∀ z : ℝ,
            ‖(expBasis x z - 1) * ((mollifierTest (hδ_pos m) z : ℝ) : ℂ)‖ ≤
              (4 * Real.pi * |x| * δ_seq m) * (mollifierBump (hδ_pos m)).normed volume z := by
          intro z
          by_cases hz : z ∈ tsupport (mollifierTest (hδ_pos m) : ℝ → ℝ)
          · have hz_abs : |z| ≤ δ_seq m :=
              abs_le.mpr (tsupport_mollifierTest_subset (hδ_pos m) hz)
            have harg_le : ‖2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (z : ℂ)‖ ≤ 1 := by
              rw [show ‖2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (z : ℂ)‖ =
                2 * Real.pi * |x| * |z| by simp [abs_of_pos Real.pi_pos]]
              have hlt1 : δ_seq m * (2 * Real.pi * |x| + 1) < 1 :=
                (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi * |x| + 1)).mp hm1
              have hδp := hδ_pos m
              calc 2 * Real.pi * |x| * |z| ≤ 2 * Real.pi * |x| * δ_seq m := by gcongr
                _ ≤ 1 := by nlinarith
            have hexp_sub : ‖expBasis x z - 1‖ ≤ 4 * Real.pi * |x| * δ_seq m := by
              rw [expBasis_apply]
              calc ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (z : ℂ)) - 1‖
                  ≤ 2 * ‖2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (z : ℂ)‖ :=
                    Complex.norm_exp_sub_one_le harg_le
                _ = 4 * Real.pi * |x| * |z| := by simp [abs_of_pos Real.pi_pos]; ring
                _ ≤ 4 * Real.pi * |x| * δ_seq m := by gcongr
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, coe_mollifierTest,
              abs_of_nonneg ((mollifierBump (hδ_pos m)).nonneg_normed z)]
            exact mul_le_mul_of_nonneg_right hexp_sub ((mollifierBump (hδ_pos m)).nonneg_normed z)
          · rw [coe_mollifierTest] at hz ⊢
            simp [image_eq_zero_of_notMem_tsupport hz]
        have hint_diff : Integrable (fun z : ℝ ↦
            (expBasis x z - 1) * ((mollifierTest (hδ_pos m) z : ℝ) : ℂ)) :=
          (hint1.sub hint2).congr (Filter.Eventually.of_forall (congrFun hcongr_sub))
        rw [hdiff]
        calc ‖∫ z : ℝ, (expBasis x z - 1) * ((mollifierTest (hδ_pos m) z : ℝ) : ℂ)‖
            ≤ ∫ z : ℝ, ‖(expBasis x z - 1) * ((mollifierTest (hδ_pos m) z : ℝ) : ℂ)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ z : ℝ,
                (4 * Real.pi * |x| * δ_seq m) * (mollifierBump (hδ_pos m)).normed volume z :=
              integral_mono hint_diff.norm
                (((mollifierBump (hδ_pos m)).continuous_normed.integrable_of_hasCompactSupport
                  (mollifierBump (hδ_pos m)).hasCompactSupport_normed).const_mul _) hpt
          _ = (4 * Real.pi * |x|) * δ_seq m := by
              rw [integral_const_mul, (mollifierBump (hδ_pos m)).integral_normed, mul_one,
                mul_assoc]
          _ < ε := hm2
      simpa using hcm_lim.mul_const (compactFourierEval α x * ψ x)
  exact tendsto_nhds_unique (by simpa only [hstep_eq] using hlhs_tendsto) hrhs_tendsto

/-- If a tempered distribution `α ∈ 𝓢'(ℝ, ℂ)` has support in `Fourier.landauDomain h K`
(`0 < h < 1/2`) and its Fourier transform vanishes at `-Fourier.landauSeq ε n` for all `n > N`,
then `α = 0`. -/
theorem landau_temperedDistribution_eq_zero {ε h : ℝ} (hε : 0 < ε) (hh0 : 0 < h)
    (hh1 : h < 1 / 2) (K N : ℕ) (α : 𝓢'(ℝ, ℂ))
    (hsupp : Distribution.dsupport α ⊆ Fourier.landauDomain h K)
    (hzero : ∀ n : ℕ, N < n → compactFourierEval α (-Fourier.landauSeq ε n) = 0) :
    α = 0 := by
  let R : ℝ := (K : ℝ) + 1
  have hR : 0 ≤ R := by positivity
  have hsupp_R : Distribution.dsupport α ⊆ Set.Icc (-R) R := fun t ht ↦ by
    obtain ⟨k, hk1, hk2, ht1, ht2⟩ := Fourier.mem_landauDomain_iff.mp (hsupp ht)
    have hk1' : -(K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk2' : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk2
    exact ⟨by linarith, by linarith⟩
  let T : 𝓓'((⊤ : Opens ℝ), ℂ) := TemperedDistribution.toDistributionLM α
  have hg_vanish : ∀ {δ : ℝ} (hδ0 : 0 < δ) (_ : δ < h),
      T.translatePairing (mollifierTest hδ0) = 0 := by
    intro δ hδ0 hδh
    let Ω_δ : Set ℝ := Fourier.landauDomain (h - δ) K
    have hΩ_comp : IsCompact Ω_δ := Fourier.isCompact_landauDomain (h - δ) K
    have hΩ_meas : MeasurableSet Ω_δ := (Fourier.isClosed_landauDomain (h - δ) K).measurableSet
    let g_δ : ℝ → ℂ := T.translatePairing (mollifierTest hδ0)
    have hg_cont : Continuous g_δ := (contDiff_translatePairing_mollifier α hδ0).continuous
    have hg_out : ∀ y ∉ Ω_δ, g_δ y = 0 := fun y hy ↦ by
      apply translatePairing_eq_zero_of_forall_abs_sub_gt α hδ0; intro z hz
      obtain ⟨k, hk1, hk2, hz1, hz2⟩ := Fourier.mem_landauDomain_iff.mp (hsupp hz)
      by_contra hle; push Not at hle; have habs := abs_le.mp hle
      exact hy (Fourier.mem_landauDomain_iff.mpr ⟨k, hk1, hk2, by linarith, by linarith⟩)
    let μ_Ω : Measure Ω_δ := Measure.comap (Subtype.val : Ω_δ → ℝ) volume
    have : IsFiniteMeasure μ_Ω := ⟨by
      rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ hΩ_meas.subtype_image hs) volume MeasurableSet.univ, Subtype.coe_image_univ]
      exact hΩ_comp.measure_lt_top⟩
    let G_δ : C(Ω_δ, ℂ) := ⟨fun x ↦ g_δ x.1, hg_cont.comp continuous_subtype_val⟩
    have hG_int : ∀ F : C(Ω_δ, ℂ), Integrable (fun x : Ω_δ ↦ G_δ x * F x) μ_Ω := fun F ↦
      (G_δ.continuous.mul F.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let Λ_lin : C(Ω_δ, ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun F ↦ ∫ x : Ω_δ, G_δ x * F x ∂μ_Ω
        map_add' := fun F₁ F₂ ↦ by
          rw [show (fun x : Ω_δ ↦ G_δ x * (F₁ + F₂) x) =
            fun x : Ω_δ ↦ G_δ x * F₁ x + G_δ x * F₂ x from
            funext fun _ ↦ mul_add _ _ _, integral_add (hG_int F₁) (hG_int F₂)]
        map_smul' := fun c F ↦ by
          rw [show (fun x : Ω_δ ↦ G_δ x * (c • F) x) = fun x : Ω_δ ↦ c * (G_δ x * F x) from
            funext fun _ ↦ mul_left_comm _ _ _, integral_const_mul, RingHom.id_apply,
            smul_eq_mul] }
    let Λ_δ : StrongDual ℂ C(Ω_δ, ℂ) :=
      Λ_lin.mkContinuous (∫ x : Ω_δ, ‖G_δ x‖ ∂μ_Ω) fun F ↦
        (norm_integral_le_integral_norm _).trans <|
          (integral_mono (hG_int F).norm
            ((G_δ.continuous.norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).mul_const ‖F‖) fun x ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm F x)
              (norm_nonneg _)).trans_eq (integral_mul_const ‖F‖ _)
    have hΛ_ann : ∀ n : ℕ, N < n →
        Λ_δ (Fourier.landauExp (h - δ) K (Fourier.landauSeq ε n)) = 0 := fun n hn ↦ by
      let lam : ℝ := Fourier.landauSeq ε n
      change (∫ x : Ω_δ, g_δ x.1 * Fourier.landauExp (h - δ) K lam x ∂μ_Ω) = 0
      have hfn : (fun x : Ω_δ ↦ g_δ x.1 * Fourier.landauExp (h - δ) K lam x) =
          fun x : Ω_δ ↦ expBasis lam x.1 * g_δ x.1 :=
        funext fun _ ↦ by rw [Fourier.landauExp_apply, expBasis_apply, mul_comm]
      have h_set_eq : (∫ t in Ω_δ, expBasis lam t * g_δ t) = ∫ t : ℝ, expBasis lam t * g_δ t := by
        rw [← integral_indicator hΩ_meas]
        exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
          by_cases ht : t ∈ Ω_δ <;> simp [ht, hg_out t])
      rw [hfn, integral_subtype_comap hΩ_meas (fun t : ℝ ↦ expBasis lam t * g_δ t), h_set_eq,
        integral_expBasis_mul_translatePairing hR hsupp_R hδ0 (by linarith) lam,
        hzero n hn, mul_zero]
    have hΛ_zero : Λ_δ = 0 :=
      Fourier.landau_annihilator_eq_zero hε (sub_pos.mpr hδh) (by linarith) K N Λ_δ hΛ_ann
    let G_conj : C(Ω_δ, ℂ) :=
      ⟨fun x ↦ conj (g_δ x.1), Complex.continuous_conj.comp (hg_cont.comp continuous_subtype_val)⟩
    have h0_eval : Λ_δ G_conj = 0 := by rw [hΛ_zero]; rfl
    have hsq_int : (∫ t : ℝ, ‖g_δ t‖ ^ 2) = 0 := by
      have h_ind : (∫ t : ℝ, ‖g_δ t‖ ^ 2) = ∫ t in Ω_δ, ‖g_δ t‖ ^ 2 := by
        rw [← integral_indicator hΩ_meas]
        exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
          by_cases ht : t ∈ Ω_δ <;> simp [ht, hg_out t])
      rw [h_ind, ← integral_subtype_comap hΩ_meas (fun t : ℝ ↦ ‖g_δ t‖ ^ 2)]
      have hre_eval : (Λ_δ G_conj).re = ∫ x : Ω_δ, ‖g_δ x.1‖ ^ 2 ∂μ_Ω := by
        change Complex.reCLM (∫ x : Ω_δ, G_δ x * G_conj x ∂μ_Ω) = _
        rw [← Complex.reCLM.integral_comp_comm (hG_int G_conj)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        change (g_δ x.1 * conj (g_δ x.1)).re = ‖g_δ x.1‖ ^ 2
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [← hre_eval, h0_eval, Complex.zero_re]
    have hsq_integrable : Integrable (fun t : ℝ ↦ ‖g_δ t‖ ^ 2) :=
      (hg_cont.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hΩ_comp fun y hy ↦ by
          by_contra hnot; exact hy (by simp [hg_out y hnot]))
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_integrable).mp hsq_int
    have hsq_eq : (fun t : ℝ ↦ ‖g_δ t‖ ^ 2) = 0 :=
      (Continuous.ae_eq_iff_eq volume (hg_cont.norm.pow 2) continuous_const).mp hae
    ext y; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun hsq_eq y))
  have hT_zero : T = 0 := by
    ext φ; rw [zero_apply]
    let δ_seq : ℕ → ℝ := fun m ↦ h / ((m : ℝ) + 2)
    have hδ_pos : ∀ m : ℕ, 0 < δ_seq m := fun _ ↦ div_pos hh0 (by positivity)
    have hδ_lt : ∀ m : ℕ, δ_seq m < h := fun _ ↦ by rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hδ_tendsto : Tendsto δ_seq atTop (𝓝 0) := by
      simpa [δ_seq, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).const_mul h
    have hmoll_tendsto := TestFunction.tendsto_mollify φ volume
      (ρ := fun m : ℕ ↦ mollifierBump (hδ_pos m))
      (by simpa [mollifierBump] using hδ_tendsto) (fun _ ↦ Set.subset_univ _)
    have hT_moll_zero : ∀ m : ℕ,
        T (TestFunction.mollify φ volume (mollifierBump (hδ_pos m)) (Set.subset_univ _)) = 0 := by
      intro m
      have hcomm : ⇑(TestFunction.mollify φ volume (mollifierBump (hδ_pos m))
          (Set.subset_univ _)) =
          (φ : ℝ → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (mollifierTest (hδ_pos m) : ℝ → ℝ) := by
        rw [TestFunction.coe_mollify]
        exact funext (convolution_lsmul_real_comm (φ : ℝ → ℝ) _)
      rw [Distribution.apply_eq_integral_smul_translatePairing T (mollifierTest (hδ_pos m))
        (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport) φ.hasCompactSupport
        (fun _ _ _ _ ↦ trivial) hcomm, hg_vanish (hδ_pos m) (hδ_lt m)]
      simp
    have hconst : Tendsto
        (fun m : ℕ ↦
          T (TestFunction.mollify φ volume (mollifierBump (hδ_pos m)) (Set.subset_univ _)))
        atTop (𝓝 (0 : ℂ)) := by
      simpa only [hT_moll_zero] using (tendsto_const_nhds (x := (0 : ℂ)))
    exact tendsto_nhds_unique ((T.continuous.tendsto φ).comp hmoll_tendsto) hconst
  exact TemperedDistribution.toDistributionLM_injective (hT_zero.trans (map_zero _).symm)

end Papers.arxiv_2401_15588

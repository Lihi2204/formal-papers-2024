module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A Zalik, "On the Hartree-Fock
   Eigenvalue Problem", arXiv:2408.07708, https://arxiv.org/abs/2408.07708. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07708.Defs
public import Papers.arxiv_2408_07708.LaplacianConvolution
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Analysis.HarmonicAnalysis.ConvolutionVanishing
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Integral
import Papers.arxiv_2408_07708.OrbitalRegularity
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Basis Approximation and Convergence of Eigenvalues (Theorem 4)

This module formalizes Section 4 (`f.tex:425-489`, Theorem 4 and Eqs. (11)–(13)) of `f.tex`:
approximation of Hartree–Fock orbitals `ψ_a` by `L²` sequences `T_{a, ν}` (such as partial sums
`∑_{|τ| ≤ ν} b_{τ, a} φ_τ` of an `L²` basis), uniform convergence of `T_{a, ν} ⋆ w` to `ψ_a ⋆ w`,
and convergence of the `L²` and pointwise approximate eigenvalues `ε_{a, ν}` and `ε_{ν, a}(x₀)`.

Rather than relying on deducing a uniform bound `‖T_{a, ν}‖_u ≤ M_a` from Eq. (12) (`f.tex:476`),
the proofs split the Coulomb kernel `h = h₁ + h₂` into a singular unit-ball piece `h₁ ∈ L²(ℝ³)`
and a bounded tail `h₂ ∈ L^∞(ℝ³)` and use Young's convolution inequality (`L¹ ⋆ L² → L²`,
`L¹ ⋆ L^∞ → L^∞`, `L² ⋆ L² → L^∞`), establishing convergence under `w ∈ L¹ ∩ L² ∩ L^∞` (and
`∂_j² w ∈ L¹ ∩ L²` for `thm4a`).

## Main declarations

* `Papers.arxiv_2408_07708.approxExchangeKernel`,
  `Papers.arxiv_2408_07708.approxCoulombPotential`.
* `Papers.arxiv_2408_07708.approxEigenvalueL2`,
  `Papers.arxiv_2408_07708.approxEigenvalueL2WithQ`,
  `Papers.arxiv_2408_07708.approxEigenvalueAt`.
* `Papers.arxiv_2408_07708.partialIndexSet`.
* `Papers.arxiv_2408_07708.thm4b`, `Papers.arxiv_2408_07708.thm4b_tendstoUniformly`.
* `Papers.arxiv_2408_07708.thm4a`, `Papers.arxiv_2408_07708.thm4a_with_qApprox`.
* `Papers.arxiv_2408_07708.thm4c`.
* `Papers.arxiv_2408_07708.thm4_of_thm3`, `Papers.arxiv_2408_07708.thm4_of_partialSums`.

## Source correspondence

* `f.tex` (`arXiv:2408.07708`): Section 4 (`f.tex:425-489`), Theorem 4 (Eqs. (11)–(13)).

## Formalization notes

* `f.tex:438` prints `s_{a, c, ν} = (T^*_{a, ν} T_{c, ν}) ⋆ h`, reversing the conjugation order
  relative to `s_{a, c} = (ψ^*_c ψ_a) ⋆ h` (`f.tex:205`); `approxExchangeKernel` uses the
  consistent order `star (T c ν s) * T a ν s`.
* Eqs. (11) and (13) (`f.tex:443, 454`) omit the factor of `2` on `ε_a` inherited from Eqs. (2)
  and (10); moreover the `L²` ratio in Eq. (11) is nonnegative and converges to `|2 * ε_a|`
  rather than `ε_a` when `ε_a < 0`.
* `f.tex:476` infers `‖T_{a, ν}‖_u ≤ M_a` from Eq. (12), which does not hold in general; we
  bypass this step via the `L¹ + L²` decomposition described above.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Convolution ENNReal

namespace Papers.arxiv_2408_07708

section Definitions

/-- Approximate exchange kernel `s_{a, c, ν}(x) = ((T_{c, ν}^* T_{a, ν}) ⋆ h)(x)`, using the
same conjugation order `star (T c ν s) * T a ν s` as `exchangeKernel`. -/
def approxExchangeKernel {n : ℕ} (T : Fin n → ℕ → Euclid3 → ℂ) (a c : Fin n) (ν : ℕ)
    (x : Euclid3) : ℂ :=
  ((fun s : Euclid3 ↦ star (T c ν s) * T a ν s) ⋆[ContinuousLinearMap.mul ℝ ℂ]
    (fun s : Euclid3 ↦ (coulombKernel s : ℂ))) x

theorem approxExchangeKernel_def {n : ℕ} (T : Fin n → ℕ → Euclid3 → ℂ) (a c : Fin n) (ν : ℕ)
    (x : Euclid3) :
    approxExchangeKernel T a c ν x =
      ((fun s : Euclid3 ↦ star (T c ν s) * T a ν s) ⋆[ContinuousLinearMap.mul ℝ ℂ]
        (fun s : Euclid3 ↦ (coulombKernel s : ℂ))) x := (rfl)

theorem approxExchangeKernel_eq_integral {n : ℕ} (T : Fin n → ℕ → Euclid3 → ℂ) (a c : Fin n)
    (ν : ℕ) (x : Euclid3) :
    approxExchangeKernel T a c ν x =
      ∫ s : Euclid3, star (T c ν s) * T a ν s * (coulombKernel (x - s) : ℂ) := (rfl)

/-- Approximate Coulomb direct potential `q_ν(x) = 4 ∑_{c=1}^n s_{c, c, ν}(x)`. -/
def approxCoulombPotential {n : ℕ} (T : Fin n → ℕ → Euclid3 → ℂ) (ν : ℕ) (x : Euclid3) : ℂ :=
  4 * ∑ c : Fin n, approxExchangeKernel T c c ν x

theorem approxCoulombPotential_def {n : ℕ} (T : Fin n → ℕ → Euclid3 → ℂ) (ν : ℕ) (x : Euclid3) :
    approxCoulombPotential T ν x = 4 * ∑ c : Fin n, approxExchangeKernel T c c ν x := (rfl)

/-- `L²`-norm approximate eigenvalue `ε_{a, ν}` (`\eqref{eq11}`). -/
def approxEigenvalueL2 {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (w : Euclid3 → ℂ) (T : Fin n → ℕ → Euclid3 → ℂ)
    (a : Fin n) (ν : ℕ) : ℝ :=
  (eLpNorm (((fun y ↦ (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * T a ν y -
      2 * ∑ c : Fin n, approxExchangeKernel T a c ν y * T c ν y) ⋆ℂ w) -
      (T a ν ⋆ℂ coordLaplacian w)) 2 volume).toReal /
    (eLpNorm (T a ν ⋆ℂ w) 2 volume).toReal

theorem approxEigenvalueL2_def {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (w : Euclid3 → ℂ) (T : Fin n → ℕ → Euclid3 → ℂ)
    (a : Fin n) (ν : ℕ) :
    approxEigenvalueL2 Z ξ ψ w T a ν =
      (eLpNorm (((fun y ↦ (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * T a ν y -
          2 * ∑ c : Fin n, approxExchangeKernel T a c ν y * T c ν y) ⋆ℂ w) -
          (T a ν ⋆ℂ coordLaplacian w)) 2 volume).toReal /
        (eLpNorm (T a ν ⋆ℂ w) 2 volume).toReal := (rfl)

/-- Variant of `approxEigenvalueL2` replacing `coulombPotential ψ` with
`approxCoulombPotential T ν`. -/
def approxEigenvalueL2WithQ {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (w : Euclid3 → ℂ) (T : Fin n → ℕ → Euclid3 → ℂ) (a : Fin n) (ν : ℕ) : ℝ :=
  (eLpNorm (((fun y ↦ (approxCoulombPotential T ν y - (nuclearPotential Z ξ y : ℂ)) * T a ν y -
      2 * ∑ c : Fin n, approxExchangeKernel T a c ν y * T c ν y) ⋆ℂ w) -
      (T a ν ⋆ℂ coordLaplacian w)) 2 volume).toReal /
    (eLpNorm (T a ν ⋆ℂ w) 2 volume).toReal

theorem approxEigenvalueL2WithQ_def {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (w : Euclid3 → ℂ) (T : Fin n → ℕ → Euclid3 → ℂ) (a : Fin n) (ν : ℕ) :
    approxEigenvalueL2WithQ Z ξ w T a ν =
      (eLpNorm (((fun y ↦ (approxCoulombPotential T ν y - (nuclearPotential Z ξ y : ℂ)) *
          T a ν y - 2 * ∑ c : Fin n, approxExchangeKernel T a c ν y * T c ν y) ⋆ℂ w) -
          (T a ν ⋆ℂ coordLaplacian w)) 2 volume).toReal /
        (eLpNorm (T a ν ⋆ℂ w) 2 volume).toReal := (rfl)

/-- Pointwise approximate eigenvalue `ε_{ν, a}(x₀)` (`\eqref{eq13}`). -/
def approxEigenvalueAt {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (w : Euclid3 → ℂ) (T : Fin n → ℕ → Euclid3 → ℂ) (a : Fin n) (x₀ : Euclid3)
    (ν : ℕ) : ℂ :=
  (((fun y ↦ (approxCoulombPotential T ν y - (nuclearPotential Z ξ y : ℂ)) * T a ν y -
      2 * ∑ c : Fin n, approxExchangeKernel T a c ν y * T c ν y) ⋆ℂ w) x₀ -
      (T a ν ⋆ℂ coordLaplacian w) x₀) /
    (T a ν ⋆ℂ w) x₀

theorem approxEigenvalueAt_def {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (w : Euclid3 → ℂ) (T : Fin n → ℕ → Euclid3 → ℂ) (a : Fin n) (x₀ : Euclid3)
    (ν : ℕ) :
    approxEigenvalueAt Z ξ w T a x₀ ν =
      (((fun y ↦ (approxCoulombPotential T ν y - (nuclearPotential Z ξ y : ℂ)) * T a ν y -
          2 * ∑ c : Fin n, approxExchangeKernel T a c ν y * T c ν y) ⋆ℂ w) x₀ -
          (T a ν ⋆ℂ coordLaplacian w) x₀) /
        (T a ν ⋆ℂ w) x₀ := (rfl)

/-- Finite index set `{τ ∈ ℕ³ | τ₀ + τ₁ + τ₂ ≤ ν}` for partial-sum orbital expansions
(`f.tex:427`). -/
def partialIndexSet (ν : ℕ) : Finset (Fin 3 → ℕ) :=
  Finset.filter (fun τ : Fin 3 → ℕ ↦ τ 0 + τ 1 + τ 2 ≤ ν)
    (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (ν + 1))

theorem partialIndexSet_def (ν : ℕ) :
    partialIndexSet ν =
      Finset.filter (fun τ : Fin 3 → ℕ ↦ τ 0 + τ 1 + τ 2 ≤ ν)
        (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (ν + 1)) := (rfl)

@[simp]
theorem mem_partialIndexSet (ν : ℕ) (τ : Fin 3 → ℕ) :
    τ ∈ partialIndexSet ν ↔ τ 0 + τ 1 + τ 2 ≤ ν := by
  rw [partialIndexSet_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Finset.mem_range.2 ?_, h⟩⟩
  fin_cases j <;> simp <;> omega

end Definitions

section Helpers

private lemma memLp_coordLaplacian {p : ℝ≥0∞} {f : Euclid3 → ℂ}
    (hf : ∀ j : Fin 3, MemLp (partialDeriv2 j f) p volume) :
    MemLp (coordLaplacian f) p volume := by
  have heq : coordLaplacian f = (partialDeriv2 0 f + partialDeriv2 1 f) + partialDeriv2 2 f := by
    ext x; simp [coordLaplacian_def, Fin.sum_univ_three, add_assoc]
  rw [heq]; exact ((hf 0).add (hf 1)).add (hf 2)

private lemma memLp_finset_sum_fun' {ι : Type*} (s : Finset ι) {p : ℝ≥0∞}
    {f : ι → Euclid3 → ℂ} (hf : ∀ i ∈ s, MemLp (f i) p volume) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p volume := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    have ha := hf a (Finset.mem_insert_self a t)
    have ht := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert hat, Pi.add_def] using ha.add ht

private lemma enorm_le_one_of_norm_le_one {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (hx : ‖x‖ ≤ 1) : ‖x‖ₑ ≤ 1 := by
  rw [← eNorm_one (G := ℝ), eNorm_le_iff_norm_le]; simpa using hx

private lemma mulCLM_flip :
    (ContinuousLinearMap.mul ℝ ℂ).flip = ContinuousLinearMap.mul ℝ ℂ := by
  ext x y; exact mul_comm y x

private lemma convolution_comm_complex (f g : Euclid3 → ℂ) : (f ⋆ℂ g) = (g ⋆ℂ f) := by
  calc (f ⋆ℂ g) = g ⋆[(ContinuousLinearMap.mul ℝ ℂ).flip, volume] f := (convolution_flip _).symm
    _ = (g ⋆ℂ f) := by rw [mulCLM_flip]

private lemma measurable_coulombKernel' : Measurable coulombKernel := by
  have heq : coulombKernel = fun x : Euclid3 ↦ ‖x‖⁻¹ := funext coulombKernel_def
  rw [heq]; exact continuous_norm.measurable.inv

private noncomputable def coulombSingular : Euclid3 → ℂ :=
  fun s ↦ Complex.ofReal ((ball (0 : Euclid3) 1).indicator coulombKernel s)

private noncomputable def coulombTail : Euclid3 → ℂ :=
  fun s ↦ Complex.ofReal ((ball (0 : Euclid3) 1)ᶜ.indicator coulombKernel s)

private lemma measurable_coulombSingular : Measurable coulombSingular :=
  Complex.continuous_ofReal.measurable.comp
    (measurable_coulombKernel'.indicator measurableSet_ball)

private lemma measurable_coulombTail : Measurable coulombTail :=
  Complex.continuous_ofReal.measurable.comp
    (measurable_coulombKernel'.indicator measurableSet_ball.compl)

private lemma coulombSingular_add_coulombTail (s : Euclid3) :
    coulombSingular s + coulombTail s = (coulombKernel s : ℂ) := by
  by_cases hs : s ∈ ball (0 : Euclid3) 1 <;> simp [coulombSingular, coulombTail, hs]

private lemma memLp_two_coulombSingular : MemLp coulombSingular 2 volume := by
  have hreal : MemLp ((ball (0 : Euclid3) 1).indicator coulombKernel) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2
      (coulombKernel_memLp_two_ball (R := 1))
  have heq : eLpNorm coulombSingular 2 volume =
      eLpNorm ((ball (0 : Euclid3) 1).indicator coulombKernel) 2 volume := by
    refine eLpNorm_congr_norm_ae measurable_coulombSingular.aestronglyMeasurable
      hreal.aestronglyMeasurable (.of_forall fun s ↦ ?_)
    simp [coulombSingular]
  change eLpNorm coulombSingular 2 volume < ⊤
  rw [heq]
  exact hreal.eLpNorm_lt_top

private lemma coulombTail_norm_le_one (s : Euclid3) : ‖coulombTail s‖ ≤ 1 := by
  dsimp only [coulombTail]
  rw [Complex.norm_real, Real.norm_eq_abs]
  by_cases hs : s ∈ ball (0 : Euclid3) 1
  · simp [hs]
  · rw [indicator_of_mem (Set.mem_compl hs), abs_of_nonneg (coulombKernel_nonneg s),
      coulombKernel_def]
    rw [mem_ball, dist_zero_right, not_lt] at hs
    exact inv_le_one_of_one_le₀ hs

private lemma memLp_infty_coulombTail : MemLp coulombTail ∞ volume :=
  memLp_top_of_bound measurable_coulombTail.aestronglyMeasurable 1
    (.of_forall coulombTail_norm_le_one)

private lemma eLpNorm_infty_coulombTail_le_one : eLpNorm coulombTail ∞ volume ≤ 1 := by
  rw [eLpNorm_exponent_top measurable_coulombTail.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun s ↦
    enorm_le_one_of_norm_le_one (coulombTail_norm_le_one s))

private lemma integrable_mul_sub_of_memLp_one_infty {f g : Euclid3 → ℂ}
    (hf : MemLp f 1 volume) (hg : MemLp g ∞ volume) (x : Euclid3) :
    Integrable (fun s : Euclid3 ↦ f (x - s) * g s) volume := by
  have h1 := (ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℝ ℂ)
    hf hg x).integrable
  have hmp := (volume.measurePreserving_sub_left x).integrable_comp_emb
    (MeasurableEquiv.subLeft x).measurableEmbedding |>.2 h1
  refine hmp.congr (.of_forall fun s ↦ ?_)
  simp

private lemma integrable_mul_sub_of_memLp_two' {f g : Euclid3 → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (x : Euclid3) :
    Integrable (fun s : Euclid3 ↦ f (x - s) * g s) volume :=
  (ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℝ ℂ) hg hf x).integrable.congr
    (.of_forall fun s ↦ by simp [mul_comm])

private lemma integrable_mul_sub_coulombTail {u : Euclid3 → ℂ} (hu : MemLp u 1 volume)
    (x : Euclid3) : Integrable (fun s : Euclid3 ↦ u s * coulombTail (x - s)) volume :=
  (ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℝ ℂ)
    hu memLp_infty_coulombTail x).integrable

private lemma ae_integrable_mul_sub_coulombSingular {u : Euclid3 → ℂ} (hu : MemLp u 1 volume) :
    ∀ᵐ x : Euclid3, Integrable (fun s : Euclid3 ↦ u s * coulombSingular (x - s)) volume := by
  let N : Euclid3 → ℝ≥0∞ := (fun s ↦ ‖u s‖ₑ) ⋆ₗ[volume] (fun s ↦ ‖coulombSingular s‖ₑ)
  have hN_le : eLpNorm N 2 volume ≤
      eLpNorm (fun s ↦ ‖u s‖ₑ) 1 volume * eLpNorm (fun s ↦ ‖coulombSingular s‖ₑ) 2 volume :=
    eLpNorm_lconvolution_le le_rfl (by norm_num) (by simp)
      hu.aestronglyMeasurable.eNorm memLp_two_coulombSingular.aestronglyMeasurable.eNorm
  rw [eLpNorm_eNorm u hu.aestronglyMeasurable,
    eLpNorm_eNorm coulombSingular memLp_two_coulombSingular.aestronglyMeasurable] at hN_le
  have hN_ne_top : eLpNorm N 2 volume ≠ ∞ :=
    (hN_le.trans_lt (ENNReal.mul_lt_top hu.eLpNorm_lt_top
      memLp_two_coulombSingular.eLpNorm_lt_top)).ne
  filter_upwards [TauCeti.ae_lt_top_of_eLpNorm_ne_top two_ne_zero hN_ne_top] with x hx
  have hmeas : AEStronglyMeasurable (fun s : Euclid3 ↦ u s * coulombSingular (x - s)) volume :=
    hu.aestronglyMeasurable.mul
      (measurable_coulombSingular.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hN_eq : ∫⁻ s : Euclid3, ‖u s * coulombSingular (x - s)‖ₑ ∂volume = N x := by
    dsimp only [N]
    rw [lconvolution_def]
    refine lintegral_congr fun s ↦ ?_
    rw [eNorm_mul, neg_add_eq_sub]
  rwa [hN_eq]

private lemma l1_coulomb_conv_split {u : Euclid3 → ℂ} (hu : MemLp u 1 volume) :
    MemLp (u ⋆ℂ coulombSingular) 2 volume ∧
      eLpNorm (u ⋆ℂ coulombSingular) 2 volume ≤
        eLpNorm u 1 volume * eLpNorm coulombSingular 2 volume ∧
      MemLp (u ⋆ℂ coulombTail) ∞ volume ∧
      eLpNorm (u ⋆ℂ coulombTail) ∞ volume ≤ eLpNorm u 1 volume ∧
      (∀ᵐ x : Euclid3, Integrable (fun s : Euclid3 ↦ u s * (coulombKernel (x - s) : ℂ)) volume) ∧
      (u ⋆ℂ (fun s : Euclid3 ↦ (coulombKernel s : ℂ))) =ᵐ[volume]
        (u ⋆ℂ coulombSingular) + (u ⋆ℂ coulombTail) := by
  have hsing_le : eLpNorm (u ⋆ℂ coulombSingular) 2 volume ≤
      eLpNorm u 1 volume * eLpNorm coulombSingular 2 volume := by
    have h := eLpNorm_convolution_le (L := ContinuousLinearMap.mul ℝ ℂ)
      hu.aestronglyMeasurable memLp_two_coulombSingular.aestronglyMeasurable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hL : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 :=
      enorm_le_one_of_norm_le_one (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
    refine h.trans ?_
    calc ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ * eLpNorm u 1 volume * eLpNorm coulombSingular 2 volume
        ≤ 1 * eLpNorm u 1 volume * eLpNorm coulombSingular 2 volume := by gcongr
      _ = eLpNorm u 1 volume * eLpNorm coulombSingular 2 volume := by rw [one_mul]
  have hsing_mem : MemLp (u ⋆ℂ coulombSingular) 2 volume :=
    hsing_le.trans_lt
      (ENNReal.mul_lt_top hu.eLpNorm_lt_top memLp_two_coulombSingular.eLpNorm_lt_top)
  have htail_le : eLpNorm (u ⋆ℂ coulombTail) ∞ volume ≤ eLpNorm u 1 volume := by
    have h := eLpNorm_convolution_le (L := ContinuousLinearMap.mul ℝ ℂ)
      hu.aestronglyMeasurable memLp_infty_coulombTail.aestronglyMeasurable le_top
    have hL : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 :=
      enorm_le_one_of_norm_le_one (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
    refine h.trans ?_
    calc ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ * eLpNorm u 1 volume * eLpNorm coulombTail ∞ volume
        ≤ 1 * eLpNorm u 1 volume * 1 := by
          gcongr; exact eLpNorm_infty_coulombTail_le_one
      _ = eLpNorm u 1 volume := by rw [one_mul, mul_one]
  have htail_mem : MemLp (u ⋆ℂ coulombTail) ∞ volume :=
    htail_le.trans_lt hu.eLpNorm_lt_top
  have hae_int : ∀ᵐ x : Euclid3,
      Integrable (fun s : Euclid3 ↦ u s * (coulombKernel (x - s) : ℂ)) volume := by
    filter_upwards [ae_integrable_mul_sub_coulombSingular hu] with x hx
    have hsum := hx.add (integrable_mul_sub_coulombTail hu x)
    refine hsum.congr (.of_forall fun s ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [← mul_add, coulombSingular_add_coulombTail]
  have hae_eq : (u ⋆ℂ (fun s : Euclid3 ↦ (coulombKernel s : ℂ))) =ᵐ[volume]
      (u ⋆ℂ coulombSingular) + (u ⋆ℂ coulombTail) := by
    filter_upwards [ae_integrable_mul_sub_coulombSingular hu] with x hx
    have htail_x := integrable_mul_sub_coulombTail hu x
    rw [Pi.add_apply, MeasureTheory.convolution_def, MeasureTheory.convolution_def,
      MeasureTheory.convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    have hpt : (fun s : Euclid3 ↦ u s * (coulombKernel (x - s) : ℂ)) =
        fun s ↦ u s * coulombSingular (x - s) + u s * coulombTail (x - s) := by
      ext s; rw [← mul_add, coulombSingular_add_coulombTail]
    rw [hpt, integral_add hx htail_x]
  exact ⟨hsing_mem, hsing_le, htail_mem, htail_le, hae_int, hae_eq⟩

private lemma conv_ae_add_memLp_one_two {f f₁ f₂ w : Euclid3 → ℂ}
    (hf : f =ᵐ[volume] f₁ + f₂) (hf₁ : MemLp f₁ 1 volume) (hf₂ : MemLp f₂ 2 volume)
    (hw1 : MemLp w 1 volume) (hw2 : MemLp w 2 volume) (hw_top : MemLp w ∞ volume) :
    (∀ x : Euclid3, Integrable (fun s : Euclid3 ↦ f (x - s) * w s) volume) ∧
      (∀ x : Euclid3, (f ⋆ℂ w) x = (f₁ ⋆ℂ w) x + (f₂ ⋆ℂ w) x) ∧
      MemLp (f ⋆ℂ w) 2 volume ∧
      (eLpNorm (f ⋆ℂ w) 2 volume).toReal ≤
        (eLpNorm f₁ 1 volume).toReal * (eLpNorm w 2 volume).toReal +
          (eLpNorm f₂ 2 volume).toReal * (eLpNorm w 1 volume).toReal ∧
      (∀ x : Euclid3, ‖(f ⋆ℂ w) x‖ ≤
        (eLpNorm f₁ 1 volume).toReal * (eLpNorm w ∞ volume).toReal +
          (eLpNorm f₂ 2 volume).toReal * (eLpNorm w 2 volume).toReal) := by
  have hint : ∀ x : Euclid3, Integrable (fun s : Euclid3 ↦ f (x - s) * w s) volume := by
    intro x
    have hi1 := integrable_mul_sub_of_memLp_one_infty hf₁ hw_top x
    have hi2 := integrable_mul_sub_of_memLp_two' hf₂ hw2 x
    have hae : (fun s : Euclid3 ↦ f₁ (x - s) * w s + f₂ (x - s) * w s) =ᵐ[volume]
        fun s ↦ f (x - s) * w s := by
      filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hf]
        with s hs
      dsimp only [Pi.add_apply] at hs
      rw [hs, add_mul]
    exact (hi1.add hi2).congr hae
  have hpt : ∀ x : Euclid3, (f ⋆ℂ w) x = (f₁ ⋆ℂ w) x + (f₂ ⋆ℂ w) x := by
    intro x
    have hi1 := integrable_mul_sub_of_memLp_one_infty hf₁ hw_top x
    have hi2 := integrable_mul_sub_of_memLp_two' hf₂ hw2 x
    rw [MeasureTheory.convolution_eq_swap, MeasureTheory.convolution_eq_swap,
      MeasureTheory.convolution_eq_swap]
    simp only [ContinuousLinearMap.mul_apply']
    have hae : (fun s : Euclid3 ↦ f (x - s) * w s) =ᵐ[volume]
        fun s ↦ f₁ (x - s) * w s + f₂ (x - s) * w s := by
      filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hf]
        with s hs
      dsimp only [Pi.add_apply] at hs
      rw [hs, add_mul]
    rw [integral_congr_ae hae, integral_add hi1 hi2]
  have h1_le : eLpNorm (f₁ ⋆ℂ w) 2 volume ≤ eLpNorm f₁ 1 volume * eLpNorm w 2 volume := by
    have h := eLpNorm_convolution_le (L := ContinuousLinearMap.mul ℝ ℂ)
      hf₁.aestronglyMeasurable hw2.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hL : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 :=
      enorm_le_one_of_norm_le_one (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
    refine h.trans ?_
    calc ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ * eLpNorm f₁ 1 volume * eLpNorm w 2 volume
        ≤ 1 * eLpNorm f₁ 1 volume * eLpNorm w 2 volume := by gcongr
      _ = eLpNorm f₁ 1 volume * eLpNorm w 2 volume := by rw [one_mul]
  have h2_le : eLpNorm (f₂ ⋆ℂ w) 2 volume ≤ eLpNorm f₂ 2 volume * eLpNorm w 1 volume := by
    rw [convolution_comm_complex f₂ w]
    have h := eLpNorm_convolution_le (L := ContinuousLinearMap.mul ℝ ℂ)
      hw1.aestronglyMeasurable hf₂.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hL : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 :=
      enorm_le_one_of_norm_le_one (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
    refine h.trans ?_
    calc ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ * eLpNorm w 1 volume * eLpNorm f₂ 2 volume
        ≤ 1 * eLpNorm w 1 volume * eLpNorm f₂ 2 volume := by gcongr
      _ = eLpNorm f₂ 2 volume * eLpNorm w 1 volume := by rw [one_mul, mul_comm]
  have h1_mem : MemLp (f₁ ⋆ℂ w) 2 volume :=
    h1_le.trans_lt (ENNReal.mul_lt_top hf₁.eLpNorm_lt_top hw2.eLpNorm_lt_top)
  have h2_mem : MemLp (f₂ ⋆ℂ w) 2 volume :=
    h2_le.trans_lt (ENNReal.mul_lt_top hf₂.eLpNorm_lt_top hw1.eLpNorm_lt_top)
  have heq_fn : (f ⋆ℂ w) = (f₁ ⋆ℂ w) + (f₂ ⋆ℂ w) := funext hpt
  have h_mem : MemLp (f ⋆ℂ w) 2 volume := by rw [heq_fn]; exact h1_mem.add h2_mem
  have h_l2_le : (eLpNorm (f ⋆ℂ w) 2 volume).toReal ≤
      (eLpNorm f₁ 1 volume).toReal * (eLpNorm w 2 volume).toReal +
        (eLpNorm f₂ 2 volume).toReal * (eLpNorm w 1 volume).toReal := by
    have htri : eLpNorm (f ⋆ℂ w) 2 volume ≤
        eLpNorm f₁ 1 volume * eLpNorm w 2 volume + eLpNorm f₂ 2 volume * eLpNorm w 1 volume := by
      rw [heq_fn]
      exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add h1_le h2_le)
    have hne1 : eLpNorm f₁ 1 volume * eLpNorm w 2 volume ≠ ⊤ :=
      (ENNReal.mul_lt_top hf₁.eLpNorm_lt_top hw2.eLpNorm_lt_top).ne
    have hne2 : eLpNorm f₂ 2 volume * eLpNorm w 1 volume ≠ ⊤ :=
      (ENNReal.mul_lt_top hf₂.eLpNorm_lt_top hw1.eLpNorm_lt_top).ne
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne1, hne2⟩) htri).trans_eq ?_
    rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_mul]
  have h_pt_le : ∀ x : Euclid3, ‖(f ⋆ℂ w) x‖ ≤
      (eLpNorm f₁ 1 volume).toReal * (eLpNorm w ∞ volume).toReal +
        (eLpNorm f₂ 2 volume).toReal * (eLpNorm w 2 volume).toReal := by
    intro x
    rw [hpt x]
    have hL : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℂ
    have hb1 : ‖(f₁ ⋆ℂ w) x‖ ≤
        (eLpNorm f₁ 1 volume).toReal * (eLpNorm w ∞ volume).toReal := by
      have h0 := MeasureTheory.norm_convolution_le_mul_eLpNorm (ContinuousLinearMap.mul ℝ ℂ)
        hf₁ hw_top x
      calc ‖(f₁ ⋆ℂ w) x‖
          ≤ ‖ContinuousLinearMap.mul ℝ ℂ‖ * (eLpNorm f₁ 1 volume).toReal *
              (eLpNorm w ∞ volume).toReal := h0
        _ ≤ 1 * (eLpNorm f₁ 1 volume).toReal * (eLpNorm w ∞ volume).toReal := by gcongr
        _ = (eLpNorm f₁ 1 volume).toReal * (eLpNorm w ∞ volume).toReal := by rw [one_mul]
    have hb2 : ‖(f₂ ⋆ℂ w) x‖ ≤
        (eLpNorm f₂ 2 volume).toReal * (eLpNorm w 2 volume).toReal := by
      have h0 := MeasureTheory.norm_convolution_le_mul_eLpNorm (ContinuousLinearMap.mul ℝ ℂ)
        hf₂ hw2 x
      calc ‖(f₂ ⋆ℂ w) x‖
          ≤ ‖ContinuousLinearMap.mul ℝ ℂ‖ * (eLpNorm f₂ 2 volume).toReal *
              (eLpNorm w 2 volume).toReal := h0
        _ ≤ 1 * (eLpNorm f₂ 2 volume).toReal * (eLpNorm w 2 volume).toReal := by gcongr
        _ = (eLpNorm f₂ 2 volume).toReal * (eLpNorm w 2 volume).toReal := by rw [one_mul]
    exact (norm_add_le _ _).trans (add_le_add hb1 hb2)
  exact ⟨hint, hpt, h_mem, h_l2_le, h_pt_le⟩

end Helpers

section ConvergenceHelpers

private lemma tendsto_toReal_eLpNorm_of_tendsto {f : ℕ → Euclid3 → ℂ} {p : ℝ≥0∞}
    (htend : Tendsto (fun ν : ℕ ↦ eLpNorm (f ν) p volume) atTop (𝓝 0)) :
    Tendsto (fun ν : ℕ ↦ (eLpNorm (f ν) p volume).toReal) atTop (𝓝 0) := by
  simpa [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend

private lemma eLpNorm_toReal_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Euclid3 → ℂ}
    (hf : MemLp f p volume) (hg : MemLp g p volume) :
    (eLpNorm (f + g) p volume).toReal ≤
      (eLpNorm f p volume).toReal + (eLpNorm g p volume).toReal := by
  have hadd := eLpNorm_add_le (f := f) (g := g) (μ := volume) hp
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    hadd).trans_eq ?_
  exact ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top

private lemma abs_eLpNorm_toReal_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Euclid3 → ℂ}
    (hf : MemLp f p volume) (hg : MemLp g p volume) :
    |(eLpNorm f p volume).toReal - (eLpNorm g p volume).toReal| ≤
      (eLpNorm (f - g) p volume).toReal := by
  have h1 : f = g + (f - g) := by ext x; simp
  have h2 : g = f + (-(f - g)) := by ext x; simp
  have hfg : MemLp (f - g) p volume := hf.sub hg
  have hle1 : (eLpNorm f p volume).toReal - (eLpNorm g p volume).toReal ≤
      (eLpNorm (f - g) p volume).toReal := by
    have h := eLpNorm_toReal_add_le hp hg hfg
    rw [← h1] at h; linarith
  have hle2 : (eLpNorm g p volume).toReal - (eLpNorm f p volume).toReal ≤
      (eLpNorm (f - g) p volume).toReal := by
    have h := eLpNorm_toReal_add_le hp hf hfg.neg
    rw [← h2, eLpNorm_neg] at h; linarith
  exact abs_sub_le_iff.2 ⟨hle1, hle2⟩

private lemma eventually_eLpNorm_toReal_le {ψ : Euclid3 → ℂ} {T : ℕ → Euclid3 → ℂ}
    (hψ : MemLp ψ 2 volume) (hT : ∀ ν : ℕ, MemLp (T ν) 2 volume)
    (htend : Tendsto (fun ν : ℕ ↦ eLpNorm (ψ - T ν) 2 volume) atTop (𝓝 0)) :
    ∀ᶠ ν in atTop, (eLpNorm (T ν) 2 volume).toReal ≤ (eLpNorm ψ 2 volume).toReal + 1 := by
  have h0 := (tendsto_toReal_eLpNorm_of_tendsto htend).eventually (gt_mem_nhds one_pos)
  filter_upwards [h0] with ν hν
  have heq : T ν = ψ + (-(ψ - T ν)) := by ext x; simp
  have hle := eLpNorm_toReal_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) hψ (hψ.sub (hT ν)).neg
  rw [← heq, eLpNorm_neg] at hle
  linarith

private lemma eLpNorm_sub_comm {p : ℝ≥0∞} (f g : Euclid3 → ℂ) :
    eLpNorm (f - g) p volume = eLpNorm (g - f) p volume := by
  rw [← neg_sub g f, eLpNorm_neg]

private lemma eLpNorm_star_eq {p : ℝ≥0∞} {f : Euclid3 → ℂ} (hf : MemLp f p volume) :
    eLpNorm (star f) p volume = eLpNorm f p volume :=
  eLpNorm_congr_norm_ae hf.star.aestronglyMeasurable hf.aestronglyMeasurable
    (.of_forall fun y ↦ by simp)

private lemma eLpNorm_mul_le_of_top {g f : Euclid3 → ℂ} (hg : MemLp g ∞ volume)
    (hf : MemLp f 2 volume) :
    (eLpNorm (fun y ↦ g y * f y) 2 volume).toReal ≤
      (eLpNorm g ∞ volume).toReal * (eLpNorm f 2 volume).toReal := by
  have h0 : eLpNorm (fun y ↦ g y * f y) 2 volume ≤ eLpNorm g ∞ volume * eLpNorm f 2 volume :=
    eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (φ := g) (f := f) 2 hg.aestronglyMeasurable
  have hne : eLpNorm g ∞ volume * eLpNorm f 2 volume ≠ ⊤ :=
    (ENNReal.mul_lt_top hg.eLpNorm_lt_top hf.eLpNorm_lt_top).ne
  exact (ENNReal.toReal_mono hne h0).trans_eq ENNReal.toReal_mul

private lemma eLpNorm_mul_le_two_two {g f : Euclid3 → ℂ} (hg : MemLp g 2 volume)
    (hf : MemLp f 2 volume) :
    (eLpNorm (fun y ↦ g y * f y) 1 volume).toReal ≤
      (eLpNorm g 2 volume).toReal * (eLpNorm f 2 volume).toReal := by
  have h0 : eLpNorm (fun y ↦ g y * f y) 1 volume ≤ eLpNorm g 2 volume * eLpNorm f 2 volume :=
    eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
      hg.aestronglyMeasurable hf.aestronglyMeasurable
  have hne : eLpNorm g 2 volume * eLpNorm f 2 volume ≠ ⊤ :=
    (ENNReal.mul_lt_top hg.eLpNorm_lt_top hf.eLpNorm_lt_top).ne
  exact (ENNReal.toReal_mono hne h0).trans_eq ENNReal.toReal_mul

private lemma memLp_two_conv_of_memLp_two_one {f w : Euclid3 → ℂ} (hf : MemLp f 2 volume)
    (hw1 : MemLp w 1 volume) :
    MemLp (f ⋆ℂ w) 2 volume ∧
      eLpNorm (f ⋆ℂ w) 2 volume ≤ eLpNorm f 2 volume * eLpNorm w 1 volume := by
  have hle : eLpNorm (f ⋆ℂ w) 2 volume ≤ eLpNorm f 2 volume * eLpNorm w 1 volume := by
    rw [convolution_comm_complex]
    have h0 := eLpNorm_convolution_le (L := ContinuousLinearMap.mul ℝ ℂ)
      hw1.aestronglyMeasurable hf.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hL : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 :=
      enorm_le_one_of_norm_le_one (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
    refine h0.trans ?_
    calc ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ * eLpNorm w 1 volume * eLpNorm f 2 volume
        ≤ 1 * eLpNorm w 1 volume * eLpNorm f 2 volume := by gcongr
      _ = eLpNorm f 2 volume * eLpNorm w 1 volume := by rw [one_mul, mul_comm]
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top hw1.eLpNorm_lt_top), hle⟩

private noncomputable def exactForce {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (a : Fin n) (y : Euclid3) : ℂ :=
  (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y -
    2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y

private noncomputable def approxForce {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (T : Fin n → ℕ → Euclid3 → ℂ) (a : Fin n) (ν : ℕ)
    (y : Euclid3) : ℂ :=
  (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * T a ν y -
    2 * ∑ c : Fin n, approxExchangeKernel T a c ν y * T c ν y

private noncomputable def approxForceWithQ {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (T : Fin n → ℕ → Euclid3 → ℂ) (a : Fin n) (ν : ℕ) (y : Euclid3) : ℂ :=
  (approxCoulombPotential T ν y - (nuclearPotential Z ξ y : ℂ)) * T a ν y -
    2 * ∑ c : Fin n, approxExchangeKernel T a c ν y * T c ν y

private lemma memLp_two_exactForce {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ) (a : Fin n) :
    MemLp (exactForce Z ξ ψ a) 2 volume := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have hqψ : MemLp (fun y ↦ coulombPotential ψ y * ψ a y) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun y ↦ coulombPotential ψ y * ψ a y) volume :=
      (continuous_coulombPotential hψ).aestronglyMeasurable.mul (hcs.2.2.1 a).aestronglyMeasurable
    refine (hcs.2.2.1 a).of_le_mul (c := 4 * (n : ℝ) * (2 * Real.sqrt Real.pi + 1))
      hmeas (.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (coulombPotential_norm_le hψ y) (norm_nonneg _)
  have hpψ : MemLp (fun y ↦ (nuclearPotential Z ξ y : ℂ) * ψ a y) 2 volume :=
    memLp_two_nuclearPotential_mul Z ξ hψ a
  have hex : MemLp (fun y ↦ 2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y) 2 volume := by
    refine MemLp.const_mul (memLp_finset_sum_fun' Finset.univ fun c _ ↦ ?_) (2 : ℂ)
    have hmeas : AEStronglyMeasurable (fun y ↦ exchangeKernel ψ a c y * ψ c y) volume :=
      (continuous_exchangeKernel hψ a c).aestronglyMeasurable.mul
        (hcs.2.2.1 c).aestronglyMeasurable
    refine (hcs.2.2.1 c).of_le_mul (c := 2 * Real.sqrt Real.pi + 1)
      hmeas (.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (exchangeKernel_norm_le hψ a c y) (norm_nonneg _)
  have heq : exactForce Z ξ ψ a = fun y ↦
      (coulombPotential ψ y * ψ a y - (nuclearPotential Z ξ y : ℂ) * ψ a y) -
        2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y := by
    ext y; dsimp only [exactForce]; ring
  rw [heq]; exact (hqψ.sub hpψ).sub hex

private def HasVanishingL1L2Split (F : ℕ → Euclid3 → ℂ) : Prop :=
  ∃ (F₁ F₂ : ℕ → Euclid3 → ℂ),
    (∀ ν, F ν =ᵐ[volume] F₁ ν + F₂ ν) ∧
      (∀ ν, MemLp (F₁ ν) 1 volume) ∧
      (∀ ν, MemLp (F₂ ν) 2 volume) ∧
      Tendsto (fun ν ↦ (eLpNorm (F₁ ν) 1 volume).toReal) atTop (𝓝 0) ∧
      Tendsto (fun ν ↦ (eLpNorm (F₂ ν) 2 volume).toReal) atTop (𝓝 0)

private lemma hasVanishingL1L2Split_of_memLp_two {F : ℕ → Euclid3 → ℂ}
    (hF : ∀ ν, MemLp (F ν) 2 volume)
    (htend : Tendsto (fun ν ↦ (eLpNorm (F ν) 2 volume).toReal) atTop (𝓝 0)) :
    HasVanishingL1L2Split F := by
  refine ⟨fun _ _ ↦ 0, F, fun ν ↦ .of_forall fun _ ↦ by simp,
    fun _ ↦ MemLp.zero, hF, ?_, htend⟩
  simp

private lemma hasVanishingL1L2Split_add {F G : ℕ → Euclid3 → ℂ}
    (hF : HasVanishingL1L2Split F) (hG : HasVanishingL1L2Split G) :
    HasVanishingL1L2Split (fun ν y ↦ F ν y + G ν y) := by
  rcases hF with ⟨F₁, F₂, hF_ae, hF₁, hF₂, hF₁_t, hF₂_t⟩
  rcases hG with ⟨G₁, G₂, hG_ae, hG₁, hG₂, hG₁_t, hG₂_t⟩
  refine ⟨fun ν y ↦ F₁ ν y + G₁ ν y, fun ν y ↦ F₂ ν y + G₂ ν y, fun ν ↦ ?_,
    fun ν ↦ (hF₁ ν).add (hG₁ ν), fun ν ↦ (hF₂ ν).add (hG₂ ν), ?_, ?_⟩
  · filter_upwards [hF_ae ν, hG_ae ν] with y hyF hyG
    dsimp only [Pi.add_apply] at hyF hyG ⊢
    rw [hyF, hyG]; ring
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hF₁_t.add hG₁_t) (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (.of_forall fun ν ↦ ?_)
    exact eLpNorm_toReal_add_le le_rfl (hF₁ ν) (hG₁ ν)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hF₂_t.add hG₂_t) (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (.of_forall fun ν ↦ ?_)
    exact eLpNorm_toReal_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hF₂ ν) (hG₂ ν)

private lemma hasVanishingL1L2Split_sub {F G : ℕ → Euclid3 → ℂ}
    (hF : HasVanishingL1L2Split F) (hG : HasVanishingL1L2Split G) :
    HasVanishingL1L2Split (fun ν y ↦ F ν y - G ν y) := by
  rcases hF with ⟨F₁, F₂, hF_ae, hF₁, hF₂, hF₁_t, hF₂_t⟩
  rcases hG with ⟨G₁, G₂, hG_ae, hG₁, hG₂, hG₁_t, hG₂_t⟩
  refine ⟨fun ν y ↦ F₁ ν y - G₁ ν y, fun ν y ↦ F₂ ν y - G₂ ν y, fun ν ↦ ?_,
    fun ν ↦ (hF₁ ν).sub (hG₁ ν), fun ν ↦ (hF₂ ν).sub (hG₂ ν), ?_, ?_⟩
  · filter_upwards [hF_ae ν, hG_ae ν] with y hyF hyG
    dsimp only [Pi.add_apply] at hyF hyG ⊢
    rw [hyF, hyG]; ring
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hF₁_t.add hG₁_t) (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (.of_forall fun ν ↦ ?_)
    have h0 := eLpNorm_toReal_add_le le_rfl (hF₁ ν) (hG₁ ν).neg
    rwa [eLpNorm_neg, ← sub_eq_add_neg] at h0
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hF₂_t.add hG₂_t) (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (.of_forall fun ν ↦ ?_)
    have h0 := eLpNorm_toReal_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hF₂ ν) (hG₂ ν).neg
    rwa [eLpNorm_neg, ← sub_eq_add_neg] at h0

private lemma hasVanishingL1L2Split_const_mul (c : ℂ) {F : ℕ → Euclid3 → ℂ}
    (hF : HasVanishingL1L2Split F) :
    HasVanishingL1L2Split (fun ν y ↦ c * F ν y) := by
  rcases hF with ⟨F₁, F₂, hF_ae, hF₁, hF₂, hF₁_t, hF₂_t⟩
  refine ⟨fun ν y ↦ c * F₁ ν y, fun ν y ↦ c * F₂ ν y, fun ν ↦ ?_,
    fun ν ↦ (hF₁ ν).const_mul c, fun ν ↦ (hF₂ ν).const_mul c, ?_, ?_⟩
  · filter_upwards [hF_ae ν] with y hy
    dsimp only [Pi.add_apply] at hy ⊢
    rw [hy, mul_add]
  · have heq : (fun ν ↦ (eLpNorm (fun y ↦ c * F₁ ν y) 1 volume).toReal) =
        fun ν ↦ ‖c‖ * (eLpNorm (F₁ ν) 1 volume).toReal := by
      ext ν
      change (eLpNorm (c • F₁ ν) 1 volume).toReal = _
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]
    rw [heq]; simpa using hF₁_t.const_mul ‖c‖
  · have heq : (fun ν ↦ (eLpNorm (fun y ↦ c * F₂ ν y) 2 volume).toReal) =
        fun ν ↦ ‖c‖ * (eLpNorm (F₂ ν) 2 volume).toReal := by
      ext ν
      change (eLpNorm (c • F₂ ν) 2 volume).toReal = _
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]
    rw [heq]; simpa using hF₂_t.const_mul ‖c‖

private lemma hasVanishingL1L2Split_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → ℕ → Euclid3 → ℂ} (hF : ∀ i ∈ s, HasVanishingL1L2Split (F i)) :
    HasVanishingL1L2Split (fun ν y ↦ ∑ i ∈ s, F i ν y) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ .of_forall fun _ ↦ by simp,
      fun _ ↦ MemLp.zero, fun _ ↦ MemLp.zero, ?_, ?_⟩ <;> simp
  | @insert a t hat ih =>
    have ha := hF a (Finset.mem_insert_self a t)
    have ht := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert hat] using hasVanishingL1L2Split_add ha ht

private lemma hasVanishingL1L2Split_conv_tendsto {F : ℕ → Euclid3 → ℂ}
    (hF : HasVanishingL1L2Split F) {w : Euclid3 → ℂ}
    (hw1 : MemLp w 1 volume) (hw2 : MemLp w 2 volume) (hw_top : MemLp w ∞ volume) :
    (∀ ν x, Integrable (fun s : Euclid3 ↦ F ν (x - s) * w s) volume) ∧
      (∀ ν, MemLp (F ν ⋆ℂ w) 2 volume) ∧
      Tendsto (fun ν ↦ (eLpNorm (F ν ⋆ℂ w) 2 volume).toReal) atTop (𝓝 0) ∧
      (∀ x, Tendsto (fun ν ↦ (F ν ⋆ℂ w) x) atTop (𝓝 0)) := by
  rcases hF with ⟨F₁, F₂, hF_ae, hF₁, hF₂, hF₁_t, hF₂_t⟩
  have hconv : ∀ ν, _ := fun ν ↦
    conv_ae_add_memLp_one_two (hF_ae ν) (hF₁ ν) (hF₂ ν) hw1 hw2 hw_top
  refine ⟨fun ν x ↦ (hconv ν).1 x, fun ν ↦ (hconv ν).2.2.1, ?_, ?_⟩
  · have hlim : Tendsto (fun ν ↦
        (eLpNorm (F₁ ν) 1 volume).toReal * (eLpNorm w 2 volume).toReal +
          (eLpNorm (F₂ ν) 2 volume).toReal * (eLpNorm w 1 volume).toReal) atTop (𝓝 0) := by
      simpa using (hF₁_t.mul_const (eLpNorm w 2 volume).toReal).add
        (hF₂_t.mul_const (eLpNorm w 1 volume).toReal)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ ENNReal.toReal_nonneg) fun ν ↦ (hconv ν).2.2.2.1
  · intro x
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun ν ↦
        (eLpNorm (F₁ ν) 1 volume).toReal * (eLpNorm w ∞ volume).toReal +
          (eLpNorm (F₂ ν) 2 volume).toReal * (eLpNorm w 2 volume).toReal) atTop (𝓝 0) := by
      simpa using (hF₁_t.mul_const (eLpNorm w ∞ volume).toReal).add
        (hF₂_t.mul_const (eLpNorm w 2 volume).toReal)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ norm_nonneg _) fun ν ↦ (hconv ν).2.2.2.2 x

private lemma hasVanishingL1L2Split_top_mul_sub {g : Euclid3 → ℂ} (hg : MemLp g ∞ volume)
    {ψ : Euclid3 → ℂ} {T : ℕ → Euclid3 → ℂ}
    (hψ : MemLp ψ 2 volume) (hT : ∀ ν, MemLp (T ν) 2 volume)
    (htend : Tendsto (fun ν ↦ eLpNorm (ψ - T ν) 2 volume) atTop (𝓝 0)) :
    HasVanishingL1L2Split (fun ν y ↦ g y * (T ν y - ψ y)) := by
  refine hasVanishingL1L2Split_of_memLp_two (fun ν ↦ hg.mul ((hT ν).sub hψ)) ?_
  have hle : ∀ ν : ℕ, (eLpNorm (fun y ↦ g y * (T ν y - ψ y)) 2 volume).toReal ≤
      (eLpNorm g ∞ volume).toReal * (eLpNorm (ψ - T ν) 2 volume).toReal := fun ν ↦ by
    have h := eLpNorm_mul_le_of_top hg ((hT ν).sub hψ)
    rwa [eLpNorm_sub_comm] at h
  have hlim := (tendsto_toReal_eLpNorm_of_tendsto htend).const_mul (eLpNorm g ∞ volume).toReal
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ ENNReal.toReal_nonneg) hle

private lemma hasVanishingL1L2Split_coulombShift_mul_sub (ξ₀ : Euclid3)
    {ψ : Euclid3 → ℂ} {T : ℕ → Euclid3 → ℂ}
    (hψ : MemLp ψ 2 volume) (hT : ∀ ν, MemLp (T ν) 2 volume)
    (htend : Tendsto (fun ν ↦ eLpNorm (ψ - T ν) 2 volume) atTop (𝓝 0)) :
    HasVanishingL1L2Split (fun ν y ↦ (coulombKernelShift ξ₀ y : ℂ) * (T ν y - ψ y)) := by
  let h₁ : Euclid3 → ℂ := fun y ↦ coulombSingular (y - ξ₀)
  let h₂ : Euclid3 → ℂ := fun y ↦ coulombTail (y - ξ₀)
  have hh₁_mem : MemLp h₁ 2 volume :=
    memLp_two_coulombSingular.comp_measurePreserving (measurePreserving_sub_right volume ξ₀)
  have hh₁_norm : eLpNorm h₁ 2 volume = eLpNorm coulombSingular 2 volume :=
    eLpNorm_comp_measurePreserving memLp_two_coulombSingular.aestronglyMeasurable
      (measurePreserving_sub_right volume ξ₀)
  have hh₂_meas : AEStronglyMeasurable h₂ volume :=
    (measurable_coulombTail.comp (measurable_id.sub_const ξ₀)).aestronglyMeasurable
  have hh₂_mem : MemLp h₂ ∞ volume :=
    memLp_top_of_bound hh₂_meas 1 (.of_forall fun y ↦ coulombTail_norm_le_one (y - ξ₀))
  have hh₂_norm : eLpNorm h₂ ∞ volume ≤ 1 := by
    rw [eLpNorm_exponent_top hh₂_meas]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun y ↦
      enorm_le_one_of_norm_le_one (coulombTail_norm_le_one (y - ξ₀)))
  refine ⟨fun ν y ↦ h₁ y * (T ν y - ψ y), fun ν y ↦ h₂ y * (T ν y - ψ y), fun ν ↦
    .of_forall fun y ↦ ?_, fun ν ↦ hh₁_mem.mul ((hT ν).sub hψ),
    fun ν ↦ hh₂_mem.mul ((hT ν).sub hψ), ?_, ?_⟩
  · dsimp only [Pi.add_apply, h₁, h₂]
    rw [coulombKernelShift_def, ← add_mul, coulombSingular_add_coulombTail]
  · have hle : ∀ ν : ℕ, (eLpNorm (fun y ↦ h₁ y * (T ν y - ψ y)) 1 volume).toReal ≤
        (eLpNorm coulombSingular 2 volume).toReal * (eLpNorm (ψ - T ν) 2 volume).toReal := by
      intro ν
      have h := eLpNorm_mul_le_two_two hh₁_mem ((hT ν).sub hψ)
      rwa [hh₁_norm, eLpNorm_sub_comm] at h
    have hlim := (tendsto_toReal_eLpNorm_of_tendsto htend).const_mul
      (eLpNorm coulombSingular 2 volume).toReal
    rw [mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ ENNReal.toReal_nonneg) hle
  · have hle : ∀ ν : ℕ, (eLpNorm (fun y ↦ h₂ y * (T ν y - ψ y)) 2 volume).toReal ≤
        (eLpNorm (ψ - T ν) 2 volume).toReal := by
      intro ν
      have h0 := eLpNorm_mul_le_of_top hh₂_mem ((hT ν).sub hψ)
      have hh₂_real : (eLpNorm h₂ ∞ volume).toReal ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top hh₂_norm).trans_eq ENNReal.toReal_one
      rw [eLpNorm_sub_comm] at h0
      calc (eLpNorm (fun y ↦ h₂ y * (T ν y - ψ y)) 2 volume).toReal
          ≤ (eLpNorm h₂ ∞ volume).toReal * (eLpNorm (ψ - T ν) 2 volume).toReal := h0
        _ ≤ 1 * (eLpNorm (ψ - T ν) 2 volume).toReal := by gcongr
        _ = (eLpNorm (ψ - T ν) 2 volume).toReal := one_mul _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_toReal_eLpNorm_of_tendsto htend) (fun _ ↦ ENNReal.toReal_nonneg) hle

private lemma hasVanishingL1L2Split_nuclearPotential_mul_sub {n : ℕ} (Z : Fin n → ℝ)
    (ξ : Fin n → Euclid3) {ψ : Euclid3 → ℂ} {T : ℕ → Euclid3 → ℂ}
    (hψ : MemLp ψ 2 volume) (hT : ∀ ν, MemLp (T ν) 2 volume)
    (htend : Tendsto (fun ν ↦ eLpNorm (ψ - T ν) 2 volume) atTop (𝓝 0)) :
    HasVanishingL1L2Split (fun ν y ↦ (nuclearPotential Z ξ y : ℂ) * (T ν y - ψ y)) := by
  have heq : (fun ν y ↦ (nuclearPotential Z ξ y : ℂ) * (T ν y - ψ y)) =
      fun ν y ↦ (2 : ℂ) * ∑ j : Fin n,
        (Z j : ℂ) * ((coulombKernelShift (ξ j) y : ℂ) * (T ν y - ψ y)) := by
    ext ν y; rw [nuclearPotential_def]; push_cast
    simp only [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [heq]
  refine hasVanishingL1L2Split_const_mul 2
    (hasVanishingL1L2Split_finset_sum Finset.univ fun j _ ↦ ?_)
  exact hasVanishingL1L2Split_const_mul (Z j : ℂ)
    (hasVanishingL1L2Split_coulombShift_mul_sub (ξ j) hψ hT htend)

private lemma hasVanishingL1L2Split_approxExchange_sub_mul {n : ℕ}
    {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ)
    {T : Fin n → ℕ → Euclid3 → ℂ}
    (hT : ∀ c : Fin n, ∀ ν : ℕ, MemLp (T c ν) 2 volume)
    (htend : ∀ c : Fin n, Tendsto (fun ν ↦ eLpNorm (ψ c - T c ν) 2 volume) atTop (𝓝 0))
    (a' c' b' : Fin n) :
    HasVanishingL1L2Split (fun ν y ↦
      (approxExchangeKernel T a' c' ν y - exchangeKernel ψ a' c' y) * T b' ν y) := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  let u_T : ℕ → Euclid3 → ℂ := fun ν s ↦ star (T c' ν s) * T a' ν s
  let u_ψ : Euclid3 → ℂ := fun s ↦ star (ψ c' s) * ψ a' s
  let u : ℕ → Euclid3 → ℂ := fun ν s ↦ u_T ν s - u_ψ s
  have huT_mem : ∀ ν, MemLp (u_T ν) 1 volume := fun ν ↦
    ((hT c' ν).star).mul (hT a' ν)
  have huψ_mem : MemLp u_ψ 1 volume :=
    ((hcs.2.2.1 c').star).mul (hcs.2.2.1 a')
  have hu_mem : ∀ ν, MemLp (u ν) 1 volume := fun ν ↦ (huT_mem ν).sub huψ_mem
  have hu_tend : Tendsto (fun ν ↦ (eLpNorm (u ν) 1 volume).toReal) atTop (𝓝 0) := by
    have hbd_a : ∀ᶠ ν in atTop,
        (eLpNorm (T a' ν) 2 volume).toReal ≤ (eLpNorm (ψ a') 2 volume).toReal + 1 :=
      eventually_eLpNorm_toReal_le (hcs.2.2.1 a') (hT a') (htend a')
    have hu_le : ∀ ν : ℕ, (eLpNorm (u ν) 1 volume).toReal ≤
        (eLpNorm (ψ c' - T c' ν) 2 volume).toReal * (eLpNorm (T a' ν) 2 volume).toReal +
          (eLpNorm (ψ c') 2 volume).toReal * (eLpNorm (ψ a' - T a' ν) 2 volume).toReal := by
      intro ν
      let p₁ : Euclid3 → ℂ := fun s ↦ star (T c' ν s - ψ c' s) * T a' ν s
      let p₂ : Euclid3 → ℂ := fun s ↦ star (ψ c' s) * (T a' ν s - ψ a' s)
      have hp₁_mem : MemLp p₁ 1 volume := (((hT c' ν).sub (hcs.2.2.1 c')).star).mul (hT a' ν)
      have hp₂_mem : MemLp p₂ 1 volume := ((hcs.2.2.1 c').star).mul ((hT a' ν).sub (hcs.2.2.1 a'))
      have hu_eq : u ν = p₁ + p₂ := by
        ext s; dsimp only [u, u_T, u_ψ, p₁, p₂, Pi.add_apply]; simp [star_sub]; ring
      have hp₁_le : (eLpNorm p₁ 1 volume).toReal ≤
          (eLpNorm (ψ c' - T c' ν) 2 volume).toReal * (eLpNorm (T a' ν) 2 volume).toReal := by
        have h := eLpNorm_mul_le_two_two ((hT c' ν).sub (hcs.2.2.1 c')).star (hT a' ν)
        rwa [eLpNorm_star_eq ((hT c' ν).sub (hcs.2.2.1 c')), eLpNorm_sub_comm] at h
      have hp₂_le : (eLpNorm p₂ 1 volume).toReal ≤
          (eLpNorm (ψ c') 2 volume).toReal * (eLpNorm (ψ a' - T a' ν) 2 volume).toReal := by
        have h := eLpNorm_mul_le_two_two (hcs.2.2.1 c').star ((hT a' ν).sub (hcs.2.2.1 a'))
        rwa [eLpNorm_star_eq (hcs.2.2.1 c'), eLpNorm_sub_comm] at h
      rw [hu_eq]
      exact (eLpNorm_toReal_add_le le_rfl hp₁_mem hp₂_mem).trans (add_le_add hp₁_le hp₂_le)
    have hlim : Tendsto (fun ν : ℕ ↦
        (eLpNorm (ψ c' - T c' ν) 2 volume).toReal * ((eLpNorm (ψ a') 2 volume).toReal + 1) +
          (eLpNorm (ψ c') 2 volume).toReal * (eLpNorm (ψ a' - T a' ν) 2 volume).toReal)
        atTop (𝓝 0) := by
      simpa using ((tendsto_toReal_eLpNorm_of_tendsto (htend c')).mul_const _).add
        ((tendsto_toReal_eLpNorm_of_tendsto (htend a')).const_mul _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    filter_upwards [hbd_a] with ν hν
    exact (hu_le ν).trans (add_le_add
      (mul_le_mul_of_nonneg_left hν ENNReal.toReal_nonneg) le_rfl)
  have hsplit : ∀ ν, _ := fun ν ↦ l1_coulomb_conv_split (hu_mem ν)
  have hsplit_T : ∀ ν, _ := fun ν ↦ l1_coulomb_conv_split (huT_mem ν)
  let F₁ : ℕ → Euclid3 → ℂ := fun ν y ↦ (u ν ⋆ℂ coulombSingular) y * T b' ν y
  let F₂ : ℕ → Euclid3 → ℂ := fun ν y ↦ (u ν ⋆ℂ coulombTail) y * T b' ν y
  have hF_ae : ∀ ν, (fun y ↦ (approxExchangeKernel T a' c' ν y - exchangeKernel ψ a' c' y) *
      T b' ν y) =ᵐ[volume] F₁ ν + F₂ ν := by
    intro ν
    filter_upwards [(hsplit_T ν).2.2.2.2.1, (hsplit ν).2.2.2.2.2] with y hyT hy_eq
    dsimp only [Pi.add_apply, F₁, F₂] at hy_eq ⊢
    have hyψ := integrable_exchangeKernel_integrand hψ a' c' y
    have hdiff : approxExchangeKernel T a' c' ν y - exchangeKernel ψ a' c' y =
        (u ν ⋆ℂ (fun s ↦ (coulombKernel s : ℂ))) y := by
      rw [approxExchangeKernel_eq_integral, exchangeKernel_def]
      rw [← integral_sub hyT hyψ, MeasureTheory.convolution_def]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      simp only [ContinuousLinearMap.mul_apply', u, u_T, u_ψ, sub_mul]
    rw [hdiff, hy_eq, add_mul]
  have hF₁_mem : ∀ ν, MemLp (F₁ ν) 1 volume := fun ν ↦ (hsplit ν).1.mul (hT b' ν)
  have hF₂_mem : ∀ ν, MemLp (F₂ ν) 2 volume := fun ν ↦ (hsplit ν).2.2.1.mul (hT b' ν)
  have hbd_b : ∀ᶠ ν in atTop,
      (eLpNorm (T b' ν) 2 volume).toReal ≤ (eLpNorm (ψ b') 2 volume).toReal + 1 :=
    eventually_eLpNorm_toReal_le (hcs.2.2.1 b') (hT b') (htend b')
  have hF₁_tend : Tendsto (fun ν ↦ (eLpNorm (F₁ ν) 1 volume).toReal) atTop (𝓝 0) := by
    have hle : ∀ ν : ℕ, (eLpNorm (F₁ ν) 1 volume).toReal ≤
        ((eLpNorm (u ν) 1 volume).toReal * (eLpNorm coulombSingular 2 volume).toReal) *
          (eLpNorm (T b' ν) 2 volume).toReal := by
      intro ν
      have h0 := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
        (hsplit ν).1.aestronglyMeasurable (hT b' ν).aestronglyMeasurable
      change eLpNorm ((u ν ⋆ℂ coulombSingular) • T b' ν) 1 volume ≤ _ at h0
      have h1 : eLpNorm (F₁ ν) 1 volume ≤
          (eLpNorm (u ν) 1 volume * eLpNorm coulombSingular 2 volume) *
            eLpNorm (T b' ν) 2 volume :=
        h0.trans (mul_le_mul_of_nonneg_right (hsplit ν).2.1 zero_le)
      have hne : (eLpNorm (u ν) 1 volume * eLpNorm coulombSingular 2 volume) *
          eLpNorm (T b' ν) 2 volume ≠ ⊤ :=
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top (hu_mem ν).eLpNorm_lt_top
          memLp_two_coulombSingular.eLpNorm_lt_top) (hT b' ν).eLpNorm_lt_top).ne
      refine (ENNReal.toReal_mono hne h1).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hlim : Tendsto (fun ν ↦
        ((eLpNorm (u ν) 1 volume).toReal * (eLpNorm coulombSingular 2 volume).toReal) *
          ((eLpNorm (ψ b') 2 volume).toReal + 1)) atTop (𝓝 0) := by
      simpa using ((hu_tend.mul_const _).mul_const _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    filter_upwards [hbd_b] with ν hν
    exact (hle ν).trans (mul_le_mul_of_nonneg_left hν (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg))
  have hF₂_tend : Tendsto (fun ν ↦ (eLpNorm (F₂ ν) 2 volume).toReal) atTop (𝓝 0) := by
    have hle : ∀ ν : ℕ, (eLpNorm (F₂ ν) 2 volume).toReal ≤
        (eLpNorm (u ν) 1 volume).toReal * (eLpNorm (T b' ν) 2 volume).toReal := by
      intro ν
      have h0 := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (φ := u ν ⋆ℂ coulombTail)
        (f := T b' ν) 2 (hsplit ν).2.2.1.aestronglyMeasurable
      change eLpNorm ((u ν ⋆ℂ coulombTail) • T b' ν) 2 volume ≤ _ at h0
      have h1 : eLpNorm (F₂ ν) 2 volume ≤
          eLpNorm (u ν) 1 volume * eLpNorm (T b' ν) 2 volume :=
        h0.trans (mul_le_mul_of_nonneg_right (hsplit ν).2.2.2.1 zero_le)
      have hne : eLpNorm (u ν) 1 volume * eLpNorm (T b' ν) 2 volume ≠ ⊤ :=
        (ENNReal.mul_lt_top (hu_mem ν).eLpNorm_lt_top (hT b' ν).eLpNorm_lt_top).ne
      exact (ENNReal.toReal_mono hne h1).trans_eq ENNReal.toReal_mul
    have hlim : Tendsto (fun ν ↦
        (eLpNorm (u ν) 1 volume).toReal * ((eLpNorm (ψ b') 2 volume).toReal + 1))
        atTop (𝓝 0) := by
      simpa using hu_tend.mul_const _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    filter_upwards [hbd_b] with ν hν
    exact (hle ν).trans (mul_le_mul_of_nonneg_left hν ENNReal.toReal_nonneg)
  exact ⟨F₁, F₂, hF_ae, hF₁_mem, hF₂_mem, hF₁_tend, hF₂_tend⟩

private lemma hasVanishingL1L2Split_approxForce_sub_exactForce {n : ℕ} (Z : Fin n → ℝ)
    (ξ : Fin n → Euclid3) {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ)
    {T : Fin n → ℕ → Euclid3 → ℂ}
    (hT : ∀ c : Fin n, ∀ ν : ℕ, MemLp (T c ν) 2 volume)
    (htend : ∀ c : Fin n, Tendsto (fun ν ↦ eLpNorm (ψ c - T c ν) 2 volume) atTop (𝓝 0))
    (a : Fin n) :
    HasVanishingL1L2Split (fun ν y ↦ approxForce Z ξ ψ T a ν y - exactForce Z ξ ψ a y) := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have heq : (fun ν y ↦ approxForce Z ξ ψ T a ν y - exactForce Z ξ ψ a y) =
      fun ν y ↦ (coulombPotential ψ y * (T a ν y - ψ a y) -
          (nuclearPotential Z ξ y : ℂ) * (T a ν y - ψ a y)) -
        2 * ∑ c : Fin n, ((approxExchangeKernel T a c ν y - exchangeKernel ψ a c y) * T c ν y +
          exchangeKernel ψ a c y * (T c ν y - ψ c y)) := by
    ext ν y; dsimp only [approxForce, exactForce]
    have hsum : ∑ c : Fin n,
          ((approxExchangeKernel T a c ν y - exchangeKernel ψ a c y) * T c ν y +
            exchangeKernel ψ a c y * (T c ν y - ψ c y)) =
        ∑ c : Fin n, approxExchangeKernel T a c ν y * T c ν y -
          ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hsum]; ring
  rw [heq]
  refine hasVanishingL1L2Split_sub
    (hasVanishingL1L2Split_sub
      (hasVanishingL1L2Split_top_mul_sub (memLp_infty_coulombPotential hψ)
        (hcs.2.2.1 a) (hT a) (htend a))
      (hasVanishingL1L2Split_nuclearPotential_mul_sub Z ξ (hcs.2.2.1 a) (hT a) (htend a)))
    (hasVanishingL1L2Split_const_mul 2
      (hasVanishingL1L2Split_finset_sum Finset.univ fun c _ ↦
        hasVanishingL1L2Split_add
          (hasVanishingL1L2Split_approxExchange_sub_mul hψ hT htend a c c)
          (hasVanishingL1L2Split_top_mul_sub (memLp_infty_exchangeKernel hψ a c)
            (hcs.2.2.1 c) (hT c) (htend c))))

private lemma hasVanishingL1L2Split_approxForceWithQ_sub_exactForce {n : ℕ} (Z : Fin n → ℝ)
    (ξ : Fin n → Euclid3) {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ)
    {T : Fin n → ℕ → Euclid3 → ℂ}
    (hT : ∀ c : Fin n, ∀ ν : ℕ, MemLp (T c ν) 2 volume)
    (htend : ∀ c : Fin n, Tendsto (fun ν ↦ eLpNorm (ψ c - T c ν) 2 volume) atTop (𝓝 0))
    (a : Fin n) :
    HasVanishingL1L2Split (fun ν y ↦ approxForceWithQ Z ξ T a ν y - exactForce Z ξ ψ a y) := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have heq : (fun ν y ↦ approxForceWithQ Z ξ T a ν y - exactForce Z ξ ψ a y) =
      fun ν y ↦ ((4 * ∑ c : Fin n,
            (approxExchangeKernel T c c ν y - exchangeKernel ψ c c y) * T a ν y +
          coulombPotential ψ y * (T a ν y - ψ a y)) -
          (nuclearPotential Z ξ y : ℂ) * (T a ν y - ψ a y)) -
        2 * ∑ c : Fin n, ((approxExchangeKernel T a c ν y - exchangeKernel ψ a c y) * T c ν y +
          exchangeKernel ψ a c y * (T c ν y - ψ c y)) := by
    ext ν y; dsimp only [approxForceWithQ, exactForce]
    rw [approxCoulombPotential_def, coulombPotential_def]
    have hsum_q : ∑ c : Fin n,
          (approxExchangeKernel T c c ν y - exchangeKernel ψ c c y) * T a ν y =
        (∑ c : Fin n, approxExchangeKernel T c c ν y) * T a ν y -
          (∑ c : Fin n, exchangeKernel ψ c c y) * T a ν y := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    have hsum_ex : ∑ c : Fin n,
          ((approxExchangeKernel T a c ν y - exchangeKernel ψ a c y) * T c ν y +
            exchangeKernel ψ a c y * (T c ν y - ψ c y)) =
        ∑ c : Fin n, approxExchangeKernel T a c ν y * T c ν y -
          ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hsum_q, hsum_ex]; ring
  rw [heq]
  refine hasVanishingL1L2Split_sub
    (hasVanishingL1L2Split_sub
      (hasVanishingL1L2Split_add
        (hasVanishingL1L2Split_const_mul 4
          (hasVanishingL1L2Split_finset_sum Finset.univ fun c _ ↦
            hasVanishingL1L2Split_approxExchange_sub_mul hψ hT htend c c a))
        (hasVanishingL1L2Split_top_mul_sub (memLp_infty_coulombPotential hψ)
          (hcs.2.2.1 a) (hT a) (htend a)))
      (hasVanishingL1L2Split_nuclearPotential_mul_sub Z ξ (hcs.2.2.1 a) (hT a) (htend a)))
    (hasVanishingL1L2Split_const_mul 2
      (hasVanishingL1L2Split_finset_sum Finset.univ fun c _ ↦
        hasVanishingL1L2Split_add
          (hasVanishingL1L2Split_approxExchange_sub_mul hψ hT htend a c c)
          (hasVanishingL1L2Split_top_mul_sub (memLp_infty_exchangeKernel hψ a c)
            (hcs.2.2.1 c) (hT c) (htend c))))

private lemma conv_force_diff_tendsto {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ)
    {w : Euclid3 → ℂ} (hw1 : MemLp w 1 volume) (hw2 : MemLp w 2 volume)
    (hw_top : MemLp w ∞ volume) (a : Fin n)
    {G : ℕ → Euclid3 → ℂ}
    (hG_split : HasVanishingL1L2Split (fun ν y ↦ G ν y - exactForce Z ξ ψ a y)) :
    (∀ ν, MemLp ((G ν ⋆ℂ w) - (exactForce Z ξ ψ a ⋆ℂ w)) 2 volume) ∧
      Tendsto (fun ν ↦ (eLpNorm ((G ν ⋆ℂ w) - (exactForce Z ξ ψ a ⋆ℂ w)) 2 volume).toReal)
        atTop (𝓝 0) ∧
      (∀ x, Tendsto (fun ν ↦ (G ν ⋆ℂ w) x - (exactForce Z ξ ψ a ⋆ℂ w) x) atTop (𝓝 0)) := by
  have hex_mem := memLp_two_exactForce Z ξ hψ a
  have hdiff := hasVanishingL1L2Split_conv_tendsto hG_split hw1 hw2 hw_top
  have hpt : ∀ ν x, ((G ν ⋆ℂ w) - (exactForce Z ξ ψ a ⋆ℂ w)) x =
      ((fun y ↦ G ν y - exactForce Z ξ ψ a y) ⋆ℂ w) x := by
    intro ν x
    have hi_ex := integrable_mul_sub_of_memLp_two' hex_mem hw2 x
    have hi_diff := hdiff.1 ν x
    have hi_G : Integrable (fun s : Euclid3 ↦ G ν (x - s) * w s) volume := by
      refine (hi_diff.add hi_ex).congr (.of_forall fun s ↦ ?_)
      dsimp only [Pi.add_apply]; ring
    rw [Pi.sub_apply, MeasureTheory.convolution_eq_swap, MeasureTheory.convolution_eq_swap,
      MeasureTheory.convolution_eq_swap]
    simp only [ContinuousLinearMap.mul_apply']
    rw [← integral_sub hi_G hi_ex]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    ring
  have hfn : ∀ ν, ((G ν ⋆ℂ w) - (exactForce Z ξ ψ a ⋆ℂ w)) =
      ((fun y ↦ G ν y - exactForce Z ξ ψ a y) ⋆ℂ w) := fun ν ↦ funext (hpt ν)
  refine ⟨fun ν ↦ ?_, ?_, fun x ↦ ?_⟩
  · rw [hfn ν]; exact hdiff.2.1 ν
  · simpa [hfn] using hdiff.2.2.1
  · have hpt_x : (fun ν ↦ (G ν ⋆ℂ w) x - (exactForce Z ξ ψ a ⋆ℂ w) x) =
        fun ν ↦ ((fun y ↦ G ν y - exactForce Z ξ ψ a y) ⋆ℂ w) x :=
      funext fun ν ↦ hpt ν x
    rw [hpt_x]; exact hdiff.2.2.2 x

private lemma conv_laplacian_sub_memLp_two_tendsto {ψ : Euclid3 → ℂ} {T : ℕ → Euclid3 → ℂ}
    {w : Euclid3 → ℂ} (hψ : MemLp ψ 2 volume) (hT : ∀ ν, MemLp (T ν) 2 volume)
    (hw2_1 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 1 volume)
    (hw2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 2 volume)
    (htend : Tendsto (fun ν ↦ eLpNorm (ψ - T ν) 2 volume) atTop (𝓝 0)) :
    (∀ ν, MemLp ((T ν ⋆ℂ coordLaplacian w) - (ψ ⋆ℂ coordLaplacian w)) 2 volume) ∧
      Tendsto (fun ν ↦
        (eLpNorm ((T ν ⋆ℂ coordLaplacian w) - (ψ ⋆ℂ coordLaplacian w)) 2 volume).toReal)
        atTop (𝓝 0) := by
  have hwL1 : MemLp (coordLaplacian w) 1 volume := memLp_coordLaplacian hw2_1
  have hwL2 : MemLp (coordLaplacian w) 2 volume := memLp_coordLaplacian hw2_2
  have hpt : ∀ ν x, ((T ν ⋆ℂ coordLaplacian w) - (ψ ⋆ℂ coordLaplacian w)) x =
      ((T ν - ψ) ⋆ℂ coordLaplacian w) x := by
    intro ν x
    have h1 := integrable_mul_sub_of_memLp_two' (hT ν) hwL2 x
    have h2 := integrable_mul_sub_of_memLp_two' hψ hwL2 x
    rw [Pi.sub_apply, MeasureTheory.convolution_eq_swap, MeasureTheory.convolution_eq_swap,
      MeasureTheory.convolution_eq_swap]
    simp only [ContinuousLinearMap.mul_apply']
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only [Pi.sub_apply]; ring
  have hfn : ∀ ν, ((T ν ⋆ℂ coordLaplacian w) - (ψ ⋆ℂ coordLaplacian w)) =
      ((T ν - ψ) ⋆ℂ coordLaplacian w) := fun ν ↦ funext (hpt ν)
  have hle : ∀ ν, eLpNorm ((T ν - ψ) ⋆ℂ coordLaplacian w) 2 volume ≤
      eLpNorm (ψ - T ν) 2 volume * eLpNorm (coordLaplacian w) 1 volume := by
    intro ν
    have h := (memLp_two_conv_of_memLp_two_one ((hT ν).sub hψ) hwL1).2
    rwa [eLpNorm_sub_comm (T ν) ψ] at h
  refine ⟨fun ν ↦ ?_, ?_⟩
  · rw [hfn ν]
    exact (hle ν).trans_lt (ENNReal.mul_lt_top (hψ.sub (hT ν)).eLpNorm_lt_top hwL1.eLpNorm_lt_top)
  · have hle_real : ∀ ν,
        (eLpNorm ((T ν ⋆ℂ coordLaplacian w) - (ψ ⋆ℂ coordLaplacian w)) 2 volume).toReal ≤
          (eLpNorm (ψ - T ν) 2 volume).toReal * (eLpNorm (coordLaplacian w) 1 volume).toReal := by
      intro ν
      rw [hfn ν]
      have hne : eLpNorm (ψ - T ν) 2 volume * eLpNorm (coordLaplacian w) 1 volume ≠ ⊤ :=
        (ENNReal.mul_lt_top (hψ.sub (hT ν)).eLpNorm_lt_top hwL1.eLpNorm_lt_top).ne
      exact (ENNReal.toReal_mono hne (hle ν)).trans_eq ENNReal.toReal_mul
    have hlim := (tendsto_toReal_eLpNorm_of_tendsto htend).mul_const
      (eLpNorm (coordLaplacian w) 1 volume).toReal
    rw [zero_mul] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ ENNReal.toReal_nonneg) hle_real

private lemma conv_l2_denom_tendsto {ψ : Euclid3 → ℂ} {T : ℕ → Euclid3 → ℂ}
    {w : Euclid3 → ℂ} (hψ : MemLp ψ 2 volume) (hT : ∀ ν, MemLp (T ν) 2 volume)
    (hw1 : MemLp w 1 volume) (hw2 : MemLp w 2 volume)
    (htend : Tendsto (fun ν ↦ eLpNorm (ψ - T ν) 2 volume) atTop (𝓝 0)) :
    MemLp (ψ ⋆ℂ w) 2 volume ∧
      (∀ ν, MemLp (T ν ⋆ℂ w) 2 volume) ∧
      Tendsto (fun ν ↦ (eLpNorm (T ν ⋆ℂ w) 2 volume).toReal) atTop
        (𝓝 (eLpNorm (ψ ⋆ℂ w) 2 volume).toReal) := by
  have hψw := (memLp_two_conv_of_memLp_two_one hψ hw1).1
  have hTw : ∀ ν, MemLp (T ν ⋆ℂ w) 2 volume := fun ν ↦
    (memLp_two_conv_of_memLp_two_one (hT ν) hw1).1
  have hsub_fn : ∀ ν, ((T ν ⋆ℂ w) - (ψ ⋆ℂ w)) = ((T ν - ψ) ⋆ℂ w) := fun ν ↦ by
    ext x
    have hi1 := integrable_mul_sub_of_memLp_two' (hT ν) hw2 x
    have hi2 := integrable_mul_sub_of_memLp_two' hψ hw2 x
    rw [Pi.sub_apply, MeasureTheory.convolution_eq_swap, MeasureTheory.convolution_eq_swap,
      MeasureTheory.convolution_eq_swap]
    simp only [ContinuousLinearMap.mul_apply']
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only [Pi.sub_apply]; ring
  have hdiff_tend :
      Tendsto (fun ν ↦ (eLpNorm ((T ν ⋆ℂ w) - (ψ ⋆ℂ w)) 2 volume).toReal) atTop (𝓝 0) := by
    have hle_real : ∀ ν, (eLpNorm ((T ν ⋆ℂ w) - (ψ ⋆ℂ w)) 2 volume).toReal ≤
        (eLpNorm (ψ - T ν) 2 volume).toReal * (eLpNorm w 1 volume).toReal := fun ν ↦ by
      rw [hsub_fn ν]
      have h0 := (memLp_two_conv_of_memLp_two_one ((hT ν).sub hψ) hw1).2
      rw [eLpNorm_sub_comm (T ν) ψ] at h0
      have hne : eLpNorm (ψ - T ν) 2 volume * eLpNorm w 1 volume ≠ ⊤ :=
        (ENNReal.mul_lt_top (hψ.sub (hT ν)).eLpNorm_lt_top hw1.eLpNorm_lt_top).ne
      exact (ENNReal.toReal_mono hne h0).trans_eq ENNReal.toReal_mul
    have hlim := (tendsto_toReal_eLpNorm_of_tendsto htend).mul_const (eLpNorm w 1 volume).toReal
    rw [zero_mul] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ ENNReal.toReal_nonneg) hle_real
  refine ⟨hψw, hTw, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_tend
    (fun _ ↦ norm_nonneg _) fun ν ↦ by
      simpa [Real.norm_eq_abs] using
        abs_eLpNorm_toReal_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hTw ν) hψw

private lemma thm4a_aux {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ} (hψ : IsClosedShellOrbitals ψ)
    {w : Euclid3 → ℂ} (hw1 : MemLp w 1 volume) (hw2 : MemLp w 2 volume)
    (hw_top : MemLp w ∞ volume)
    (hw2_1 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 1 volume)
    (hw2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 2 volume)
    {T : Fin n → ℕ → Euclid3 → ℂ} (a : Fin n)
    (heq10 : ∀ x : Euclid3,
      2 * (ε a : ℂ) * (ψ a ⋆ℂ w) x =
        (exactForce Z ξ ψ a ⋆ℂ w) x - (ψ a ⋆ℂ coordLaplacian w) x)
    (hT : ∀ c : Fin n, ∀ ν : ℕ, MemLp (T c ν) 2 volume)
    (htend : ∀ c : Fin n, Tendsto (fun ν ↦ eLpNorm (ψ c - T c ν) 2 volume) atTop (𝓝 0))
    (hne : eLpNorm (ψ a ⋆ℂ w) 2 volume ≠ 0)
    {G : ℕ → Euclid3 → ℂ}
    (hG_split : HasVanishingL1L2Split (fun ν y ↦ G ν y - exactForce Z ξ ψ a y)) :
    Tendsto (fun ν ↦
      (eLpNorm ((G ν ⋆ℂ w) - (T a ν ⋆ℂ coordLaplacian w)) 2 volume).toReal /
        (eLpNorm (T a ν ⋆ℂ w) 2 volume).toReal) atTop (𝓝 |2 * ε a|) := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have hforce := conv_force_diff_tendsto Z ξ hψ hw1 hw2 hw_top a hG_split
  have hlap := conv_laplacian_sub_memLp_two_tendsto (hcs.2.2.1 a) (hT a) hw2_1 hw2_2 (htend a)
  have hdenom := conv_l2_denom_tendsto (hcs.2.2.1 a) (hT a) hw1 hw2 (htend a)
  let E₀ : Euclid3 → ℂ := (exactForce Z ξ ψ a ⋆ℂ w) - (ψ a ⋆ℂ coordLaplacian w)
  have hE₀_mem : MemLp E₀ 2 volume :=
    (memLp_two_conv_of_memLp_two_one (memLp_two_exactForce Z ξ hψ a) hw1).1.sub
      (memLp_two_conv_of_memLp_two_one (hcs.2.2.1 a) (memLp_coordLaplacian hw2_1)).1
  have hnum_mem : ∀ ν, MemLp ((G ν ⋆ℂ w) - (T a ν ⋆ℂ coordLaplacian w)) 2 volume := fun ν ↦ by
    have heq : ((G ν ⋆ℂ w) - (T a ν ⋆ℂ coordLaplacian w)) =
        E₀ + (((G ν ⋆ℂ w) - (exactForce Z ξ ψ a ⋆ℂ w)) -
          ((T a ν ⋆ℂ coordLaplacian w) - (ψ a ⋆ℂ coordLaplacian w))) := by
      ext x; simp only [E₀, Pi.add_apply, Pi.sub_apply]; ring
    rw [heq]; exact hE₀_mem.add ((hforce.1 ν).sub (hlap.1 ν))
  have hdiff_tend : Tendsto (fun ν ↦
      (eLpNorm (((G ν ⋆ℂ w) - (T a ν ⋆ℂ coordLaplacian w)) - E₀) 2 volume).toReal)
      atTop (𝓝 0) := by
    have heq : ∀ ν, (((G ν ⋆ℂ w) - (T a ν ⋆ℂ coordLaplacian w)) - E₀) =
        ((G ν ⋆ℂ w) - (exactForce Z ξ ψ a ⋆ℂ w)) -
          ((T a ν ⋆ℂ coordLaplacian w) - (ψ a ⋆ℂ coordLaplacian w)) := fun ν ↦ by
      ext x; simp only [E₀, Pi.sub_apply]; ring
    have hle : ∀ ν, (eLpNorm (((G ν ⋆ℂ w) - (T a ν ⋆ℂ coordLaplacian w)) - E₀) 2 volume).toReal ≤
        (eLpNorm ((G ν ⋆ℂ w) - (exactForce Z ξ ψ a ⋆ℂ w)) 2 volume).toReal +
          (eLpNorm ((T a ν ⋆ℂ coordLaplacian w) -
            (ψ a ⋆ℂ coordLaplacian w)) 2 volume).toReal := by
      intro ν
      rw [heq ν]
      have h0 := eLpNorm_toReal_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hforce.1 ν) (hlap.1 ν).neg
      rwa [eLpNorm_neg, ← sub_eq_add_neg] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hforce.2.1.add hlap.2) (fun _ ↦ ENNReal.toReal_nonneg) hle
  have hnum_tend : Tendsto (fun ν ↦
      (eLpNorm ((G ν ⋆ℂ w) - (T a ν ⋆ℂ coordLaplacian w)) 2 volume).toReal)
      atTop (𝓝 (eLpNorm E₀ 2 volume).toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_tend
      (fun _ ↦ norm_nonneg _) fun ν ↦ by
        simpa [Real.norm_eq_abs] using
          abs_eLpNorm_toReal_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hnum_mem ν) hE₀_mem
  have hE₀_eq : (eLpNorm E₀ 2 volume).toReal =
      |2 * ε a| * (eLpNorm (ψ a ⋆ℂ w) 2 volume).toReal := by
    have hfn : E₀ = (2 * (ε a : ℂ)) • (ψ a ⋆ℂ w) := funext fun x ↦ (heq10 x).symm
    rw [hfn, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]
    congr 1
    rw [show (2 : ℂ) * (ε a : ℂ) = ((2 * ε a : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  have hD₀_ne : (eLpNorm (ψ a ⋆ℂ w) 2 volume).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨hne, hdenom.1.eLpNorm_ne_top⟩
  rw [hE₀_eq] at hnum_tend
  simpa only [Pi.div_def, mul_div_cancel_right₀ _ hD₀_ne] using hnum_tend.div hdenom.2.2 hD₀_ne

end ConvergenceHelpers

section Theorem4

/-- **Theorem 4(b) pointwise uniform bound** (`\eqref{eq12}`):
`‖(ψ_a ⋆ℂ w - T_{a, ν} ⋆ℂ w)(x)‖ ≤ ‖ψ_a - T_{a, ν}‖₂ ‖w‖₂`. -/
theorem thm4b {n : ℕ} {ψ : Fin n → Euclid3 → ℂ} {T : Fin n → ℕ → Euclid3 → ℂ}
    {w : Euclid3 → ℂ} {a : Fin n} {ν : ℕ}
    (hψ : MemLp (ψ a) 2 volume) (hT : MemLp (T a ν) 2 volume) (hw2 : MemLp w 2 volume)
    (x : Euclid3) :
    ‖((ψ a ⋆ℂ w) - (T a ν ⋆ℂ w)) x‖ ≤
      (eLpNorm (ψ a - T a ν) 2 volume).toReal * (eLpNorm w 2 volume).toReal := by
  have hpt : ((ψ a ⋆ℂ w) - (T a ν ⋆ℂ w)) x = ((ψ a - T a ν) ⋆ℂ w) x := by
    have h1 := integrable_mul_sub_of_memLp_two' hψ hw2 x
    have h2 := integrable_mul_sub_of_memLp_two' hT hw2 x
    rw [Pi.sub_apply, MeasureTheory.convolution_eq_swap, MeasureTheory.convolution_eq_swap,
      MeasureTheory.convolution_eq_swap]
    simp only [ContinuousLinearMap.mul_apply']
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only [Pi.sub_apply]; ring
  rw [hpt]
  have h0 := MeasureTheory.norm_convolution_le_mul_eLpNorm (ContinuousLinearMap.mul ℝ ℂ)
    (hψ.sub hT) hw2 x
  have hL : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℂ
  calc ‖((ψ a - T a ν) ⋆ℂ w) x‖
      ≤ ‖ContinuousLinearMap.mul ℝ ℂ‖ * (eLpNorm (ψ a - T a ν) 2 volume).toReal *
          (eLpNorm w 2 volume).toReal := h0
    _ ≤ 1 * (eLpNorm (ψ a - T a ν) 2 volume).toReal * (eLpNorm w 2 volume).toReal := by gcongr
    _ = (eLpNorm (ψ a - T a ν) 2 volume).toReal * (eLpNorm w 2 volume).toReal := by rw [one_mul]

/-- **Theorem 4(b) uniform convergence**: if `T_{a, ν} → ψ_a` in `L²(ℝ³)` and `w ∈ L²(ℝ³)`,
then `T_{a, ν} ⋆ℂ w → ψ_a ⋆ℂ w` uniformly on `ℝ³`. -/
theorem thm4b_tendstoUniformly {n : ℕ} {ψ : Fin n → Euclid3 → ℂ} {T : Fin n → ℕ → Euclid3 → ℂ}
    {w : Euclid3 → ℂ} {a : Fin n} (hψ : MemLp (ψ a) 2 volume)
    (hT : ∀ ν : ℕ, MemLp (T a ν) 2 volume) (hw2 : MemLp w 2 volume)
    (htend : Tendsto (fun ν : ℕ ↦ eLpNorm (ψ a - T a ν) 2 volume) atTop (𝓝 0)) :
    TendstoUniformly (fun ν ↦ (T a ν ⋆ℂ w)) (ψ a ⋆ℂ w) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  have hlim : Tendsto (fun ν : ℕ ↦
      (eLpNorm (ψ a - T a ν) 2 volume).toReal * (eLpNorm w 2 volume).toReal) atTop (𝓝 0) := by
    simpa using (tendsto_toReal_eLpNorm_of_tendsto htend).mul_const (eLpNorm w 2 volume).toReal
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with ν hν x
  rw [dist_eq_norm]
  exact (thm4b hψ (hT ν) hw2 x).trans_lt hν

/-- **Theorem 4(a)** (`\eqref{eq11}`): under `\eqref{eq10}`, `w ∈ L¹ ∩ L² ∩ L^∞`,
`∂_j² w ∈ L¹ ∩ L²`, `T_{c, ν} → ψ_c` in `L²`, and `‖ψ_a ⋆ℂ w‖₂ ≠ 0`, the `L²`-norm ratio
`approxEigenvalueL2` converges to `|2 * ε_a|`. -/
theorem thm4a {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ} (hψ : IsClosedShellOrbitals ψ)
    {w : Euclid3 → ℂ} (hw1 : MemLp w 1 volume) (hw2 : MemLp w 2 volume)
    (hw_top : MemLp w ∞ volume)
    (hw2_1 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 1 volume)
    (hw2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 2 volume)
    {T : Fin n → ℕ → Euclid3 → ℂ} (a : Fin n)
    (heq10 : ∀ x : Euclid3,
      2 * (ε a : ℂ) * (ψ a ⋆ℂ w) x =
        ((fun y ↦ (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y -
          2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y) ⋆ℂ w) x -
          (ψ a ⋆ℂ coordLaplacian w) x)
    (hT : ∀ c : Fin n, ∀ ν : ℕ, MemLp (T c ν) 2 volume)
    (htend : ∀ c : Fin n, Tendsto (fun ν ↦ eLpNorm (ψ c - T c ν) 2 volume) atTop (𝓝 0))
    (hne : eLpNorm (ψ a ⋆ℂ w) 2 volume ≠ 0) :
    Tendsto (approxEigenvalueL2 Z ξ ψ w T a) atTop (𝓝 |2 * ε a|) := by
  have heq_fn : approxEigenvalueL2 Z ξ ψ w T a = fun ν ↦
      (eLpNorm ((approxForce Z ξ ψ T a ν ⋆ℂ w) - (T a ν ⋆ℂ coordLaplacian w)) 2 volume).toReal /
        (eLpNorm (T a ν ⋆ℂ w) 2 volume).toReal := by
    ext ν; exact approxEigenvalueL2_def Z ξ ψ w T a ν
  rw [heq_fn]
  exact thm4a_aux hψ hw1 hw2 hw_top hw2_1 hw2_2 a heq10 hT htend hne
    (hasVanishingL1L2Split_approxForce_sub_exactForce Z ξ hψ hT htend a)

/-- **Theorem 4(a) with approximate Coulomb potential `q_ν`**: variant of `thm4a` replacing
`coulombPotential ψ` by `approxCoulombPotential T ν`. -/
theorem thm4a_with_qApprox {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ} (hψ : IsClosedShellOrbitals ψ)
    {w : Euclid3 → ℂ} (hw1 : MemLp w 1 volume) (hw2 : MemLp w 2 volume)
    (hw_top : MemLp w ∞ volume)
    (hw2_1 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 1 volume)
    (hw2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 2 volume)
    {T : Fin n → ℕ → Euclid3 → ℂ} (a : Fin n)
    (heq10 : ∀ x : Euclid3,
      2 * (ε a : ℂ) * (ψ a ⋆ℂ w) x =
        ((fun y ↦ (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y -
          2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y) ⋆ℂ w) x -
          (ψ a ⋆ℂ coordLaplacian w) x)
    (hT : ∀ c : Fin n, ∀ ν : ℕ, MemLp (T c ν) 2 volume)
    (htend : ∀ c : Fin n, Tendsto (fun ν ↦ eLpNorm (ψ c - T c ν) 2 volume) atTop (𝓝 0))
    (hne : eLpNorm (ψ a ⋆ℂ w) 2 volume ≠ 0) :
    Tendsto (approxEigenvalueL2WithQ Z ξ w T a) atTop (𝓝 |2 * ε a|) := by
  have heq_fn : approxEigenvalueL2WithQ Z ξ w T a = fun ν ↦
      (eLpNorm ((approxForceWithQ Z ξ T a ν ⋆ℂ w) -
          (T a ν ⋆ℂ coordLaplacian w)) 2 volume).toReal /
        (eLpNorm (T a ν ⋆ℂ w) 2 volume).toReal := by
    ext ν; exact approxEigenvalueL2WithQ_def Z ξ w T a ν
  rw [heq_fn]
  exact thm4a_aux hψ hw1 hw2 hw_top hw2_1 hw2_2 a heq10 hT htend hne
    (hasVanishingL1L2Split_approxForceWithQ_sub_exactForce Z ξ hψ hT htend a)

/-- **Theorem 4(c)** (`\eqref{eq13}`): if `(ψ_a ⋆ℂ w)(x₀) ≠ 0`, then for `ν` sufficiently large
`(T_{a, ν} ⋆ℂ w)(x₀) ≠ 0` and `approxEigenvalueAt Z ξ w T a x₀ ν → 2 * ε_a`. -/
theorem thm4c {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ} (hψ : IsClosedShellOrbitals ψ)
    {w : Euclid3 → ℂ} (hw1 : MemLp w 1 volume) (hw2 : MemLp w 2 volume)
    (hw_top : MemLp w ∞ volume) (hw2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 2 volume)
    {T : Fin n → ℕ → Euclid3 → ℂ} (a : Fin n) (x₀ : Euclid3)
    (heq10 : 2 * (ε a : ℂ) * (ψ a ⋆ℂ w) x₀ =
      ((fun y ↦ (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y -
        2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y) ⋆ℂ w) x₀ -
        (ψ a ⋆ℂ coordLaplacian w) x₀)
    (hT : ∀ c : Fin n, ∀ ν : ℕ, MemLp (T c ν) 2 volume)
    (htend : ∀ c : Fin n, Tendsto (fun ν ↦ eLpNorm (ψ c - T c ν) 2 volume) atTop (𝓝 0))
    (hne : (ψ a ⋆ℂ w) x₀ ≠ 0) :
    (∀ᶠ ν in atTop, (T a ν ⋆ℂ w) x₀ ≠ 0) ∧
      Tendsto (approxEigenvalueAt Z ξ w T a x₀) atTop (𝓝 (2 * (ε a : ℂ))) := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have hdenom_tend : Tendsto (fun ν : ℕ ↦ (T a ν ⋆ℂ w) x₀) atTop (𝓝 ((ψ a ⋆ℂ w) x₀)) := by
    have hdiff : Tendsto (fun ν : ℕ ↦ (ψ a ⋆ℂ w) x₀ - (T a ν ⋆ℂ w) x₀) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun ν : ℕ ↦
          (eLpNorm (ψ a - T a ν) 2 volume).toReal * (eLpNorm w 2 volume).toReal) atTop (𝓝 0) := by
        simpa using (tendsto_toReal_eLpNorm_of_tendsto (htend a)).mul_const
          (eLpNorm w 2 volume).toReal
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ ↦ norm_nonneg _) fun ν ↦ thm4b (hcs.2.2.1 a) (hT a ν) hw2 x₀
    simpa using (tendsto_const_nhds (x := (ψ a ⋆ℂ w) x₀)).sub hdiff
  have hne_ev : ∀ᶠ ν in atTop, (T a ν ⋆ℂ w) x₀ ≠ 0 := hdenom_tend.eventually_ne hne
  have hforce := conv_force_diff_tendsto Z ξ hψ hw1 hw2 hw_top a
    (hasVanishingL1L2Split_approxForceWithQ_sub_exactForce Z ξ hψ hT htend a)
  have hforce_tend : Tendsto (fun ν ↦ (approxForceWithQ Z ξ T a ν ⋆ℂ w) x₀)
      atTop (𝓝 ((exactForce Z ξ ψ a ⋆ℂ w) x₀)) := by
    simpa using (hforce.2.2 x₀).add_const ((exactForce Z ξ ψ a ⋆ℂ w) x₀)
  have hlap_tend : Tendsto (fun ν ↦ (T a ν ⋆ℂ coordLaplacian w) x₀)
      atTop (𝓝 ((ψ a ⋆ℂ coordLaplacian w) x₀)) := by
    have hdiff : Tendsto (fun ν ↦
        (ψ a ⋆ℂ coordLaplacian w) x₀ - (T a ν ⋆ℂ coordLaplacian w) x₀) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun ν : ℕ ↦ (eLpNorm (ψ a - T a ν) 2 volume).toReal *
          (eLpNorm (coordLaplacian w) 2 volume).toReal) atTop (𝓝 0) := by
        simpa using (tendsto_toReal_eLpNorm_of_tendsto (htend a)).mul_const
          (eLpNorm (coordLaplacian w) 2 volume).toReal
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ ↦ norm_nonneg _) fun ν ↦
          thm4b (hcs.2.2.1 a) (hT a ν) (memLp_coordLaplacian hw2_2) x₀
    simpa using (tendsto_const_nhds (x := (ψ a ⋆ℂ coordLaplacian w) x₀)).sub hdiff
  have hnum_tend : Tendsto (fun ν ↦
      (approxForceWithQ Z ξ T a ν ⋆ℂ w) x₀ - (T a ν ⋆ℂ coordLaplacian w) x₀)
      atTop (𝓝 (2 * (ε a : ℂ) * (ψ a ⋆ℂ w) x₀)) := by
    rw [heq10]
    exact hforce_tend.sub hlap_tend
  refine ⟨hne_ev, ?_⟩
  have heq_fn : approxEigenvalueAt Z ξ w T a x₀ = fun ν ↦
      ((approxForceWithQ Z ξ T a ν ⋆ℂ w) x₀ - (T a ν ⋆ℂ coordLaplacian w) x₀) /
        (T a ν ⋆ℂ w) x₀ := by
    ext ν; exact approxEigenvalueAt_def Z ξ w T a x₀ ν
  have hdiv : Tendsto (approxEigenvalueAt Z ξ w T a x₀) atTop
      (𝓝 ((2 * (ε a : ℂ) * (ψ a ⋆ℂ w) x₀) / (ψ a ⋆ℂ w) x₀)) := by
    rw [heq_fn]
    simpa only [Pi.div_def] using hnum_tend.div hdenom_tend hne
  rwa [mul_div_cancel_right₀ _ hne] at hdiv

/-- **Theorem 4 from Theorem 3**: under the standing Hartree–Fock hypotheses and `Theorem 3`
conditions on `w` (including `w ∈ L¹ ∩ L² ∩ L^∞` and `∂_j² w ∈ L¹ ∩ L²`), any `L²`-convergent
approximating sequences `T_{c, ν} → ψ_c` satisfy parts (b), (a), and (c) of Theorem 4. -/
theorem thm4_of_thm3 {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ}
    (hψ : IsClosedShellOrbitals ψ) (hhf : IsHartreeFockEq Z ξ ψ ε)
    {G : Set Euclid3} (hG : IsIsolatedPointSet G)
    (hψ_diff : ∀ a : Fin n, ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j (ψ a) x)
    (hψ2_top : ∀ a : Fin n, ∀ j : Fin 3, MemLp (partialDeriv2 j (ψ a)) ∞ volume)
    {w : Euclid3 → ℂ} (hw1 : MemLp w 1 volume) (hw2 : MemLp w 2 volume)
    (hw_top : MemLp w ∞ volume)
    (hw2_1 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 1 volume)
    (hw2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 2 volume)
    (hconv_diff : ∀ a : Fin n, ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j (ψ a ⋆ℂ w) x)
    (heq7 : ∀ a : Fin n, ∀ x ∉ G, coordLaplacian (ψ a ⋆ℂ w) x = (ψ a ⋆ℂ coordLaplacian w) x)
    {T : Fin n → ℕ → Euclid3 → ℂ}
    (hT : ∀ c : Fin n, ∀ ν : ℕ, MemLp (T c ν) 2 volume)
    (htend : ∀ c : Fin n, Tendsto (fun ν ↦ eLpNorm (ψ c - T c ν) 2 volume) atTop (𝓝 0)) :
    (∀ a : Fin n, ∀ ν : ℕ, ∀ x : Euclid3,
      ‖((ψ a ⋆ℂ w) - (T a ν ⋆ℂ w)) x‖ ≤
        (eLpNorm (ψ a - T a ν) 2 volume).toReal * (eLpNorm w 2 volume).toReal) ∧
      (∀ a : Fin n, TendstoUniformly (fun ν ↦ (T a ν ⋆ℂ w)) (ψ a ⋆ℂ w) atTop) ∧
      (∀ a : Fin n, eLpNorm (ψ a ⋆ℂ w) 2 volume ≠ 0 →
        Tendsto (approxEigenvalueL2 Z ξ ψ w T a) atTop (𝓝 |2 * ε a|)) ∧
      (∀ a : Fin n, eLpNorm (ψ a ⋆ℂ w) 2 volume ≠ 0 →
        Tendsto (approxEigenvalueL2WithQ Z ξ w T a) atTop (𝓝 |2 * ε a|)) ∧
      (∀ a : Fin n, ∀ x₀ : Euclid3, (ψ a ⋆ℂ w) x₀ ≠ 0 →
        (∀ᶠ ν in atTop, (T a ν ⋆ℂ w) x₀ ≠ 0) ∧
          Tendsto (approxEigenvalueAt Z ξ w T a x₀) atTop (𝓝 (2 * (ε a : ℂ)))) := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have h3 := (thm3 hψ hhf hG hψ_diff hψ2_top hw1 hw2 hw2_2 hconv_diff heq7).1
  refine ⟨fun a ν x ↦ thm4b (hcs.2.2.1 a) (hT a ν) hw2 x,
    fun a ↦ thm4b_tendstoUniformly (hcs.2.2.1 a) (hT a) hw2 (htend a),
    fun a hne ↦ thm4a hψ hw1 hw2 hw_top hw2_1 hw2_2 a (h3 a) hT htend hne,
    fun a hne ↦ thm4a_with_qApprox hψ hw1 hw2 hw_top hw2_1 hw2_2 a (h3 a) hT htend hne,
    fun a x₀ hne ↦ thm4c hψ hw1 hw2 hw_top hw2_2 a x₀ (h3 a x₀) hT htend hne⟩

/-- **Theorem 4 specialized to `L²`-basis partial sums** (`f.tex:425-432`): for
`T_{a, ν}(x) = ∑_{τ₀ + τ₁ + τ₂ ≤ ν} b_{τ, a} φ_τ(x)` with `φ_τ ∈ L²(ℝ³)` converging to `ψ_a`
in `L²(ℝ³)`, parts (b), (a), and (c) of Theorem 4 hold. -/
theorem thm4_of_partialSums {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ}
    (hψ : IsClosedShellOrbitals ψ) (hhf : IsHartreeFockEq Z ξ ψ ε)
    {G : Set Euclid3} (hG : IsIsolatedPointSet G)
    (hψ_diff : ∀ a : Fin n, ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j (ψ a) x)
    (hψ2_top : ∀ a : Fin n, ∀ j : Fin 3, MemLp (partialDeriv2 j (ψ a)) ∞ volume)
    {w : Euclid3 → ℂ} (hw1 : MemLp w 1 volume) (hw2 : MemLp w 2 volume)
    (hw_top : MemLp w ∞ volume)
    (hw2_1 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 1 volume)
    (hw2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 2 volume)
    (hconv_diff : ∀ a : Fin n, ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j (ψ a ⋆ℂ w) x)
    (heq7 : ∀ a : Fin n, ∀ x ∉ G, coordLaplacian (ψ a ⋆ℂ w) x = (ψ a ⋆ℂ coordLaplacian w) x)
    {φ : (Fin 3 → ℕ) → Euclid3 → ℂ} (hφ : ∀ τ : Fin 3 → ℕ, MemLp (φ τ) 2 volume)
    (b : Fin n → (Fin 3 → ℕ) → ℂ)
    (htend : ∀ c : Fin n, Tendsto (fun ν : ℕ ↦
      eLpNorm (ψ c - fun x ↦ ∑ τ ∈ partialIndexSet ν, b c τ * φ τ x) 2 volume) atTop (𝓝 0)) :
    let T : Fin n → ℕ → Euclid3 → ℂ := fun c ν x ↦ ∑ τ ∈ partialIndexSet ν, b c τ * φ τ x
    (∀ a : Fin n, ∀ ν : ℕ, ∀ x : Euclid3,
      ‖((ψ a ⋆ℂ w) - (T a ν ⋆ℂ w)) x‖ ≤
        (eLpNorm (ψ a - T a ν) 2 volume).toReal * (eLpNorm w 2 volume).toReal) ∧
      (∀ a : Fin n, TendstoUniformly (fun ν ↦ (T a ν ⋆ℂ w)) (ψ a ⋆ℂ w) atTop) ∧
      (∀ a : Fin n, eLpNorm (ψ a ⋆ℂ w) 2 volume ≠ 0 →
        Tendsto (approxEigenvalueL2 Z ξ ψ w T a) atTop (𝓝 |2 * ε a|)) ∧
      (∀ a : Fin n, eLpNorm (ψ a ⋆ℂ w) 2 volume ≠ 0 →
        Tendsto (approxEigenvalueL2WithQ Z ξ w T a) atTop (𝓝 |2 * ε a|)) ∧
      (∀ a : Fin n, ∀ x₀ : Euclid3, (ψ a ⋆ℂ w) x₀ ≠ 0 →
        (∀ᶠ ν in atTop, (T a ν ⋆ℂ w) x₀ ≠ 0) ∧
          Tendsto (approxEigenvalueAt Z ξ w T a x₀) atTop (𝓝 (2 * (ε a : ℂ)))) := by
  let T : Fin n → ℕ → Euclid3 → ℂ := fun c ν x ↦ ∑ τ ∈ partialIndexSet ν, b c τ * φ τ x
  have hT : ∀ c : Fin n, ∀ ν : ℕ, MemLp (T c ν) 2 volume := fun c ν ↦
    memLp_finset_sum_fun' (partialIndexSet ν) fun τ _ ↦ (hφ τ).const_mul (b c τ)
  exact thm4_of_thm3 hψ hhf hG hψ_diff hψ2_top hw1 hw2 hw_top hw2_1 hw2_2 hconv_diff heq7 hT htend

end Theorem4

end Papers.arxiv_2408_07708

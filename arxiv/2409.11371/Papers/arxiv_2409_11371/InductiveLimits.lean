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

public import PaperLib.Analysis.LocallyConvex.Bornological
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.LocallyConvex.Montel
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import PaperLib.Analysis.LocallyConvex.BanachDisk
import PaperLib.Analysis.LocallyConvex.Completion
import PaperLib.Analysis.LocallyConvex.OpenMapping.NonmeagreRange
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import TauCeti.Analysis.LocallyConvex.CompactInductiveLimit
import TauCeti.Analysis.Normed.Operator.Compact.Decomposition
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Inductive Limits, Spectral Theory, and Ergodic Criteria on Locally Convex Spaces

This module formalizes the general functional-analytic, spectral, ergodic, linear-dynamical, and
countable `(LB)`/`(DFS)`-space machinery used in Bonet's study of Cesàro operators on
$VH(\mathbb{D})$ (`arXiv:2409.11371`) under standard Lean axioms.

## Main declarations

- **Locally convex spectral, ergodic, and linear-dynamical theory**:
  `lchsResolventSet`, `lchsSpectrum`, `pointSpectrum`, `pointSpectrum_subset_lchsSpectrum`,
  `IsPowerBounded`, `isPowerBounded_iff_nhds_zero`, `isPowerBounded_iff_bddAbove_opNorm`,
  `cesaroMeanOp`, `IsMeanErgodic`, `IsUniformlyMeanErgodic`,
  `IsMeanErgodic.isCompl_ker_closure_range` (Yosida's theorem),
  `IsPowerBounded.isUniformlyMeanErgodic_of_montelSpace`, `IsHypercyclic`, `IsSupercyclic`,
  `IsHypercyclic.isSupercyclic`, `IsSupercyclic.of_denseRange_comp`, `IsCompactLCHSOp`,
  `isCompactLCHSOp_iff_isCompactOperator`.
- **Countable `(LB)`- and `(DFS)`-spaces**:
  `IsLBSystem`, `IsLBSystem.continuous_linearMap_iff_forall_exists_step` (Grothendieck
  factorization criterion), `IsLBSystem.isVonNBounded_iff_of_compact` (bounded regularity),
  `IsLBSystem.montelSpace_of_compact`, `IsLBSystem.isCompactLCHSOp_iff_forall_range_subset`
  (compactness on `(DFS)`-spaces).

## Source correspondence

- `main.tex` (`arXiv:2409.11371`):
  - Section 2: Lemma `continuityLB` (`IsLBSystem.continuous_linearMap_iff_forall_exists_step`),
    resolvent/spectrum/point spectrum (`lchsResolventSet`, `lchsSpectrum`, `pointSpectrum`),
    Yosida's ergodic decomposition (`IsMeanErgodic.isCompl_ker_closure_range`), power bounded on
    Montel implies uniformly mean ergodic (`IsPowerBounded.isUniformlyMeanErgodic_of_montelSpace`),
    supercyclicity comparison principle (`IsSupercyclic.of_denseRange_comp`).
  - Section 3: Lemma `compact-LB` (`IsLBSystem.isCompactLCHSOp_iff_forall_range_subset`).

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped ComplexOrder Pointwise

namespace Papers.arxiv_2409_11371

/-! ## Locally convex spectral, ergodic, and linear-dynamical theory -/

section LCHSOperatorTheory

section SpectralDefs

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]

/-- The resolvent set $\rho(T; X)$ of a continuous linear operator $T \in \mathcal{L}(X)$ on a
complex locally convex Hausdorff space: all $\lambda \in \mathbb{C}$ such that
$\lambda I - T$ is invertible in $\mathcal{L}(X)$. -/
def lchsResolventSet (T : X →L[ℂ] X) : Set ℂ :=
  resolventSet ℂ T

/-- Definitional unfolding of `lchsResolventSet`. -/
theorem lchsResolventSet_def (T : X →L[ℂ] X) :
    lchsResolventSet T = resolventSet ℂ T := rfl

/-- Membership in `lchsResolventSet T`. -/
@[simp, grind =]
theorem mem_lchsResolventSet_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ lchsResolventSet T ↔ IsUnit (algebraMap ℂ (X →L[ℂ] X) μ - T) :=
  Iff.rfl

/-- Characterization of `lchsResolventSet T` via continuous two-sided inverses in
$\mathcal{L}(X)$. -/
theorem mem_lchsResolventSet_iff_exists_inv {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ lchsResolventSet T ↔
      ∃ R : X →L[ℂ] X,
        (μ • ContinuousLinearMap.id ℂ X - T).comp R = ContinuousLinearMap.id ℂ X ∧
        R.comp (μ • ContinuousLinearMap.id ℂ X - T) = ContinuousLinearMap.id ℂ X := by
  rw [mem_lchsResolventSet_iff]
  constructor
  · rintro ⟨u, hu⟩
    have hu' : (u : X →L[ℂ] X) = μ • ContinuousLinearMap.id ℂ X - T := by rw [hu]; ext x; simp
    exact ⟨(u⁻¹ : (X →L[ℂ] X)ˣ),
      by rw [← ContinuousLinearMap.mul_def, ← hu']; exact Units.mul_inv u,
      by rw [← ContinuousLinearMap.mul_def, ← hu']; exact Units.inv_mul u⟩
  · rintro ⟨R, hR1, hR2⟩
    exact ⟨⟨μ • ContinuousLinearMap.id ℂ X - T, R, hR1, hR2⟩, by ext x; simp⟩

/-- Characterization of `lchsResolventSet T` via continuous linear automorphisms of `X`. -/
theorem mem_lchsResolventSet_iff_exists_equiv {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ lchsResolventSet T ↔
      ∃ e : X ≃L[ℂ] X, (e : X →L[ℂ] X) = μ • ContinuousLinearMap.id ℂ X - T := by
  rw [mem_lchsResolventSet_iff_exists_inv]
  constructor
  · rintro ⟨R, hR1, hR2⟩
    refine ⟨{ toFun := (μ • ContinuousLinearMap.id ℂ X - T)
              map_add' := (μ • ContinuousLinearMap.id ℂ X - T).map_add
              map_smul' := (μ • ContinuousLinearMap.id ℂ X - T).map_smul
              invFun := R
              left_inv := DFunLike.congr_fun hR2
              right_inv := DFunLike.congr_fun hR1
              continuous_toFun := (μ • ContinuousLinearMap.id ℂ X - T).continuous
              continuous_invFun := R.continuous }, by ext x; rfl⟩
  · rintro ⟨e, he⟩
    exact ⟨(e.symm : X →L[ℂ] X), by rw [← he]; ext x; simp, by rw [← he]; ext x; simp⟩

/-- The spectrum $\sigma(T; X) := \mathbb{C} \setminus \rho(T; X)$ of $T \in \mathcal{L}(X)$. -/
def lchsSpectrum (T : X →L[ℂ] X) : Set ℂ := spectrum ℂ T

/-- Definitional unfolding of `lchsSpectrum`. -/
theorem lchsSpectrum_def (T : X →L[ℂ] X) : lchsSpectrum T = spectrum ℂ T := rfl

/-- Characterization of membership in `lchsSpectrum T`. -/
@[simp, grind =]
theorem mem_lchsSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ lchsSpectrum T ↔ μ ∉ lchsResolventSet T := Iff.rfl

/-- `lchsSpectrum T` is the complement of `lchsResolventSet T`. -/
theorem lchsSpectrum_eq_compl (T : X →L[ℂ] X) : lchsSpectrum T = (lchsResolventSet T)ᶜ := rfl

/-- The point spectrum $\sigma_{\mathrm{pt}}(T; X)$ of $T \in \mathcal{L}(X)$: all
$\lambda \in \mathbb{C}$ such that $\lambda I - T$ is not injective. -/
def pointSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ Injective (μ • ContinuousLinearMap.id ℂ X - T)}

/-- Definitional unfolding of `pointSpectrum`. -/
theorem pointSpectrum_def (T : X →L[ℂ] X) :
    pointSpectrum T = {μ : ℂ | ¬ Injective (μ • ContinuousLinearMap.id ℂ X - T)} := rfl

/-- Characterization of membership in `pointSpectrum T`. -/
@[simp, grind =]
theorem mem_pointSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ pointSpectrum T ↔ ¬ Injective (μ • ContinuousLinearMap.id ℂ X - T) := Iff.rfl

/-- Membership in `pointSpectrum T` in terms of nonzero eigenvectors. -/
theorem mem_pointSpectrum_iff_exists_ne_zero {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ pointSpectrum T ↔ ∃ x : X, x ≠ 0 ∧ T x = μ • x := by
  rw [mem_pointSpectrum_iff, injective_iff_map_eq_zero]
  constructor
  · intro h; push Not at h; rcases h with ⟨x, hx, hx0⟩
    exact ⟨x, hx0, (sub_eq_zero.mp (by simpa using hx)).symm⟩
  · rintro ⟨x, hx0, hTx⟩ hall; exact hx0 (hall x (by simp [hTx]))

/-- Membership in `pointSpectrum T` in terms of `Module.End.HasEigenvalue`. -/
theorem mem_pointSpectrum_iff_hasEigenvalue {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ pointSpectrum T ↔ Module.End.HasEigenvalue (T : Module.End ℂ X) μ := by
  rw [mem_pointSpectrum_iff_exists_ne_zero, Module.End.hasEigenvalue_iff]
  constructor
  · rintro ⟨x, hx0, hTx⟩ hbot
    have hx := Module.End.mem_eigenspace_iff.mpr hTx
    rw [hbot] at hx
    exact hx0 hx
  · intro hne; obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨x, hx0, Module.End.mem_eigenspace_iff.mp hx⟩

/-- Every eigenvalue of $T \in \mathcal{L}(X)$ belongs to the spectrum $\sigma(T; X)$. -/
theorem pointSpectrum_subset_lchsSpectrum (T : X →L[ℂ] X) :
    pointSpectrum T ⊆ lchsSpectrum T := by
  intro μ hμ hres
  obtain ⟨e, he⟩ := mem_lchsResolventSet_iff_exists_equiv.mp hres
  rw [mem_pointSpectrum_iff, ← he] at hμ
  exact hμ e.injective

end SpectralDefs

section PowerBoundedAndErgodic

section PowerBoundedDefs

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X]

/-- An operator $T \in \mathcal{L}(X)$ is *power bounded* if its family of iterates
$\{T^n : n \in \mathbb{N}\}$ is an equicontinuous subset of $\mathcal{L}(X)$. -/
def IsPowerBounded (T : X →L[ℂ] X) : Prop :=
  let _ : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  Equicontinuous fun n : ℕ ↦ ⇑(T ^ n)

/-- Definitional unfolding of `IsPowerBounded`. -/
theorem isPowerBounded_def (T : X →L[ℂ] X) :
    IsPowerBounded T =
      (@Equicontinuous ℕ X X _ (IsTopologicalAddGroup.rightUniformSpace X)
        fun n : ℕ ↦ ⇑(T ^ n)) := rfl

/-- Characterization of `IsPowerBounded T`. -/
@[simp, grind =]
theorem isPowerBounded_iff {T : X →L[ℂ] X} :
    IsPowerBounded T ↔
      @Equicontinuous ℕ X X _ (IsTopologicalAddGroup.rightUniformSpace X)
        fun n : ℕ ↦ ⇑(T ^ n) := Iff.rfl

/-- Neighborhood characterization of `IsPowerBounded`: $T$ is power bounded iff for every
$0$-neighborhood $U$ in $X$ there exists a $0$-neighborhood $V$ such that $T^n(V) \subseteq U$
for all $n \in \mathbb{N}$. -/
theorem isPowerBounded_iff_nhds_zero {T : X →L[ℂ] X} :
    IsPowerBounded T ↔ ∀ U ∈ 𝓝 (0 : X), ∃ V ∈ 𝓝 (0 : X), ∀ n : ℕ, (T ^ n) '' V ⊆ U := by
  let uX : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  let _ : UniformSpace X := uX
  have hrX : IsRightUniformAddGroup X := ⟨rfl⟩
  have hunif : uniformity X = Filter.comap (fun p : X × X ↦ p.2 + (-p.1)) (𝓝 0) :=
    IsRightUniformAddGroup.uniformity_eq
  constructor
  · intro h U hU
    have h0 := h 0 {p : X × X | p.2 + (-p.1) ∈ U}
      (hunif.symm ▸ Filter.mem_comap.mpr ⟨U, hU, fun _ hab ↦ hab⟩)
    obtain ⟨V, hV, hsub⟩ := Filter.eventually_iff_exists_mem.mp h0
    exact ⟨V, hV, fun n _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ by
      simpa [map_zero, add_zero] using hsub x hx n⟩
  · intro h x₀ s hs
    rw [hunif, Filter.mem_comap] at hs
    obtain ⟨U, hU, hUS⟩ := hs
    obtain ⟨V, hV, hTV⟩ := h U hU
    have hVx₀ : (fun x : X ↦ x + (-x₀)) ⁻¹' V ∈ 𝓝 x₀ :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (by simpa [add_neg_cancel] using hV)
    refine Filter.mem_of_superset hVx₀ fun x hx n ↦ hUS ?_
    change (T ^ n) x + -((T ^ n) x₀) ∈ U
    rw [← map_neg, ← map_add]
    exact hTV n ⟨x + (-x₀), hx, rfl⟩

end PowerBoundedDefs

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]

/-- Every orbit $\{T^n x : n \in \mathbb{N}\}$ of a power-bounded operator is von Neumann
bounded. -/
theorem IsPowerBounded.isVonNBounded_range_pow {T : X →L[ℂ] X} (hT : IsPowerBounded T) (x : X) :
    IsVonNBounded ℂ (Set.range fun n : ℕ ↦ (T ^ n) x) := by
  intro U hU
  obtain ⟨V, hV, hTV⟩ := isPowerBounded_iff_nhds_zero.mp hT U hU
  obtain ⟨r, _, hr⟩ := ((isVonNBounded_singleton (𝕜 := ℂ) x) hV).exists_pos
  refine Absorbs.of_norm ⟨r, fun c hc _ ⟨n, hn⟩ ↦ ?_⟩
  obtain ⟨v, hv, hcv⟩ := hr c hc (mem_singleton x)
  change c • v = x at hcv
  dsimp only at hn
  exact ⟨(T ^ n) v, hTV n ⟨v, hv, rfl⟩,
    by change c • (T ^ n) v = _; rw [← (T ^ n).map_smul, hcv, hn]⟩

private lemma tendsto_inv_natCast_complex_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) :=
  ((Complex.continuous_ofReal.tendsto 0).comp
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr fun n ↦ by
      simp [Complex.ofReal_inv]

/-- For a power-bounded operator $T \in \mathcal{L}(X)$, $\frac{1}{n} T^n x \to 0$ as
$n \to \infty$ for every $x \in X$. -/
theorem IsPowerBounded.tendsto_pow_div_nat {T : X →L[ℂ] X} (hT : IsPowerBounded T) (x : X) :
    Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹ • (T ^ n : X →L[ℂ] X)) x) atTop (𝓝 0) :=
  (hT.isVonNBounded_range_pow x).smul_tendsto_zero
    (Eventually.of_forall fun n ↦ Set.mem_range_self n) tendsto_inv_natCast_complex_atTop

/-- On a complex normed space, $T$ is power bounded iff $\{\|T^n\| : n \in \mathbb{N}\}$ is
bounded above. -/
theorem isPowerBounded_iff_bddAbove_opNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} :
    IsPowerBounded T ↔ BddAbove (Set.range fun n : ℕ ↦ ‖T ^ n‖) := by
  rw [isPowerBounded_iff_nhds_zero]
  constructor
  · intro h
    obtain ⟨V, hV, hTV⟩ := h (Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
    obtain ⟨δ, hδ_pos, hδV⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨2 * δ⁻¹, fun _ ⟨n, hn⟩ ↦ hn ▸ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hc_pos : 0 < (δ / (2 * ‖x‖) : ℝ) := by positivity
      have hcx : ((δ / (2 * ‖x‖) : ℝ) : ℂ) • x ∈ Metric.ball 0 δ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hc_pos.le]
        calc (δ / (2 * ‖x‖)) * ‖x‖ = δ / 2 := by field_simp [hn_pos.ne']
          _ < δ := half_lt_self hδ_pos
      have hTcx := hTV n ⟨_, hδV hcx, rfl⟩
      rw [Metric.mem_ball, dist_zero_right, (T ^ n).map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le] at hTcx
      calc ‖(T ^ n) x‖ = (2 * ‖x‖ / δ) * ((δ / (2 * ‖x‖)) * ‖(T ^ n) x‖) := by
            field_simp [hn_pos.ne', hδ_pos.ne']
        _ ≤ (2 * ‖x‖ / δ) * 1 := mul_le_mul_of_nonneg_left hTcx.le (by positivity)
        _ = 2 * δ⁻¹ * ‖x‖ := by ring
  · rintro ⟨C, hC⟩ U hU
    obtain ⟨ε, hε_pos, hεU⟩ := Metric.mem_nhds_iff.mp hU
    let M : ℝ := max C 0 + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨Metric.ball 0 (ε / M), Metric.ball_mem_nhds 0 (div_pos hε_pos hM_pos),
      fun n _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hεU ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    have hTn : ‖T ^ n‖ ≤ M := (hC (mem_range_self n)).trans (by linarith [le_max_left C 0])
    calc ‖(T ^ n) x‖ ≤ ‖T ^ n‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_right hTn (norm_nonneg x)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hx hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- The $n$-th Cesàro mean operator $T_{[n]} := \frac{1}{n} \sum_{m=1}^n T^m$ for
$T \in \mathcal{L}(X)$. -/
noncomputable def cesaroMeanOp (T : X →L[ℂ] X) (n : ℕ) : X →L[ℂ] X :=
  (n : ℂ)⁻¹ • ∑ m ∈ Finset.Icc 1 n, T ^ m

/-- Definitional unfolding of `cesaroMeanOp`. -/
theorem cesaroMeanOp_def (T : X →L[ℂ] X) (n : ℕ) :
    cesaroMeanOp T n = (n : ℂ)⁻¹ • ∑ m ∈ Finset.Icc 1 n, T ^ m := rfl

/-- Pointwise evaluation of `cesaroMeanOp`. -/
@[simp, grind =]
theorem cesaroMeanOp_apply (T : X →L[ℂ] X) (n : ℕ) (x : X) :
    cesaroMeanOp T n x = (n : ℂ)⁻¹ • ∑ m ∈ Finset.Icc 1 n, (T ^ m) x := by simp [cesaroMeanOp]

/-- At index $0$, `cesaroMeanOp T 0 = 0`. -/
@[simp]
theorem cesaroMeanOp_zero (T : X →L[ℂ] X) : cesaroMeanOp T 0 = 0 := by simp [cesaroMeanOp]

/-- At index $1$, `cesaroMeanOp T 1 = T`. -/
@[simp]
theorem cesaroMeanOp_one (T : X →L[ℂ] X) : cesaroMeanOp T 1 = T := by simp [cesaroMeanOp]

private lemma finset_Icc_succ (k : ℕ) : Finset.Icc 1 (k + 1) = Finset.Icc 1 k ∪ {k + 1} := by
  ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega

/-- Telescoping identity $\frac{1}{n} T^n = T_{[n]} - \frac{n-1}{n} T_{[n-1]}$ for $1 \le n$. -/
theorem inv_natCast_smul_pow_eq_cesaroMeanOp_sub (T : X →L[ℂ] X) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℂ)⁻¹ • T ^ n =
      cesaroMeanOp T n - (((n - 1 : ℕ) : ℂ) / (n : ℂ)) • cesaroMeanOp T (n - 1) := by
  rcases n with _ | _ | k
  · simp at hn
  · simp [cesaroMeanOp]
  · have hn0 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsplit : ∑ m ∈ Finset.Icc 1 (k + 2), T ^ m =
        ∑ m ∈ Finset.Icc 1 (k + 1), T ^ m + T ^ (k + 2) := by
      rw [finset_Icc_succ, Finset.sum_union (by simp), Finset.sum_singleton]
    rw [cesaroMeanOp, cesaroMeanOp, show k + 2 - 1 = k + 1 from rfl, hsplit, smul_add, smul_smul,
      show (((k + 1 : ℕ) : ℂ) / ((k + 2 : ℕ) : ℂ)) * ((k + 1 : ℕ) : ℂ)⁻¹ =
          ((k + 2 : ℕ) : ℂ)⁻¹ by field_simp [hn0, hk0]]
    abel

omit [ContinuousSMul ℂ X] in
private lemma one_sub_mul_sum_Icc (T : X →L[ℂ] X) (n : ℕ) :
    (1 - T) * ∑ m ∈ Finset.Icc 1 n, T ^ m = T - T ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [finset_Icc_succ, Finset.sum_union (by simp), Finset.sum_singleton, mul_add, ih,
      sub_mul, one_mul, ← pow_succ']
    abel

omit [ContinuousSMul ℂ X] in
private lemma sum_Icc_mul_one_sub (T : X →L[ℂ] X) (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, T ^ m) * (1 - T) = T - T ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [finset_Icc_succ, Finset.sum_union (by simp), Finset.sum_singleton, add_mul, ih,
      mul_sub, mul_one, ← pow_succ]
    abel

/-- Identity $(I - T) \circ T_{[n]} = \frac{1}{n} (T - T^{n+1})$. -/
theorem one_sub_comp_cesaroMeanOp (T : X →L[ℂ] X) (n : ℕ) :
    (ContinuousLinearMap.id ℂ X - T).comp (cesaroMeanOp T n) =
      (n : ℂ)⁻¹ • (T - T ^ (n + 1)) := by
  change (1 - T) * ((n : ℂ)⁻¹ • ∑ m ∈ Finset.Icc 1 n, T ^ m) = _
  rw [mul_smul_comm, one_sub_mul_sum_Icc]

/-- Identity $T_{[n]} \circ (I - T) = \frac{1}{n} (T - T^{n+1})$. -/
theorem cesaroMeanOp_comp_one_sub (T : X →L[ℂ] X) (n : ℕ) :
    (cesaroMeanOp T n).comp (ContinuousLinearMap.id ℂ X - T) =
      (n : ℂ)⁻¹ • (T - T ^ (n + 1)) := by
  change ((n : ℂ)⁻¹ • ∑ m ∈ Finset.Icc 1 n, T ^ m) * (1 - T) = _
  rw [smul_mul_assoc, sum_Icc_mul_one_sub]

/-- For $1 \le n$ and $x \in X$, $x - T_{[n]} x \in \mathrm{Im}(I - T)$. -/
theorem sub_cesaroMeanOp_mem_range_one_sub (T : X →L[ℂ] X) {n : ℕ} (hn : 1 ≤ n) (x : X) :
    x - cesaroMeanOp T n x ∈
      LinearMap.range ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X) := by
  have h1 : ∀ m : ℕ, x - (T ^ m) x ∈
      LinearMap.range ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X) := fun m ↦ by
    refine ⟨∑ j ∈ Finset.range m, (T ^ j) x, ?_⟩
    rw [map_sum]
    change (∑ j ∈ Finset.range m, (1 - T) ((T ^ j) x)) = x - (T ^ m) x
    simp_rw [show ∀ j : ℕ, (1 - T) ((T ^ j) x) = (T ^ j) x - (T ^ (j + 1)) x by
      intro j; simp [pow_succ'], Finset.sum_range_sub' (fun j ↦ (T ^ j) x) m, pow_zero]
    rfl
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ _m ∈ Finset.Icc 1 n, x = (n : ℂ) • x := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_smul_eq_nsmul]
  rw [show x - cesaroMeanOp T n x = (n : ℂ)⁻¹ • ∑ m ∈ Finset.Icc 1 n, (x - (T ^ m) x) by
    rw [cesaroMeanOp_apply, Finset.sum_sub_distrib, hsum, smul_sub, smul_smul,
      inv_mul_cancel₀ hn0, one_smul]]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m _ ↦ h1 m)

/-- An operator $T \in \mathcal{L}(X)$ is *mean ergodic* if the Cesàro means $(T_{[n]})_{n \ge 1}$
converge in $\mathcal{L}_s(X)$ (the strong operator / pointwise convergence topology) to an
operator $P \in \mathcal{L}(X)$. -/
def IsMeanErgodic (T : X →L[ℂ] X) : Prop :=
  ∃ P : X →L[ℂ] X,
    Tendsto (fun n : ℕ ↦
        ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) X X (cesaroMeanOp T n))
      atTop (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) X X P))

/-- Definitional unfolding of `IsMeanErgodic`. -/
theorem isMeanErgodic_def (T : X →L[ℂ] X) :
    IsMeanErgodic T =
      (∃ P : X →L[ℂ] X,
        Tendsto (fun n : ℕ ↦
            ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) X X (cesaroMeanOp T n))
          atTop (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) X X P))) :=
  rfl

/-- Characterization of `IsMeanErgodic T` via pointwise convergence on $X$. -/
@[simp, grind =]
theorem isMeanErgodic_iff_forall_tendsto {T : X →L[ℂ] X} :
    IsMeanErgodic T ↔ ∃ P : X →L[ℂ] X, ∀ x : X, Tendsto (fun n : ℕ ↦ cesaroMeanOp T n x)
      atTop (𝓝 (P x)) := by
  simp_rw [isMeanErgodic_def, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  rfl

/-- An operator $T \in \mathcal{L}(X)$ is *uniformly mean ergodic* if the Cesàro means
$(T_{[n]})_{n \ge 1}$ converge in $\mathcal{L}_b(X)$ (uniform convergence on bounded sets) to an
operator $P \in \mathcal{L}(X)$. -/
def IsUniformlyMeanErgodic (T : X →L[ℂ] X) : Prop :=
  ∃ P : X →L[ℂ] X, Tendsto (cesaroMeanOp T) atTop (𝓝 P)

/-- Definitional unfolding of `IsUniformlyMeanErgodic`. -/
theorem isUniformlyMeanErgodic_def (T : X →L[ℂ] X) :
    IsUniformlyMeanErgodic T = (∃ P : X →L[ℂ] X, Tendsto (cesaroMeanOp T) atTop (𝓝 P)) := rfl

/-- Characterization of `IsUniformlyMeanErgodic T`. -/
@[simp, grind =]
theorem isUniformlyMeanErgodic_iff {T : X →L[ℂ] X} :
    IsUniformlyMeanErgodic T ↔ ∃ P : X →L[ℂ] X, Tendsto (cesaroMeanOp T) atTop (𝓝 P) := Iff.rfl

/-- Every uniformly mean ergodic operator is mean ergodic. -/
theorem IsUniformlyMeanErgodic.isMeanErgodic {T : X →L[ℂ] X} (hT : IsUniformlyMeanErgodic T) :
    IsMeanErgodic T := by
  obtain ⟨P, hP⟩ := hT
  exact ⟨P, ((ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) X X).continuous.tendsto
    P).comp hP⟩

/-- For any mean ergodic operator $T \in \mathcal{L}(X)$, $\frac{1}{n} T^n x \to 0$ pointwise. -/
theorem IsMeanErgodic.tendsto_pow_div_nat {T : X →L[ℂ] X} (hT : IsMeanErgodic T) (x : X) :
    Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹ • (T ^ n : X →L[ℂ] X)) x) atTop (𝓝 0) := by
  obtain ⟨P, hP⟩ := isMeanErgodic_iff_forall_tendsto.mp hT
  have hcoeff : Tendsto (fun n : ℕ ↦ (((n - 1 : ℕ) : ℂ) / (n : ℂ))) atTop (𝓝 (1 : ℂ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℂ) - (n : ℂ)⁻¹) atTop (𝓝 (1 : ℂ)) := by
      simpa using tendsto_const_nhds.sub tendsto_inv_natCast_complex_atTop
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn0]
  have hsub : Tendsto (fun n : ℕ ↦
      cesaroMeanOp T n x - (((n - 1 : ℕ) : ℂ) / (n : ℂ)) • cesaroMeanOp T (n - 1) x)
      atTop (𝓝 0) := by
    simpa [one_smul, sub_self] using
      (hP x).sub (hcoeff.smul ((hP x).comp (tendsto_sub_atTop_nat 1)))
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (DFunLike.congr_fun (inv_natCast_smul_pow_eq_cesaroMeanOp_sub T hn) x).symm

private lemma tendsto_inv_natCast_smul_sub_pow_succ {T : X →L[ℂ] X} {x : X}
    (hpow : Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹ • (T ^ n : X →L[ℂ] X)) x) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹ • (T - T ^ (n + 1))) x) atTop (𝓝 0) := by
  have hT0 : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ • T x) atTop (𝓝 0) := by
    simpa [zero_smul] using tendsto_inv_natCast_complex_atTop.smul (tendsto_const_nhds (x := T x))
  have hcoeff : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ) / (n : ℂ))) atTop (𝓝 (1 : ℂ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℂ) + (n : ℂ)⁻¹) atTop (𝓝 (1 : ℂ)) := by
      simpa using tendsto_const_nhds.add tendsto_inv_natCast_complex_atTop
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_add, Nat.cast_one]; field_simp [hn0]
  have hpow_succ : Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹ • (T ^ (n + 1) : X →L[ℂ] X)) x) atTop (𝓝 0) := by
    have hlim := hcoeff.smul (hpow.comp (tendsto_add_atTop_nat 1))
    rw [smul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change (((n + 1 : ℕ) : ℂ) / (n : ℂ)) • (((n + 1 : ℕ) : ℂ)⁻¹ • (T ^ (n + 1)) x) =
      (n : ℂ)⁻¹ • (T ^ (n + 1)) x
    rw [smul_smul]; congr 1; field_simp [hn0, hn1]
  simpa [sub_zero, ← smul_sub] using hT0.sub hpow_succ

private lemma cesaroMeanOp_apply_of_fixed {T : X →L[ℂ] X} {y : X} (hTy : T y = y) {n : ℕ}
    (hn : 1 ≤ n) : cesaroMeanOp T n y = y := by
  have hTpow : ∀ m : ℕ, (T ^ m) y = y := fun m ↦ by
    induction m with | zero => simp | succ k ih => rw [pow_succ']; exact (congrArg T ih).trans hTy
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cesaroMeanOp_apply, Finset.sum_congr rfl fun m _ ↦ hTpow m, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn0, one_smul]

/-- For a mean ergodic operator on a Hausdorff space, the Cesàro limit $P$ is a projection onto
$\ker(I - T)$ along $\overline{\mathrm{Im}(I - T)}$ commuting with $T$. -/
theorem IsMeanErgodic.exists_idempotent_proj [T2Space X] {T : X →L[ℂ] X} (hT : IsMeanErgodic T) :
    ∃ P : X →L[ℂ] X, IsIdempotentElem P ∧ P * T = P ∧ T * P = P ∧
      LinearMap.range P.toLinearMap =
        LinearMap.ker ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X) ∧
      LinearMap.ker P.toLinearMap =
        (LinearMap.range ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X)
          ).topologicalClosure := by
  have hpow := hT.tendsto_pow_div_nat
  obtain ⟨P, hP⟩ := isMeanErgodic_iff_forall_tendsto.mp hT
  have hcomm_lim (x : X) := tendsto_inv_natCast_smul_sub_pow_succ (hpow x)
  have hAP : (ContinuousLinearMap.id ℂ X - T).comp P = 0 := by
    ext x
    exact tendsto_nhds_unique (((ContinuousLinearMap.id ℂ X - T).continuous.tendsto _).comp (hP x))
      ((hcomm_lim x).congr fun n ↦ (DFunLike.congr_fun (one_sub_comp_cesaroMeanOp T n) x).symm)
  have hPA : P.comp (ContinuousLinearMap.id ℂ X - T) = 0 := by
    ext x
    exact tendsto_nhds_unique (hP ((ContinuousLinearMap.id ℂ X - T) x))
      ((hcomm_lim x).congr fun n ↦ (DFunLike.congr_fun (cesaroMeanOp_comp_one_sub T n) x).symm)
  have hTP : T * P = P := by
    ext x; exact (sub_eq_zero.mp (DFunLike.congr_fun hAP x)).symm
  have hPT : P * T = P := by
    ext x; have hx := DFunLike.congr_fun hPA x
    change P (x - T x) = 0 at hx; rw [P.map_sub, sub_eq_zero] at hx; exact hx.symm
  have hP_fixed : ∀ x ∈ LinearMap.ker ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X),
      P x = x := fun x hx ↦
    tendsto_nhds_unique (hP x) (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (cesaroMeanOp_apply_of_fixed (sub_eq_zero.mp hx).symm hn).symm))
  have hP_idem : IsIdempotentElem P := by ext x; exact hP_fixed (P x) (DFunLike.congr_fun hAP x)
  refine ⟨P, hP_idem, hPT, hTP, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun hAP x
  · intro x hx; exact ⟨x, hP_fixed x hx⟩
  · intro x hx
    have hlim : Tendsto (fun n : ℕ ↦ x - cesaroMeanOp T n x) atTop (𝓝 (x - P x)) :=
      tendsto_const_nhds.sub (hP x)
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    have hx0 : P x = 0 := hx
    simpa [hx0] using isClosed_closure.mem_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact subset_closure (sub_cesaroMeanOp_mem_range_one_sub T hn x))
  · refine Submodule.topologicalClosure_minimal _ (fun _ ⟨y, hy⟩ ↦ ?_) P.isClosed_ker
    rw [← hy]; exact DFunLike.congr_fun hPA y

/-- **Yosida's Ergodic Theorem**: if $T \in \mathcal{L}(X)$ is mean ergodic on a Hausdorff TVS $X$,
then $X = \ker(I - T) \oplus \overline{\mathrm{Im}(I - T)}$. -/
theorem IsMeanErgodic.isCompl_ker_closure_range [T2Space X] {T : X →L[ℂ] X}
    (hT : IsMeanErgodic T) :
    IsCompl
      (LinearMap.ker ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X))
      ((LinearMap.range ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X)
        ).topologicalClosure) := by
  obtain ⟨P, hP_idem, _, _, hrange, hker⟩ := hT.exists_idempotent_proj
  rw [← hrange, ← hker]
  refine ⟨Submodule.disjoint_def.mpr fun x ⟨y, hy⟩ hx ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr
    fun x _ ↦ ?_)⟩
  · have hPPy : P (P y) = P y := by
      rw [← mul_apply_eq_comp P P y]; exact DFunLike.congr_fun hP_idem y
    have hx' : P x = 0 := hx
    rw [← hy] at hx'
    change P (P y) = 0 at hx'
    rw [hPPy] at hx'
    exact hy ▸ hx'
  · have hPPx : P (P x) = P x := by
      rw [← mul_apply_eq_comp P P x]; exact DFunLike.congr_fun hP_idem x
    rw [show x = P x + (x - P x) by abel]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ (by
      change P (x - P x) = 0; rw [P.map_sub, hPPx, sub_self])

private lemma cesaroMeanOp_eq_sum_real [Module ℝ X] [IsScalarTower ℝ ℂ X]
    (T : X →L[ℂ] X) (k : ℕ) (x : X) :
    cesaroMeanOp T (k + 1) x =
      ∑ m ∈ Finset.Icc 1 (k + 1), (((k + 1 : ℕ) : ℝ)⁻¹) • (T ^ m) x := by
  rw [cesaroMeanOp_apply, ← Finset.smul_sum, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  push_cast; rfl

private lemma sum_Icc_inv_eq_one (k : ℕ) :
    ∑ _m ∈ Finset.Icc 1 (k + 1), (((k + 1 : ℕ) : ℝ)⁻¹) = 1 := by
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- On a Montel locally convex Hausdorff space $X$, every power-bounded operator
$T \in \mathcal{L}(X)$ is uniformly mean ergodic. -/
theorem IsPowerBounded.isUniformlyMeanErgodic_of_montelSpace
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [LocallyConvexSpace ℝ X] [T2Space X] [MontelSpace ℂ X]
    {T : X →L[ℂ] X} (hT : IsPowerBounded T) :
    IsUniformlyMeanErgodic T := by
  have : ContinuousSMul ℝ X := IsScalarTower.continuousSMul ℂ
  have : LocallyConvexSpace ℂ X := LocallyConvexSpace.of_real
  have hces_equi : ∀ U ∈ 𝓝 (0 : X), ∃ V ∈ 𝓝 (0 : X), ∀ n : ℕ, (cesaroMeanOp T n) '' V ⊆ U := by
    intro U hU
    obtain ⟨W, ⟨hW_nhds, _, hW_abs⟩, hWU⟩ := (nhds_hasBasis_absConvex_closed ℂ X).mem_iff.mp hU
    obtain ⟨V, hV, hTV⟩ := isPowerBounded_iff_nhds_zero.mp hT W hW_nhds
    refine ⟨V, hV, fun n _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hWU ?_⟩
    rcases n with _ | k
    · simpa using mem_of_mem_nhds hW_nhds
    · rw [cesaroMeanOp_eq_sum_real]
      exact (hW_abs.2.lift ℝ).sum_mem (fun _ _ ↦ by positivity) (sum_Icc_inv_eq_one k)
        fun m _ ↦ hTV m ⟨x, hx, rfl⟩
  have hconv_pt : ∀ x : X, ∃ y : X, Tendsto (fun n : ℕ ↦ cesaroMeanOp T n x) atTop (𝓝 y) := by
    intro x
    let S : Set X := Set.range fun m : ℕ ↦ (T ^ m) x
    have hS_bdd : IsVonNBounded ℂ S := hT.isVonNBounded_range_pow x
    let K : Set X := closedAbsConvexHull ℂ S
    have hK_comp : IsCompact K := MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℂ
      isClosed_closedAbsConvexHull (Bornology.IsVonNBounded.closedAbsConvexHull hS_bdd)
    have hmem_K : ∀ n : ℕ, cesaroMeanOp T n x ∈ K := fun n ↦ by
      rcases n with _ | k
      · rw [cesaroMeanOp_zero, zero_apply]
        exact absConvex_convexClosedHull.1.zero_mem ⟨(T ^ 0) x, subset_closedAbsConvexHull ⟨0, rfl⟩⟩
      · rw [cesaroMeanOp_eq_sum_real]
        exact (absConvex_convexClosedHull.2.lift ℝ).sum_mem (fun _ _ ↦ by positivity)
          (sum_Icc_inv_eq_one k) fun m _ ↦ subset_closedAbsConvexHull ⟨m, rfl⟩
    obtain ⟨y, _, hy_cl⟩ := hK_comp.exists_mapClusterPt
      (f := (atTop : Filter ℕ)) (u := fun n : ℕ ↦ cesaroMeanOp T n x)
      (tendsto_principal.mpr (Eventually.of_forall hmem_K))
    have hy_ker : (ContinuousLinearMap.id ℂ X - T) y = 0 :=
      eq_of_nhds_neBot (ClusterPt.mono
        (hy_cl.continuousAt_comp (ContinuousLinearMap.id ℂ X - T).continuous.continuousAt)
        ((tendsto_inv_natCast_smul_sub_pow_succ (hT.tendsto_pow_div_nat x)).congr
          fun n ↦ (DFunLike.congr_fun (one_sub_comp_cesaroMeanOp T n) x).symm))
    have hsub_cl : x - y ∈
        (LinearMap.range ((ContinuousLinearMap.id ℂ X - T : X →L[ℂ] X) : X →ₗ[ℂ] X)
          ).topologicalClosure := by
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      exact isClosed_closure.mem_of_mapClusterPt
        (hy_cl.continuousAt_comp (continuous_const.sub continuous_id).continuousAt)
        (by filter_upwards [eventually_ge_atTop 1] with n hn
            exact subset_closure (sub_cesaroMeanOp_mem_range_one_sub T hn x))
    have hlim_y : Tendsto (fun n : ℕ ↦ cesaroMeanOp T n y) atTop (𝓝 y) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact (cesaroMeanOp_apply_of_fixed (sub_eq_zero.mp hy_ker).symm hn).symm)
    have hlim_sub : Tendsto (fun n : ℕ ↦ cesaroMeanOp T n (x - y)) atTop (𝓝 0) := by
      rw [tendsto_nhds]
      intro U hU_open h0U
      have hadd : ContinuousAt (fun p : X × X ↦ p.1 + p.2) (0, 0) := continuous_add.continuousAt
      have hpre := hadd.preimage_mem_nhds (by simpa using hU_open.mem_nhds h0U)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
      rcases hpre with ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩
      obtain ⟨V, hV, hTV⟩ := hces_equi U₁ hU₁
      obtain ⟨z, hzV, u, hu⟩ := mem_closure_iff_nhds.mp hsub_cl _
        (((continuous_const (y := x - y)).sub continuous_id).continuousAt.preimage_mem_nhds
          (by simpa [sub_self] using hV))
      have hz_lim : Tendsto (fun n : ℕ ↦ cesaroMeanOp T n z) atTop (𝓝 0) :=
        (tendsto_inv_natCast_smul_sub_pow_succ (hT.tendsto_pow_div_nat u)).congr fun n ↦ by
          rw [← hu]; exact (DFunLike.congr_fun (cesaroMeanOp_comp_one_sub T n) u).symm
      filter_upwards [hz_lim.eventually hU₂] with n hnz
      change cesaroMeanOp T n (x - y) ∈ U
      rw [show cesaroMeanOp T n (x - y) = cesaroMeanOp T n ((x - y) - z) + cesaroMeanOp T n z by
        rw [← ContinuousLinearMap.map_add, sub_add_cancel]]
      exact hU₁₂ (Set.mk_mem_prod (hTV n ⟨(x - y) - z, hzV, rfl⟩) hnz)
    refine ⟨y, ?_⟩
    have hadd := hlim_y.add hlim_sub
    rw [add_zero] at hadd
    exact hadd.congr fun n ↦ by rw [← ContinuousLinearMap.map_add, add_sub_cancel]
  choose Pfun hPfun using hconv_pt
  let Plin : X →ₗ[ℂ] X :=
    { toFun := Pfun
      map_add' := fun x₁ x₂ ↦ tendsto_nhds_unique (hPfun (x₁ + x₂))
        (by simpa [map_add] using (hPfun x₁).add (hPfun x₂))
      map_smul' := fun c x ↦ tendsto_nhds_unique (hPfun (c • x))
        (by simpa [map_smul] using (hPfun x).const_smul c) }
  have hP_cont : Continuous Plin := by
    refine continuous_of_continuousAt_zero Plin ?_
    rw [ContinuousAt, Plin.map_zero]
    intro U hU
    change Plin ⁻¹' U ∈ 𝓝 (0 : X)
    obtain ⟨W, hW_nhds, hW_cl, hWU⟩ := exists_mem_nhds_isClosed_subset hU
    obtain ⟨V, hV, hTV⟩ := hces_equi W hW_nhds
    exact Filter.mem_of_superset hV fun x hx ↦ hWU
      (hW_cl.mem_of_tendsto (hPfun x) (Eventually.of_forall fun n ↦ hTV n ⟨x, hx, rfl⟩))
  let P : X →L[ℂ] X := ⟨Plin, hP_cont⟩
  refine ⟨P, ?_⟩
  rw [← tendsto_sub_nhds_zero_iff, ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff]
  rintro ⟨S, U⟩ ⟨hS, hU⟩
  have hcont3 : ContinuousAt (fun q : X × X × X ↦ q.1 + q.2.1 + q.2.2) (0, 0, 0) :=
    ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
      (continuous_snd.comp continuous_snd)).continuousAt
  have hpre3 := hcont3.preimage_mem_nhds (by simpa using hU)
  rw [nhds_prod_eq, nhds_prod_eq, Filter.mem_prod_iff] at hpre3
  rcases hpre3 with ⟨W₁, hW₁, W₂₃, hW₂₃, hsub1⟩
  rw [Filter.mem_prod_iff] at hW₂₃
  rcases hW₂₃ with ⟨W₂, hW₂, W₃, hW₃, hsub23⟩
  obtain ⟨V₁, hV₁, hTV₁⟩ := hces_equi W₁ hW₁
  have hV₂ : (fun z : X ↦ P (-z)) ⁻¹' W₃ ∈ 𝓝 (0 : X) :=
    (P.continuous.comp continuous_neg).continuousAt.preimage_mem_nhds (by simpa using hW₃)
  let V₀ : Set X := interior (V₁ ∩ (fun z : X ↦ P (-z)) ⁻¹' W₃)
  have hK_comp : IsCompact (closure S) := MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℂ
    isClosed_closure hS.closure
  obtain ⟨t, _, ht_fin, ht_cov⟩ := hK_comp.elim_finite_subcover_image
    (fun x₀ _ ↦ (Homeomorph.addLeft x₀).isOpenMap V₀ isOpen_interior)
    fun x hx ↦ mem_biUnion hx ⟨0, mem_interior_iff_mem_nhds.mpr (inter_mem hV₁ hV₂), add_zero x⟩
  have hev_fin : ∀ᶠ n in atTop, ∀ x₀ ∈ t, cesaroMeanOp T n x₀ - P x₀ ∈ W₂ :=
    ht_fin.eventually_all.mpr fun x₀ _ ↦ by
      have h0 : Tendsto (fun n ↦ cesaroMeanOp T n x₀ - Pfun x₀) atTop (𝓝 0) := by
        simpa using (hPfun x₀).sub (tendsto_const_nhds (x := Pfun x₀))
      exact h0.eventually hW₂
  filter_upwards [hev_fin] with n hn x hxS
  obtain ⟨x₀, hx₀t, y, hyV₀, hy_eq⟩ := Set.mem_iUnion₂.mp (ht_cov (subset_closure hxS))
  have hy_eq' : x₀ + y = x := hy_eq
  have hy_in := interior_subset hyV₀
  rw [← hy_eq', show (cesaroMeanOp T n - P) (x₀ + y) =
      cesaroMeanOp T n y + (cesaroMeanOp T n x₀ - P x₀) + P (-y) by
    simp only [sub_apply, map_add, map_neg]; abel]
  exact hsub1 (Set.mk_mem_prod (hTV₁ n ⟨y, hy_in.1, rfl⟩)
    (hsub23 (Set.mk_mem_prod (hn x₀ hx₀t) hy_in.2)))

end PowerBoundedAndErgodic

section LinearDynamics

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]

/-- An operator $T \in \mathcal{L}(X)$ is *hypercyclic* if there exists $x \in X$ whose orbit
$\{T^n x : n \in \mathbb{N}\}$ is dense in $X$. -/
def IsHypercyclic (T : X →L[ℂ] X) : Prop :=
  ∃ x : X, Dense (Set.range fun n : ℕ ↦ (T ^ n) x)

/-- Definitional unfolding of `IsHypercyclic`. -/
theorem isHypercyclic_def (T : X →L[ℂ] X) :
    IsHypercyclic T = (∃ x : X, Dense (Set.range fun n : ℕ ↦ (T ^ n) x)) := rfl

/-- Characterization of `IsHypercyclic T`. -/
@[simp, grind =]
theorem isHypercyclic_iff {T : X →L[ℂ] X} :
    IsHypercyclic T ↔ ∃ x : X, Dense (Set.range fun n : ℕ ↦ (T ^ n) x) := Iff.rfl

/-- An operator $T \in \mathcal{L}(X)$ is *supercyclic* if there exists $x \in X$ whose projective
orbit $\{c \cdot T^n x : c \in \mathbb{C},\ n \in \mathbb{N}\}$ is dense in $X$. -/
def IsSupercyclic (T : X →L[ℂ] X) : Prop :=
  ∃ z : X, Dense {y : X | ∃ (c : ℂ) (n : ℕ), c • (T ^ n) z = y}

/-- Definitional unfolding of `IsSupercyclic`. -/
theorem isSupercyclic_def (T : X →L[ℂ] X) :
    IsSupercyclic T = (∃ z : X, Dense {y : X | ∃ (c : ℂ) (n : ℕ), c • (T ^ n) z = y}) := rfl

/-- Characterization of `IsSupercyclic T`. -/
@[simp, grind =]
theorem isSupercyclic_iff {T : X →L[ℂ] X} :
    IsSupercyclic T ↔ ∃ z : X, Dense {y : X | ∃ (c : ℂ) (n : ℕ), c • (T ^ n) z = y} := Iff.rfl

/-- Every hypercyclic operator is supercyclic. -/
theorem IsHypercyclic.isSupercyclic {T : X →L[ℂ] X} (hT : IsHypercyclic T) : IsSupercyclic T := by
  obtain ⟨x, hx⟩ := hT
  refine ⟨x, hx.mono ?_⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨1, n, one_smul ℂ _⟩

omit [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] in
private lemma dense_image_of_denseRange {f : X → Y} (hf_cont : Continuous f)
    (hf_dense : DenseRange f) {S : Set X} (hS : Dense S) : Dense (f '' S) := by
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_univ_subset
  calc (Set.univ : Set Y) = closure (Set.range f) := hf_dense.closure_range.symm
    _ = closure (f '' closure S) := by rw [hS.closure_eq, Set.image_univ]
    _ ⊆ closure (closure (f '' S)) := closure_mono (image_closure_subset_closure_image hf_cont)
    _ = closure (f '' S) := closure_closure

private lemma pow_apply_intertwine {T_X : X →L[ℂ] X} {T_Y : Y →L[ℂ] Y} (j : X →L[ℂ] Y)
    (hcomm : T_Y.comp j = j.comp T_X) (z : X) (n : ℕ) : (T_Y ^ n) (j z) = j ((T_X ^ n) z) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change T_Y ((T_Y ^ k) (j z)) = j (T_X ((T_X ^ k) z))
    rw [ih]
    exact DFunLike.congr_fun hcomm ((T_X ^ k) z)

/-- **Hypercyclicity comparison principle**: if $j \colon X \to Y$ is continuous with dense range
and intertwines $T_X$ and $T_Y$ ($T_Y \circ j = j \circ T_X$), then hypercyclicity of $T_X$
implies hypercyclicity of $T_Y$. -/
theorem IsHypercyclic.of_denseRange_comp {T_X : X →L[ℂ] X} {T_Y : Y →L[ℂ] Y} (j : X →L[ℂ] Y)
    (hj_dense : DenseRange j) (hcomm : T_Y.comp j = j.comp T_X) (hT : IsHypercyclic T_X) :
    IsHypercyclic T_Y := by
  obtain ⟨x, hx⟩ := hT
  refine ⟨j x, (dense_image_of_denseRange j.continuous hj_dense hx).mono ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨n, pow_apply_intertwine j hcomm x n⟩

/-- **Supercyclicity comparison principle**: if $j \colon X \to Y$ is continuous with dense range
and intertwines $T_X$ and $T_Y$ ($T_Y \circ j = j \circ T_X$), then supercyclicity of $T_X$
implies supercyclicity of $T_Y$. -/
theorem IsSupercyclic.of_denseRange_comp {T_X : X →L[ℂ] X} {T_Y : Y →L[ℂ] Y} (j : X →L[ℂ] Y)
    (hj_dense : DenseRange j) (hcomm : T_Y.comp j = j.comp T_X) (hT : IsSupercyclic T_X) :
    IsSupercyclic T_Y := by
  obtain ⟨z, hz⟩ := hT
  refine ⟨j z, (dense_image_of_denseRange j.continuous hj_dense hz).mono ?_⟩
  rintro _ ⟨_, ⟨c, n, rfl⟩, rfl⟩
  exact ⟨c, n, by rw [pow_apply_intertwine j hcomm z n, j.map_smul]⟩

/-- Contrapositive supercyclicity comparison: if $T_Y$ is not supercyclic, neither is $T_X$. -/
theorem not_isSupercyclic_of_denseRange_comp {T_X : X →L[ℂ] X} {T_Y : Y →L[ℂ] Y} (j : X →L[ℂ] Y)
    (hj_dense : DenseRange j) (hcomm : T_Y.comp j = j.comp T_X) (hT_Y : ¬ IsSupercyclic T_Y) :
    ¬ IsSupercyclic T_X :=
  fun hT_X ↦ hT_Y (hT_X.of_denseRange_comp j hj_dense hcomm)

end LinearDynamics

section CompactOperatorDef

/-- An operator $T \in \mathcal{L}(X)$ on a locally convex space $X$ is *compact* if there exists a
$0$-neighborhood $U$ in $X$ whose image $T(U)$ is relatively compact in $X$, i.e.,
$\overline{T(U)}$ is compact. -/
def IsCompactLCHSOp {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (T : X →L[ℂ] X) : Prop :=
  ∃ U ∈ 𝓝 (0 : X), IsCompact (closure (T '' U))

/-- Definitional unfolding of `IsCompactLCHSOp`. -/
theorem isCompactLCHSOp_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (T : X →L[ℂ] X) :
    IsCompactLCHSOp T = (∃ U ∈ 𝓝 (0 : X), IsCompact (closure (T '' U))) := rfl

/-- Characterization of `IsCompactLCHSOp`. -/
@[simp, grind =]
theorem isCompactLCHSOp_iff {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {T : X →L[ℂ] X} :
    IsCompactLCHSOp T ↔ ∃ U ∈ 𝓝 (0 : X), IsCompact (closure (T '' U)) := Iff.rfl

/-- On a complex normed space, `IsCompactLCHSOp T` coincides with `IsCompactOperator T`. -/
theorem isCompactLCHSOp_iff_isCompactOperator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} : IsCompactLCHSOp T ↔ IsCompactOperator T := by
  constructor
  · rintro ⟨U, hU, hK⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    exact (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap
      (half_pos hr)).mpr (hK.of_isClosed_subset isClosed_closure
        (closure_mono (Set.image_mono
          ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball))))
  · intro hT
    refine ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds 0 one_pos, ?_⟩
    exact (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap one_pos).mp hT

end CompactOperatorDef

end LCHSOperatorTheory

/-! ## Countable `(LB)`- and `(DFS)`-spaces -/

section InductiveLimits

/-- Auxiliary final locally convex topology on $X$ induced by a sequence of complex linear maps
$\iota_n \colon E_n \to X$ via restriction of scalars to $\mathbb{R}$. -/
@[instance_reducible]
noncomputable def lbFinalTopology (E : ℕ → Type*) [∀ n, AddCommGroup (E n)] [∀ n, Module ℂ (E n)]
    [∀ n, TopologicalSpace (E n)] {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] (ι : ∀ n, E n →ₗ[ℂ] X) : TopologicalSpace X :=
  let _ (n : ℕ) : Module ℝ (E n) := .restrictScalars ℝ ℂ (E n)
  let _ (n : ℕ) : IsScalarTower ℝ ℂ (E n) := .restrictScalars ℝ ℂ (E n)
  TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ

/-- Definitional unfolding of `lbFinalTopology`. -/
theorem lbFinalTopology_def (E : ℕ → Type*) [∀ n, AddCommGroup (E n)] [∀ n, Module ℂ (E n)]
    [∀ n, TopologicalSpace (E n)] {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] (ι : ∀ n, E n →ₗ[ℂ] X) :
    lbFinalTopology E ι =
      let _ (n : ℕ) : Module ℝ (E n) := .restrictScalars ℝ ℂ (E n)
      let _ (n : ℕ) : IsScalarTower ℝ ℂ (E n) := .restrictScalars ℝ ℂ (E n)
      TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ := rfl

private lemma lbFinalTopology_le_of_continuous {E : ℕ → Type*} [∀ n, AddCommGroup (E n)]
    [∀ n, Module ℂ (E n)] [∀ n, TopologicalSpace (E n)] {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (ι : ∀ n, E n →ₗ[ℂ] X) (t : TopologicalSpace X)
    [@IsTopologicalAddGroup X t _] [@ContinuousSMul ℝ X _ _ t]
    [@LocallyConvexSpace ℝ X _ _ _ _ t] (h : ∀ n, @Continuous (E n) X _ t (ι n)) :
    lbFinalTopology E ι ≤ t := by
  let _ (n : ℕ) : Module ℝ (E n) := .restrictScalars ℝ ℂ (E n)
  let _ (n : ℕ) : IsScalarTower ℝ ℂ (E n) := .restrictScalars ℝ ℂ (E n)
  exact (TauCeti.FinalLocallyConvexTopology.le_iff (fun n ↦ (ι n).restrictScalars ℝ) t).2 h

/-- When each step $E_n$ already carries a compatible real module structure, `lbFinalTopology`
agrees with `TauCeti.finalLocallyConvexTopology`. -/
theorem lbFinalTopology_eq_finalLocallyConvexTopology (E : ℕ → Type*)
    [∀ n, AddCommGroup (E n)] [∀ n, Module ℂ (E n)] [∀ n, Module ℝ (E n)]
    [∀ n, IsScalarTower ℝ ℂ (E n)] [∀ n, TopologicalSpace (E n)]
    {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
    (ι : ∀ n, E n →ₗ[ℂ] X) :
    lbFinalTopology E ι = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ := by
  let t₁ := lbFinalTopology E ι
  let t₂ := TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ
  have _ : @IsTopologicalAddGroup X t₁ _ := by
    let _ (n : ℕ) : Module ℝ (E n) := .restrictScalars ℝ ℂ (E n); unfold t₁ lbFinalTopology
    infer_instance
  have _ : @ContinuousSMul ℝ X _ _ t₁ := by
    let _ (n : ℕ) : Module ℝ (E n) := .restrictScalars ℝ ℂ (E n); unfold t₁ lbFinalTopology
    infer_instance
  have _ : @LocallyConvexSpace ℝ X _ _ _ _ t₁ := by
    let _ (n : ℕ) : Module ℝ (E n) := .restrictScalars ℝ ℂ (E n); unfold t₁ lbFinalTopology
    infer_instance
  refine le_antisymm
    (lbFinalTopology_le_of_continuous ι t₂ fun n ↦
      TauCeti.FinalLocallyConvexTopology.continuous (fun n ↦ (ι n).restrictScalars ℝ) n)
    ((TauCeti.FinalLocallyConvexTopology.le_iff (fun n ↦ (ι n).restrictScalars ℝ) t₁).2
      fun n ↦ by
        let _ (n : ℕ) : Module ℝ (E n) := .restrictScalars ℝ ℂ (E n)
        let _ (n : ℕ) : IsScalarTower ℝ ℂ (E n) := .restrictScalars ℝ ℂ (E n)
        exact TauCeti.FinalLocallyConvexTopology.continuous (fun n ↦ (ι n).restrictScalars ℝ) n)

/-- A countable Hausdorff inductive limit of complex Banach spaces $X = \mathrm{ind}_n E_n$
(`(LB)`-system): injective compatible continuous linear embeddings $\iota_n \colon E_n \to X$,
bonding maps $\mathrm{bond}_n \colon E_n \to E_{n+1}$, covering $X = \bigcup_n \iota_n(E_n)$,
and the final locally convex topology on $X$. -/
@[nolint unusedArguments]
def IsLBSystem (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]
    [∀ n, CompleteSpace (E n)] {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [tX : TopologicalSpace X] (ι : ∀ n, E n →L[ℂ] X)
    (bond : ∀ n, E n →L[ℂ] E (n + 1)) : Prop :=
  (∀ n, (ι (n + 1)).comp (bond n) = ι n) ∧ (∀ n, Injective (ι n)) ∧
    (∀ x : X, ∃ n, ∃ y : E n, ι n y = x) ∧
    tX = lbFinalTopology E (fun n ↦ (ι n).toLinearMap) ∧ @T2Space X tX

/-- Definitional unfolding of `IsLBSystem`. -/
theorem isLBSystem_def (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]
    [∀ n, CompleteSpace (E n)] {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [tX : TopologicalSpace X] (ι : ∀ n, E n →L[ℂ] X)
    (bond : ∀ n, E n →L[ℂ] E (n + 1)) :
    IsLBSystem E ι bond =
      ((∀ n, (ι (n + 1)).comp (bond n) = ι n) ∧ (∀ n, Injective (ι n)) ∧
        (∀ x : X, ∃ n, ∃ y : E n, ι n y = x) ∧
        tX = lbFinalTopology E (fun n ↦ (ι n).toLinearMap) ∧ @T2Space X tX) := rfl

/-- Characterization of `IsLBSystem`. -/
@[simp, grind =]
theorem isLBSystem_iff {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]
    [∀ n, CompleteSpace (E n)] {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [tX : TopologicalSpace X] {ι : ∀ n, E n →L[ℂ] X}
    {bond : ∀ n, E n →L[ℂ] E (n + 1)} :
    IsLBSystem E ι bond ↔
      ((∀ n, (ι (n + 1)).comp (bond n) = ι n) ∧ (∀ n, Injective (ι n)) ∧
        (∀ x : X, ∃ n, ∃ y : E n, ι n y = x) ∧
        tX = lbFinalTopology E (fun n ↦ (ι n).toLinearMap) ∧ @T2Space X tX) := Iff.rfl

section IsLBSystemAPI

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]
  [∀ n, CompleteSpace (E n)] {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
  [IsScalarTower ℝ ℂ X] [tX : TopologicalSpace X] {ι : ∀ n, E n →L[ℂ] X}
  {bond : ∀ n, E n →L[ℂ] E (n + 1)}

theorem IsLBSystem.step_comp (hX : IsLBSystem E ι bond) (n : ℕ) :
    (ι (n + 1)).comp (bond n) = ι n := hX.1 n
theorem IsLBSystem.injective (hX : IsLBSystem E ι bond) (n : ℕ) : Injective (ι n) := hX.2.1 n
theorem IsLBSystem.exists_mem_range (hX : IsLBSystem E ι bond) (x : X) :
    ∃ n, ∃ y : E n, ι n y = x := hX.2.2.1 x
theorem IsLBSystem.topology_eq (hX : IsLBSystem E ι bond) :
    tX = lbFinalTopology E (fun n ↦ (ι n).toLinearMap) := hX.2.2.2.1
theorem IsLBSystem.t2Space (hX : IsLBSystem E ι bond) : T2Space X := hX.2.2.2.2

theorem IsLBSystem.isTopologicalAddGroup (hX : IsLBSystem E ι bond) : IsTopologicalAddGroup X := by
  rw [hX.topology_eq]; let _ (n : ℕ) : Module ℝ (E n) := .restrictScalars ℝ ℂ (E n)
  unfold lbFinalTopology; infer_instance

theorem IsLBSystem.continuousSMul_real (hX : IsLBSystem E ι bond) : ContinuousSMul ℝ X := by
  rw [hX.topology_eq]; let _ (n : ℕ) : Module ℝ (E n) := .restrictScalars ℝ ℂ (E n)
  unfold lbFinalTopology; infer_instance

theorem IsLBSystem.locallyConvexSpace_real (hX : IsLBSystem E ι bond) :
    LocallyConvexSpace ℝ X := by
  rw [hX.topology_eq]; let _ (n : ℕ) : Module ℝ (E n) := .restrictScalars ℝ ℂ (E n)
  unfold lbFinalTopology; infer_instance

theorem IsLBSystem.continuousSMul_complex (hX : IsLBSystem E ι bond) : ContinuousSMul ℂ X := by
  have _ : IsTopologicalAddGroup X := hX.isTopologicalAddGroup
  have _ : ContinuousSMul ℝ X := hX.continuousSMul_real
  have _ : LocallyConvexSpace ℝ X := hX.locallyConvexSpace_real
  have hI_cont : Continuous fun x : X ↦ (Complex.I : ℂ) • x := by
    let gI : X →ₗ[ℝ] X :=
      { toFun := fun x ↦ (Complex.I : ℂ) • x, map_add' := fun x y ↦ smul_add _ x y
        map_smul' := fun r x ↦ by
          change (Complex.I : ℂ) • (r • x) = r • ((Complex.I : ℂ) • x)
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_comm,
            ← RCLike.real_smul_eq_coe_smul (K := ℂ)] }
    change Continuous gI
    let _ (n : ℕ) : Module ℝ (E n) := .restrictScalars ℝ ℂ (E n)
    let _ (n : ℕ) : IsScalarTower ℝ ℂ (E n) := .restrictScalars ℝ ℂ (E n)
    let f : ∀ n, E n →ₗ[ℝ] X := fun n ↦ (ι n).toLinearMap.restrictScalars ℝ
    have ht : tX = TauCeti.finalLocallyConvexTopology f := hX.topology_eq
    have hcont_gI : @Continuous X X (TauCeti.finalLocallyConvexTopology f)
        (TauCeti.finalLocallyConvexTopology f) gI := by
      let _ : TopologicalSpace X := TauCeti.finalLocallyConvexTopology f
      rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp f gI]
      intro n
      have hιn : @Continuous (E n) X _ (TauCeti.finalLocallyConvexTopology f) (ι n) :=
        TauCeti.FinalLocallyConvexTopology.continuous f n
      have heq : ⇑gI ∘ ⇑(f n) = ⇑(ι n) ∘ fun y : E n ↦ (Complex.I : ℂ) • y := funext fun y ↦ by
        change (Complex.I : ℂ) • (ι n y) = ι n ((Complex.I : ℂ) • y)
        exact (map_smul (ι n) (Complex.I : ℂ) y).symm
      rw [heq]; exact hιn.comp (continuous_const_smul (Complex.I : ℂ))
    rwa [← ht] at hcont_gI
  refine ⟨?_⟩
  have heq : (fun p : ℂ × X ↦ p.1 • p.2) = fun p : ℂ × X ↦
      p.1.re • p.2 + p.1.im • ((Complex.I : ℂ) • p.2) := by
    ext ⟨c, x⟩; simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← add_smul]
    congr 1; exact (Complex.re_add_im c).symm
  rw [heq]
  exact (Complex.continuous_re.comp continuous_fst).smul continuous_snd |>.add
    ((Complex.continuous_im.comp continuous_fst).smul (hI_cont.comp continuous_snd))

theorem IsLBSystem.bornologicalSpace_real (hX : IsLBSystem E ι bond) :
    BornologicalSpace ℝ X := by
  rw [hX.topology_eq]
  let _ (n : ℕ) : Module ℝ (E n) := .restrictScalars ℝ ℂ (E n)
  let _ (n : ℕ) : IsTopologicalAddGroup (E n) := inferInstance
  let _ (n : ℕ) : BornologicalSpace ℝ (E n) := inferInstance
  exact TauCeti.FinalLocallyConvexTopology.bornologicalSpace _

theorem IsLBSystem.separatingDual_complex (hX : IsLBSystem E ι bond) : SeparatingDual ℂ X := by
  have _ : IsTopologicalAddGroup X := hX.isTopologicalAddGroup
  have _ : ContinuousSMul ℝ X := hX.continuousSMul_real
  have _ : ContinuousSMul ℂ X := hX.continuousSMul_complex
  have _ : LocallyConvexSpace ℝ X := hX.locallyConvexSpace_real
  have _ : T1Space X := hX.t2Space.t1Space
  exact ⟨fun _ hx ↦ RCLike.geometric_hahn_banach_point_point hx |>.imp fun f hf hf' ↦ by
    simp [hf'] at hf⟩

/-- Universal continuity criterion out of a countable `(LB)`-system into any real locally convex
space $G$. -/
theorem IsLBSystem.continuous_iff_continuous_comp (hX : IsLBSystem E ι bond)
    {G : Type*} [AddCommGroup G] [Module ℂ G] [Module ℝ G] [IsScalarTower ℝ ℂ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    [LocallyConvexSpace ℝ G] (g : X →ₗ[ℂ] G) :
    Continuous g ↔ ∀ n : ℕ, Continuous (g ∘ ι n) := by
  let _ (n : ℕ) : Module ℝ (E n) := .restrictScalars ℝ ℂ (E n)
  let _ (n : ℕ) : IsScalarTower ℝ ℂ (E n) := .restrictScalars ℝ ℂ (E n)
  let f : ∀ n, E n →ₗ[ℝ] X := fun n ↦ (ι n).toLinearMap.restrictScalars ℝ
  have ht : tX = TauCeti.finalLocallyConvexTopology f := hX.topology_eq
  have hc : @Continuous X G (TauCeti.finalLocallyConvexTopology f) inferInstance g ↔
      ∀ n : ℕ, Continuous (g ∘ ι n) :=
    TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp f g
  rwa [← ht] at hc

/-- **Grothendieck's factorization criterion for `(LB)`-spaces**: a complex linear map
$T \colon X \to Y$ between two countable `(LB)`-spaces is continuous iff for every
$n \in \mathbb{N}$ there exist $m \in \mathbb{N}$ and $T_{n,m} \colon E_n \to F_m$ continuous
linear with $\iota_{Y,m} \circ T_{n,m} = T \circ \iota_{X,n}$. -/
theorem IsLBSystem.continuous_linearMap_iff_forall_exists_step
    (hX : IsLBSystem E ι bond)
    {F : ℕ → Type*} [∀ m, NormedAddCommGroup (F m)] [∀ m, NormedSpace ℂ (F m)]
    [∀ m, CompleteSpace (F m)] {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [Module ℝ Y]
    [IsScalarTower ℝ ℂ Y] [TopologicalSpace Y] {ι_Y : ∀ m, F m →L[ℂ] Y}
    {bond_Y : ∀ m, F m →L[ℂ] F (m + 1)} (hY : IsLBSystem F ι_Y bond_Y) (T : X →ₗ[ℂ] Y) :
    Continuous T ↔ ∀ n : ℕ, ∃ (m : ℕ) (T_nm : E n →L[ℂ] F m),
      (ι_Y m).toLinearMap.comp T_nm.toLinearMap = T.comp (ι n).toLinearMap := by
  have _ : IsTopologicalAddGroup Y := hY.isTopologicalAddGroup
  have _ : ContinuousSMul ℝ Y := hY.continuousSMul_real
  have _ : LocallyConvexSpace ℝ Y := hY.locallyConvexSpace_real
  have _ : T2Space Y := hY.t2Space
  rw [hX.continuous_iff_continuous_comp]
  constructor
  · intro hT n
    let Tn : E n →L[ℂ] Y := ⟨T.comp (ι n).toLinearMap, hT n⟩
    let W : ∀ m : ℕ, Submodule ℂ (E n × F m) := fun m ↦
      LinearMap.ker ((Tn.comp (ContinuousLinearMap.fst ℂ (E n) (F m))).toLinearMap -
        ((ι_Y m).comp (ContinuousLinearMap.snd ℂ (E n) (F m))).toLinearMap)
    have hW_closed : ∀ m : ℕ, IsClosed (W m : Set (E n × F m)) := fun m ↦
      (Tn.comp (ContinuousLinearMap.fst ℂ (E n) (F m)) -
        (ι_Y m).comp (ContinuousLinearMap.snd ℂ (E n) (F m))).isClosed_ker
    let π₁ : ∀ m : ℕ, W m →L[ℂ] E n := fun m ↦
      (ContinuousLinearMap.fst ℂ (E n) (F m)).comp (W m).subtypeL
    have hcov : (⋃ m : ℕ, Set.range (π₁ m)) = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨m, y, hy⟩ := hY.exists_mem_range (Tn x)
      exact ⟨m, ⟨(x, y), show Tn x - ι_Y m y = 0 by rw [hy, sub_self]⟩, rfl⟩
    obtain ⟨m, hm_nm⟩ : ∃ m : ℕ, ¬ IsMeagre (Set.range (π₁ m)) := by
      by_contra! hall; have hbaire : BaireSpace (E n) := inferInstance
      exact (not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty) (hcov ▸ isMeagre_iUnion hall)
    have _ : CompleteSpace (W m) := (hW_closed m).completeSpace_coe
    have _ : IsFrechetSpace ℂ (W m) := IsFrechetSpace.of_normed
    have hsurj := (π₁ m).surjective_of_not_isMeagre_range_frechet hm_nm
    have hopen := (π₁ m).isOpenMap_of_not_isMeagre_range_frechet hm_nm
    have hinj : Injective (π₁ m) := by
      rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ hxx
      have hx_eq : x₁ = x₂ := hxx; subst hx_eq
      have hy_eq : y₁ = y₂ := hY.injective m ((sub_eq_zero.mp h₁).symm.trans (sub_eq_zero.mp h₂))
      subst hy_eq; rfl
    let eLin := LinearEquiv.ofBijective (π₁ m).toLinearMap ⟨hinj, hsurj⟩
    let eCont : W m ≃L[ℂ] E n :=
      { toLinearEquiv := eLin, continuous_toFun := (π₁ m).continuous
        continuous_invFun := continuous_def.mpr fun U hU ↦ by
          have heq : (eLin.symm : E n → W m) ⁻¹' U = eLin '' U := by
            ext x; exact ⟨fun hx ↦ ⟨eLin.symm x, hx, eLin.apply_symm_apply x⟩,
              fun ⟨w, hw, hwx⟩ ↦ hwx ▸ by simpa [eLin] using hw⟩
          change IsOpen ((eLin.symm : E n → W m) ⁻¹' U); rw [heq]; exact hopen U hU }
    refine ⟨m, (ContinuousLinearMap.snd ℂ (E n) (F m)).comp
      ((W m).subtypeL.comp (eCont.symm : E n →L[ℂ] W m)), ?_⟩
    ext x
    have h1 : (eCont.symm x : E n × F m).1 = x := eCont.apply_symm_apply x
    have h2 : Tn (eCont.symm x : E n × F m).1 - ι_Y m (eCont.symm x : E n × F m).2 = 0 :=
      (eCont.symm x).2
    rw [h1, sub_eq_zero] at h2; exact h2.symm
  · intro h n; obtain ⟨m, Tnm, hcomm⟩ := h n
    rw [show (T ∘ ι n) = ι_Y m ∘ Tnm from funext fun x ↦ (LinearMap.congr_fun hcomm x).symm]
    exact (ι_Y m).continuous.comp Tnm.continuous

/-- Bounded regularity of `(DFS)`-spaces: when all bonding maps $\mathrm{bond}_n$ are compact,
every von Neumann bounded subset of $X$ lies in the image of a closed ball of a single step $E_j$.
-/
theorem IsLBSystem.isVonNBounded_iff_of_compact (hX : IsLBSystem E ι bond)
    (hbond : ∀ n, IsCompactOperator (bond n)) {A : Set X} :
    IsVonNBounded ℂ A ↔ ∃ j : ℕ, ∃ R : ℝ, A ⊆ ι j '' Metric.closedBall 0 R := by
  have _ : IsTopologicalAddGroup X := hX.isTopologicalAddGroup
  have _ : ContinuousSMul ℝ X := hX.continuousSMul_real
  have _ : ContinuousSMul ℂ X := hX.continuousSMul_complex
  have _ : LocallyConvexSpace ℝ X := hX.locallyConvexSpace_real
  have _ : SeparatingDual ℂ X := hX.separatingDual_complex
  exact TauCeti.isVonNBounded_iff_exists_subset_image_closedBall
    (fun n ↦ (hbond n).isWeaklyCompact) hX.step_comp hX.injective hX.exists_mem_range
    fun ψ hψ ↦ (hX.continuous_iff_continuous_comp ψ).2 hψ

/-- Every countable `(LB)`-space with compact bonding maps (a `(DFS)`-space) is a Montel space. -/
theorem IsLBSystem.montelSpace_of_compact (hX : IsLBSystem E ι bond)
    (hbond : ∀ n, IsCompactOperator (bond n)) : MontelSpace ℂ X := by
  have _ : T2Space X := hX.t2Space
  refine ⟨fun {s} hs_closed hs_bdd ↦ ?_⟩
  obtain ⟨j, R, hs_sub⟩ := (hX.isVonNBounded_iff_of_compact hbond).1 hs_bdd
  obtain ⟨K, hK_comp, hK_sub⟩ := (hbond j).image_closedBall_subset_compact R
  have hs_K : s ⊆ ι (j + 1) '' K := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := hs_sub hx
    rw [← hX.step_comp j]; exact ⟨bond j y, hK_sub ⟨y, hy, rfl⟩, rfl⟩
  exact (hK_comp.image (ι (j + 1)).continuous).of_isClosed_subset hs_closed hs_K

/-- **Compactness criterion on `(DFS)`-spaces**: let $X = \mathrm{ind}_k E_k$ be a `(DFS)`-space
(Hausdorff countable `(LB)`-space with compact bonding maps). An operator $T \in \mathcal{L}(X)$ is
compact (`IsCompactLCHSOp T`) iff there exists $m \in \mathbb{N}$ such that
$T(\iota_k(E_k)) \subseteq \iota_m(E_m)$ for every $k \in \mathbb{N}$. -/
theorem IsLBSystem.isCompactLCHSOp_iff_forall_range_subset (hX : IsLBSystem E ι bond)
    (hbond : ∀ n, IsCompactOperator (bond n)) (T : X →L[ℂ] X) :
    IsCompactLCHSOp T ↔ ∃ m : ℕ, ∀ k : ℕ, Set.range (T.comp (ι k)) ⊆ Set.range (ι m) := by
  have _ : IsTopologicalAddGroup X := hX.isTopologicalAddGroup
  have _ : ContinuousSMul ℝ X := hX.continuousSMul_real
  have _ : ContinuousSMul ℂ X := hX.continuousSMul_complex
  have _ : LocallyConvexSpace ℝ X := hX.locallyConvexSpace_real
  have _ : T2Space X := hX.t2Space
  have _ : BornologicalSpace ℝ X := hX.bornologicalSpace_real
  constructor
  · rintro ⟨U, hU, hK⟩
    obtain ⟨m, R, hKR⟩ := (hX.isVonNBounded_iff_of_compact hbond).1 (hK.isVonNBounded ℂ)
    refine ⟨m, fun k _ ⟨y, hy_eq⟩ ↦ ?_⟩
    rw [← hy_eq]
    obtain ⟨r, hr_pos, hrU⟩ := ((absorbent_nhds_zero (𝕜 := ℝ) hU) ((ι k) y)).exists_pos
    have hmem : (r⁻¹ : ℝ) • ((ι k) y) ∈ U := by
      rcases (hrU r (by rw [Real.norm_of_nonneg hr_pos.le])) rfl with ⟨u, hu, hu_eq⟩
      change r • u = (ι k) y at hu_eq; rw [← hu_eq, inv_smul_smul₀ hr_pos.ne']; exact hu
    obtain ⟨w, _, hw⟩ := hKR (subset_closure ⟨_, hmem, rfl⟩)
    refine ⟨(r : ℂ) • w, ?_⟩
    change (ι m) ((r : ℂ) • w) = T ((ι k) y)
    have h1 : (r : ℂ) • (ι m) w = (r : ℝ) • (ι m) w :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) r _).symm
    rw [map_smul, h1, hw]
    have hT_real : (r : ℝ) • T ((r⁻¹ : ℝ) • (ι k) y) = T ((r : ℝ) • ((r⁻¹ : ℝ) • (ι k) y)) := by
      simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r]
      exact (T.map_smul (r : ℂ) ((r⁻¹ : ℝ) • (ι k) y)).symm
    rw [hT_real, ← mul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  · rintro ⟨m, hm⟩
    have hlift : ∀ k : ℕ, ∃ Tk : E k →L[ℂ] E m, (ι m).comp Tk = T.comp (ι k) := fun k ↦ by
      choose f hf using fun y : E k ↦ hm k (Set.mem_range_self y)
      let Tk_lin : E k →ₗ[ℂ] E m :=
        { toFun := f
          map_add' := fun y₁ y₂ ↦ hX.injective m
            (by rw [map_add, hf, hf, hf]; exact map_add (T.comp (ι k)) y₁ y₂)
          map_smul' := fun c y ↦ hX.injective m
            (by rw [map_smul, hf, hf]; exact map_smul (T.comp (ι k)) c y) }
      have hclosed : IsClosed (Tk_lin.graph : Set (E k × E m)) := by
        have heq : (Tk_lin.graph : Set (E k × E m)) =
            {p : E k × E m | T ((ι k) p.1) = (ι m) p.2} := by
          ext ⟨y, z⟩; rw [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_ofPred_eq]
          change z = f y ↔ T ((ι k) y) = (ι m) z
          exact ⟨fun h ↦ h ▸ (hf y).symm, fun h ↦ hX.injective m ((hf y).trans h).symm⟩
        rw [heq]
        exact isClosed_eq (T.continuous.comp (ι k).continuous |>.comp continuous_fst)
          ((ι m).continuous.comp continuous_snd)
      exact ⟨⟨Tk_lin, Tk_lin.continuous_of_isClosed_graph hclosed⟩, by ext y; exact hf y⟩
    choose Tk hTk using hlift
    have hμ : ∀ k : ℕ, ∃ μ : ℝ, 0 < μ ∧ Tk k '' Metric.closedBall 0 μ ⊆ Metric.closedBall 0 1 :=
      fun k ↦ ⟨(‖Tk k‖ + 1)⁻¹, by positivity, fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ by
        rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
        calc ‖Tk k y‖ ≤ ‖Tk k‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖Tk k‖ + 1) * (‖Tk k‖ + 1)⁻¹ := mul_le_mul (by linarith) hy (norm_nonneg y)
            (by positivity)
          _ = 1 := mul_inv_cancel₀ (by positivity)⟩
    choose μ hμ_pos hμ_sub using hμ
    let S : Set X := ⋃ k : ℕ, ι k '' Metric.closedBall 0 (μ k)
    let U : Set X := absConvexHull ℂ S
    have hU_abs : AbsConvex ℂ U := absConvex_absConvexHull
    have hU_mem : U ∈ 𝓝 (0 : X) := by
      have _ : LocallyConvexSpace ℂ X := LocallyConvexSpace.of_real
      refine BornologicalSpace.mem_nhds_of_absConvex_isBornivorous
        ⟨fun r hr _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ by
          change (r : ℝ) • y ∈ U
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
          exact hU_abs.1 (r : ℂ) (by simpa using hr) ⟨y, hy, rfl⟩, hU_abs.2.lift ℝ⟩ fun B hB ↦ ?_
      have hB_cplx : IsVonNBounded ℂ B := fun V hV ↦ by
        obtain ⟨W, ⟨hW_nhds, _, hW_abs⟩, hWV⟩ := (nhds_hasBasis_absConvex_closed ℂ X).mem_iff.mp hV
        obtain ⟨r, hr_pos, hrW⟩ := (hB hW_nhds).exists_pos
        refine Absorbs.of_norm ⟨r, fun c hc x hx ↦ ?_⟩
        rcases (hrW (‖c‖ : ℝ) (by simpa using hc)) hx with ⟨w, hw, hcw⟩
        change (‖c‖ : ℝ) • w = x at hcw
        have hcr : 0 < ‖c‖ := lt_of_lt_of_le hr_pos hc
        refine ⟨c⁻¹ • x, hWV ?_, by
          change c • (c⁻¹ • x) = x; rw [smul_inv_smul₀ (norm_pos_iff.mp hcr)]⟩
        rw [← hcw, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
        exact hW_abs.1 (c⁻¹ * (‖c‖ : ℂ)) (by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcr.le,
            inv_mul_cancel₀ hcr.ne']) ⟨w, hw, rfl⟩
      obtain ⟨k, R, hBR⟩ := (hX.isVonNBounded_iff_of_compact hbond).1 hB_cplx
      let r : ℝ := (max R 0 + 1) / μ k
      have hr_pos : 0 < r := div_pos (by positivity) (hμ_pos k)
      refine Absorbs.of_norm ⟨r, fun c hc x hx ↦ ?_⟩
      obtain ⟨y, hy, rfl⟩ := hBR hx
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hcr : 0 < ‖c‖ := lt_of_lt_of_le hr_pos hc
      refine ⟨c⁻¹ • (ι k) y, ?_, by
        change c • (c⁻¹ • (ι k) y) = (ι k) y; rw [smul_inv_smul₀ (norm_pos_iff.mp hcr)]⟩
      refine subset_absConvexHull (Set.mem_iUnion.mpr ⟨k, (c⁻¹ : ℝ) • y, ?_, ?_⟩)
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, inv_mul_le_iff₀ hcr]
        calc ‖y‖ ≤ R := hy
          _ ≤ max R 0 + 1 := by linarith [le_max_left R 0]
          _ = r * μ k := by dsimp only [r]; field_simp [(hμ_pos k).ne']
          _ ≤ ‖c‖ * μ k := mul_le_mul_of_nonneg_right hc (hμ_pos k).le
      · rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
          map_smul]
    have hTU_sub : T '' U ⊆ ι m '' Metric.closedBall 0 1 := by
      have hTS : T '' S ⊆ ι m '' Metric.closedBall 0 1 := by
        rintro _ ⟨x, hx, rfl⟩; obtain ⟨k, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
        have h1 : T ((ι k) y) = (ι m) (Tk k y) := by
          simpa using (DFunLike.congr_fun (hTk k) y).symm
        exact h1 ▸ ⟨Tk k y, hμ_sub k ⟨y, hy, rfl⟩, rfl⟩
      have hpre_abs : AbsConvex ℂ (T ⁻¹' (ι m '' Metric.closedBall 0 1)) :=
        ⟨fun c hc _ ⟨x, hx, hy_eq⟩ ↦ hy_eq ▸ by
          rw [Set.mem_preimage] at hx ⊢
          rcases hx with ⟨w, hw, hw_eq⟩
          rw [map_smul, ← hw_eq, ← map_smul]
          exact ⟨c • w, by
            rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
            exact (norm_smul c w).symm ▸
              (mul_le_mul_of_nonneg_left hw (norm_nonneg c)).trans (by simpa using hc), rfl⟩,
          convex_RCLike_iff_convex_real.mpr
            (((convex_closedBall (0 : E m) 1).linear_image
              ((ι m).toLinearMap.restrictScalars ℝ)).linear_preimage
                (T.toLinearMap.restrictScalars ℝ))⟩
      exact fun _ ⟨_, hx, hx_eq⟩ ↦ hx_eq ▸ absConvexHull_min (Set.image_subset_iff.mp hTS)
        hpre_abs hx
    obtain ⟨K, hK_comp, hK_sub⟩ := (hbond m).image_closedBall_subset_compact 1
    have hTU_K : T '' U ⊆ ι (m + 1) '' K := by
      rintro _ ⟨_, hw, rfl⟩; obtain ⟨y, hy, hy_eq⟩ := hTU_sub ⟨_, hw, rfl⟩
      rw [← hy_eq, ← hX.step_comp m]; exact ⟨bond m y, hK_sub ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨U, hU_mem, (hK_comp.image (ι (m + 1)).continuous).of_isClosed_subset isClosed_closure
      (closure_minimal hTU_K (hK_comp.image (ι (m + 1)).continuous).isClosed)⟩
end IsLBSystemAPI
end InductiveLimits
end Papers.arxiv_2409_11371

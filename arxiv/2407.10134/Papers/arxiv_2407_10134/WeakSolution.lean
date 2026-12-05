module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C Berselli, Stefanos Georgiadis,
   Athanasios E Tzavaras, "Absence of anomalous dissipation for weak solutions of the
   Maxwell–Stefan system", arXiv:2407.10134, https://arxiv.org/abs/2407.10134, DOI:
   https://doi.org/10.1088/1361-6544/ada7b8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Papers.arxiv_2407_10134.AlgebraicSystem
public import Papers.arxiv_2407_10134.SobolevTools
public import TauCeti.Analysis.Sobolev.EvolutionSpace.IntegrationByParts

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2407_10134.EvolutionTools
import Papers.arxiv_2407_10134.SpaceTimeTestCurves
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Order.Interval

/-!
# Weak Solutions, Regularity, Remark 1, and Boltzmann Entropy

Formalizes Definition 1, the flux integrability observation (line 206), Lemma 3, Remark 1,
the Boltzmann entropy functional `H(c)`, and arbitrary-time restriction on `(0, T]`
(`main.tex`, `arXiv:2407.10134`).

## Main declarations

* `Papers.«arxiv-2407.10134».IsMaxwellStefanWeakPDE`:
  weak PDE `\eqref{wk-form}` together with `cᵢ ∈ L²(0, T; H¹(Ω))`, `cᵢ ≥ 0`, `∑ cᵢ = 1`,
  `√cᵢ ∈ L²(0, T; H¹(Ω))`, and measurable fluxes `mᵢ` solving `\eqref{alg-system}`–
  `\eqref{constr2}`.
* `Papers.«arxiv-2407.10134».IsMaxwellStefanWeakPDE.m_memLp`:
  line 206 deduction `mᵢ ∈ L²(0, T; L²(Ω))` from the algebraic Maxwell--Stefan system.
* `Papers.«arxiv-2407.10134».IsMaxwellStefanWeakPDE.lemma_3_regularity`:
  Lemma 3 deduction `∂_t cᵢ ∈ L²(0, T; (H¹(Ω))*)` and `cᵢ ∈ C([0, T]; L²(Ω))`.
* `Papers.«arxiv-2407.10134».IsWeakMaxwellStefanSolution`:
  Definition 1 full weak solution with strong `L²(Ω)` continuous representative and initial data.
* `Papers.«arxiv-2407.10134».remark_1_boundary_weak_form`:
  Remark 1 boundary-term weak formulation for `ψᵢ ∈ C¹`.
* `Papers.«arxiv-2407.10134».boltzmannIntegrand`,
  `Papers.«arxiv-2407.10134».boltzmannEntropy`,
  `Papers.«arxiv-2407.10134».boltzmannEntropy_nonpos`,
  `Papers.«arxiv-2407.10134».tendsto_boltzmannEntropy_of_tendsto_Lp`:
  Boltzmann entropy functional `H(c) ≤ 0` and continuity under bounded `L²(Ω)` convergence.

## Source correspondence (`main.tex`)

* `\label{def:def-weak}`, `\label{wk-form}` (lines 170--183) —
  `IsMaxwellStefanWeakPDE`, `IsWeakMaxwellStefanSolution`.
* `\label{cut-off}` (Remark 1, lines 185--202) — `remark_1_boundary_weak_form`.
* Flux `L²` bound (line 206) — `IsMaxwellStefanWeakPDE.m_memLp`.
* `\label{entropy}` (lines 212--219) — `boltzmannIntegrand`, `boltzmannEntropy`,
  `boltzmannEntropy_nonpos`.
* `\label{lemma}`, `\label{continuity}` (Lemma 3, lines 256--283) —
  `IsMaxwellStefanWeakPDE.lemma_3_regularity`.
* Arbitrary `t ∈ (0, T]` (line 473) — `IsWeakMaxwellStefanSolution.restrict`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10134

open Filter MeasureTheory Set TopologicalSpace Topology TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Real

/-! ### Weak PDE formulation and Definition 1 -/

section WeakSolution

private lemma isFiniteMeasure_of_isBounded_weak {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩

/-- Pre-solution formulation of the Maxwell--Stefan PDE (`cᵢ ∈ L²(0, T; H¹)`, `cᵢ ≥ 0`,
`∑ cᵢ = 1`, `√cᵢ ∈ L²(0, T; H¹)`, and measurable `mᵢ` solving the regularized algebraic
Maxwell--Stefan system) before deducing `mᵢ ∈ L²`, `∂_t cᵢ ∈ L²(H¹*)`, and `cᵢ ∈ C([0, T]; L²)`. -/
def IsMaxwellStefanWeakPDE {N n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (D : Fin n → Fin n → ℝ)
    (c s : Fin n → ℝ → TauCeti.W1p volume Ω 2)
    (m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) : Prop :=
  IsBinaryDiffusionMatrix D ∧
  (∀ i, MemLp (c i) 2 (volume.restrict (Ioo 0 T))) ∧
  (∀ i, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value (c i t) x) ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 T),
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∑ i, TauCeti.W1p.value (c i t) x = 1) ∧
  (∀ i, MemLp (s i) 2 (volume.restrict (Ioo 0 T))) ∧
  (∀ i, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (s i t) x = Real.sqrt (TauCeti.W1p.value (c i t) x)) ∧
  (∀ i, AEStronglyMeasurable (m i) (volume.restrict (Ioo 0 T))) ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 T),
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      IsMaxwellStefanFlux D (fun i ↦ TauCeti.W1p.value (c i t) x)
        (fun i ↦ TauCeti.W1p.gradient (s i t) x) (fun i ↦ m i t x)) ∧
  (∀ i (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), ContDiff ℝ 1 φ →
    (∃ a b, 0 < a ∧ a ≤ b ∧ b < T ∧ ∀ x t, t ∉ Icc a b → φ (x, t) = 0) →
    (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (c i t) x * deriv (fun τ ↦ φ (x, τ)) t) +
    (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      inner ℝ (Real.sqrt (TauCeti.W1p.value (c i t) x) • m i t x)
        (gradient (fun y ↦ φ (y, t)) x)) = 0)

/-- Unfolding equality for `IsMaxwellStefanWeakPDE`. -/
theorem isMaxwellStefanWeakPDE_def {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {D : Fin n → Fin n → ℝ}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))} :
    IsMaxwellStefanWeakPDE Ω T D c s m =
      (IsBinaryDiffusionMatrix D ∧
      (∀ i, MemLp (c i) 2 (volume.restrict (Ioo 0 T))) ∧
      (∀ i, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          0 ≤ TauCeti.W1p.value (c i t) x) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ∑ i, TauCeti.W1p.value (c i t) x = 1) ∧
      (∀ i, MemLp (s i) 2 (volume.restrict (Ioo 0 T))) ∧
      (∀ i, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          TauCeti.W1p.value (s i t) x = Real.sqrt (TauCeti.W1p.value (c i t) x)) ∧
      (∀ i, AEStronglyMeasurable (m i) (volume.restrict (Ioo 0 T))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          IsMaxwellStefanFlux D (fun i ↦ TauCeti.W1p.value (c i t) x)
            (fun i ↦ TauCeti.W1p.gradient (s i t) x) (fun i ↦ m i t x)) ∧
      (∀ i (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), ContDiff ℝ 1 φ →
        (∃ a b, 0 < a ∧ a ≤ b ∧ b < T ∧ ∀ x t, t ∉ Icc a b → φ (x, t) = 0) →
        (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          TauCeti.W1p.value (c i t) x * deriv (fun τ ↦ φ (x, τ)) t) +
        (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          inner ℝ (Real.sqrt (TauCeti.W1p.value (c i t) x) • m i t x)
            (gradient (fun y ↦ φ (y, t)) x)) = 0)) := by
  rw [IsMaxwellStefanWeakPDE]

/-- Logical equivalence characterization of `IsMaxwellStefanWeakPDE`. -/
theorem isMaxwellStefanWeakPDE_iff {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {D : Fin n → Fin n → ℝ}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))} :
    IsMaxwellStefanWeakPDE Ω T D c s m ↔
      IsBinaryDiffusionMatrix D ∧
      (∀ i, MemLp (c i) 2 (volume.restrict (Ioo 0 T))) ∧
      (∀ i, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          0 ≤ TauCeti.W1p.value (c i t) x) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ∑ i, TauCeti.W1p.value (c i t) x = 1) ∧
      (∀ i, MemLp (s i) 2 (volume.restrict (Ioo 0 T))) ∧
      (∀ i, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          TauCeti.W1p.value (s i t) x = Real.sqrt (TauCeti.W1p.value (c i t) x)) ∧
      (∀ i, AEStronglyMeasurable (m i) (volume.restrict (Ioo 0 T))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          IsMaxwellStefanFlux D (fun i ↦ TauCeti.W1p.value (c i t) x)
            (fun i ↦ TauCeti.W1p.gradient (s i t) x) (fun i ↦ m i t x)) ∧
      (∀ i (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), ContDiff ℝ 1 φ →
        (∃ a b, 0 < a ∧ a ≤ b ∧ b < T ∧ ∀ x t, t ∉ Icc a b → φ (x, t) = 0) →
        (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          TauCeti.W1p.value (c i t) x * deriv (fun τ ↦ φ (x, τ)) t) +
        (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          inner ℝ (Real.sqrt (TauCeti.W1p.value (c i t) x) • m i t x)
            (gradient (fun y ↦ φ (y, t)) x)) = 0) :=
  by rw [isMaxwellStefanWeakPDE_def]

section WeakPDEProjections

variable {N n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
  {D : Fin n → Fin n → ℝ} {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
  {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}

/-- Binary diffusion matrix is strictly positive and symmetric off the diagonal. -/
theorem IsMaxwellStefanWeakPDE.hD (h : IsMaxwellStefanWeakPDE Ω T D c s m) :
    IsBinaryDiffusionMatrix D := h.1

/-- Component mass fractions lie in `L²(0, T; W^{1,2}(Ω))`. -/
theorem IsMaxwellStefanWeakPDE.c_memLp (h : IsMaxwellStefanWeakPDE Ω T D c s m) (i : Fin n) :
    MemLp (c i) 2 (volume.restrict (Ioo 0 T)) := h.2.1 i

/-- Mass fractions are nonnegative a.e. in `Ω × (0, T)`. -/
theorem IsMaxwellStefanWeakPDE.c_nonneg (h : IsMaxwellStefanWeakPDE Ω T D c s m) (i : Fin n) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value (c i t) x := h.2.2.1 i

/-- Mass fractions sum to `1` a.e. in `Ω × (0, T)`. -/
theorem IsMaxwellStefanWeakPDE.c_sum_one (h : IsMaxwellStefanWeakPDE Ω T D c s m) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ∑ i, TauCeti.W1p.value (c i t) x = 1 := h.2.2.2.1

/-- Square roots `√cᵢ` lie in `L²(0, T; W^{1,2}(Ω))`. -/
theorem IsMaxwellStefanWeakPDE.s_memLp (h : IsMaxwellStefanWeakPDE Ω T D c s m) (i : Fin n) :
    MemLp (s i) 2 (volume.restrict (Ioo 0 T)) := h.2.2.2.2.1 i

/-- Each `s i` represents `√(c i)` a.e. in `Ω × (0, T)`. -/
theorem IsMaxwellStefanWeakPDE.s_value_ae (h : IsMaxwellStefanWeakPDE Ω T D c s m) (i : Fin n) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        TauCeti.W1p.value (s i t) x = Real.sqrt (TauCeti.W1p.value (c i t) x) := h.2.2.2.2.2.1 i

/-- Regularized molar fluxes `mᵢ` are strongly measurable in time. -/
theorem IsMaxwellStefanWeakPDE.m_meas (h : IsMaxwellStefanWeakPDE Ω T D c s m) (i : Fin n) :
    AEStronglyMeasurable (m i) (volume.restrict (Ioo 0 T)) := h.2.2.2.2.2.2.1 i

/-- Regularized algebraic Maxwell--Stefan system and zero-mass-flux constraint hold a.e. -/
theorem IsMaxwellStefanWeakPDE.flux_ae (h : IsMaxwellStefanWeakPDE Ω T D c s m) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        IsMaxwellStefanFlux D (fun i ↦ TauCeti.W1p.value (c i t) x)
          (fun i ↦ TauCeti.W1p.gradient (s i t) x) (fun i ↦ m i t x) := h.2.2.2.2.2.2.2.1

/-- Weak conservation law for `C¹` space-time test functions supported in `(0, T)`. -/
theorem IsMaxwellStefanWeakPDE.weak_eq (h : IsMaxwellStefanWeakPDE Ω T D c s m) (i : Fin n)
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hsupp : ∃ a b, 0 < a ∧ a ≤ b ∧ b < T ∧ ∀ x t, t ∉ Icc a b → φ (x, t) = 0) :
    (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (c i t) x * deriv (fun τ ↦ φ (x, τ)) t) +
    (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      inner ℝ (Real.sqrt (TauCeti.W1p.value (c i t) x) • m i t x)
        (gradient (fun y ↦ φ (y, t)) x)) = 0 := h.2.2.2.2.2.2.2.2 i φ hφ hsupp

end WeakPDEProjections

/-- Every component `cᵢ` of a weak solution satisfies `0 ≤ cᵢ ≤ 1` a.e. in `Ω × (0, T)`. -/
theorem IsMaxwellStefanWeakPDE.c_mem_Icc_ae {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {D : Fin n → Fin n → ℝ}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hpde : IsMaxwellStefanWeakPDE Ω T D c s m) (i : Fin n) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value (c i t) x ∧ TauCeti.W1p.value (c i t) x ≤ 1 := by
  filter_upwards [ae_all_iff.mpr hpde.c_nonneg, hpde.c_sum_one] with t ht_nn ht_sum
  filter_upwards [ae_all_iff.mpr ht_nn, ht_sum] with x hx_nn hx_sum
  refine ⟨hx_nn i, ?_⟩
  calc TauCeti.W1p.value (c i t) x
      ≤ ∑ j, TauCeti.W1p.value (c j t) x :=
        Finset.single_le_sum (fun j _ ↦ hx_nn j) (Finset.mem_univ i)
    _ = 1 := hx_sum

/-- Essential supremum bound `‖cᵢ(t)‖_{L^∞(Ω)} ≤ 1` a.e. in `(0, T)`. -/
theorem IsMaxwellStefanWeakPDE.eLpNorm_value_le_one {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {D : Fin n → Fin n → ℝ}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hpde : IsMaxwellStefanWeakPDE Ω T D c s m) (i : Fin n) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      eLpNorm (TauCeti.W1p.value (c i t)) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤ 1 := by
  filter_upwards [hpde.c_mem_Icc_ae i] with t ht
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine (eLpNormEssSup_le_of_ae_bound (C := (1 : ℝ)) ?_).trans_eq ENNReal.ofReal_one
  filter_upwards [ht] with x hx
  rw [Real.norm_of_nonneg hx.1]
  exact hx.2

/-- Each `sᵢ = √cᵢ` satisfies `0 ≤ sᵢ ≤ 1` a.e. in `Ω × (0, T)`. -/
theorem IsMaxwellStefanWeakPDE.s_mem_Icc_ae {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {D : Fin n → Fin n → ℝ}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hpde : IsMaxwellStefanWeakPDE Ω T D c s m) (i : Fin n) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value (s i t) x ∧ TauCeti.W1p.value (s i t) x ≤ 1 := by
  filter_upwards [hpde.c_mem_Icc_ae i, hpde.s_value_ae i] with t htc hts
  filter_upwards [htc, hts] with x hxc hxs
  rw [hxs]
  exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hxc.2).trans_eq Real.sqrt_one⟩

/-- Slicewise `L²(Ω)` flux bound from the algebraic Maxwell--Stefan system:
`‖mᵢ(t)‖_{L²(Ω)}² ≤ 4 D_max² ∑ j, ‖∇√cⱼ(t)‖_{L²(Ω)}²`. -/
theorem IsMaxwellStefanWeakPDE.norm_sq_flux_le {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {D : Fin n → Fin n → ℝ}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hpde : IsMaxwellStefanWeakPDE Ω T D c s m) (i : Fin n) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖m i t‖ ^ 2 ≤ 4 * maxBinaryDiffusion D ^ 2 * ∑ j, ‖TauCeti.W1p.gradient (s j t)‖ ^ 2 := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  filter_upwards [ae_all_iff.mpr hpde.c_nonneg, hpde.c_sum_one, hpde.flux_ae] with
    t ht_nn ht_sum ht_flux
  have hpt : ∀ᵐ x ∂μΩ,
      ‖m i t x‖ ^ 2 ≤ 4 * maxBinaryDiffusion D ^ 2 *
        ∑ j, ‖TauCeti.W1p.gradient (s j t) x‖ ^ 2 := by
    filter_upwards [ae_all_iff.mpr ht_nn, ht_sum, ht_flux] with x hx_nn hx_sum hx_flux
    exact norm_sq_le_of_isMaxwellStefanFlux hpde.hD hx_nn hx_sum hx_flux i
  have hint_l : Integrable (fun x ↦ ‖m i t x‖ ^ 2) μΩ :=
    (Lp.memLp (m i t)).integrable_norm_pow two_ne_zero
  have hint_r : Integrable (fun x ↦ 4 * maxBinaryDiffusion D ^ 2 *
      ∑ j, ‖TauCeti.W1p.gradient (s j t) x‖ ^ 2) μΩ :=
    (integrable_finsetSum _ fun j _ ↦
      (Lp.memLp (TauCeti.W1p.gradient (s j t))).integrable_norm_pow two_ne_zero).const_mul _
  have hint_le := integral_mono_ae hint_l hint_r hpt
  rw [Lp.integral_norm_sq_eq_norm_sq (m i t), integral_const_mul,
    integral_finsetSum _ fun j _ ↦
      (Lp.memLp (TauCeti.W1p.gradient (s j t))).integrable_norm_pow two_ne_zero] at hint_le
  simpa only [Lp.integral_norm_sq_eq_norm_sq] using hint_le

/-- From `cᵢ ∈ L^∞`, `∇√cᵢ ∈ L²(0, T; L²(Ω))`, and the algebraic Maxwell--Stefan system, the
regularized fluxes satisfy `mᵢ ∈ L²(0, T; L²(Ω))`. -/
theorem IsMaxwellStefanWeakPDE.m_memLp {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {D : Fin n → Fin n → ℝ}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hpde : IsMaxwellStefanWeakPDE Ω T D c s m) (i : Fin n) :
    MemLp (m i) 2 (volume.restrict (Ioo 0 T)) := by
  have hg_mem : ∀ j, MemLp (fun t ↦ TauCeti.W1p.gradient (s j t)) 2
      (volume.restrict (Ioo 0 T)) := fun j ↦
    ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp'
      (hpde.s_memLp j)).ae_eq (.of_forall fun t ↦ TauCeti.W1p.gradientL_apply (s j t))
  have hg_int : Integrable (fun t ↦ 4 * maxBinaryDiffusion D ^ 2 *
      ∑ j, ‖TauCeti.W1p.gradient (s j t)‖ ^ 2) (volume.restrict (Ioo 0 T)) :=
    (integrable_finsetSum _ fun j _ ↦
      (hg_mem j).integrable_norm_pow two_ne_zero).const_mul _
  refine (memLp_two_iff_integrable_sq_norm (hpde.m_meas i)).mpr ?_
  refine hg_int.mono' ((hpde.m_meas i).norm.pow 2) ?_
  filter_upwards [hpde.norm_sq_flux_le i] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact ht

/-- From `IsMaxwellStefanWeakPDE` (giving `cᵢ ∈ L^∞` and `mᵢ ∈ L²(0, T; L²(Ω))`), deduce
dual weak time derivatives `∂_t cᵢ ∈ L²(0, T; (H¹(Ω))*)` and strong `L²` continuity
`cᵢ ∈ C([0, T]; L²(Ω))`. -/
theorem IsMaxwellStefanWeakPDE.lemma_3_regularity {N n : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} (hT : 0 < T) {D : Fin n → Fin n → ℝ}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hpde : IsMaxwellStefanWeakPDE Ω T D c s m) :
    (∀ i, MemLp (fun t ↦
      (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i t)) (m i t)))
      2 (volume.restrict (Ioo 0 T))) ∧
    (∀ i, TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (TauCeti.W1p.value (c i t)))
      (fun t ↦ (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i t)) (m i t))) 1) ∧
    ∃ w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))),
      ∀ i, (fun t ↦ TauCeti.W1p.value (c i t)) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ w i (projIcc 0 T hT.le t) := by
  have h_i (i : Fin n) := hasWeakLineDerivOn_evolution_of_bounded_weak_eq hN hΩ hT
    zero_le_one (hpde.c_memLp i) (hpde.m_memLp i) (hpde.c_mem_Icc_ae i) (hpde.weak_eq i)
  refine ⟨fun i ↦ (h_i i).1, fun i ↦ (h_i i).2.2.1,
    fun i ↦ (h_i i).2.2.2.choose, fun i ↦ (h_i i).2.2.2.choose_spec⟩

/-- Weak solution to the Maxwell--Stefan system with strong `C([0, T]; L²(Ω))` representative `w`
matching `c₀` at `t = 0` and dual weak time derivative `∂_t cᵢ ∈ L²(0, T; (H¹(Ω))*)`. -/
def IsWeakMaxwellStefanSolution {N n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) {T : ℝ} (hT : 0 < T)
    (D : Fin n → Fin n → ℝ)
    (c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (c s : Fin n → ℝ → TauCeti.W1p volume Ω 2)
    (m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))) :
    Prop :=
  IsMaxwellStefanWeakPDE Ω T D c s m ∧
  (∀ i, (fun t ↦ TauCeti.W1p.value (c i t)) =ᵐ[volume.restrict (Ioo 0 T)]
    fun t ↦ w i (projIcc 0 T hT.le t)) ∧
  (∀ i, w i ⟨0, left_mem_Icc.mpr hT.le⟩ = c₀ i) ∧
  (∀ i, MemLp (fun t ↦
    (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
      (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i t)) (m i t)))
    2 (volume.restrict (Ioo 0 T))) ∧
  (∀ i, TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
    (fun t ↦ (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
      (TauCeti.W1p.value (c i t)))
    (fun t ↦ (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
      (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i t)) (m i t))) 1)

/-- Unfolding equality for `IsWeakMaxwellStefanSolution`. -/
theorem isWeakMaxwellStefanSolution_def {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ} (hT : 0 < T)
    {D : Fin n → Fin n → ℝ}
    {c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))} :
    IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w =
      (IsMaxwellStefanWeakPDE Ω T D c s m ∧
      (∀ i, (fun t ↦ TauCeti.W1p.value (c i t)) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ w i (projIcc 0 T hT.le t)) ∧
      (∀ i, w i ⟨0, left_mem_Icc.mpr hT.le⟩ = c₀ i) ∧
      (∀ i, MemLp (fun t ↦
        (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i t)) (m i t)))
        2 (volume.restrict (Ioo 0 T))) ∧
      (∀ i, TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (TauCeti.W1p.value (c i t)))
        (fun t ↦ (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i t)) (m i t))) 1)) :=
  IsWeakMaxwellStefanSolution.eq_1 Ω hT D c₀ c s m w

/-- Logical equivalence characterization of `IsWeakMaxwellStefanSolution`. -/
theorem isWeakMaxwellStefanSolution_iff {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ} (hT : 0 < T)
    {D : Fin n → Fin n → ℝ}
    {c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))} :
    IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w ↔
      IsMaxwellStefanWeakPDE Ω T D c s m ∧
      (∀ i, (fun t ↦ TauCeti.W1p.value (c i t)) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ w i (projIcc 0 T hT.le t)) ∧
      (∀ i, w i ⟨0, left_mem_Icc.mpr hT.le⟩ = c₀ i) ∧
      (∀ i, MemLp (fun t ↦
        (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i t)) (m i t)))
        2 (volume.restrict (Ioo 0 T))) ∧
      (∀ i, TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (TauCeti.W1p.value (c i t)))
        (fun t ↦ (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i t)) (m i t))) 1) :=
  iff_of_eq (isWeakMaxwellStefanSolution_def hT)

section WeakSolutionProjections

variable {N n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ} {hT : 0 < T}
  {D : Fin n → Fin n → ℝ}
  {c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
  {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
  {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
  {w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}

/-- Underlying weak PDE formulation. -/
theorem IsWeakMaxwellStefanSolution.pde (h : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w) :
    IsMaxwellStefanWeakPDE Ω T D c s m := h.1

/-- `w i` is the continuous `L²(Ω)` representative of `c i`. -/
theorem IsWeakMaxwellStefanSolution.value_ae_eq_w
    (h : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w) (i : Fin n) :
    (fun t ↦ TauCeti.W1p.value (c i t)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ w i (projIcc 0 T hT.le t) := h.2.1 i

/-- Initial condition `cᵢ(0) = cᵢ⁰` in `L²(Ω)`. -/
theorem IsWeakMaxwellStefanSolution.init_eq
    (h : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w) (i : Fin n) :
    w i ⟨0, left_mem_Icc.mpr hT.le⟩ = c₀ i := h.2.2.1 i

/-- Dual weak time derivative lies in `L²(0, T; (W^{1,2}(Ω))*)`. -/
theorem IsWeakMaxwellStefanSolution.dt_memLp
    (h : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w) (i : Fin n) :
    MemLp (fun t ↦
      (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i t)) (m i t)))
      2 (volume.restrict (Ioo 0 T)) := h.2.2.2.1 i

/-- Dual weak time derivative matches the divergence of `-√cᵢ mᵢ`. -/
theorem IsWeakMaxwellStefanSolution.hasWeakLineDerivOn
    (h : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w) (i : Fin n) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (TauCeti.W1p.value (c i t)))
      (fun t ↦ (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i t)) (m i t))) 1 := h.2.2.2.2 i

end WeakSolutionProjections

/-- Construct a full `IsWeakMaxwellStefanSolution` directly from `IsMaxwellStefanWeakPDE` on a
smooth bounded domain via `IsMaxwellStefanWeakPDE.lemma_3_regularity`. -/
theorem IsWeakMaxwellStefanSolution.exists_of_weakPDE {N n : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} (hT : 0 < T) {D : Fin n → Fin n → ℝ}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hpde : IsMaxwellStefanWeakPDE Ω T D c s m) :
    ∃ (w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))),
      IsWeakMaxwellStefanSolution Ω hT D (fun i ↦ w i ⟨0, left_mem_Icc.mpr hT.le⟩) c s m w := by
  obtain ⟨hdt, hwd, w, hw⟩ := hpde.lemma_3_regularity hN hΩ hT
  exact ⟨w, hpde, hw, fun _ ↦ rfl, hdt, hwd⟩

private def mkMaxwellStefanEvolution {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {c : ℝ → TauCeti.W1p volume Ω 2}
    {m : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hc : MemLp c 2 (volume.restrict (Ioo 0 T)))
    (hdt : MemLp (fun t ↦
      (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c t)) (m t)))
      2 (volume.restrict (Ioo 0 T)))
    (hwd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (TauCeti.W1p.value (c t)))
      (fun t ↦ (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c t)) (m t))) 1) :
    TauCeti.EvolutionSpace (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T :=
  TauCeti.EvolutionSpace.mk (hc.toLp c) (hdt.toLp _)
    ((hwd.congr_ae (hc.coeFn_toLp.mono fun _ ht ↦ by
      simp only [ht, TauCeti.W1p.valueL_apply])).congr_ae_deriv hdt.coeFn_toLp.symm)

private lemma mkMaxwellStefanEvolution_value {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {c : ℝ → TauCeti.W1p volume Ω 2}
    {m : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hc : MemLp c 2 (volume.restrict (Ioo 0 T)))
    (hdt : MemLp (fun t ↦
      (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c t)) (m t)))
      2 (volume.restrict (Ioo 0 T)))
    (hwd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (TauCeti.W1p.value (c t)))
      (fun t ↦ (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c t)) (m t))) 1) :
    TauCeti.EvolutionSpace.value (mkMaxwellStefanEvolution hc hdt hwd) = hc.toLp c :=
  TauCeti.EvolutionSpace.value_mk _ _ _

private lemma mkMaxwellStefanEvolution_timeDeriv {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {c : ℝ → TauCeti.W1p volume Ω 2}
    {m : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hc : MemLp c 2 (volume.restrict (Ioo 0 T)))
    (hdt : MemLp (fun t ↦
      (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c t)) (m t)))
      2 (volume.restrict (Ioo 0 T)))
    (hwd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (TauCeti.W1p.value (c t)))
      (fun t ↦ (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c t)) (m t))) 1) :
    TauCeti.EvolutionSpace.timeDeriv (mkMaxwellStefanEvolution hc hdt hwd) = hdt.toLp _ :=
  TauCeti.EvolutionSpace.timeDeriv_mk _ _ _

/-- Extract the canonical `TauCeti.EvolutionSpace` trajectory for component `i` of a weak
solution, whose continuous time trace equals `w i` everywhere on `[0, T]`. -/
theorem IsWeakMaxwellStefanSolution.exists_evolutionSpace {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ} {hT : 0 < T}
    {D : Fin n → Fin n → ℝ}
    {c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hsol : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w) (i : Fin n) :
    ∃ U : TauCeti.EvolutionSpace (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T,
      TauCeti.EvolutionSpace.value U = (hsol.pde.c_memLp i).toLp (c i) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : TauCeti.W1p volume Ω 2,
        TauCeti.EvolutionSpace.timeDeriv U t v =
          ⟪sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i t)) (m i t),
            TauCeti.W1p.gradient v⟫_ℝ) ∧
      TauCeti.EvolutionSpace.toContinuousMap hT U = w i := by
  let U := mkMaxwellStefanEvolution (hsol.pde.c_memLp i) (hsol.dt_memLp i)
    (hsol.hasWeakLineDerivOn i)
  have hval : TauCeti.EvolutionSpace.value U = (hsol.pde.c_memLp i).toLp (c i) :=
    mkMaxwellStefanEvolution_value _ _ _
  have hdt : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : TauCeti.W1p volume Ω 2,
      TauCeti.EvolutionSpace.timeDeriv U t v =
        ⟪sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i t)) (m i t),
          TauCeti.W1p.gradient v⟫_ℝ := by
    have htime : TauCeti.EvolutionSpace.timeDeriv U = (hsol.dt_memLp i).toLp _ :=
      mkMaxwellStefanEvolution_timeDeriv _ _ _
    have hae : (TauCeti.EvolutionSpace.timeDeriv U : ℝ → _) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i t)) (m i t)) := by
      refine EventuallyEq.trans ?_ (hsol.dt_memLp i).coeFn_toLp
      exact .of_forall fun t ↦ congrFun (congrArg (fun x : Lp _ 2 _ ↦ (x : ℝ → _)) htime) t
    filter_upwards [hae] with t ht v
    rw [DFunLike.congr_fun ht v, ContinuousLinearMap.gelfandDual_apply,
      TauCeti.W1p.gradientL_apply]
  have hw_eq : TauCeti.EvolutionSpace.toContinuousMap hT U = w i := by
    rw [TauCeti.EvolutionSpace.toContinuousMap_eq_iff, hval]
    have hval_ae : (fun t ↦ (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
          ((hsol.pde.c_memLp i).toLp (c i) t)) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ TauCeti.W1p.value (c i t) :=
      (hsol.pde.c_memLp i).coeFn_toLp.mono fun t ht ↦ by
        simp only [ht, TauCeti.W1p.valueL_apply]
    exact hval_ae.trans (hsol.value_ae_eq_w i)
  exact ⟨U, hval, hdt, hw_eq⟩

private lemma exists_subseq_tendsto_ae_range {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (m : ℕ)
    {u : ℕ → ℕ → Lp E 2 μ} {v : ℕ → Lp E 2 μ}
    (hu : ∀ i < m, Tendsto (fun k ↦ u i k) atTop (𝓝 (v i))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i < m, ∀ᵐ x ∂μ, Tendsto (fun k ↦ (u i (φ k) : _ → E) x) atTop (𝓝 ((v i : _ → E) x)) := by
  induction m with
  | zero => exact ⟨id, strictMono_id, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨φ, hφ_mono, hφ_ae⟩ := ih (fun i hi ↦ hu i (Nat.lt_succ_of_lt hi))
    have hum : Tendsto (fun k ↦ u m (φ k)) atTop (𝓝 (v m)) :=
      (hu m (Nat.lt_succ_self m)).comp hφ_mono.tendsto_atTop
    obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hum).exists_seq_tendsto_ae
    refine ⟨φ ∘ ψ, hφ_mono.comp hψ_mono, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact (hφ_ae i hi').mono fun x hx ↦ hx.comp hψ_mono.tendsto_atTop
    · exact hψ_ae

/-- Pointwise simplex invariants `0 ≤ wᵢ(t) ≤ 1` and `∑ wᵢ(t) = 1` hold a.e. in `Ω` at every
time `t ∈ [0, T]`, including the initial data `t = 0` (`c₀`) and final time `t = T`. -/
theorem IsWeakMaxwellStefanSolution.w_simplex_ae {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ} {hT : 0 < T}
    {D : Fin n → Fin n → ℝ}
    {c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hsol : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w)
    (t : Icc (0 : ℝ) T) :
    (∀ i, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ (w i t : _ → ℝ) x ∧ (w i t : _ → ℝ) x ≤ 1) ∧
    (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∑ i, (w i t : _ → ℝ) x = 1) := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let good : ℝ → Prop := fun τ ↦
    (∀ i, TauCeti.W1p.value (c i τ) = w i (projIcc 0 T hT.le τ)) ∧
    (∀ i, ∀ᵐ x ∂μΩ, 0 ≤ TauCeti.W1p.value (c i τ) x ∧ TauCeti.W1p.value (c i τ) x ≤ 1) ∧
    (∀ᵐ x ∂μΩ, ∑ i, TauCeti.W1p.value (c i τ) x = 1)
  have hgood_ae : ∀ᵐ τ ∂volume.restrict (Ioo 0 T), good τ := by
    filter_upwards [ae_all_iff.mpr hsol.value_ae_eq_w,
      ae_all_iff.mpr fun i ↦ hsol.pde.c_mem_Icc_ae i, hsol.pde.c_sum_one] with τ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hpick : ∀ k : ℕ, ∃ τ : Icc (0 : ℝ) T,
      τ.1 ∈ Ioo 0 T ∧ |τ.1 - t.1| < 1 / (k + 1 : ℝ) ∧ good τ.1 := fun k ↦ by
    let δ : ℝ := 1 / (k + 1 : ℝ)
    let a : ℝ := max 0 (t.1 - δ)
    let b : ℝ := min T (t.1 + δ)
    have hδ : 0 < δ := by positivity
    have hab : a < b := max_lt (lt_min hT (by linarith [t.2.1]))
      (lt_min (by linarith [t.2.2]) (by linarith))
    have hsub : Ioo a b ⊆ Ioo 0 T := fun r hr ↦
      ⟨(le_max_left 0 _).trans_lt hr.1, hr.2.trans_le (min_le_left T _)⟩
    have hpos : 0 < volume.restrict (Ioo 0 T) (Ioo a b) := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    have hnonempty : (Ioo a b ∩ {τ | good τ}).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hle : volume.restrict (Ioo 0 T) (Ioo a b) ≤
          volume.restrict (Ioo 0 T) {τ | ¬good τ} := by
        refine measure_mono fun r hr ↦ ?_
        by_contra hgood
        exact Set.eq_empty_iff_forall_notMem.mp hempty r ⟨hr, not_not.mp hgood⟩
      rw [ae_iff.mp hgood_ae, nonpos_iff_eq_zero] at hle
      exact hpos.ne' hle
    obtain ⟨r, hr_ab, hr_good⟩ := hnonempty
    have hr_Ioo : r ∈ Ioo 0 T := hsub hr_ab
    refine ⟨⟨r, Ioo_subset_Icc_self hr_Ioo⟩, hr_Ioo, abs_lt.mpr ⟨?_, ?_⟩, hr_good⟩
    · linarith [le_max_right 0 (t.1 - δ), hr_ab.1]
    · linarith [min_le_right T (t.1 + δ), hr_ab.2]
  choose τ hτ_mem hτ_dist hτ_good using hpick
  have hτ_tend : Tendsto τ atTop (𝓝 t) := by
    rw [tendsto_subtype_rng, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    refine (hτ_dist k).trans ?_
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hk)).trans_lt hK
  let u : ℕ → ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    fun i k ↦ if h : i < n then w ⟨i, h⟩ (τ k) else 0
  let v : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    fun i ↦ if h : i < n then w ⟨i, h⟩ t else 0
  have hu : ∀ i < n, Tendsto (fun k ↦ u i k) atTop (𝓝 (v i)) := fun i hi ↦ by
    dsimp only [u, v]
    simp only [dite_eq_left hi]
    exact ((w ⟨i, hi⟩).continuous.tendsto t).comp hτ_tend
  obtain ⟨φ, _, hφ_ae⟩ := exists_subseq_tendsto_ae_range n hu
  have hw_tend : ∀ i : Fin n, ∀ᵐ x ∂μΩ,
      Tendsto (fun k ↦ (w i (τ (φ k)) : _ → ℝ) x) atTop (𝓝 ((w i t : _ → ℝ) x)) := fun i ↦ by
    simpa only [u, v, dite_eq_left i.isLt, Fin.eta] using hφ_ae i.1 i.2
  have hc_ae : ∀ k, (∀ i, TauCeti.W1p.value (c i (τ (φ k)).1) = w i (τ (φ k))) ∧
      (∀ i, ∀ᵐ x ∂μΩ, 0 ≤ (w i (τ (φ k)) : _ → ℝ) x ∧ (w i (τ (φ k)) : _ → ℝ) x ≤ 1) ∧
      (∀ᵐ x ∂μΩ, ∑ i, (w i (τ (φ k)) : _ → ℝ) x = 1) := fun k ↦ by
    obtain ⟨h1, h2, h3⟩ := hτ_good (φ k)
    have hproj : projIcc 0 T hT.le (τ (φ k)).1 = τ (φ k) :=
      projIcc_of_mem hT.le (τ (φ k)).2
    have h1' : ∀ i, TauCeti.W1p.value (c i (τ (φ k)).1) = w i (τ (φ k)) := fun i ↦ by
      rw [h1 i, hproj]
    refine ⟨h1', fun i ↦ ?_, ?_⟩
    · simpa only [h1' i] using h2 i
    · filter_upwards [h3] with x hx
      simpa only [← h1'] using hx
  refine ⟨fun i ↦ ?_, ?_⟩
  · filter_upwards [hw_tend i, ae_all_iff.mpr fun k ↦ (hc_ae k).2.1 i] with x hx_lim hx_bd
    exact ⟨ge_of_tendsto hx_lim (.of_forall fun k ↦ (hx_bd k).1),
      le_of_tendsto hx_lim (.of_forall fun k ↦ (hx_bd k).2)⟩
  · filter_upwards [ae_all_iff.mpr hw_tend, ae_all_iff.mpr fun k ↦ (hc_ae k).2.2] with
      x hx_lim hx_sum
    have hsum_tend := tendsto_finsetSum Finset.univ (fun i _ ↦ hx_lim i)
    exact tendsto_nhds_unique hsum_tend (tendsto_const_nhds.congr fun k ↦ (hx_sum k).symm)

/-- Restriction of a weak solution on `[0, T]` to `[0, t]` for any `0 < t ≤ T`. -/
theorem IsWeakMaxwellStefanSolution.restrict {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ} {hT : 0 < T}
    {D : Fin n → Fin n → ℝ}
    {c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hsol : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    let wt : Fin n → C(Icc 0 t, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :=
      fun i ↦ (w i).comp
        ⟨fun r ↦ ⟨r.1, ⟨r.2.1, r.2.2.trans htT⟩⟩, continuous_subtype_val.subtype_mk _⟩
    IsWeakMaxwellStefanSolution Ω ht0 D c₀ c s m wt := by
  intro wt
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right htT
  have hres : volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono hsub le_rfl
  refine ⟨⟨hsol.pde.hD, fun i ↦ (hsol.pde.c_memLp i).mono_measure hres,
    fun i ↦ ae_restrict_of_ae_restrict_of_subset hsub (hsol.pde.c_nonneg i),
    ae_restrict_of_ae_restrict_of_subset hsub hsol.pde.c_sum_one,
    fun i ↦ (hsol.pde.s_memLp i).mono_measure hres,
    fun i ↦ ae_restrict_of_ae_restrict_of_subset hsub (hsol.pde.s_value_ae i),
    fun i ↦ (hsol.pde.m_meas i).mono_measure hres,
    ae_restrict_of_ae_restrict_of_subset hsub hsol.pde.flux_ae,
    fun i φ hφ ⟨a, b, ha, hab, hbt, hφ0⟩ ↦ ?_⟩,
    fun i ↦ ?_, fun i ↦ hsol.init_eq i,
    fun i ↦ (hsol.dt_memLp i).mono_measure hres,
    fun i ↦ (hsol.hasWeakLineDerivOn i).mono hsub⟩
  · have hzero : ∀ r, r ∉ Ioo 0 t → r ∈ Ioo 0 T →
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          TauCeti.W1p.value (c i r) x * deriv (fun τ ↦ φ (x, τ)) r) = 0 ∧
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          inner ℝ (Real.sqrt (TauCeti.W1p.value (c i r) x) • m i r x)
            (gradient (fun y ↦ φ (y, r)) x)) = 0 := fun r hr_not hr_mem ↦ by
      have htr : t ≤ r := by
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hr_not
        rcases hr_not with hle | hge
        · exact False.elim (hr_mem.1.not_ge hle)
        · exact hge
      have hbr : b < r := hbt.trans_le htr
      have hd0 : ∀ x, deriv (fun τ ↦ φ (x, τ)) r = 0 := fun x ↦ by
        have hev : (fun τ ↦ φ (x, τ)) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hbr) fun τ hτ ↦
            hφ0 x τ fun hIcc ↦ hτ.not_ge hIcc.2
        rw [hev.deriv_eq, deriv_const]
      have hg0 : ∀ x, gradient (fun y ↦ φ (y, r)) x = 0 := fun x ↦ by
        have heq : (fun y ↦ φ (y, r)) = Function.const _ (0 : ℝ) := funext fun y ↦
          hφ0 y r fun hIcc ↦ hbr.not_ge hIcc.2
        rw [heq, gradient_const]
      simp [hd0, hg0]
    have h1 : (∫ r in Ioo 0 t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          TauCeti.W1p.value (c i r) x * deriv (fun τ ↦ φ (x, τ)) r) =
        ∫ r in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          TauCeti.W1p.value (c i r) x * deriv (fun τ ↦ φ (x, τ)) r := by
      rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      by_cases hrt : r ∈ Ioo 0 t
      · exact indicator_of_mem hrt _
      · rw [indicator_of_notMem hrt, (hzero r hrt hr).1]
    have h2 : (∫ r in Ioo 0 t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          inner ℝ (Real.sqrt (TauCeti.W1p.value (c i r) x) • m i r x)
            (gradient (fun y ↦ φ (y, r)) x)) =
        ∫ r in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          inner ℝ (Real.sqrt (TauCeti.W1p.value (c i r) x) • m i r x)
            (gradient (fun y ↦ φ (y, r)) x) := by
      rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      by_cases hrt : r ∈ Ioo 0 t
      · exact indicator_of_mem hrt _
      · rw [indicator_of_notMem hrt, (hzero r hrt hr).2]
    rw [h1, h2]
    exact hsol.pde.weak_eq i φ hφ ⟨a, b, ha, hab, hbt.trans_le htT, hφ0⟩
  · have hae := ae_restrict_of_ae_restrict_of_subset hsub (hsol.value_ae_eq_w i)
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with r hr hmem
    rw [hr, projIcc_of_mem hT.le (Ioo_subset_Icc_self (hsub hmem)),
      projIcc_of_mem ht0.le (Ioo_subset_Icc_self hmem)]
    rfl

end WeakSolution

/-! ### Remark 1: boundary-term weak formulation -/

section Remark1

/-- Boundary-term weak formulation for any `C¹` space-time test function `ψ : ℝ^N × ℝ → ℝ`,
including endpoint traces at `t = 0` (`c₀`) and `t = T`. -/
theorem remark_1_boundary_weak_form {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} {hT : 0 < T} {D : Fin n → Fin n → ℝ}
    {c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hsol : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w)
    (i : Fin n) {ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (w i ⟨T, right_mem_Icc.mpr hT.le⟩ : _ → ℝ) x * ψ (x, T)) -
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (c₀ i : _ → ℝ) x * ψ (x, 0)) -
    (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (c i t) x * deriv (fun τ ↦ ψ (x, τ)) t) -
    (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      inner ℝ (Real.sqrt (TauCeti.W1p.value (c i t) x) • m i t x)
        (gradient (fun y ↦ ψ (y, t)) x)) = 0 := by
  obtain ⟨U, hU_val, hU_dt, hU_w⟩ := hsol.exists_evolutionSpace i
  have hibp := evolutionSpace_remark_ibp hΩ hT (hsol.pde.c_memLp i) (hsol.pde.c_mem_Icc_ae i)
    hU_val hU_dt hψ
  simpa only [hU_w, hsol.init_eq i] using hibp

end Remark1

/-! ### Boltzmann entropy functional -/

section BoltzmannEntropy

/-- Scalar Boltzmann entropy integrand `s ↦ s (ln s - 1)`, extended by `0` on `(-∞, 0]`. -/
def boltzmannIntegrand (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else s * (Real.log s - 1)

/-- Unfolding equality for `boltzmannIntegrand`. -/
theorem boltzmannIntegrand_def (s : ℝ) :
    boltzmannIntegrand s = if s ≤ 0 then 0 else s * (Real.log s - 1) := by
  rw [boltzmannIntegrand]

/-- `boltzmannIntegrand s = max 0 s * Real.log (max 0 s) - max 0 s` everywhere on `ℝ`. -/
theorem boltzmannIntegrand_eq_max (s : ℝ) :
    boltzmannIntegrand s = max 0 s * Real.log (max 0 s) - max 0 s := by
  by_cases hs : s ≤ 0
  · simp [boltzmannIntegrand_def, hs]
  · simp [boltzmannIntegrand_def, hs, max_eq_right (not_le.mp hs).le, mul_sub_one]

/-- On `[0, ∞)`, `boltzmannIntegrand s = s * (Real.log s - 1)`. -/
theorem boltzmannIntegrand_eq_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    boltzmannIntegrand s = s * (Real.log s - 1) := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [boltzmannIntegrand_def]
  · simp [boltzmannIntegrand_def, hpos.not_ge]

/-- Global continuity of `boltzmannIntegrand` on `ℝ` (incorporating `lim_{s → 0⁺} s ln s = 0`). -/
theorem continuous_boltzmannIntegrand : Continuous boltzmannIntegrand := by
  have heq : boltzmannIntegrand = fun s ↦ max 0 s * Real.log (max 0 s) - max 0 s :=
    funext boltzmannIntegrand_eq_max
  rw [heq]
  exact (Real.continuous_mul_log.sub continuous_id).comp (continuous_const.max continuous_id)

/-- Nonpositivity of `boltzmannIntegrand` for `s ≤ 1`. -/
theorem boltzmannIntegrand_nonpos {s : ℝ} (hs : s ≤ 1) : boltzmannIntegrand s ≤ 0 := by
  rw [boltzmannIntegrand_def]
  split_ifs with h0
  · exact le_rfl
  · exact mul_nonpos_of_nonneg_of_nonpos (not_le.mp h0).le
      (sub_nonpos.mpr ((Real.log_nonpos (not_le.mp h0).le hs).trans zero_le_one))

/-- Uniform bound `|boltzmannIntegrand s| ≤ 1` for all `s ≤ 1`. -/
theorem abs_boltzmannIntegrand_le_one {s : ℝ} (hs : s ≤ 1) : |boltzmannIntegrand s| ≤ 1 := by
  refine abs_le.mpr ⟨?_, (boltzmannIntegrand_nonpos hs).trans zero_le_one⟩
  rw [boltzmannIntegrand_def]
  split_ifs with h0
  · linarith
  · have hs0 : 0 < s := not_le.mp h0
    have hlog : Real.log s⁻¹ ≤ s⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)
    have hmul : s * Real.log s⁻¹ ≤ s * (s⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog hs0.le
    rw [Real.log_inv, mul_neg, mul_sub, mul_inv_cancel₀ hs0.ne', mul_one] at hmul
    linarith

/-- Boltzmann entropy functional `H(c) = ∑ i, ∫_Ω cᵢ (ln cᵢ - 1) dx`. -/
def boltzmannEntropy {N n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (c : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) : ℝ :=
  ∑ i, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), boltzmannIntegrand ((c i : _ → ℝ) x)

/-- Unfolding equality for `boltzmannEntropy`. -/
theorem boltzmannEntropy_def {N n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (c : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    boltzmannEntropy Ω c =
      ∑ i, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), boltzmannIntegrand ((c i : _ → ℝ) x) := by
  rw [boltzmannEntropy]

/-- Nonpositivity `H(c) ≤ 0` whenever `cᵢ ≤ 1` a.e. in `Ω`. -/
theorem boltzmannEntropy_nonpos {N n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {c : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hc : ∀ i, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (c i : _ → ℝ) x ≤ 1) :
    boltzmannEntropy Ω c ≤ 0 := by
  rw [boltzmannEntropy_def]
  refine Finset.sum_nonpos fun i _ ↦ integral_nonpos_of_ae ?_
  filter_upwards [hc i] with x hx
  exact boltzmannIntegrand_nonpos hx

/-- Congruence of `boltzmannEntropy` under a.e. equality on `Ω`. -/
theorem boltzmannEntropy_congr_ae {N n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {c₁ c₂ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hc : ∀ i, (c₁ i : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      (c₂ i : _ → ℝ)) :
    boltzmannEntropy Ω c₁ = boltzmannEntropy Ω c₂ := by
  rw [boltzmannEntropy_def, boltzmannEntropy_def]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  filter_upwards [hc i] with x hx
  rw [hx]

/-- Continuity of `boltzmannEntropy` under `L²(Ω)` convergence along uniformly `[0, 1]`-bounded
sequences on bounded `Ω`. -/
theorem tendsto_boltzmannEntropy_of_tendsto_Lp {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {u : ℕ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {u₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hu : ∀ i, Tendsto (fun k ↦ u k i) atTop (𝓝 (u₀ i)))
    (hbd : ∀ k i, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (u k i : _ → ℝ) x ≤ 1) :
    Tendsto (fun k ↦ boltzmannEntropy Ω (u k)) atTop (𝓝 (boltzmannEntropy Ω u₀)) := by
  have := isFiniteMeasure_of_isBounded_weak hΩ
  simp only [boltzmannEntropy_def]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, _, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((hu i).comp hns)).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun _ ↦ continuous_boltzmannIntegrand.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
    (integrable_const _) (fun j ↦ ?_) ?_
  · filter_upwards [hbd (ns (ms j)) i] with x hx
    exact abs_boltzmannIntegrand_le_one hx
  · filter_upwards [hae] with x hx
    exact (continuous_boltzmannIntegrand.continuousAt.tendsto.comp hx)

end BoltzmannEntropy

end Papers.arxiv_2407_10134

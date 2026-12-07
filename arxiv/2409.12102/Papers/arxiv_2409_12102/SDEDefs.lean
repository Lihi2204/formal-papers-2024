module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Vector SDE Solution Predicate, Coefficient Regularity, and $L^2$ Helpers

This module defines Euclidean vector and Frobenius matrix norms, the multidimensional Itô SDE
solution predicate `IsSDESolution`, the linear growth and repaired Lipschitz regularity
conditions corresponding to eqs. (2.22)–(2.23) of Vivek Kaushik, *Cyclicity Analysis of the
Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`), the literal drift-only Lipschitz predicate
`HasSDELiteralLipschitz`, and reusable predictability and $L^2$ Itô-integral helper lemmas.

## Main declarations

- **Norms**: `vecEuclidNorm`, `vecEuclidNorm_def`, `matFrobNorm`, `matFrobNorm_def`,
  `sq_vecEuclidNorm`, `sq_matFrobNorm`.
- **SDE solution & regularity predicates**: `IsSDESolution`, `isSDESolution_def`,
  `isSDESolution_iff`, `IsSDESolution.integrable_integral_sum_sq`, `HasSDELinearGrowth`,
  `hasSDELinearGrowth_def`, `hasSDELinearGrowth_iff`, `HasSDELipschitz`, `hasSDELipschitz_def`,
  `hasSDELipschitz_iff`, `HasSDELiteralLipschitz`, `hasSDELiteralLipschitz_def`,
  `hasSDELiteralLipschitz_iff`.
- **Reusable $L^2$ & predictability lemmas**: `isStronglyPredictable_comp_vec`,
  `brownianIntegrable_of_uniform_L2`, `ae_integrableOn_and_continuous_Ioc`,
  `memLp_and_integral_sq_Ioc_le`, `memLp_and_integral_sq_sum_ito_le`,
  `brownianIntegrable_drift_diff_of_L2`.

## Source correspondence

Corresponds to `Chapter2/ch2-preliminaries.tex`
(`arXiv:2409.12102v1`, §2.4, eqs. (2.20)–(2.23) and Theorem 2.5).

## Formalization notes

In `arXiv:2409.12102v1`, Theorem 2.5 eq. (2.23) omits the diffusion Lipschitz term
`‖σ(t, z) - σ(t, y)‖_F`. Here `HasSDELipschitz` states the repaired joint drift-diffusion
Lipschitz condition (per Øksendal, Theorem 5.2.1), while `HasSDELiteralLipschitz` records the
literal drift-only condition from eq. (2.23).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_12102

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Euclidean Vector Norm and Frobenius Matrix Norm -/

section Norms

/-- Euclidean 2-norm `‖y‖ = √(∑ i, (y i)²)` on `Fin N → ℝ`. -/
def vecEuclidNorm {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin N, (y i) ^ 2)

/-- Definitional unfolding of `vecEuclidNorm`. -/
theorem vecEuclidNorm_def {N : ℕ} (y : Fin N → ℝ) :
    vecEuclidNorm y = Real.sqrt (∑ i : Fin N, (y i) ^ 2) := by rfl

/-- Nonnegativity of `vecEuclidNorm`. -/
theorem vecEuclidNorm_nonneg {N : ℕ} (y : Fin N → ℝ) : 0 ≤ vecEuclidNorm y :=
  Real.sqrt_nonneg _

/-- The Euclidean norm of the zero vector vanishes. -/
@[simp]
theorem vecEuclidNorm_zero {N : ℕ} : vecEuclidNorm (0 : Fin N → ℝ) = 0 := by
  simp [vecEuclidNorm_def]

/-- Squared Euclidean 2-norm equals the sum of squared coordinates. -/
@[simp]
theorem sq_vecEuclidNorm {N : ℕ} (y : Fin N → ℝ) :
    (vecEuclidNorm y) ^ 2 = ∑ i : Fin N, (y i) ^ 2 := by
  rw [vecEuclidNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Every squared coordinate is bounded by the squared Euclidean norm. -/
theorem sq_apply_le_sq_vecEuclidNorm {N : ℕ} (y : Fin N → ℝ) (i : Fin N) :
    (y i) ^ 2 ≤ (vecEuclidNorm y) ^ 2 := by
  rw [sq_vecEuclidNorm]
  exact Finset.single_le_sum (f := fun j ↦ (y j) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- The Euclidean norm is bounded by the `ℓ¹` sum of coordinate magnitudes. -/
theorem vecEuclidNorm_le_sum_abs {N : ℕ} (y : Fin N → ℝ) :
    vecEuclidNorm y ≤ ∑ i : Fin N, |y i| := by
  rw [vecEuclidNorm_def]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  have hsq : ∑ i : Fin N, (y i) ^ 2 = ∑ i : Fin N, |y i| ^ 2 := by
    simp only [sq_abs]
  rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)

/-- Frobenius norm `‖A‖_F = √(∑ i, ∑ m, (A i m)²)` on `Matrix (Fin N) (Fin M) ℝ`. -/
def matFrobNorm {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin N, ∑ m : Fin M, (A i m) ^ 2)

/-- Definitional unfolding of `matFrobNorm`. -/
theorem matFrobNorm_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    matFrobNorm A = Real.sqrt (∑ i : Fin N, ∑ m : Fin M, (A i m) ^ 2) := by rfl

/-- Nonnegativity of `matFrobNorm`. -/
theorem matFrobNorm_nonneg {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : 0 ≤ matFrobNorm A :=
  Real.sqrt_nonneg _

/-- The Frobenius norm of the zero matrix vanishes. -/
@[simp]
theorem matFrobNorm_zero {N M : ℕ} : matFrobNorm (0 : Matrix (Fin N) (Fin M) ℝ) = 0 := by
  simp [matFrobNorm_def]

/-- Squared Frobenius norm equals the double sum of squared entries. -/
@[simp]
theorem sq_matFrobNorm {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    (matFrobNorm A) ^ 2 = ∑ i : Fin N, ∑ m : Fin M, (A i m) ^ 2 := by
  rw [matFrobNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Every squared matrix entry is bounded by the squared Frobenius norm. -/
theorem sq_entry_le_sq_matFrobNorm {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (i : Fin N)
    (m : Fin M) : (A i m) ^ 2 ≤ (matFrobNorm A) ^ 2 := by
  rw [sq_matFrobNorm]
  exact (Finset.single_le_sum (f := fun k ↦ (A i k) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ m)).trans
    (Finset.single_le_sum (f := fun j ↦ ∑ k : Fin M, (A j k) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

end Norms

/-! ### 2. Vector SDE Solution and Coefficient Regularity Predicates -/

section Predicates

/-- A vector process `X : ℝ≥0 → Ω → Fin N → ℝ` is a strong `L²` solution of the $N$-dimensional
Itô SDE $dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,dW_t$ with initial vector `X₀` if every coordinate
$X^{(i)}$ is an `IsMultiItoProcess` driven by $W$ with initial value $X_0^{(i)}$, drift
$b^{(i)}(s, X_s)$, and diffusion coefficients $(\sigma_{i,m}(s, X_s))_{m}$. -/
def IsSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P)
    (b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ)
    (X₀ : Ω → Fin N → ℝ) (X : ℝ≥0 → Ω → Fin N → ℝ) : Prop :=
  ∀ i : Fin N, IsMultiItoProcess ℱ W P hW
    (fun t ω ↦ X t ω i) (fun ω ↦ X₀ ω i)
    (fun s ω ↦ b s (X s ω) i) (fun m s ω ↦ σ s (X s ω) i m)

/-- Definitional unfolding of `IsSDESolution`. -/
theorem isSDESolution_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P)
    (b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ)
    (X₀ : Ω → Fin N → ℝ) (X : ℝ≥0 → Ω → Fin N → ℝ) :
    IsSDESolution ℱ W P hW b σ X₀ X =
      (∀ i : Fin N, IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ X t ω i) (fun ω ↦ X₀ ω i)
        (fun s ω ↦ b s (X s ω) i) (fun m s ω ↦ σ s (X s ω) i m)) := by rfl

/-- Definitional `↔` characterization of `IsSDESolution`. -/
@[grind =]
theorem isSDESolution_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P}
    {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ}
    {X₀ : Ω → Fin N → ℝ} {X : ℝ≥0 → Ω → Fin N → ℝ} :
    IsSDESolution ℱ W P hW b σ X₀ X ↔
      ∀ i : Fin N, IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ X t ω i) (fun ω ↦ X₀ ω i)
        (fun s ω ↦ b s (X s ω) i) (fun m s ω ↦ σ s (X s ω) i m) := by rfl

section SolutionProjections

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P}
  {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
  {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ}
  {X₀ : Ω → Fin N → ℝ} {X : ℝ≥0 → Ω → Fin N → ℝ}

/-- Coordinate `IsMultiItoProcess` projection of an `IsSDESolution`. -/
theorem IsSDESolution.isMultiItoProcess (h : IsSDESolution ℱ W P hW b σ X₀ X) (i : Fin N) :
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ X t ω i) (fun ω ↦ X₀ ω i)
      (fun s ω ↦ b s (X s ω) i) (fun m s ω ↦ σ s (X s ω) i m) :=
  isSDESolution_iff.mp h i

/-- Strong `ℱ 0`-measurability of coordinate `i` of the initial condition `X₀`. -/
theorem IsSDESolution.stronglyMeasurable_init (h : IsSDESolution ℱ W P hW b σ X₀ X) (i : Fin N) :
    StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) :=
  (h.isMultiItoProcess i).stronglyMeasurable_init

/-- `L²(P)` membership of coordinate `i` of the initial condition `X₀`. -/
theorem IsSDESolution.memLp_init (h : IsSDESolution ℱ W P hW b σ X₀ X) (i : Fin N) :
    MemLp (fun ω ↦ X₀ ω i) 2 P :=
  (h.isMultiItoProcess i).memLp_init

/-- Every coordinate of an SDE solution is strongly predictable. -/
theorem IsSDESolution.isStronglyPredictable (h : IsSDESolution ℱ W P hW b σ X₀ X) (i : Fin N) :
    IsStronglyPredictable ℱ (fun t ω ↦ X t ω i) :=
  (h.isMultiItoProcess i).isStronglyPredictable_X

/-- Every coordinate of an SDE solution has almost surely continuous sample paths. -/
theorem IsSDESolution.ae_continuous (h : IsSDESolution ℱ W P hW b σ X₀ X) (i : Fin N) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω i) :=
  (h.isMultiItoProcess i).ae_continuous_X

/-- Every coordinate of an SDE solution belongs to `L²(P)` at every time `t`. -/
theorem IsSDESolution.memLp (h : IsSDESolution ℱ W P hW b σ X₀ X) (i : Fin N) (t : ℝ≥0) :
    MemLp (fun ω ↦ X t ω i) 2 P :=
  (h.isMultiItoProcess i).memLp_X t

/-- `BrownianIntegrable` regularity of the drift coordinate `b_i(s, X_s)`. -/
theorem IsSDESolution.brownianIntegrable_drift (h : IsSDESolution ℱ W P hW b σ X₀ X) (i : Fin N) :
    BrownianIntegrable ℱ P (fun s ω ↦ b s (X s ω) i) :=
  (h.isMultiItoProcess i).brownianIntegrable_drift

/-- `BrownianIntegrable` regularity of the diffusion entry `σ_{i,m}(s, X_s)`. -/
theorem IsSDESolution.brownianIntegrable_diff (h : IsSDESolution ℱ W P hW b σ X₀ X)
    (i : Fin N) (m : Fin M) :
    BrownianIntegrable ℱ P (fun s ω ↦ σ s (X s ω) i m) :=
  (h.isMultiItoProcess i).brownianIntegrable_diff m

/-- Almost-sure integral equation for coordinate `i` of an SDE solution at time `t`. -/
theorem IsSDESolution.ae_eq (h : IsSDESolution ℱ W P hW b σ X₀ X) (i : Fin N) (t : ℝ≥0) :
    (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦
      X₀ ω i + (∫ s in Set.Ioc 0 t, b s (X s ω) i ∂nnvolume) +
        ∑ m : Fin M, (hW m).itoIntegral (fun s ω' ↦ σ s (X s ω') i m) t ω :=
  (h.isMultiItoProcess i).ae_eq t

/-- Every SDE solution is square-integrable on every compact horizon `[0, T]`:
$\mathbb{E}\bigl[\int_0^T \|X_s\|^2\,ds\bigr] < \infty$. -/
theorem IsSDESolution.integrable_integral_sum_sq [IsProbabilityMeasure P]
    (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (h : IsSDESolution ℱ W P hW b σ X₀ X) (T : ℝ≥0) :
    Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, ∑ i : Fin N, (X s ω i) ^ 2 ∂nnvolume) P := by
  have hprod : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ i : Fin N, (X p.1 p.2 i) ^ 2)
      ((timeMeasure T).prod P) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      ((h.isMultiItoProcess i).memLp_timeMeasure hW_cont T).integrable_sq
  simpa only [timeMeasure_eq_nnvolume_restrict] using hprod.integral_prod_right

/-- Strong `ℱ t`-measurability of `ω ↦ X t ω` as a `Fin N → ℝ`-valued random vector. -/
theorem IsSDESolution.stronglyMeasurable_eval (h : IsSDESolution ℱ W P hW b σ X₀ X) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (X t) := by
  let _ : MeasurableSpace Ω := ℱ t
  exact (measurable_pi_iff.mpr fun i ↦
    ((h.isStronglyPredictable i).stronglyAdapted t).measurable).stronglyMeasurable

/-- Almost-sure sample-path continuity of `t ↦ X t ω` as a `Fin N → ℝ`-valued process. -/
theorem IsSDESolution.ae_continuous_vec (h : IsSDESolution ℱ W P hW b σ X₀ X) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
  filter_upwards [ae_all_iff.mpr fun i : Fin N ↦ h.ae_continuous i] with ω hω
  exact continuous_pi hω

end SolutionProjections

/-- Linear growth condition (eq. (2.22) of `arXiv:2409.12102v1`):
$\|b(t, y)\| + \|\sigma(t, y)\|_F \le C (1 + \|y\|)$ for all $t \ge 0$ and $y \in \mathbb{R}^N$. -/
def HasSDELinearGrowth {N M : ℕ}
    (b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ) (C : ℝ) : Prop :=
  ∀ (t : ℝ≥0) (y : Fin N → ℝ),
    vecEuclidNorm (b t y) + matFrobNorm (σ t y) ≤ C * (1 + vecEuclidNorm y)

/-- Definitional unfolding of `HasSDELinearGrowth`. -/
theorem hasSDELinearGrowth_def {N M : ℕ}
    (b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ) (C : ℝ) :
    HasSDELinearGrowth b σ C =
      (∀ (t : ℝ≥0) (y : Fin N → ℝ),
        vecEuclidNorm (b t y) + matFrobNorm (σ t y) ≤ C * (1 + vecEuclidNorm y)) := by rfl

/-- Definitional `↔` characterization of `HasSDELinearGrowth`. -/
@[grind =]
theorem hasSDELinearGrowth_iff {N M : ℕ}
    {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ} {C : ℝ} :
    HasSDELinearGrowth b σ C ↔
      ∀ (t : ℝ≥0) (y : Fin N → ℝ),
        vecEuclidNorm (b t y) + matFrobNorm (σ t y) ≤ C * (1 + vecEuclidNorm y) := by rfl

/-- Squared form of `HasSDELinearGrowth`:
$\sum_i b_i(t, y)^2 + \sum_{i,m} \sigma_{i,m}(t, y)^2 \le 2 C^2 (1 + \sum_i y_i^2)$. -/
theorem HasSDELinearGrowth.sq_sum_le {N M : ℕ}
    {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ} {C : ℝ}
    (h : HasSDELinearGrowth b σ C) (t : ℝ≥0) (y : Fin N → ℝ) :
    (∑ i : Fin N, (b t y i) ^ 2) + (∑ i : Fin N, ∑ m : Fin M, (σ t y i m) ^ 2) ≤
      2 * C ^ 2 * (1 + ∑ i : Fin N, (y i) ^ 2) := by
  have hb := vecEuclidNorm_nonneg (b t y)
  have hσ := matFrobNorm_nonneg (σ t y)
  have h1 : (vecEuclidNorm (b t y) + matFrobNorm (σ t y)) ^ 2 ≤
      (C * (1 + vecEuclidNorm y)) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg hb hσ) (hasSDELinearGrowth_iff.mp h t y) 2
  have h2 : (vecEuclidNorm (b t y)) ^ 2 + (matFrobNorm (σ t y)) ^ 2 ≤
      (vecEuclidNorm (b t y) + matFrobNorm (σ t y)) ^ 2 := by
    nlinarith
  have h3 : (1 + vecEuclidNorm y) ^ 2 ≤ 2 * (1 + (vecEuclidNorm y) ^ 2) := by
    nlinarith [sq_nonneg (1 - vecEuclidNorm y)]
  rw [← sq_vecEuclidNorm, ← sq_matFrobNorm, ← sq_vecEuclidNorm]
  nlinarith [sq_nonneg C]

/-- Repaired joint Lipschitz condition (eq. (2.23) of `arXiv:2409.12102v1` together with the
diffusion Lipschitz term per Øksendal, Theorem 5.2.1):
$\|b(t, z) - b(t, y)\| + \|\sigma(t, z) - \sigma(t, y)\|_F \le D \|z - y\|$. -/
def HasSDELipschitz {N M : ℕ}
    (b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ) (D : ℝ) : Prop :=
  ∀ (t : ℝ≥0) (y z : Fin N → ℝ),
    vecEuclidNorm (b t z - b t y) + matFrobNorm (σ t z - σ t y) ≤ D * vecEuclidNorm (z - y)

/-- Definitional unfolding of `HasSDELipschitz`. -/
theorem hasSDELipschitz_def {N M : ℕ}
    (b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ) (D : ℝ) :
    HasSDELipschitz b σ D =
      (∀ (t : ℝ≥0) (y z : Fin N → ℝ),
        vecEuclidNorm (b t z - b t y) + matFrobNorm (σ t z - σ t y) ≤
          D * vecEuclidNorm (z - y)) := by rfl

/-- Definitional `↔` characterization of `HasSDELipschitz`. -/
@[grind =]
theorem hasSDELipschitz_iff {N M : ℕ}
    {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ} {D : ℝ} :
    HasSDELipschitz b σ D ↔
      ∀ (t : ℝ≥0) (y z : Fin N → ℝ),
        vecEuclidNorm (b t z - b t y) + matFrobNorm (σ t z - σ t y) ≤
          D * vecEuclidNorm (z - y) := by rfl

/-- Squared form of `HasSDELipschitz`:
$\sum_i (b_i(t, z) - b_i(t, y))^2 + \sum_{i,m} (\sigma_{i,m}(t, z) - \sigma_{i,m}(t, y))^2
\le D^2 \sum_i (z_i - y_i)^2$. -/
theorem HasSDELipschitz.sq_sum_le {N M : ℕ}
    {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ} {D : ℝ}
    (h : HasSDELipschitz b σ D) (t : ℝ≥0) (y z : Fin N → ℝ) :
    (∑ i : Fin N, (b t z i - b t y i) ^ 2) +
        (∑ i : Fin N, ∑ m : Fin M, (σ t z i m - σ t y i m) ^ 2) ≤
      D ^ 2 * ∑ i : Fin N, (z i - y i) ^ 2 := by
  have hb := vecEuclidNorm_nonneg (b t z - b t y)
  have hσ := matFrobNorm_nonneg (σ t z - σ t y)
  have h1 : (vecEuclidNorm (b t z - b t y) + matFrobNorm (σ t z - σ t y)) ^ 2 ≤
      (D * vecEuclidNorm (z - y)) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg hb hσ) (hasSDELipschitz_iff.mp h t y z) 2
  have h2 : (vecEuclidNorm (b t z - b t y)) ^ 2 + (matFrobNorm (σ t z - σ t y)) ^ 2 ≤
      (vecEuclidNorm (b t z - b t y) + matFrobNorm (σ t z - σ t y)) ^ 2 := by
    nlinarith
  have h3 : (vecEuclidNorm (b t z - b t y)) ^ 2 = ∑ i : Fin N, (b t z i - b t y i) ^ 2 := by
    simp [sq_vecEuclidNorm]
  have h4 : (matFrobNorm (σ t z - σ t y)) ^ 2 =
      ∑ i : Fin N, ∑ m : Fin M, (σ t z i m - σ t y i m) ^ 2 := by
    simp [sq_matFrobNorm]
  have h5 : (vecEuclidNorm (z - y)) ^ 2 = ∑ i : Fin N, (z i - y i) ^ 2 := by
    simp [sq_vecEuclidNorm]
  rw [← h3, ← h4, ← h5]; nlinarith

/-- Literal eq. (2.23) of `arXiv:2409.12102v1` (drift-only Lipschitz condition, omitting the
diffusion Lipschitz term $\|\sigma(t, z) - \sigma(t, y)\|_F$). -/
def HasSDELiteralLipschitz {N M : ℕ}
    (b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ))
    (_σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ) (D : ℝ) : Prop :=
  ∀ (t : ℝ≥0) (y z : Fin N → ℝ),
    vecEuclidNorm (b t z - b t y) ≤ D * vecEuclidNorm (z - y)

/-- Definitional unfolding of `HasSDELiteralLipschitz`. -/
theorem hasSDELiteralLipschitz_def {N M : ℕ}
    (b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ) (D : ℝ) :
    HasSDELiteralLipschitz b σ D =
      (∀ (t : ℝ≥0) (y z : Fin N → ℝ),
        vecEuclidNorm (b t z - b t y) ≤ D * vecEuclidNorm (z - y)) := by rfl

/-- Definitional `↔` characterization of `HasSDELiteralLipschitz`. -/
@[grind =]
theorem hasSDELiteralLipschitz_iff {N M : ℕ}
    {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ} {D : ℝ} :
    HasSDELiteralLipschitz b σ D ↔
      ∀ (t : ℝ≥0) (y z : Fin N → ℝ),
        vecEuclidNorm (b t z - b t y) ≤ D * vecEuclidNorm (z - y) := by rfl

end Predicates

/-! ### 3. General Predictability, Time-Integral, and Multi-Itô `L²` Helpers -/

section GeneralHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- Composing a jointly measurable scalar function with a coordinatewise strongly predictable
`Fin N`-valued process yields a strongly predictable scalar process. -/
theorem isStronglyPredictable_comp_vec {N : ℕ}
    {X : ℝ≥0 → Ω → Fin N → ℝ}
    (hX : ∀ i : Fin N, IsStronglyPredictable ℱ (fun t ω ↦ X t ω i))
    {f : ℝ≥0 × (Fin N → ℝ) → ℝ} (hf : Measurable f) :
    IsStronglyPredictable ℱ (fun t ω ↦ f (t, X t ω)) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hvec : Measurable (fun p : ℝ≥0 × Ω ↦ X p.1 p.2) :=
    measurable_pi_iff.mpr fun i ↦ (hX i).measurable
  exact (hf.comp (ℱ.measurable_fst_predictable.prodMk hvec)).stronglyMeasurable

/-- A strongly predictable process whose second moments are uniformly bounded on every compact
horizon `[0, T]` is `BrownianIntegrable`. -/
theorem brownianIntegrable_of_uniform_L2 [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable ℱ H)
    (hL2 : ∀ T : ℝ≥0, ∃ B : ℝ, ∀ s ≤ T, MemLp (H s) 2 P ∧ ∫ ω, (H s ω) ^ 2 ∂P ≤ B) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨B, hB⟩ := hL2 T
  have hm : AEStronglyMeasurable (Function.uncurry H) ((timeMeasure T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ⟨hm.pow 2, ?_⟩
  rw [HasFiniteIntegral,
    lintegral_prod (fun a ↦ ‖Function.uncurry H a ^ 2‖ₑ) (hm.pow 2).eNorm]
  have hle_tot :
      ∫⁻ s, ∫⁻ ω, ‖(H s ω) ^ 2‖ₑ ∂P ∂(timeMeasure T) ≤
        ENNReal.ofReal (max 0 B) * (timeMeasure T) Set.univ := by
    rw [← lintegral_const]; refine lintegral_mono_ae ?_
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨hmem, hle⟩ := hB s hs.2
    rw [show ∫⁻ ω, ‖(H s ω) ^ 2‖ₑ ∂P = ENNReal.ofReal (∫ ω, (H s ω) ^ 2 ∂P) by
      rw [ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hle.trans (le_max_right _ _))
  exact hle_tot.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

/-- Almost surely, a `BrownianIntegrable` process is integrable on `(0, T]` for every `T` and its
indefinite Lebesgue integral `t ↦ ∫ s in Ioc 0 t, H s ω` is continuous. -/
theorem ae_integrableOn_and_continuous_Ioc [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, (∀ T : ℝ≥0, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 T) nnvolume) ∧
      Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) := by
  have hnat (n : ℕ) :
      ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 (n : ℝ≥0)) nnvolume := by
    filter_upwards [((hH.memLp_timeMeasure (n : ℝ≥0)).integrable one_le_two).prod_left_ae]
      with ω hω
    simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
      Function.uncurry_apply_pair] using hω
  filter_upwards [ae_all_iff.mpr hnat] with ω hω
  have hint : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 T) nnvolume := fun T ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge T
    exact (hω n).mono_set (Set.Ioc_subset_Ioc_right hn)
  exact ⟨hint, continuous_integral_Ioc_of_forall_integrable hint⟩

/-- `L²(P)` membership and Cauchy–Schwarz bound for `ω ↦ ∫ s in Ioc 0 T, |H s ω|`. -/
theorem memLp_and_integral_sq_Ioc_abs_le [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) 2 P ∧
      ∫ ω, (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2 ∂P ≤
        (T : ℝ) * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
  have hsq_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure T).prod P) :=
    (hH.memLp_timeMeasure T).integrable_sq
  have hsq_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hsq_prod.integral_prod_right
  have habs_meas : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) P := by
    have habs_prod : Integrable (fun p : ℝ≥0 × Ω ↦ |H p.1 p.2|) ((timeMeasure T).prod P) :=
      ((hH.memLp_timeMeasure T).integrable one_le_two).abs
    simpa only [timeMeasure_eq_nnvolume_restrict] using
      habs_prod.integral_prod_right.aestronglyMeasurable
  have hae_cs : ∀ᵐ ω ∂P,
      (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2 ≤
        (T : ℝ) * ∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume := by
    filter_upwards [hsq_prod.prod_left_ae,
      ((hH.memLp_timeMeasure T).integrable one_le_two).prod_left_ae] with ω hωsq hωm
    exact sq_setIntegral_Ioc_abs_le
      ((memLp_two_iff_integrable_sq hωm.aestronglyMeasurable).mpr hωsq)
  have hsq_le : Integrable (fun ω ↦ (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2) P :=
    (hsq_int.const_mul (T : ℝ)).mono' (habs_meas.pow 2) (hae_cs.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
  refine ⟨(memLp_two_iff_integrable_sq habs_meas).mpr hsq_le, ?_⟩
  calc ∫ ω, (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2 ∂P
      ≤ ∫ ω, (T : ℝ) * (∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ∂P :=
        integral_mono_ae hsq_le (hsq_int.const_mul (T : ℝ)) hae_cs
    _ = (T : ℝ) * ∫ ω, (∫ s, (H s ω) ^ 2 ∂(timeMeasure T)) ∂P := by
        rw [integral_const_mul]; simp only [timeMeasure_eq_nnvolume_restrict]
    _ = (T : ℝ) * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
        rw [integral_prod_symm _ hsq_prod]

/-- `L²(P)` membership and Cauchy–Schwarz bound for `ω ↦ ∫ s in Ioc 0 t, H s ω`. -/
theorem memLp_and_integral_sq_Ioc_le [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) 2 P ∧
      ∫ ω, (∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) ^ 2 ∂P ≤
        (t : ℝ) * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
  obtain ⟨habs_lp, habs_le⟩ := memLp_and_integral_sq_Ioc_abs_le hH t
  have hle_pw (ω : Ω) :
      |∫ s in Set.Ioc 0 t, H s ω ∂nnvolume| ≤ ∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ H s ω)
  have hmem : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) 2 P :=
    habs_lp.mono
      ((((isStronglyPredictable_integral_Ioc hH.isStronglyPredictable).stronglyAdapted t).mono
        (ℱ.le t)).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        exact hle_pw ω)
  refine ⟨hmem, (integral_mono_ae hmem.integrable_sq habs_lp.integrable_sq
    (.of_forall fun ω ↦ by
      dsimp only; rw [← sq_abs (∫ s in Set.Ioc 0 t, H s ω ∂nnvolume)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hle_pw ω) 2)).trans habs_le⟩

/-- `L²(P)` membership and Itô-isometry bound for a finite sum of Brownian Itô integrals. -/
theorem memLp_and_integral_sq_sum_ito_le {M : ℕ}
    {W : Fin M → ℝ≥0 → Ω → ℝ} {hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P}
    (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    {H : Fin M → ℝ≥0 → Ω → ℝ} (hH : ∀ m, BrownianIntegrable ℱ P (H m)) (t : ℝ≥0) :
    MemLp (fun ω ↦ ∑ m : Fin M, (hW m).itoIntegral (H m) t ω) 2 P ∧
      ∫ ω, (∑ m : Fin M, (hW m).itoIntegral (H m) t ω) ^ 2 ∂P ≤
        (M : ℝ) * ∑ m : Fin M, ∫ p, (H m p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
  have hlp (m : Fin M) : MemLp ((hW m).itoIntegral (H m) t) 2 P :=
    (hW m).memLp_itoIntegral (hW_cont m) (hH m) t
  have hmem : MemLp (fun ω ↦ ∑ m : Fin M, (hW m).itoIntegral (H m) t ω) 2 P :=
    memLp_finsetSum Finset.univ fun m _ ↦ hlp m
  refine ⟨hmem, ?_⟩
  have hpw (ω : Ω) : (∑ m : Fin M, (hW m).itoIntegral (H m) t ω) ^ 2 ≤
      (M : ℝ) * ∑ m : Fin M, ((hW m).itoIntegral (H m) t ω) ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      sq_finset_sum_le_card_mul_sum_sq Finset.univ fun m : Fin M ↦ (hW m).itoIntegral (H m) t ω
  calc ∫ ω, (∑ m : Fin M, (hW m).itoIntegral (H m) t ω) ^ 2 ∂P
      ≤ ∫ ω, (M : ℝ) * ∑ m : Fin M, ((hW m).itoIntegral (H m) t ω) ^ 2 ∂P :=
        integral_mono_ae hmem.integrable_sq
          ((integrable_finsetSum Finset.univ fun m _ ↦ (hlp m).integrable_sq).const_mul _)
          (.of_forall hpw)
    _ = (M : ℝ) * ∑ m : Fin M, ∫ ω, ((hW m).itoIntegral (H m) t ω) ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ (hlp m).integrable_sq]
    _ = (M : ℝ) * ∑ m : Fin M, ∫ p, (H m p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
        congr 1; exact Finset.sum_congr rfl fun m _ ↦
          (hW m).integral_sq_itoIntegral (hW_cont m) (hH m) t

/-- Square root commutes with natural powers on nonnegative reals. -/
theorem sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx m), ih, pow_succ]

/-- Finite sums of `ℝ≥0∞`-valued sequences tending to `0` also tend to `0`. -/
theorem tendsto_finset_sum_zero {α : Type*} {s : Finset α} {f : α → ℕ → ℝ≥0∞}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∑ a ∈ s, f a m) atTop (𝓝 0) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    simpa only [add_zero] using (hf a (Finset.mem_cons_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- Under `HasSDELinearGrowth` and joint measurability, composing `b` or `σ` with a strongly
predictable, uniformly `L²`-bounded vector process yields `BrownianIntegrable` coordinates. -/
theorem brownianIntegrable_drift_diff_of_L2 [IsProbabilityMeasure P] {N M : ℕ}
    {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ} {C : ℝ}
    (hb_meas : Measurable (Function.uncurry b)) (hσ_meas : Measurable (Function.uncurry σ))
    (hgrowth : HasSDELinearGrowth b σ C) {X : ℝ≥0 → Ω → Fin N → ℝ}
    (hX_pred : ∀ i, IsStronglyPredictable ℱ (fun t ω ↦ X t ω i))
    (hX_L2 : ∀ T : ℝ≥0, ∃ B : ℝ, ∀ t ≤ T, ∀ i : Fin N,
      MemLp (fun ω ↦ X t ω i) 2 P ∧ ∫ ω, (X t ω i) ^ 2 ∂P ≤ B) :
    (∀ i : Fin N, BrownianIntegrable ℱ P (fun s ω ↦ b s (X s ω) i)) ∧
    (∀ i : Fin N, ∀ m : Fin M, BrownianIntegrable ℱ P (fun s ω ↦ σ s (X s ω) i m)) := by
  have hpred_b (i : Fin N) : IsStronglyPredictable ℱ (fun s ω ↦ b s (X s ω) i) :=
    isStronglyPredictable_comp_vec hX_pred ((measurable_pi_apply i).comp hb_meas)
  have hpred_σ (i : Fin N) (m : Fin M) : IsStronglyPredictable ℱ (fun s ω ↦ σ s (X s ω) i m) :=
    isStronglyPredictable_comp_vec hX_pred
      ((measurable_pi_apply m).comp ((measurable_pi_apply i).comp hσ_meas))
  have hdom {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H)
      (hsq : ∀ s ω, (H s ω) ^ 2 ≤ 2 * C ^ 2 * (1 + ∑ j : Fin N, (X s ω j) ^ 2)) :
      BrownianIntegrable ℱ P H :=
    brownianIntegrable_of_uniform_L2 hH fun T ↦ by
      obtain ⟨B, hB⟩ := hX_L2 T
      refine ⟨2 * C ^ 2 * (1 + (N : ℝ) * max 0 B), fun s hs ↦ ?_⟩
      have hdom_int : Integrable (fun ω ↦ 2 * C ^ 2 * (1 + ∑ j : Fin N, (X s ω j) ^ 2)) P :=
        ((integrable_const (1 : ℝ)).add
          (integrable_finsetSum Finset.univ fun j _ ↦ (hB s hs j).1.integrable_sq)).const_mul _
      have haesm : AEStronglyMeasurable (H s) P :=
        ((hH.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
      have hH_sq : Integrable (fun ω ↦ (H s ω) ^ 2) P :=
        hdom_int.mono' (haesm.pow 2) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq s ω)
      refine ⟨(memLp_two_iff_integrable_sq haesm).mpr hH_sq, ?_⟩
      calc ∫ ω, (H s ω) ^ 2 ∂P
          ≤ ∫ ω, 2 * C ^ 2 * (1 + ∑ j : Fin N, (X s ω j) ^ 2) ∂P :=
            integral_mono_ae hH_sq hdom_int (.of_forall fun ω ↦ hsq s ω)
        _ = 2 * C ^ 2 * (1 + ∑ j : Fin N, ∫ ω, (X s ω j) ^ 2 ∂P) := by
            rw [integral_const_mul, integral_add (integrable_const 1)
                (integrable_finsetSum Finset.univ fun j _ ↦ (hB s hs j).1.integrable_sq),
              integral_const, probReal_univ, smul_eq_mul, mul_one,
              integral_finsetSum Finset.univ fun j _ ↦ (hB s hs j).1.integrable_sq]
        _ ≤ 2 * C ^ 2 * (1 + (N : ℝ) * max 0 B) := by
            have hsum : ∑ j : Fin N, ∫ ω, (X s ω j) ^ 2 ∂P ≤ (N : ℝ) * max 0 B := by
              calc ∑ j : Fin N, ∫ ω, (X s ω j) ^ 2 ∂P
                  ≤ ∑ _j : Fin N, max 0 B :=
                    Finset.sum_le_sum fun j _ ↦ (hB s hs j).2.trans (le_max_right _ _)
                _ = (N : ℝ) * max 0 B := by simp
            gcongr
  refine ⟨fun i ↦ hdom (hpred_b i) fun s ω ↦ ?_, fun i m ↦ hdom (hpred_σ i m) fun s ω ↦ ?_⟩
  · have h1 := sq_apply_le_sq_vecEuclidNorm (b s (X s ω)) i
    rw [sq_vecEuclidNorm] at h1
    have h2 : (0 : ℝ) ≤ ∑ j : Fin N, ∑ k : Fin M, (σ s (X s ω) j k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [hgrowth.sq_sum_le s (X s ω)]
  · have h1 := sq_entry_le_sq_matFrobNorm (σ s (X s ω)) i m
    rw [sq_matFrobNorm] at h1
    have h2 : (0 : ℝ) ≤ ∑ j : Fin N, (b s (X s ω) j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [hgrowth.sq_sum_le s (X s ω)]

end GeneralHelpers

/-! ### 4. Markov Processes, Diffusion Processes, and Multi-Brownian Future Increments -/

section MarkovAndDiffusion

/-- The sub-$\sigma$-algebra generated by all post-`s` Brownian increments
`ω ↦ W m (s + u) ω - W m s ω` across `m : Fin M` and `u : ℝ≥0`. -/
@[instance_reducible, expose]
def multiBrownianFutureSigma {Ω : Type*} {M : ℕ}
    (W : Fin M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ m : Fin M, ⨆ u : ℝ≥0,
    MeasurableSpace.comap (fun ω ↦ W m (s + u) ω - W m s ω) inferInstance

/-- Definitional unfolding of `multiBrownianFutureSigma`. -/
theorem multiBrownianFutureSigma_def {Ω : Type*} {M : ℕ}
    (W : Fin M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) :
    multiBrownianFutureSigma W s =
      ⨆ m : Fin M, ⨆ u : ℝ≥0,
        MeasurableSpace.comap (fun ω ↦ W m (s + u) ω - W m s ω) inferInstance := by rfl

/-- When each `W m` is `ℱ`-adapted, `multiBrownianFutureSigma W s ≤ mΩ`. -/
theorem multiBrownianFutureSigma_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P) (s : ℝ≥0) :
    multiBrownianFutureSigma W s ≤ mΩ :=
  iSup₂_le fun m u ↦
    (((hW m).adapted (s + u)).mono (ℱ.le _) le_rfl |>.sub
      (((hW m).adapted s).mono (ℱ.le _) le_rfl)).comap_le

/-- For a single Brownian driver (`M = 1`), `multiBrownianFutureSigma W s` is automatically
independent of `ℱ s` by `IsFilteredPreBrownianReal.indep_shift`. -/
theorem indep_multiBrownianFutureSigma_fin_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ m : Fin 1, IsFilteredPreBrownianReal ℱ (W m) P) (s : ℝ≥0) :
    Indep (multiBrownianFutureSigma W s) (ℱ s) P := by
  have hind := (hW 0).indep_shift s
  have hle : multiBrownianFutureSigma W s ≤
      MeasurableSpace.comap (fun ω (u : ℝ≥0) ↦ W 0 (s + u) ω - W 0 s ω) inferInstance := by
    refine iSup_le fun m ↦ ?_
    have hm : m = 0 := Fin.eq_zero m
    subst hm
    refine iSup_le fun u ↦ ?_
    have hcomp : Measurable[MeasurableSpace.comap
        (fun ω (u : ℝ≥0) ↦ W 0 (s + u) ω - W 0 s ω) inferInstance]
        (fun ω (u : ℝ≥0) ↦ W 0 (s + u) ω - W 0 s ω) :=
      measurable_iff_comap_le.mpr le_rfl
    exact ((measurable_pi_apply u).comp hcomp).comap_le
  exact indep_of_indep_of_le_left hind hle

/-- A stochastic process `X : ℝ≥0 → Ω → Fin N → ℝ` is **Markov** with respect to the filtration
`ℱ` under `P` (`arXiv:2409.12102v1`, §2.1, `ch2-preliminaries.tex:175-179`) if it is
`ℱ`-adapted and for all `s, t ≥ 0` and every bounded measurable function `f : (Fin N → ℝ) → ℝ`,
`P[fun ω ↦ f (X (s + t) ω) | ℱ s]` agrees `P`-a.e. with
`P[fun ω ↦ f (X (s + t) ω) | MeasurableSpace.comap (X s) inferInstance]`. -/
@[expose]
def IsMarkovProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin N → ℝ) (P : Measure Ω) : Prop :=
  (∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (X t)) ∧
  ∀ (s t : ℝ≥0) (f : (Fin N → ℝ) → ℝ),
    Measurable f → (∃ B : ℝ, ∀ y, |f y| ≤ B) →
    P[fun ω ↦ f (X (s + t) ω) | ℱ s] =ᵐ[P]
      P[fun ω ↦ f (X (s + t) ω) | MeasurableSpace.comap (X s) inferInstance]

/-- Definitional unfolding of `IsMarkovProcess`. -/
theorem isMarkovProcess_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin N → ℝ) (P : Measure Ω) :
    IsMarkovProcess ℱ X P =
      ((∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (X t)) ∧
        ∀ (s t : ℝ≥0) (f : (Fin N → ℝ) → ℝ),
          Measurable f → (∃ B : ℝ, ∀ y, |f y| ≤ B) →
          P[fun ω ↦ f (X (s + t) ω) | ℱ s] =ᵐ[P]
            P[fun ω ↦ f (X (s + t) ω) | MeasurableSpace.comap (X s) inferInstance]) := by rfl

/-- Definitional `↔` characterization of `IsMarkovProcess`. -/
@[grind =]
theorem isMarkovProcess_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → Fin N → ℝ} {P : Measure Ω} :
    IsMarkovProcess ℱ X P ↔
      (∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (X t)) ∧
      ∀ (s t : ℝ≥0) (f : (Fin N → ℝ) → ℝ),
        Measurable f → (∃ B : ℝ, ∀ y, |f y| ≤ B) →
        P[fun ω ↦ f (X (s + t) ω) | ℱ s] =ᵐ[P]
          P[fun ω ↦ f (X (s + t) ω) | MeasurableSpace.comap (X s) inferInstance] := by
  exact Iff.rfl

/-- A stochastic process `X : ℝ≥0 → Ω → Fin N → ℝ` is a **diffusion process** with respect to `ℱ`
under `P` (`arXiv:2409.12102v1`, §2.1, `ch2-preliminaries.tex:179`) if it is a Markov process with
respect to `ℱ` having `P`-almost surely continuous sample paths. -/
@[expose]
def IsDiffusionProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin N → ℝ) (P : Measure Ω) : Prop :=
  IsMarkovProcess ℱ X P ∧ ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)

/-- Definitional unfolding of `IsDiffusionProcess`. -/
theorem isDiffusionProcess_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin N → ℝ) (P : Measure Ω) :
    IsDiffusionProcess ℱ X P =
      (IsMarkovProcess ℱ X P ∧ ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) := by rfl

/-- Definitional `↔` characterization of `IsDiffusionProcess`. -/
@[grind =]
theorem isDiffusionProcess_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → Fin N → ℝ} {P : Measure Ω} :
    IsDiffusionProcess ℱ X P ↔
      IsMarkovProcess ℱ X P ∧ ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
  exact Iff.rfl

/-- Any process that is Markov with respect to a filtration `ℱ` is also Markov with respect to its
own standard (natural) filtration `Filtration.natural X hX`. -/
theorem isMarkovProcess_natural_of_isMarkovProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → Fin N → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hM : IsMarkovProcess ℱ X P)
    (hX_meas : ∀ t : ℝ≥0, StronglyMeasurable (X t) :=
      fun t ↦ (isMarkovProcess_iff.mp hM |>.1 t).mono (ℱ.le t)) :
    IsMarkovProcess (Filtration.natural X hX_meas) X P := by
  obtain ⟨hM_adapt, hM_markov⟩ := isMarkovProcess_iff.mp hM
  let 𝒮 := Filtration.natural X hX_meas
  refine isMarkovProcess_iff.mpr ⟨fun t ↦ ?_, fun s t f hf hb ↦ ?_⟩
  · exact (measurable_iff_comap_le.mpr
      (le_iSup₂ (f := fun j (_ : j ≤ t) ↦ MeasurableSpace.comap (X j) inferInstance)
        t le_rfl)).stronglyMeasurable
  · have hXs_le : MeasurableSpace.comap (X s) inferInstance ≤ 𝒮 s :=
      le_iSup₂ (f := fun j (_ : j ≤ s) ↦ MeasurableSpace.comap (X j) inferInstance) s le_rfl
    have h𝒮_le : 𝒮 s ≤ ℱ s :=
      iSup₂_le fun u hu ↦ ((hM_adapt u).measurable.mono (ℱ.mono hu) le_rfl).comap_le
    have hℱs : ℱ s ≤ mΩ := ℱ.le s
    have h𝒮s : 𝒮 s ≤ mΩ := 𝒮.le s
    have hLHS : P[P[fun ω ↦ f (X (s + t) ω) | ℱ s] | 𝒮 s] =ᵐ[P]
        P[fun ω ↦ f (X (s + t) ω) | 𝒮 s] :=
      condExp_condExp_of_le h𝒮_le hℱs
    have hRHS : P[P[fun ω ↦ f (X (s + t) ω) |
          MeasurableSpace.comap (X s) inferInstance] | 𝒮 s] =ᵐ[P]
        P[fun ω ↦ f (X (s + t) ω) | MeasurableSpace.comap (X s) inferInstance] :=
      EventuallyEq.of_eq <| condExp_of_stronglyMeasurable (μ := P) h𝒮s
        ((stronglyMeasurable_condExp (m := MeasurableSpace.comap (X s) inferInstance)
          (f := fun ω ↦ f (X (s + t) ω))).mono hXs_le)
        integrable_condExp
    have hcongr : P[P[fun ω ↦ f (X (s + t) ω) | ℱ s] | 𝒮 s] =ᵐ[P]
        P[P[fun ω ↦ f (X (s + t) ω) | MeasurableSpace.comap (X s) inferInstance] | 𝒮 s] :=
      condExp_congr_ae (hM_markov s t f hf hb)
    exact (hLHS.symm.trans hcongr).trans hRHS

/-- Any diffusion process with respect to `ℱ` is also a diffusion process with respect to its own
standard (natural) filtration `Filtration.natural X hX`. -/
theorem isDiffusionProcess_natural_of_isDiffusionProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → Fin N → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hD : IsDiffusionProcess ℱ X P)
    (hX_meas : ∀ t : ℝ≥0, StronglyMeasurable (X t) :=
      fun t ↦ ((isDiffusionProcess_iff.mp hD).1 |> isMarkovProcess_iff.mp |>.1 t).mono (ℱ.le t)) :
    IsDiffusionProcess (Filtration.natural X hX_meas) X P := by
  obtain ⟨hM, hC⟩ := isDiffusionProcess_iff.mp hD
  exact isDiffusionProcess_iff.mpr ⟨isMarkovProcess_natural_of_isMarkovProcess hM hX_meas, hC⟩

end MarkovAndDiffusion

end Papers.arxiv_2409_12102

end
end

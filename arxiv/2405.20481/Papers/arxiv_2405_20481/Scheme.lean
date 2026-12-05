module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Przybyłowicz, Michał Sobieraj, "On
   the randomized Euler scheme for SDEs with integral-form drift", arXiv:2405.20481,
   https://arxiv.org/abs/2405.20481. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticDifferentialEquation.MultidimEuler.MomentBounds
public import Papers.arxiv_2405_20481.Defs
public import Papers.arxiv_2405_20481.DriftApproximation

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Finance.SimpleStrategy.Basic

/-!
# Randomized Euler Scheme, Adaptedness, Independence, and Drift Error for `arXiv:2405.20481`

Definitions and structural properties of the discrete randomized Euler scheme `X_{n,M}^{RE}`, its
continuous-time interpolation `\tilde{X}_{n,M}^{RE}`, the perturbed stochastic gradient descent
(PSGD) identification, special-case reductions on `A₁` and `A₂`, enlarged-filtration adaptedness and
stepwise independence, uniform `L^p` finiteness (Fact 2, `fact_finite_alg`), and the grid-point
Monte Carlo drift approximation bound (Lemma 3, `lem_a_diff`) under the literal coefficient class
`InClassF μ L K p H b`, following Przybyłowicz and Sobieraj (arXiv:2405.20481). All results in this
module are proved under standard Lean axioms.

## Main declarations

- `randomizedEulerDrift`, `randomizedEulerStep`, `randomizedEulerGrid`, `randomizedEulerCont`,
  together with `_def`/`_apply`/`_zero`/`_succ` API lemmas and `randomizedEulerCont_mesh`.
- Special-case reductions: `randomizedEulerCont_zero_diff`,
  `randomizedEulerGrid_zero_diff_of_const_space`, `randomizedEulerGrid_zero_diff_inClassA1`,
  `randomizedEulerGrid_ae_eq_matrixEulerGrid_of_inClassA2`,
  `randomizedEulerCont_ae_eq_matrixEulerCont_of_inClassA2`.
- PSGD identification: `psgdStep`, `psgdStep_def`, `psgdStep_apply`,
  `psgdStep_eq_randomizedEulerStep`.
- Adaptedness and independence: `stronglyMeasurable_randomizedEulerGrid_enlarged`,
  `measurable_randomizedEulerGrid_past`, `randomizedEulerGrid_indep_batch_sigma`,
  `randomizedEulerGrid_indep_batch`, `randomizedEulerGrid_indep_sample`,
  `randomizedEulerGrid_indep_wienerInc`.
- `L^p` finiteness (Fact 2): `InLip.continuous`, `InLip.measurable`, `memLp_randomizedEulerGrid`,
  `memLp_randomizedEulerCont`, `fact_finite_alg`, `bddAbove_integral_rpow_norm_randomizedEulerCont`.
- Grid-point Monte Carlo drift error bound (Lemma 3): `lem_a_diff_pointwise`, `lem_a_diff`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti.Probability TauCeti.Finance
open scoped NNReal ENNReal Matrix.Norms.Frobenius

namespace Papers.arxiv_2405_20481

/-! ### 1. Randomized Euler Scheme Definitions and Structural Identities -/

section SchemeDefinitions

variable {Ω α : Type*} {d m : ℕ}

/-- Monte Carlo drift estimator at step `k` using `M` independent samples from `ξArr k`. -/
def randomizedEulerDrift (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξArr : ℕ → ℕ → Ω → α) (M k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ((M : ℝ)⁻¹) • ∑ j ∈ Finset.range M, H (ξArr k j ω) x

/-- Definitional unfolding of `randomizedEulerDrift`. -/
theorem randomizedEulerDrift_def (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξArr : ℕ → ℕ → Ω → α) (M k : ℕ) :
    randomizedEulerDrift H ξArr M k =
      fun x ω ↦ ((M : ℝ)⁻¹) • ∑ j ∈ Finset.range M, H (ξArr k j ω) x := by
  unfold randomizedEulerDrift; rfl

/-- Pointwise evaluation formula for `randomizedEulerDrift`. -/
@[simp]
theorem randomizedEulerDrift_apply (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξArr : ℕ → ℕ → Ω → α) (M k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    randomizedEulerDrift H ξArr M k x ω =
      ((M : ℝ)⁻¹) • ∑ j ∈ Finset.range M, H (ξArr k j ω) x := by
  unfold randomizedEulerDrift; rfl

/-- One-step randomized Euler update `x + dt • drift + b(x) dw`. -/
def randomizedEulerStep (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (ξArr : ℕ → ℕ → Ω → α) (M k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (dt : ℝ)
    (dw : EuclideanSpace ℝ (Fin m)) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  x + dt • randomizedEulerDrift H ξArr M k x ω + WithLp.toLp 2 (b x *ᵥ dw.ofLp)

/-- Definitional unfolding of `randomizedEulerStep`. -/
theorem randomizedEulerStep_def (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (ξArr : ℕ → ℕ → Ω → α) (M k : ℕ) :
    randomizedEulerStep H b ξArr M k =
      fun x dt dw ω ↦
        x + dt • randomizedEulerDrift H ξArr M k x ω + WithLp.toLp 2 (b x *ᵥ dw.ofLp) := by
  unfold randomizedEulerStep; rfl

/-- Pointwise evaluation formula for `randomizedEulerStep`. -/
@[simp]
theorem randomizedEulerStep_apply (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (ξArr : ℕ → ℕ → Ω → α) (M k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (dt : ℝ)
    (dw : EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    randomizedEulerStep H b ξArr M k x dt dw ω =
      x + dt • randomizedEulerDrift H ξArr M k x ω + WithLp.toLp 2 (b x *ᵥ dw.ofLp) := by
  unfold randomizedEulerStep; rfl

/-- Discrete randomized Euler grid iterates along time partition `τ` and Wiener driver `W`. -/
def randomizedEulerGrid (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (ξArr : ℕ → ℕ → Ω → α) (M : ℕ)
    (τ : ℕ → ℝ≥0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (η : EuclideanSpace ℝ (Fin d)) : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
  Nat.rec (fun _ ↦ η) fun k X ω ↦
    randomizedEulerStep H b ξArr M k (X ω) ((τ (k + 1) : ℝ) - (τ k : ℝ))
      (WithLp.toLp 2 fun j ↦ W j (τ (k + 1)) ω - W j (τ k) ω) ω

/-- Definitional unfolding of `randomizedEulerGrid`. -/
theorem randomizedEulerGrid_def (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (ξArr : ℕ → ℕ → Ω → α) (M : ℕ)
    (τ : ℕ → ℝ≥0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (η : EuclideanSpace ℝ (Fin d)) :
    randomizedEulerGrid H b ξArr M τ W η =
      Nat.rec (fun _ ↦ η) fun k X ω ↦
        randomizedEulerStep H b ξArr M k (X ω) ((τ (k + 1) : ℝ) - (τ k : ℝ))
          (WithLp.toLp 2 fun j ↦ W j (τ (k + 1)) ω - W j (τ k) ω) ω := by
  unfold randomizedEulerGrid; rfl

/-- Initial value of `randomizedEulerGrid`. -/
@[simp]
theorem randomizedEulerGrid_zero (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (ξArr : ℕ → ℕ → Ω → α) (M : ℕ)
    (τ : ℕ → ℝ≥0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (η : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    randomizedEulerGrid H b ξArr M τ W η 0 ω = η := by
  unfold randomizedEulerGrid; rfl

/-- One-step recursion for `randomizedEulerGrid`. -/
@[simp]
theorem randomizedEulerGrid_succ (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (ξArr : ℕ → ℕ → Ω → α) (M : ℕ)
    (τ : ℕ → ℝ≥0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (η : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    randomizedEulerGrid H b ξArr M τ W η (k + 1) ω =
      randomizedEulerStep H b ξArr M k (randomizedEulerGrid H b ξArr M τ W η k ω)
        ((τ (k + 1) : ℝ) - (τ k : ℝ))
        (WithLp.toLp 2 fun j ↦ W j (τ (k + 1)) ω - W j (τ k) ω) ω := by
  unfold randomizedEulerGrid; rfl

/-- Function-level one-step expansion of `randomizedEulerGrid`. -/
private lemma randomizedEulerGrid_succ_eq
    (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (ξArr : ℕ → ℕ → Ω → α) (M : ℕ)
    (τ : ℕ → ℝ≥0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (η : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    randomizedEulerGrid H b ξArr M τ W η (r + 1) = fun ω ↦
      randomizedEulerGrid H b ξArr M τ W η r ω +
        ((τ (r + 1) : ℝ) - (τ r : ℝ)) •
          randomizedEulerDrift H ξArr M r (randomizedEulerGrid H b ξArr M τ W η r ω) ω +
        WithLp.toLp 2 (b (randomizedEulerGrid H b ξArr M τ W η r ω) *ᵥ
          (WithLp.toLp 2 fun j ↦ W j (τ (r + 1)) ω - W j (τ r) ω).ofLp) := by
  funext ω
  rw [randomizedEulerGrid_succ, randomizedEulerStep_apply]

/-- Continuous-time interpolation of the randomized Euler scheme over `n` partition steps. -/
def randomizedEulerCont (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (ξArr : ℕ → ℕ → Ω → α) (M : ℕ)
    (τ : ℕ → ℝ≥0) (n : ℕ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (η : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  η +
    (∑ k ∈ Finset.range n,
      ((min (τ (k + 1)) t : ℝ) - (min (τ k) t : ℝ)) •
        randomizedEulerDrift H ξArr M k (randomizedEulerGrid H b ξArr M τ W η k ω) ω) +
    vecSimpleGains τ n (fun k ω' ↦ b (randomizedEulerGrid H b ξArr M τ W η k ω')) W t ω

/-- Definitional unfolding of `randomizedEulerCont`. -/
theorem randomizedEulerCont_def (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (ξArr : ℕ → ℕ → Ω → α) (M : ℕ)
    (τ : ℕ → ℝ≥0) (n : ℕ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (η : EuclideanSpace ℝ (Fin d)) :
    randomizedEulerCont H b ξArr M τ n W η = fun (t : ℝ≥0) ω ↦
      η +
        (∑ k ∈ Finset.range n,
          ((min (τ (k + 1)) t : ℝ) - (min (τ k) t : ℝ)) •
            randomizedEulerDrift H ξArr M k (randomizedEulerGrid H b ξArr M τ W η k ω) ω) +
        vecSimpleGains τ n (fun k ω' ↦ b (randomizedEulerGrid H b ξArr M τ W η k ω')) W t ω := by
  unfold randomizedEulerCont; rfl

/-- Pointwise evaluation formula for `randomizedEulerCont`. -/
@[simp]
theorem randomizedEulerCont_apply (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (ξArr : ℕ → ℕ → Ω → α) (M : ℕ)
    (τ : ℕ → ℝ≥0) (n : ℕ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (η : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    randomizedEulerCont H b ξArr M τ n W η t ω =
      η +
        (∑ k ∈ Finset.range n,
          ((min (τ (k + 1)) t : ℝ) - (min (τ k) t : ℝ)) •
            randomizedEulerDrift H ξArr M k (randomizedEulerGrid H b ξArr M τ W η k ω) ω) +
        vecSimpleGains τ n (fun k ω' ↦ b (randomizedEulerGrid H b ξArr M τ W η k ω')) W t ω := by
  unfold randomizedEulerCont; rfl

/-- Telescoping sum expansion of the discrete randomized Euler grid iterate. -/
private lemma randomizedEulerGrid_eq_add_sum
    (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (ξArr : ℕ → ℕ → Ω → α) (M : ℕ)
    (τ : ℕ → ℝ≥0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (η : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    randomizedEulerGrid H b ξArr M τ W η k ω =
      η +
        (∑ r ∈ Finset.range k,
          ((τ (r + 1) : ℝ) - (τ r : ℝ)) •
            randomizedEulerDrift H ξArr M r (randomizedEulerGrid H b ξArr M τ W η r ω) ω) +
        WithLp.toLp 2 (fun i : Fin d ↦
          ∑ j : Fin m, ∑ r ∈ Finset.range k,
            b (randomizedEulerGrid H b ξArr M τ W η r ω) i j *
              (W j (τ (r + 1)) ω - W j (τ r) ω)) := by
  induction k with
  | zero =>
    ext i; simp
  | succ k ih =>
    rw [randomizedEulerGrid_succ, randomizedEulerStep_apply]
    nth_rw 1 [ih]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Finset.sum_range_succ, Finset.sum_add_distrib]
    ring

/-- At every mesh point `τ k` (`k ≤ n`) of a monotone partition, `randomizedEulerCont` agrees
pointwise with `randomizedEulerGrid`. -/
theorem randomizedEulerCont_mesh
    (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (ξArr : ℕ → ℕ → Ω → α) (M : ℕ)
    {τ : ℕ → ℝ≥0} {n k : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) (hk : k ≤ n)
    (W : Fin m → ℝ≥0 → Ω → ℝ) (η : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    randomizedEulerCont H b ξArr M τ n W η (τ k) ω =
      randomizedEulerGrid H b ξArr M τ W η k ω := by
  rw [randomizedEulerCont_apply, randomizedEulerGrid_eq_add_sum]
  have hdrift :
      ∑ r ∈ Finset.range n,
        ((min (τ (r + 1)) (τ k) : ℝ) - (min (τ r) (τ k) : ℝ)) •
          randomizedEulerDrift H ξArr M r (randomizedEulerGrid H b ξArr M τ W η r ω) ω =
      ∑ r ∈ Finset.range k,
        ((τ (r + 1) : ℝ) - (τ r : ℝ)) •
          randomizedEulerDrift H ξArr M r (randomizedEulerGrid H b ξArr M τ W η r ω) ω := by
    rw [← Finset.sum_subset (Finset.range_mono hk)]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' := Finset.mem_range.mp hr
      have h1 : τ (r + 1) ≤ τ k :=
        hτ (Nat.succ_le_of_lt (hr'.trans_le hk)) hk (Nat.succ_le_of_lt hr')
      have h2 : τ r ≤ τ k := hτ (hr'.le.trans hk) hk hr'.le
      rw [min_eq_left (NNReal.coe_le_coe.mpr h1), min_eq_left (NNReal.coe_le_coe.mpr h2)]
    · intro r hr hnot
      have hr' := Finset.mem_range.mp hr
      have hkr : k ≤ r := not_lt.mp (by simpa [Finset.mem_range] using hnot)
      have h1 : τ k ≤ τ (r + 1) := hτ hk (Nat.succ_le_of_lt hr') (hkr.trans (Nat.le_succ r))
      have h2 : τ k ≤ τ r := hτ hk hr'.le hkr
      rw [min_eq_right (NNReal.coe_le_coe.mpr h1), min_eq_right (NNReal.coe_le_coe.mpr h2),
        sub_self, zero_smul]
  rw [hdrift]
  congr 1
  ext i
  simp only [vecSimpleGains_apply]
  refine Finset.sum_congr rfl fun j _ ↦ simpleGains_apply_eq_sum hτ hk (W j) ω

/-- When the diffusion coefficient `b` vanishes identically, `randomizedEulerCont` reduces to the
initial value plus the drift sum. -/
theorem randomizedEulerCont_zero_diff
    (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξArr : ℕ → ℕ → Ω → α) (M : ℕ)
    (τ : ℕ → ℝ≥0) (n : ℕ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (η : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    randomizedEulerCont H (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
        ξArr M τ n W η t ω =
      η + ∑ k ∈ Finset.range n,
        ((min (τ (k + 1)) t : ℝ) - (min (τ k) t : ℝ)) •
          randomizedEulerDrift H ξArr M k
            (randomizedEulerGrid H (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
              ξArr M τ W η k ω) ω := by
  rw [randomizedEulerCont_apply]
  have h0 : vecSimpleGains τ n (fun _ _ ↦ (0 : Matrix (Fin d) (Fin m) ℝ)) W t ω = 0 := by
    ext i; simp [vecSimpleGains_apply, simpleGains_def]
  rw [show (fun k ω' ↦ (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
      (randomizedEulerGrid H 0 ξArr M τ W η k ω')) = fun _ _ ↦ 0 from rfl, h0, add_zero]

/-- Pointwise evaluation of the zero-diffusion randomized Euler scheme at time `T` when `H` is
independent of the spatial variable at the sampled points. -/
theorem randomizedEulerGrid_zero_diff_of_const_space
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ξArr : ℕ → ℕ → Ω → α} {ω : Ω}
    (hH : ∀ k j x, H (ξArr k j ω) x = H (ξArr k j ω) 0)
    (M : ℕ) (T : ℝ≥0) (n : ℕ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (η : EuclideanSpace ℝ (Fin d)) :
    randomizedEulerGrid H (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
        ξArr M (multidimUniformMesh T n) W η n ω =
      η + (T : ℝ) • (((n * M : ℕ) : ℝ)⁻¹ •
        ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range M, H (ξArr k j ω) 0) := by
  rw [randomizedEulerGrid_eq_add_sum]
  have hdiff0 : WithLp.toLp 2 (fun i : Fin d ↦
      ∑ j : Fin m, ∑ r ∈ Finset.range n,
        (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
          (randomizedEulerGrid H 0 ξArr M (multidimUniformMesh T n) W η r ω) i j *
          (W j (multidimUniformMesh T n (r + 1)) ω -
            W j (multidimUniformMesh T n r) ω)) = 0 := by
    ext i; simp
  rw [hdiff0, add_zero]
  congr 1
  have hstep : ∀ r : ℕ,
      ((multidimUniformMesh T n (r + 1) : ℝ) - (multidimUniformMesh T n r : ℝ)) =
        (T : ℝ) / (n : ℝ) := fun r ↦ by
    simp only [multidimUniformMesh_apply, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
    push_cast
    ring
  calc
    ∑ r ∈ Finset.range n,
        ((multidimUniformMesh T n (r + 1) : ℝ) - (multidimUniformMesh T n r : ℝ)) •
          randomizedEulerDrift H ξArr M r
            (randomizedEulerGrid H 0 ξArr M (multidimUniformMesh T n) W η r ω) ω
      = ∑ r ∈ Finset.range n,
          ((T : ℝ) * ((n * M : ℕ) : ℝ)⁻¹) •
            ∑ j ∈ Finset.range M, H (ξArr r j ω) 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hstep r, randomizedEulerDrift_apply, smul_smul]
        have hcoef : (T : ℝ) / (n : ℝ) * (M : ℝ)⁻¹ = (T : ℝ) * ((n * M : ℕ) : ℝ)⁻¹ := by
          rw [Nat.cast_mul, _root_.mul_inv_rev, div_eq_mul_inv]
          ring
        rw [hcoef]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ hH r j _
    _ = ((T : ℝ) * ((n * M : ℕ) : ℝ)⁻¹) •
          ∑ r ∈ Finset.range n, ∑ j ∈ Finset.range M, H (ξArr r j ω) 0 := by
        rw [← Finset.smul_sum]
    _ = (T : ℝ) • (((n * M : ℕ) : ℝ)⁻¹ •
          ∑ r ∈ Finset.range n, ∑ j ∈ Finset.range M, H (ξArr r j ω) 0) := by
        rw [smul_smul]

/-- Almost-sure reduction of the zero-diffusion randomized Euler scheme at time `T` to a pure
`n * M`-sample Monte Carlo average for drift kernels in `InClassA1`. -/
theorem randomizedEulerGrid_zero_diff_inClassA1
    {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {L : α → ℝ} {K p : ℝ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ξArr : ℕ → ℕ → Ω → α}
    (hξ_meas : ∀ k j, Measurable (ξArr k j))
    (hξ_map : ∀ k j, P.map (ξArr k j) = μ)
    (hA1 : InClassA1 μ L K p H)
    (M : ℕ) (T : ℝ≥0) (n : ℕ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (η : EuclideanSpace ℝ (Fin d)) :
    randomizedEulerGrid H (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
        ξArr M (multidimUniformMesh T n) W η n =ᵐ[P]
      fun ω ↦ η + (T : ℝ) • (((n * M : ℕ) : ℝ)⁻¹ •
        ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range M, H (ξArr k j ω) 0) := by
  have hconst := (inClassA1_iff.mp hA1).2
  have hae : ∀ᵐ ω ∂P, ∀ k j x, H (ξArr k j ω) x = H (ξArr k j ω) 0 := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro j
    exact ae_of_ae_map (hξ_meas k j).aemeasurable (by rw [hξ_map k j]; exact hconst)
  filter_upwards [hae] with ω hω
  exact randomizedEulerGrid_zero_diff_of_const_space hω M T n W η

/-- For a drift kernel in `InClassA2` and `0 < M`, the discrete randomized Euler grid coincides
almost surely with the deterministic-drift multidimensional Euler–Maruyama grid. -/
theorem randomizedEulerGrid_ae_eq_matrixEulerGrid_of_inClassA2
    {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {L : α → ℝ} {K p : ℝ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    {ξArr : ℕ → ℕ → Ω → α}
    (hξ_meas : ∀ k j, Measurable (ξArr k j))
    (hξ_map : ∀ k j, P.map (ξArr k j) = μ)
    (hA2 : InClassA2 μ L K p H)
    {M : ℕ} (hM : 0 < M)
    (τ : ℕ → ℝ≥0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (η : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    randomizedEulerGrid H b ξArr M τ W η k =ᵐ[P]
      matrixEulerGrid (driftOf μ H) b τ W (fun _ ↦ η) k := by
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [← hξ_map 0 0]
    exact (Measure.isProbabilityMeasure_map_iff (hξ_meas 0 0).aemeasurable).mpr inferInstance
  have hae : ∀ᵐ ω ∂P, ∀ r j x, H (ξArr r j ω) x = driftOf μ H x := by
    rw [ae_all_iff]; intro r
    rw [ae_all_iff]; intro j
    exact ae_of_ae_map (hξ_meas r j).aemeasurable (by rw [hξ_map r j]; exact hA2.ae_eq_driftOf)
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  filter_upwards [hae] with ω hω
  induction k with
  | zero => simp
  | succ r ih =>
    rw [randomizedEulerGrid_succ, randomizedEulerStep_apply,
      matrixEulerGrid_succ, matrixEulerStep_apply, ih]
    have hdrift : randomizedEulerDrift H ξArr M r
        (matrixEulerGrid (driftOf μ H) b τ W (fun _ ↦ η) r ω) ω =
        driftOf μ H (matrixEulerGrid (driftOf μ H) b τ W (fun _ ↦ η) r ω) := by
      rw [randomizedEulerDrift_apply]
      have hsum : ∑ j ∈ Finset.range M,
          H (ξArr r j ω) (matrixEulerGrid (driftOf μ H) b τ W (fun _ ↦ η) r ω) =
          (M : ℝ) • driftOf μ H (matrixEulerGrid (driftOf μ H) b τ W (fun _ ↦ η) r ω) := by
        calc
          ∑ j ∈ Finset.range M,
              H (ξArr r j ω) (matrixEulerGrid (driftOf μ H) b τ W (fun _ ↦ η) r ω)
            = ∑ _j ∈ Finset.range M,
                driftOf μ H (matrixEulerGrid (driftOf μ H) b τ W (fun _ ↦ η) r ω) :=
              Finset.sum_congr rfl fun j _ ↦ hω r j _
          _ = (M : ℝ) • driftOf μ H (matrixEulerGrid (driftOf μ H) b τ W (fun _ ↦ η) r ω) := by
              rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul ℝ]
      rw [hsum, smul_smul, inv_mul_cancel₀ hMne, one_smul]
    rw [hdrift]

/-- For a drift kernel in `InClassA2` and `0 < M`, the continuous randomized Euler interpolation
coincides almost surely with the deterministic-drift multidimensional Euler–Maruyama
interpolation. -/
theorem randomizedEulerCont_ae_eq_matrixEulerCont_of_inClassA2
    {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {L : α → ℝ} {K p : ℝ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    {ξArr : ℕ → ℕ → Ω → α}
    (hξ_meas : ∀ k j, Measurable (ξArr k j))
    (hξ_map : ∀ k j, P.map (ξArr k j) = μ)
    (hA2 : InClassA2 μ L K p H)
    {M : ℕ} (hM : 0 < M)
    (τ : ℕ → ℝ≥0) (n : ℕ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (η : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    randomizedEulerCont H b ξArr M τ n W η t =ᵐ[P]
      matrixEulerCont (driftOf μ H) b τ n W (fun _ ↦ η) t := by
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [← hξ_map 0 0]
    exact (Measure.isProbabilityMeasure_map_iff (hξ_meas 0 0).aemeasurable).mpr inferInstance
  have hae_H : ∀ᵐ ω ∂P, ∀ r j x, H (ξArr r j ω) x = driftOf μ H x := by
    rw [ae_all_iff]; intro r
    rw [ae_all_iff]; intro j
    exact ae_of_ae_map (hξ_meas r j).aemeasurable (by rw [hξ_map r j]; exact hA2.ae_eq_driftOf)
  have hae_grid : ∀ᵐ ω ∂P, ∀ r : ℕ,
      randomizedEulerGrid H b ξArr M τ W η r ω =
        matrixEulerGrid (driftOf μ H) b τ W (fun _ ↦ η) r ω := by
    rw [ae_all_iff]; intro r
    exact randomizedEulerGrid_ae_eq_matrixEulerGrid_of_inClassA2
      b hξ_meas hξ_map hA2 hM τ W η r
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  filter_upwards [hae_H, hae_grid] with ω hωH hωG
  rw [randomizedEulerCont_apply, matrixEulerCont_apply]
  have hdrift :
      ∑ k ∈ Finset.range n,
        ((min (τ (k + 1)) t : ℝ) - (min (τ k) t : ℝ)) •
          randomizedEulerDrift H ξArr M k (randomizedEulerGrid H b ξArr M τ W η k ω) ω =
      ∑ k ∈ Finset.range n,
        ((min (τ (k + 1)) t : ℝ) - (min (τ k) t : ℝ)) •
          driftOf μ H (matrixEulerGrid (driftOf μ H) b τ W (fun _ ↦ η) k ω) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hωG k, randomizedEulerDrift_apply]
    congr 1
    have hsum : ∑ j ∈ Finset.range M,
        H (ξArr k j ω) (matrixEulerGrid (driftOf μ H) b τ W (fun _ ↦ η) k ω) =
        (M : ℝ) • driftOf μ H (matrixEulerGrid (driftOf μ H) b τ W (fun _ ↦ η) k ω) := by
      calc
        ∑ j ∈ Finset.range M,
            H (ξArr k j ω) (matrixEulerGrid (driftOf μ H) b τ W (fun _ ↦ η) k ω)
          = ∑ _j ∈ Finset.range M,
              driftOf μ H (matrixEulerGrid (driftOf μ H) b τ W (fun _ ↦ η) k ω) :=
            Finset.sum_congr rfl fun j _ ↦ hωH k j _
        _ = (M : ℝ) • driftOf μ H (matrixEulerGrid (driftOf μ H) b τ W (fun _ ↦ η) k ω) := by
            rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul ℝ]
    rw [hsum, smul_smul, inv_mul_cancel₀ hMne, one_smul]
  have hdiff :
      vecSimpleGains τ n (fun k ω' ↦ b (randomizedEulerGrid H b ξArr M τ W η k ω')) W t ω =
        vecSimpleGains τ n
          (fun k ω' ↦ b (matrixEulerGrid (driftOf μ H) b τ W (fun _ ↦ η) k ω')) W t ω := by
    ext i
    simp only [vecSimpleGains_apply, simpleGains_def]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hωG k]
  rw [hdrift, hdiff]

/-- One-step perturbed stochastic gradient descent (PSGD) update
`y - (dt / M) • ∑ j < M, gradG (ξArr k j ω) y + σ • dw`. -/
def psgdStep (gradG : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (ξArr : ℕ → ℕ → Ω → α) (M k : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) (dt : ℝ)
    (dw : EuclideanSpace ℝ (Fin d)) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  y - (dt / (M : ℝ)) • (∑ j ∈ Finset.range M, gradG (ξArr k j ω) y) + σ • dw

/-- Definitional unfolding of `psgdStep`. -/
theorem psgdStep_def (gradG : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (ξArr : ℕ → ℕ → Ω → α) (M k : ℕ) :
    psgdStep gradG σ ξArr M k = fun y dt dw ω ↦
      y - (dt / (M : ℝ)) • (∑ j ∈ Finset.range M, gradG (ξArr k j ω) y) + σ • dw := by
  unfold psgdStep; rfl

/-- Pointwise evaluation formula for `psgdStep`. -/
@[simp]
theorem psgdStep_apply (gradG : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (ξArr : ℕ → ℕ → Ω → α) (M k : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) (dt : ℝ)
    (dw : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    psgdStep gradG σ ξArr M k y dt dw ω =
      y - (dt / (M : ℝ)) • (∑ j ∈ Finset.range M, gradG (ξArr k j ω) y) + σ • dw := by
  unfold psgdStep; rfl

/-- Identification of the perturbed stochastic gradient descent step as a special case of
`randomizedEulerStep` with drift kernel `-gradG` and constant scalar diffusion `σ • 1`. -/
theorem psgdStep_eq_randomizedEulerStep
    (gradG : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (ξArr : ℕ → ℕ → Ω → α) (M k : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) (dt : ℝ)
    (dw : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    psgdStep gradG σ ξArr M k y dt dw ω =
      randomizedEulerStep (fun t x ↦ -gradG t x)
        (fun _ ↦ σ • (1 : Matrix (Fin d) (Fin d) ℝ)) ξArr M k y dt dw ω := by
  rw [psgdStep_apply, randomizedEulerStep_apply, randomizedEulerDrift_apply]
  have hdiff :
      WithLp.toLp 2 ((σ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ dw.ofLp) = σ • dw := by
    ext i; simp [Matrix.smul_mulVec]
  rw [hdiff, Finset.sum_neg_distrib, smul_neg, smul_neg, smul_smul, ← div_eq_mul_inv,
    sub_eq_add_neg]

end SchemeDefinitions

/-! ### 2. Adaptedness and Independence Properties -/

section AdaptednessAndIndependence

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure α} {d m : ℕ}

/-- Strong measurability of a matrix-valued composition `ω ↦ b (X ω)`. -/
private lemma stronglyMeasurable_comp_matrix' {E : Type*} [MeasurableSpace E]
    {m' : MeasurableSpace Ω} {b : E → Matrix (Fin d) (Fin m) ℝ} {X : Ω → E}
    (hb : Measurable b) (hX : Measurable[m'] X) :
    StronglyMeasurable[m'] (fun ω ↦ b (X ω)) := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin m) ℝ) :=
    PseudoEMetricSpace.pseudoMetrizableSpace
  have : SecondCountableTopology (Matrix (Fin d) (Fin m) ℝ) :=
    TopologicalSpace.instSecondCountableTopologyForallOfCountable
  exact (hb.comp hX).stronglyMeasurable

/-- Adaptedness of the discrete randomized Euler grid to the enlarged filtration
`enlargedFiltration ℱ ξArr hξ`. -/
theorem stronglyMeasurable_randomizedEulerGrid_enlarged {n k : ℕ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {ξArr : ℕ → ℕ → Ω → α}
    (hξ : ∀ r j, Measurable (ξArr r j))
    (hH_meas : Measurable (Function.uncurry H))
    (hb_meas : Measurable b)
    {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Set.Iic n))
    {W : Fin m → ℝ≥0 → Ω → ℝ} (hW_ad : ∀ j : Fin m, Adapted ℱ (W j))
    (M : ℕ) (η : EuclideanSpace ℝ (Fin d)) (hk : k ≤ n) :
    StronglyMeasurable[enlargedFiltration ℱ ξArr hξ (τ k)]
      (randomizedEulerGrid H b ξArr M τ W η k) := by
  let 𝒢 := enlargedFiltration ℱ ξArr hξ
  induction k with
  | zero =>
    have h0 : randomizedEulerGrid H b ξArr M τ W η 0 = fun _ ↦ η :=
      funext (randomizedEulerGrid_zero H b ξArr M τ W η)
    rw [h0]
    exact stronglyMeasurable_const
  | succ r ih =>
    have hrn : r < n := Nat.lt_of_succ_le hk
    have hstep : τ r ≤ τ (r + 1) := hτ hrn.le hk (Nat.le_succ r)
    have hXr : StronglyMeasurable[𝒢 (τ (r + 1))] (randomizedEulerGrid H b ξArr M τ W η r) :=
      (ih hrn.le).mono (𝒢.mono hstep)
    have hdrift : StronglyMeasurable[𝒢 (τ (r + 1))]
        (fun ω ↦ randomizedEulerDrift H ξArr M r
          (randomizedEulerGrid H b ξArr M τ W η r ω) ω) := by
      have hsum : StronglyMeasurable[𝒢 (τ (r + 1))]
          (fun ω ↦ ∑ j ∈ Finset.range M,
            H (ξArr r j ω) (randomizedEulerGrid H b ξArr M τ W η r ω)) := by
        refine Finset.stronglyMeasurable_fun_sum (Finset.range M) fun j _ ↦ ?_
        have hξ_le : MeasurableSpace.comap (ξArr r j) inferInstance ≤ 𝒢 (τ (r + 1)) := by
          have h1 : MeasurableSpace.comap (ξArr r j) inferInstance ≤ randomizationSigma ξArr := by
            rw [randomizationSigma_def]
            exact le_iSup (fun p : ℕ × ℕ ↦ MeasurableSpace.comap (ξArr p.1 p.2) inferInstance)
              (r, j)
          exact h1.trans (by simp [𝒢, enlargedFiltration_apply])
        have hξ_m : Measurable[𝒢 (τ (r + 1))] (ξArr r j) :=
          (comap_measurable (ξArr r j)).mono hξ_le le_rfl
        exact (hH_meas.comp (hξ_m.prodMk hXr.measurable)).stronglyMeasurable
      have heq : (fun ω ↦ randomizedEulerDrift H ξArr M r
          (randomizedEulerGrid H b ξArr M τ W η r ω) ω) =
          fun ω ↦ ((M : ℝ)⁻¹) • ∑ j ∈ Finset.range M,
            H (ξArr r j ω) (randomizedEulerGrid H b ξArr M τ W η r ω) := by
        funext ω; rw [randomizedEulerDrift_apply]
      rw [heq]
      exact hsum.const_smul ((M : ℝ)⁻¹)
    have hbX : StronglyMeasurable[𝒢 (τ (r + 1))]
        (fun ω ↦ b (randomizedEulerGrid H b ξArr M τ W η r ω)) :=
      stronglyMeasurable_comp_matrix' hb_meas hXr.measurable
    have hdw_coord (j : Fin m) :
        StronglyMeasurable[𝒢 (τ (r + 1))]
          (fun ω ↦ W j (τ (r + 1)) ω - W j (τ r) ω) := by
      have hsub : Measurable[ℱ (τ (r + 1))] (fun ω ↦ W j (τ (r + 1)) ω - W j (τ r) ω) :=
        (hW_ad j (τ (r + 1))).sub ((hW_ad j (τ r)).mono (ℱ.mono hstep) le_rfl)
      have hle : ℱ (τ (r + 1)) ≤ 𝒢 (τ (r + 1)) := by simp [𝒢, enlargedFiltration_apply]
      exact (hsub.mono hle le_rfl).stronglyMeasurable
    have hdiff_coord (i : Fin d) :
        StronglyMeasurable[𝒢 (τ (r + 1))]
          (fun ω ↦ ∑ j : Fin m,
            b (randomizedEulerGrid H b ξArr M τ W η r ω) i j *
              (W j (τ (r + 1)) ω - W j (τ r) ω)) := by
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      have hcont : Continuous (fun A : Matrix (Fin d) (Fin m) ℝ ↦ A i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact (hcont.comp_stronglyMeasurable hbX).mul (hdw_coord j)
    have hdiff : StronglyMeasurable[𝒢 (τ (r + 1))]
        (fun ω ↦ WithLp.toLp 2 (b (randomizedEulerGrid H b ξArr M τ W η r ω) *ᵥ
          (WithLp.toLp 2 fun j ↦ W j (τ (r + 1)) ω - W j (τ r) ω).ofLp)) := by
      have hmeas_vec : Measurable[𝒢 (τ (r + 1))]
          (fun ω (i : Fin d) ↦ ∑ j : Fin m,
            b (randomizedEulerGrid H b ξArr M τ W η r ω) i j *
              (W j (τ (r + 1)) ω - W j (τ r) ω)) :=
        (@measurable_pi_iff _ _ _ (𝒢 (τ (r + 1))) _ _).mpr fun i ↦ (hdiff_coord i).measurable
      exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_stronglyMeasurable
        hmeas_vec.stronglyMeasurable
    rw [randomizedEulerGrid_succ_eq]
    exact (hXr.add (hdrift.const_smul ((τ (r + 1) : ℝ) - (τ r : ℝ)))).add hdiff

/-- At every step `k`, the discrete randomized Euler iterate depends only on the driving filtration
`⨆ t, ℱ t` and the strictly earlier randomization batches `(ξArr r j)_{r < k, j}`. -/
theorem measurable_randomizedEulerGrid_past
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (ξArr : ℕ → ℕ → Ω → α)
    (hH_meas : Measurable (Function.uncurry H))
    (hb_meas : Measurable b)
    (τ : ℕ → ℝ≥0) {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW_ad : ∀ j : Fin m, Adapted ℱ (W j))
    (M : ℕ) (η : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Measurable[(⨆ t : ℝ≥0, ℱ t) ⊔
        (⨆ (r : ℕ) (_ : r < k) (j : ℕ), MeasurableSpace.comap (ξArr r j) inferInstance)]
      (randomizedEulerGrid H b ξArr M τ W η k) := by
  let 𝒢 : ℕ → MeasurableSpace Ω := fun i ↦
    (⨆ t : ℝ≥0, ℱ t) ⊔
      (⨆ (r : ℕ) (_ : r < i) (j : ℕ), MeasurableSpace.comap (ξArr r j) inferInstance)
  change Measurable[𝒢 k] (randomizedEulerGrid H b ξArr M τ W η k)
  induction k with
  | zero =>
    have h0 : randomizedEulerGrid H b ξArr M τ W η 0 = fun _ ↦ η :=
      funext (randomizedEulerGrid_zero H b ξArr M τ W η)
    rw [h0]
    exact measurable_const
  | succ r ih =>
    have hmono : 𝒢 r ≤ 𝒢 (r + 1) := by
      refine sup_le le_sup_left ?_
      refine (iSup_le fun s ↦ iSup_le fun hs ↦ ?_).trans le_sup_right
      exact le_iSup₂_of_le s (Nat.lt_succ_of_lt hs) le_rfl
    have hXr : Measurable[𝒢 (r + 1)] (randomizedEulerGrid H b ξArr M τ W η r) :=
      ih.mono hmono le_rfl
    have hdrift : Measurable[𝒢 (r + 1)]
        (fun ω ↦ randomizedEulerDrift H ξArr M r
          (randomizedEulerGrid H b ξArr M τ W η r ω) ω) := by
      have hsum : Measurable[𝒢 (r + 1)]
          (fun ω ↦ ∑ j ∈ Finset.range M,
            H (ξArr r j ω) (randomizedEulerGrid H b ξArr M τ W η r ω)) := by
        refine (Finset.stronglyMeasurable_fun_sum (Finset.range M) fun j _ ↦ ?_).measurable
        have hξ_le : MeasurableSpace.comap (ξArr r j) inferInstance ≤ 𝒢 (r + 1) := by
          have h1 : MeasurableSpace.comap (ξArr r j) inferInstance ≤
              ⨆ (s : ℕ) (_ : s < r + 1) (j' : ℕ),
                MeasurableSpace.comap (ξArr s j') inferInstance :=
            le_iSup₂_of_le r (Nat.lt_succ_self r)
              (le_iSup (fun j' ↦ MeasurableSpace.comap (ξArr r j') inferInstance) j)
          exact h1.trans le_sup_right
        have hξ_m : Measurable[𝒢 (r + 1)] (ξArr r j) :=
          (comap_measurable (ξArr r j)).mono hξ_le le_rfl
        exact (hH_meas.comp (hξ_m.prodMk hXr)).stronglyMeasurable
      have heq : (fun ω ↦ randomizedEulerDrift H ξArr M r
          (randomizedEulerGrid H b ξArr M τ W η r ω) ω) =
          fun ω ↦ ((M : ℝ)⁻¹) • ∑ j ∈ Finset.range M,
            H (ξArr r j ω) (randomizedEulerGrid H b ξArr M τ W η r ω) := by
        funext ω; rw [randomizedEulerDrift_apply]
      rw [heq]
      exact (continuous_const_smul ((M : ℝ)⁻¹)).measurable.comp hsum
    have hbX : StronglyMeasurable[𝒢 (r + 1)]
        (fun ω ↦ b (randomizedEulerGrid H b ξArr M τ W η r ω)) :=
      stronglyMeasurable_comp_matrix' hb_meas hXr
    have hdw_coord (j : Fin m) :
        Measurable[𝒢 (r + 1)] (fun ω ↦ W j (τ (r + 1)) ω - W j (τ r) ω) :=
      ((hW_ad j (τ (r + 1))).mono ((le_iSup ℱ (τ (r + 1))).trans le_sup_left) le_rfl).sub
        ((hW_ad j (τ r)).mono ((le_iSup ℱ (τ r)).trans le_sup_left) le_rfl)
    have hdiff_coord (i : Fin d) :
        Measurable[𝒢 (r + 1)]
          (fun ω ↦ ∑ j : Fin m,
            b (randomizedEulerGrid H b ξArr M τ W η r ω) i j *
              (W j (τ (r + 1)) ω - W j (τ r) ω)) := by
      refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_).measurable
      have hcont : Continuous (fun A : Matrix (Fin d) (Fin m) ℝ ↦ A i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact (hcont.comp_stronglyMeasurable hbX).mul (hdw_coord j).stronglyMeasurable
    have hdiff : Measurable[𝒢 (r + 1)]
        (fun ω ↦ WithLp.toLp 2 (b (randomizedEulerGrid H b ξArr M τ W η r ω) *ᵥ
          (WithLp.toLp 2 fun j ↦ W j (τ (r + 1)) ω - W j (τ r) ω).ofLp)) := by
      have hmeas_vec : Measurable[𝒢 (r + 1)]
          (fun ω (i : Fin d) ↦ ∑ j : Fin m,
            b (randomizedEulerGrid H b ξArr M τ W η r ω) i j *
              (W j (τ (r + 1)) ω - W j (τ r) ω)) :=
        (@measurable_pi_iff _ _ _ (𝒢 (r + 1)) _ _).mpr fun i ↦ hdiff_coord i
      exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp hmeas_vec
    rw [randomizedEulerGrid_succ_eq]
    exact (hXr.add ((continuous_const_smul ((τ (r + 1) : ℝ) - (τ r : ℝ))).measurable.comp
      hdrift)).add hdiff

/-- Independence of the `k`-th randomization batch `σ`-algebra from the `k`-th discrete randomized
Euler grid iterate. -/
theorem randomizedEulerGrid_indep_batch_sigma [IsProbabilityMeasure P]
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {ξArr : ℕ → ℕ → Ω → α}
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hH_meas : Measurable (Function.uncurry H))
    (hb_meas : Measurable b)
    (τ : ℕ → ℝ≥0) {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW_ad : ∀ j : Fin m, Adapted ℱ (W j))
    (M : ℕ) (η : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Indep (⨆ j : ℕ, MeasurableSpace.comap (ξArr k j) inferInstance)
      (MeasurableSpace.comap (randomizedEulerGrid H b ξArr M τ W η k) inferInstance) P := by
  have hmeas := measurable_randomizedEulerGrid_past ξArr hH_meas hb_meas τ hW_ad M η k
  exact indep_of_indep_of_le_right (hSetup.indep_batch_past k)
    (@Measurable.comap_le _ _ _ _ _ hmeas)

/-- Independence of the `k`-th discrete randomized Euler iterate from the `k`-th finite
randomization batch `(ξArr k 0, ..., ξArr k (M - 1))`. -/
theorem randomizedEulerGrid_indep_batch [IsProbabilityMeasure P]
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {ξArr : ℕ → ℕ → Ω → α}
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hH_meas : Measurable (Function.uncurry H))
    (hb_meas : Measurable b)
    (τ : ℕ → ℝ≥0) {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW_ad : ∀ j : Fin m, Adapted ℱ (W j))
    (M : ℕ) (η : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    IndepFun (randomizedEulerGrid H b ξArr M τ W η k)
      (fun ω (j : Fin M) ↦ ξArr k j.1 ω) P := by
  let mξ : MeasurableSpace Ω := ⨆ j : ℕ, MeasurableSpace.comap (ξArr k j) inferInstance
  have hbatch_meas : Measurable[mξ] (fun ω (j : Fin M) ↦ ξArr k j.1 ω) :=
    (@measurable_pi_iff Ω (Fin M) (fun _ ↦ α) mξ _ _).mpr fun j ↦
      (comap_measurable (ξArr k j.1)).mono
        (le_iSup (fun j' ↦ MeasurableSpace.comap (ξArr k j') inferInstance) j.1) le_rfl
  have hle : MeasurableSpace.comap (fun ω (j : Fin M) ↦ ξArr k j.1 ω) inferInstance ≤ mξ :=
    @Measurable.comap_le Ω (Fin M → α) mξ _ _ hbatch_meas
  exact indep_of_indep_of_le_right
    (randomizedEulerGrid_indep_batch_sigma hSetup hH_meas hb_meas τ hW_ad M η k).symm hle

/-- Independence of the `k`-th discrete randomized Euler iterate from any single sample `ξArr k j`
in the `k`-th batch. -/
theorem randomizedEulerGrid_indep_sample [IsProbabilityMeasure P]
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {ξArr : ℕ → ℕ → Ω → α}
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hH_meas : Measurable (Function.uncurry H))
    (hb_meas : Measurable b)
    (τ : ℕ → ℝ≥0) {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW_ad : ∀ j : Fin m, Adapted ℱ (W j))
    (M : ℕ) (η : EuclideanSpace ℝ (Fin d)) (k j : ℕ) :
    IndepFun (randomizedEulerGrid H b ξArr M τ W η k) (ξArr k j) P := by
  have hle : MeasurableSpace.comap (ξArr k j) inferInstance ≤
      ⨆ j' : ℕ, MeasurableSpace.comap (ξArr k j') inferInstance :=
    le_iSup (fun j' ↦ MeasurableSpace.comap (ξArr k j') inferInstance) j
  exact indep_of_indep_of_le_right
    (randomizedEulerGrid_indep_batch_sigma hSetup hH_meas hb_meas τ hW_ad M η k).symm hle

/-- Independence of the `k`-th discrete randomized Euler iterate from the subsequent Wiener
increment `ΔW_k` across a monotone partition. -/
theorem randomizedEulerGrid_indep_wienerInc {n k : ℕ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {ξArr : ℕ → ℕ → Ω → α}
    {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hH_meas : Measurable (Function.uncurry H))
    (hb_meas : Measurable b)
    {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Set.Iic n))
    (M : ℕ) (η : EuclideanSpace ℝ (Fin d)) (hk : k < n) :
    IndepFun (randomizedEulerGrid H b ξArr M τ W η k)
      (fun ω (j : Fin m) ↦ W j (τ (k + 1)) ω - W j (τ k) ω) P := by
  have hW_enl := hSetup.isFilteredIndepPreBrownian_enlarged hW
  have hW_ad : ∀ j : Fin m, Adapted ℱ (W j) := fun j ↦
    (hW.coord_isFilteredPreBrownianReal j).adapted
  have hstep : τ k ≤ τ (k + 1) := hτ hk.le (Nat.succ_le_of_lt hk) (Nat.le_succ k)
  have hind := ((isFilteredIndepPreBrownian_iff.mp hW_enl).2.2.2 hstep).2
  have hsm := stronglyMeasurable_randomizedEulerGrid_enlarged hSetup.measurable
    hH_meas hb_meas hτ hW_ad M η hk.le
  exact (indep_of_indep_of_le_right hind (@Measurable.comap_le _ _ _ _ _ hsm.measurable)).symm

end AdaptednessAndIndependence

/-! ### 3. `L^p` Membership and Uniform Finiteness (Fact 2) -/

section MomentFiniteness

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure α} {d m : ℕ}

/-- Any globally Lipschitz diffusion `b ∈ Lip(K)` is continuous. -/
theorem InLip.continuous {K : ℝ}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (hb : InLip K b) : Continuous b := by
  have hlip : LipschitzWith (Real.toNNReal K) b := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    calc
      ‖b x - b y‖ ≤ K * ‖x - y‖ := (inLip_iff.mp hb) x y
      _ ≤ (Real.toNNReal K : ℝ) * ‖x - y‖ := by
        gcongr
        exact Real.le_coe_toNNReal K
  exact hlip.continuous

/-- Any globally Lipschitz diffusion `b ∈ Lip(K)` is Borel measurable. -/
theorem InLip.measurable {K : ℝ}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (hb : InLip K b) : Measurable b :=
  hb.continuous.measurable

/-- Coordinatewise `L^p` membership of an `EuclideanSpace` random vector. -/
private lemma memLp_toLp_of_coord {q : ℝ≥0∞} {f : Fin d → Ω → ℝ}
    (hf : ∀ i : Fin d, MemLp (f i) q P) :
    MemLp (fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ f i ω) q P := by
  have haesm : AEStronglyMeasurable (fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ f i ω) P :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_aestronglyMeasurable
      (AEMeasurable.of_eval fun i ↦ (hf i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
  have hsum : MemLp (fun ω ↦ ∑ i : Fin d, ‖f i ω‖) q P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hf i).norm
  refine hsum.mono' haesm (.of_forall fun ω ↦ ?_)
  have hle : ‖WithLp.toLp 2 fun i : Fin d ↦ f i ω‖ ^ 2 ≤ (∑ i : Fin d, ‖f i ω‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hnn (i : Fin d) : 0 ≤ ‖f i ω‖ := norm_nonneg _
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)) (hnn i)
  nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin d ↦ f i ω),
    Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (f i ω)]

/-- `L^p` membership of a matrix entry from `L^p` membership in Frobenius norm. -/
private lemma memLp_entry_of_memLp_matrix {q : ℝ≥0∞} {Φ : Ω → Matrix (Fin d) (Fin m) ℝ}
    (hΦ : MemLp Φ q P) (i : Fin d) (j : Fin m) :
    MemLp (fun ω ↦ Φ ω i j) q P := by
  have hcont : Continuous (fun A : Matrix (Fin d) (Fin m) ℝ ↦ A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  refine hΦ.norm.mono' (hcont.comp_aestronglyMeasurable hΦ.aestronglyMeasurable)
    (.of_forall fun ω ↦ Matrix.norm_apply_le_frobenius_norm (Φ ω) i j)

/-- `L^p` membership of a pre-Brownian increment `W t - W s` for `s ≤ t` and `0 < p`. -/
private lemma memLp_sub_preBrownian' {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {s t : ℝ≥0} (hst : s ≤ t)
    {p : ℝ} (hp : 0 < p) :
    MemLp (fun ω ↦ W t ω - W s ω) (ENNReal.ofReal p) P := by
  have hlaw := hW.hasLaw_sub_of_le hst
  have hmem_gauss : MemLp (id : ℝ → ℝ) (ENNReal.ofReal p) (gaussianReal 0 (t - s)) := by
    have h : ENNReal.ofReal p = ((p.toNNReal : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hp.le]
      exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (Subtype.ext (Real.coe_toNNReal p hp.le).symm)
    rw [h]
    exact memLp_id_gaussianReal p.toNNReal
  rw [← hlaw.map_eq] at hmem_gauss
  exact (memLp_map_measure_iff hmem_gauss.aestronglyMeasurable hlaw.aemeasurable).mp hmem_gauss

/-- `L^p` membership of `U * (W t - W s)` when `U ∈ L^p(P)` is `ℱ s`-strongly measurable. -/
private lemma memLp_mul_of_indepFun_past' {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {s t : ℝ≥0} (hst : s ≤ t)
    {U : Ω → ℝ} (hU_meas : StronglyMeasurable[ℱ s] U)
    {p : ℝ} (hp : 0 < p) (hU_lp : MemLp U (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ U ω * (W t ω - W s ω)) (ENNReal.ofReal p) P := by
  have hP := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hV_lp : MemLp (fun ω ↦ W t ω - W s ω) (ENNReal.ofReal p) P :=
    memLp_sub_preBrownian' hW hst hp
  have hindep : IndepFun U (fun ω ↦ W t ω - W s ω) P :=
    (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_left (hW.indep_sub hst).symm hU_meas.measurable.comap_le)
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hUp : Integrable (fun ω ↦ |U ω| ^ p) P :=
    (hU_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs])
  have hVp : Integrable (fun ω ↦ |W t ω - W s ω| ^ p) P :=
    (hV_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs])
  have hindep_pow : IndepFun (fun ω ↦ |U ω| ^ p) (fun ω ↦ |W t ω - W s ω| ^ p) P := by
    have hm : Measurable (fun x : ℝ ↦ |x| ^ p) := continuous_abs.measurable.pow_const p
    exact hindep.comp hm hm
  have hprod_int : Integrable (fun ω ↦ |U ω * (W t ω - W s ω)| ^ p) P := by
    have heq : (fun ω ↦ |U ω * (W t ω - W s ω)| ^ p) =
        fun ω ↦ |U ω| ^ p * |W t ω - W s ω| ^ p := by
      ext ω; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [heq]
    exact hindep_pow.integrable_mul hUp hVp
  have hprod_aem : AEStronglyMeasurable (fun ω ↦ U ω * (W t ω - W s ω)) P :=
    hU_lp.aestronglyMeasurable.mul hV_lp.aestronglyMeasurable
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne ENNReal.ofReal_ne_top
    hprod_aem, ENNReal.toReal_ofReal hp.le]
  have hcongr : (fun ω ↦ ‖U ω * (W t ω - W s ω)‖ₑ ^ p) =
      fun ω ↦ ENNReal.ofReal (|U ω * (W t ω - W s ω)| ^ p) := by
    ext ω
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [hcongr]
  exact (hasFiniteIntegral_iff_ofReal
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mp hprod_int.2

/-- `L^p` membership of `ω ↦ b (X ω)` under `InLip K b` (without assuming `‖b 0‖ ≤ K`). -/
private lemma memLp_comp_inLip [IsFiniteMeasure P] {K : ℝ} {q : ℝ≥0∞}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hb : InLip K b) (hX_meas : Measurable X) (hX_lp : MemLp X q P) :
    MemLp (fun ω ↦ b (X ω)) q P := by
  let C := max ‖b 0‖ K
  have hbound : MemLp (fun ω ↦ |C| * (1 + ‖X ω‖)) q P :=
    ((memLp_const (1 : ℝ)).add hX_lp.norm).const_mul |C|
  refine hbound.mono' (stronglyMeasurable_comp_matrix' hb.measurable hX_meas).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  exact (fact_basic_properties_iv hb (X ω)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

/-- `L^p` membership of the randomized drift estimator at step `k` evaluated at `X_k`. -/
private lemma memLp_randomizedEulerDrift_step [IsProbabilityMeasure P]
    {L : α → ℝ} {K p : ℝ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {ξArr : ℕ → ℕ → Ω → α}
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 1 ≤ p) (hH : InClassA μ L K p H) (hb_meas : Measurable b)
    (hL : MemLp L (ENNReal.ofReal p) μ)
    (τ : ℕ → ℝ≥0) {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW_ad : ∀ j : Fin m, Adapted ℱ (W j))
    (M : ℕ) (η : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (hXk_meas : Measurable (randomizedEulerGrid H b ξArr M τ W η k))
    (hXk_lp : MemLp (randomizedEulerGrid H b ξArr M τ W η k) (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ randomizedEulerDrift H ξArr M k
      (randomizedEulerGrid H b ξArr M τ W η k ω) ω) (ENNReal.ofReal p) P := by
  have hsum : MemLp (fun ω ↦ ∑ j ∈ Finset.range M,
      H (ξArr k j ω) (randomizedEulerGrid H b ξArr M τ W η k ω)) (ENNReal.ofReal p) P :=
    memLp_finsetSum (Finset.range M) fun j _ ↦
      memLp_H_comp_of_indep hp hH hL hXk_meas hXk_lp
        (hSetup.measurable k j) (hSetup.map_eq k j)
        (randomizedEulerGrid_indep_sample hSetup hH.measurable hb_meas τ hW_ad M η k j)
  have heq : (fun ω ↦ randomizedEulerDrift H ξArr M k
      (randomizedEulerGrid H b ξArr M τ W η k ω) ω) =
      fun ω ↦ ((M : ℝ)⁻¹) • ∑ j ∈ Finset.range M,
        H (ξArr k j ω) (randomizedEulerGrid H b ξArr M τ W η k ω) := by
    funext ω; rw [randomizedEulerDrift_apply]
  rw [heq]
  exact hsum.const_smul ((M : ℝ)⁻¹)

/-- Triangle inequality for finite sums in `LpNorm` when `1 ≤ p`. -/
private lemma LpNorm_finsetSum_le {ι E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 1 ≤ p) (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) (ENNReal.ofReal p) P) :
    LpNorm P p (fun ω ↦ ∑ i ∈ s, f i ω) ≤ ∑ i ∈ s, LpNorm P p (f i) := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, LpNorm_def, norm_zero, Real.zero_rpow hp0.ne', integral_zero,
      Real.zero_rpow (one_div_pos.mpr hp0).ne', le_refl]
  | @insert a s ha ih =>
    have hfa : MemLp (f a) (ENNReal.ofReal p) P := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, MemLp (f i) (ENNReal.ofReal p) P :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_lp : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) (ENNReal.ofReal p) P :=
      memLp_finsetSum s hfs
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; rw [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha]
    have h1 := LpNorm_add_le hp hfa hsum_lp
    have h2 := ih hfs
    linarith

/-- `L^p` integrability (`2 ≤ p`) of every discrete randomized Euler grid iterate under the
literal coefficient class `InClassF μ L K p H b`. -/
theorem memLp_randomizedEulerGrid {n k : ℕ} {L : α → ℝ} {K p : ℝ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hF : InClassF μ L K p H b)
    (hL : MemLp L (ENNReal.ofReal p) μ)
    {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Set.Iic n))
    (M : ℕ) (η : EuclideanSpace ℝ (Fin d)) (hk : k ≤ n) :
    MemLp (randomizedEulerGrid H b ξArr M τ W η k) (ENNReal.ofReal p) P := by
  rcases inClassF_iff.mp hF with ⟨hH, hb⟩
  have hP : IsProbabilityMeasure P := (isFilteredIndepPreBrownian_iff.mp hW).1
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hW_ad : ∀ j : Fin m, Adapted ℱ (W j) := fun j ↦
    (hW.coord_isFilteredPreBrownianReal j).adapted
  have hW_enl := hSetup.isFilteredIndepPreBrownian_enlarged hW
  have hb_meas : Measurable b := hb.measurable
  induction k with
  | zero =>
    have h0 : randomizedEulerGrid H b ξArr M τ W η 0 = fun _ ↦ η :=
      funext (randomizedEulerGrid_zero H b ξArr M τ W η)
    rw [h0]
    exact memLp_const η
  | succ r ih =>
    have hrn : r < n := Nat.lt_of_succ_le hk
    have hstep : τ r ≤ τ (r + 1) := hτ hrn.le hk (Nat.le_succ r)
    have hXr_lp : MemLp (randomizedEulerGrid H b ξArr M τ W η r) (ENNReal.ofReal p) P :=
      ih hrn.le
    have hXr_sm : StronglyMeasurable[enlargedFiltration ℱ ξArr hSetup.measurable (τ r)]
        (randomizedEulerGrid H b ξArr M τ W η r) :=
      stronglyMeasurable_randomizedEulerGrid_enlarged hSetup.measurable
        hH.measurable hb_meas hτ hW_ad M η hrn.le
    have hXr_meas : Measurable (randomizedEulerGrid H b ξArr M τ W η r) :=
      hXr_sm.measurable.mono ((enlargedFiltration ℱ ξArr hSetup.measurable).le (τ r)) le_rfl
    have hdrift_lp := memLp_randomizedEulerDrift_step hSetup hp1 hH hb_meas hL τ hW_ad M η r
      hXr_meas hXr_lp
    have hbX_lp : MemLp (fun ω ↦ b (randomizedEulerGrid H b ξArr M τ W η r ω))
        (ENNReal.ofReal p) P :=
      memLp_comp_inLip hb hXr_meas hXr_lp
    have hbX_sm : StronglyMeasurable[enlargedFiltration ℱ ξArr hSetup.measurable (τ r)]
        (fun ω ↦ b (randomizedEulerGrid H b ξArr M τ W η r ω)) :=
      stronglyMeasurable_comp_matrix' hb_meas hXr_sm.measurable
    have hdiff_lp : MemLp
        (fun ω ↦ WithLp.toLp 2 (b (randomizedEulerGrid H b ξArr M τ W η r ω) *ᵥ
          (WithLp.toLp 2 fun j ↦ W j (τ (r + 1)) ω - W j (τ r) ω).ofLp))
        (ENNReal.ofReal p) P := by
      refine memLp_toLp_of_coord fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
      have hcont : Continuous (fun A : Matrix (Fin d) (Fin m) ℝ ↦ A i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact memLp_mul_of_indepFun_past' (hW_enl.coord_isFilteredPreBrownianReal j) hstep
        (hcont.comp_stronglyMeasurable hbX_sm) hp0 (memLp_entry_of_memLp_matrix hbX_lp i j)
    rw [randomizedEulerGrid_succ_eq]
    exact (hXr_lp.add (hdrift_lp.const_smul ((τ (r + 1) : ℝ) - (τ r : ℝ)))).add hdiff_lp

/-- `L^p` integrability (`2 ≤ p`) of the continuous-time randomized Euler interpolation under the
literal coefficient class `InClassF μ L K p H b`. -/
theorem memLp_randomizedEulerCont {n : ℕ} {L : α → ℝ} {K p : ℝ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hF : InClassF μ L K p H b)
    (hL : MemLp L (ENNReal.ofReal p) μ)
    {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Set.Iic n))
    (M : ℕ) (η : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    MemLp (randomizedEulerCont H b ξArr M τ n W η t) (ENNReal.ofReal p) P := by
  rcases inClassF_iff.mp hF with ⟨hH, hb⟩
  have hP : IsProbabilityMeasure P := (isFilteredIndepPreBrownian_iff.mp hW).1
  have hgrid_sm (k : ℕ) (hk : k < n) :
      StronglyMeasurable[enlargedFiltration ℱ ξArr hSetup.measurable (τ k)]
        (randomizedEulerGrid H b ξArr M τ W η k) :=
    stronglyMeasurable_randomizedEulerGrid_enlarged hSetup.measurable
      hH.measurable hb.measurable hτ
      (fun j ↦ (hW.coord_isFilteredPreBrownianReal j).adapted) M η hk.le
  have hgrid_lp (k : ℕ) (hk : k < n) :
      MemLp (randomizedEulerGrid H b ξArr M τ W η k) (ENNReal.ofReal p) P :=
    memLp_randomizedEulerGrid hW hSetup hp hF hL hτ M η hk.le
  have hdrift_lp : MemLp
      (fun ω ↦ ∑ k ∈ Finset.range n,
        ((min (τ (k + 1)) t : ℝ) - (min (τ k) t : ℝ)) •
          randomizedEulerDrift H ξArr M k (randomizedEulerGrid H b ξArr M τ W η k ω) ω)
      (ENNReal.ofReal p) P := by
    refine memLp_finsetSum (Finset.range n) fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have hXk_meas : Measurable (randomizedEulerGrid H b ξArr M τ W η k) :=
      (hgrid_sm k hk').measurable.mono
        ((enlargedFiltration ℱ ξArr hSetup.measurable).le (τ k)) le_rfl
    exact (memLp_randomizedEulerDrift_step hSetup (by linarith) hH hb.measurable hL τ
      (fun j ↦ (hW.coord_isFilteredPreBrownianReal j).adapted) M η k
      hXk_meas (hgrid_lp k hk')).const_smul ((min (τ (k + 1)) t : ℝ) - (min (τ k) t : ℝ))
  have hdiff_lp : MemLp
      (vecSimpleGains τ n (fun k ω' ↦ b (randomizedEulerGrid H b ξArr M τ W η k ω')) W t)
      (ENNReal.ofReal p) P := by
    refine memLp_vecSimpleGains (hSetup.isFilteredIndepPreBrownian_enlarged hW) hW_cont hτ
      (fun k hk ↦ stronglyMeasurable_comp_matrix' hb.measurable (hgrid_sm k hk).measurable)
      hp ?_ t
    intro k hk
    have hXk_meas : Measurable (randomizedEulerGrid H b ξArr M τ W η k) :=
      (hgrid_sm k hk).measurable.mono
        ((enlargedFiltration ℱ ξArr hSetup.measurable).le (τ k)) le_rfl
    exact memLp_comp_inLip hb hXk_meas (hgrid_lp k hk)
  have hcont : randomizedEulerCont H b ξArr M τ n W η t = fun ω ↦
      η +
        (∑ k ∈ Finset.range n,
          ((min (τ (k + 1)) t : ℝ) - (min (τ k) t : ℝ)) •
            randomizedEulerDrift H ξArr M k (randomizedEulerGrid H b ξArr M τ W η k ω) ω) +
        vecSimpleGains τ n (fun k ω' ↦ b (randomizedEulerGrid H b ξArr M τ W η k ω')) W t ω := by
    funext ω; rw [randomizedEulerCont_apply]
  rw [hcont]
  exact ((memLp_const η).add hdrift_lp).add hdiff_lp

/-- Uniform finiteness of the `L^p(Ω)` norm of the continuous randomized Euler scheme over `[0, T]`
for fixed `n, M`, under the literal coefficient class `InClassF μ L K p H b`. -/
theorem fact_finite_alg {L : α → ℝ} {K p : ℝ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hF : InClassF μ L K p H b)
    (hL : MemLp L (ENNReal.ofReal p) μ)
    (T : ℝ≥0) (n M : ℕ) (η : EuclideanSpace ℝ (Fin d)) :
    BddAbove
      ((fun t : ℝ≥0 ↦
        LpNorm P p (randomizedEulerCont H b ξArr M (multidimUniformMesh T n) n W η t)) ''
          Set.Icc 0 T) := by
  rcases inClassF_iff.mp hF with ⟨hH, hb⟩
  have hP : IsProbabilityMeasure P := (isFilteredIndepPreBrownian_iff.mp hW).1
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hW_ad : ∀ j : Fin m, Adapted ℱ (W j) := fun j ↦
    (hW.coord_isFilteredPreBrownianReal j).adapted
  have hW_enl := hSetup.isFilteredIndepPreBrownian_enlarged hW
  have hb_meas : Measurable b := hb.measurable
  let mesh := multidimUniformMesh T n
  have hmesh_mono : Monotone mesh := monotone_multidimUniformMesh T n
  have hmesh : MonotoneOn mesh (Set.Iic n) := hmesh_mono.monotoneOn _
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin d) := randomizedEulerGrid H b ξArr M mesh W η
  let D : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦
    randomizedEulerDrift H ξArr M k (X k ω) ω
  let B : ℕ → Ω → Matrix (Fin d) (Fin m) ℝ := fun k ω ↦ b (X k ω)
  have hX_sm (k : ℕ) (hk : k < n) :
      StronglyMeasurable[enlargedFiltration ℱ ξArr hSetup.measurable (mesh k)] (X k) :=
    stronglyMeasurable_randomizedEulerGrid_enlarged hSetup.measurable
      hH.measurable hb_meas hmesh hW_ad M η hk.le
  have hX_lp (k : ℕ) (hk : k < n) : MemLp (X k) (ENNReal.ofReal p) P :=
    memLp_randomizedEulerGrid hW hSetup hp hF hL hmesh M η hk.le
  have hD_lp (k : ℕ) (hk : k < n) : MemLp (D k) (ENNReal.ofReal p) P := by
    have hXk_meas : Measurable (X k) :=
      (hX_sm k hk).measurable.mono
        ((enlargedFiltration ℱ ξArr hSetup.measurable).le (mesh k)) le_rfl
    exact memLp_randomizedEulerDrift_step hSetup hp1 hH hb_meas hL mesh hW_ad M η k
      hXk_meas (hX_lp k hk)
  have hB_sm (k : ℕ) (hk : k < n) :
      StronglyMeasurable[enlargedFiltration ℱ ξArr hSetup.measurable (mesh k)] (B k) :=
    stronglyMeasurable_comp_matrix' hb_meas (hX_sm k hk).measurable
  have hB_lp (k : ℕ) (hk : k < n) : MemLp (B k) (ENNReal.ofReal p) P := by
    have hXk_meas : Measurable (X k) :=
      (hX_sm k hk).measurable.mono
        ((enlargedFiltration ℱ ξArr hSetup.measurable).le (mesh k)) le_rfl
    exact memLp_comp_inLip hb hXk_meas (hX_lp k hk)
  let Mdiff : ℝ :=
    multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) *
      ∑ k ∈ Finset.range n, (T : ℝ) * ∫ ω, ‖B k ω‖ ^ p ∂P
  refine ⟨‖η‖ + (∑ k ∈ Finset.range n, (T : ℝ) * LpNorm P p (D k)) + Mdiff ^ (1 / p), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht.2
  have hdrift_lp : MemLp
      (fun ω ↦ ∑ k ∈ Finset.range n,
        ((min (mesh (k + 1)) t : ℝ) - (min (mesh k) t : ℝ)) • D k ω)
      (ENNReal.ofReal p) P :=
    memLp_finsetSum (Finset.range n) fun k hk ↦
      (hD_lp k (Finset.mem_range.mp hk)).const_smul
        ((min (mesh (k + 1)) t : ℝ) - (min (mesh k) t : ℝ))
  have hdiff_lp : MemLp (vecSimpleGains mesh n B W t) (ENNReal.ofReal p) P :=
    memLp_vecSimpleGains hW_enl hW_cont hmesh hB_sm hp hB_lp t
  have hcont_eq : randomizedEulerCont H b ξArr M mesh n W η t = fun ω ↦
      (η + ∑ k ∈ Finset.range n,
        ((min (mesh (k + 1)) t : ℝ) - (min (mesh k) t : ℝ)) • D k ω) +
        vecSimpleGains mesh n B W t ω := by
    funext ω; rw [randomizedEulerCont_apply]
  have htri1 : LpNorm P p (randomizedEulerCont H b ξArr M mesh n W η t) ≤
      ‖η‖ +
        LpNorm P p (fun ω ↦ ∑ k ∈ Finset.range n,
          ((min (mesh (k + 1)) t : ℝ) - (min (mesh k) t : ℝ)) • D k ω) +
        LpNorm P p (vecSimpleGains mesh n B W t) := by
    rw [hcont_eq]
    have h12 : MemLp
        (fun ω ↦ η + ∑ k ∈ Finset.range n,
          ((min (mesh (k + 1)) t : ℝ) - (min (mesh k) t : ℝ)) • D k ω)
        (ENNReal.ofReal p) P := (memLp_const η).add hdrift_lp
    have h1 := LpNorm_add_le hp1 h12 hdiff_lp
    have h2 := LpNorm_add_le hp1 (memLp_const η) hdrift_lp
    rw [LpNorm_const hp0] at h2
    linarith
  have hdrift_le :
      LpNorm P p (fun ω ↦ ∑ k ∈ Finset.range n,
          ((min (mesh (k + 1)) t : ℝ) - (min (mesh k) t : ℝ)) • D k ω) ≤
        ∑ k ∈ Finset.range n, (T : ℝ) * LpNorm P p (D k) := by
    refine (LpNorm_finsetSum_le
      (f := fun k ω ↦ ((min (mesh (k + 1)) t : ℝ) - (min (mesh k) t : ℝ)) • D k ω)
      hp1 (Finset.range n) fun k hk ↦
        (hD_lp k (Finset.mem_range.mp hk)).const_smul
          ((min (mesh (k + 1)) t : ℝ) - (min (mesh k) t : ℝ))).trans ?_
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [LpNorm_smul hp0]
    have hdt_nn : 0 ≤ (min (mesh (k + 1)) t : ℝ) - (min (mesh k) t : ℝ) := by
      have hle : min (mesh k) t ≤ min (mesh (k + 1)) t :=
        min_le_min_right t (hmesh_mono (Nat.le_succ k))
      exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)
    have hdt_le : (min (mesh (k + 1)) t : ℝ) - (min (mesh k) t : ℝ) ≤ (T : ℝ) := by
      have h1 : (min (mesh (k + 1)) t : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (min_le_right _ _)
      have h2 : (0 : ℝ) ≤ (min (mesh k) t : ℝ) := le_min (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
      linarith
    rw [abs_of_nonneg hdt_nn]
    exact mul_le_mul_of_nonneg_right hdt_le (LpNorm_nonneg P p (D k))
  have hdiff_le : LpNorm P p (vecSimpleGains mesh n B W t) ≤ Mdiff ^ (1 / p) := by
    have hbdg := integral_rpow_norm_vecSimpleGains_le hW_enl hW_cont hmesh hB_sm hp hB_lp t
    have hmom_le : ∫ ω, ‖vecSimpleGains mesh n B W t ω‖ ^ p ∂P ≤ Mdiff := by
      refine hbdg.trans ?_
      have hbdg_nn : 0 ≤ multidimBdgConst d m p := (multidimBdgConst_pos d m (by linarith)).le
      have htp_le : (t : ℝ) ^ (p / 2 - 1) ≤ (T : ℝ) ^ (p / 2 - 1) :=
        Real.rpow_le_rpow (NNReal.coe_nonneg t) htT (by linarith)
      have hsum_le :
          ∑ k ∈ Finset.range n,
            max 0 (min (t : ℝ) (mesh (k + 1) : ℝ) - (mesh k : ℝ)) * ∫ ω, ‖B k ω‖ ^ p ∂P ≤
          ∑ k ∈ Finset.range n, (T : ℝ) * ∫ ω, ‖B k ω‖ ^ p ∂P := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        refine max_le (NNReal.coe_nonneg T) ?_
        have h1 : min (t : ℝ) (mesh (k + 1) : ℝ) ≤ (t : ℝ) := min_le_left _ _
        have h2 : (0 : ℝ) ≤ (mesh k : ℝ) := NNReal.coe_nonneg _
        linarith
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n,
          max 0 (min (t : ℝ) (mesh (k + 1) : ℝ) - (mesh k : ℝ)) * ∫ ω, ‖B k ω‖ ^ p ∂P :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (le_max_left _ _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left htp_le hbdg_nn) hsum_le hsum_nn
        (mul_nonneg hbdg_nn (Real.rpow_nonneg (NNReal.coe_nonneg T) _))
    rw [LpNorm_def]
    exact Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hmom_le (by positivity)
  linarith

/-- Uniform finiteness of the `p`-th moment `∫ ‖\tilde{X}_{n,M}^{RE}(t)‖ ^ p ∂P` over `[0, T]`
for fixed `n, M`, under the literal coefficient class `InClassF μ L K p H b`. -/
theorem bddAbove_integral_rpow_norm_randomizedEulerCont {L : α → ℝ} {K p : ℝ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hF : InClassF μ L K p H b)
    (hL : MemLp L (ENNReal.ofReal p) μ)
    (T : ℝ≥0) (n M : ℕ) (η : EuclideanSpace ℝ (Fin d)) :
    BddAbove
      ((fun t : ℝ≥0 ↦
        ∫ ω, ‖randomizedEulerCont H b ξArr M (multidimUniformMesh T n) n W η t ω‖ ^ p ∂P) ''
          Set.Icc 0 T) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC⟩ := fact_finite_alg hW hW_cont hSetup hp hF hL T n M η
  refine ⟨(max C 0) ^ p, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  have hle : LpNorm P p (randomizedEulerCont H b ξArr M (multidimUniformMesh T n) n W η t) ≤
      max C 0 :=
    (hC ⟨t, ht, rfl⟩).trans (le_max_left C 0)
  rw [← LpNorm_rpow_eq hp0]
  exact Real.rpow_le_rpow (LpNorm_nonneg P p _) hle hp0.le

end MomentFiniteness

/-! ### 4. Grid-Point Monte Carlo Drift Approximation Bound (Lemma 3) -/

section DriftErrorBound

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure α} {d m : ℕ}

/-- Pointwise grid-step Monte Carlo drift approximation bound in `L^p(Ω)` at grid step `k ≤ n`,
under the literal coefficient class `InClassF μ L K p H b`. -/
theorem lem_a_diff_pointwise {n k : ℕ} {L : α → ℝ} {K p : ℝ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hF : InClassF μ L K p H b)
    (hL : MemLp L (ENNReal.ofReal p) μ)
    {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Set.Iic n))
    {M : ℕ} (hM : 0 < M) (η : EuclideanSpace ℝ (Fin d)) (hk : k ≤ n) :
    LpNorm P p (fun ω ↦
      driftOf μ H (randomizedEulerGrid H b ξArr M τ W η k ω) -
        randomizedEulerDrift H ξArr M k (randomizedEulerGrid H b ξArr M τ W η k ω) ω) ≤
      driftApproxConst d K p (LpNorm μ p L) *
        (1 + LpNorm P p (randomizedEulerGrid H b ξArr M τ W η k)) * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rcases inClassF_iff.mp hF with ⟨hH, hb⟩
  have hP : IsProbabilityMeasure P := (isFilteredIndepPreBrownian_iff.mp hW).1
  have hW_ad : ∀ j : Fin m, Adapted ℱ (W j) := fun j ↦
    (hW.coord_isFilteredPreBrownianReal j).adapted
  have hb_meas : Measurable b := hb.measurable
  have hξ_indep : iIndepFun (ξArr k) P := by
    have hinj : Function.Injective (fun j : ℕ ↦ (k, j)) := fun _ _ h ↦ (Prod.mk.inj h).2
    exact hSetup.iIndepFun.precomp (g := fun j : ℕ ↦ (k, j)) hinj
  have hX_sm := stronglyMeasurable_randomizedEulerGrid_enlarged hSetup.measurable
    hH.measurable hb_meas hτ hW_ad M η hk
  have hX_meas : Measurable (randomizedEulerGrid H b ξArr M τ W η k) :=
    hX_sm.measurable.mono ((enlargedFiltration ℱ ξArr hSetup.measurable).le (τ k)) le_rfl
  have hX_lp := memLp_randomizedEulerGrid hW hSetup hp hF hL hτ M η hk
  have hind := randomizedEulerGrid_indep_batch_sigma hSetup hH.measurable hb_meas τ hW_ad M η k
  have hbound := drift_mc_LpNorm_bound_of_indep (Nat.succ_le_of_lt hM) hp hH hL
    (fun j ↦ hSetup.measurable k j) (fun j ↦ hSetup.map_eq k j) hξ_indep hX_meas hX_lp hind
  have heq : (fun ω ↦
      driftOf μ H (randomizedEulerGrid H b ξArr M τ W η k ω) -
        randomizedEulerDrift H ξArr M k (randomizedEulerGrid H b ξArr M τ W η k ω) ω) =
      fun ω ↦
        driftOf μ H (randomizedEulerGrid H b ξArr M τ W η k ω) -
          (M : ℝ)⁻¹ • ∑ j ∈ Finset.range M,
            H (ξArr k j ω) (randomizedEulerGrid H b ξArr M τ W η k ω) := by
    funext ω; rw [randomizedEulerDrift_apply]
  rw [heq]
  exact hbound

/-- Uniform-constant grid-point Monte Carlo drift approximation bound in `L^p(Ω)` over the literal
coefficient class `InClassF μ L K p H b`. -/
theorem lem_a_diff {L : α → ℝ} {K p : ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hL : MemLp L (ENNReal.ofReal p) μ)
    (T : ℝ≥0) (η : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ),
        InClassF μ L K p H b →
        ∀ (n M : ℕ), 0 < n → 0 < M → ∀ k : ℕ, k < n →
          LpNorm P p (fun ω ↦
            driftOf μ H (randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η k ω) -
              randomizedEulerDrift H ξArr M k
                (randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η k ω) ω) ≤
            C * (1 + Finset.sup' (Finset.range (n + 1))
              (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
              (fun i ↦ LpNorm P p (randomizedEulerGrid H b ξArr M
                (multidimUniformMesh T n) W η i))) * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let C : ℝ := max (driftApproxConst d K p (LpNorm μ p L)) 0
  refine ⟨C, le_max_right _ _, fun H b hF n M _ hM k hk ↦ ?_⟩
  have hmesh : MonotoneOn (multidimUniformMesh T n) (Set.Iic n) :=
    (monotone_multidimUniformMesh T n).monotoneOn _
  have hpt := lem_a_diff_pointwise hW hSetup hp hF hL hmesh hM η hk.le
  have hsup :
      LpNorm P p (randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η k) ≤
        Finset.sup' (Finset.range (n + 1))
          (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
          (fun i ↦ LpNorm P p (randomizedEulerGrid H b ξArr M
            (multidimUniformMesh T n) W η i)) :=
    Finset.le_sup'
      (f := fun i ↦ LpNorm P p (randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))
  have hC_ge : driftApproxConst d K p (LpNorm μ p L) ≤ C := le_max_left _ _
  have hC_nn : 0 ≤ C := le_max_right _ _
  have h1_nn : 0 ≤ 1 + LpNorm P p
      (randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η k) := by
    linarith [LpNorm_nonneg P p (randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η k)]
  have hM_nn : 0 ≤ (M : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  refine hpt.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hM_nn
  exact mul_le_mul hC_ge (add_le_add_right hsup 1) h1_nn hC_nn

end DriftErrorBound

end Papers.arxiv_2405_20481

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "A Symplectic
   Discretization Based Proximal Point Algorithm for Convex Minimization", arXiv:2412.09077,
   https://arxiv.org/abs/2412.09077. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09077.DiscreteLittleO

import Mathlib.Analysis.Calculus.FDeriv.Norm

/-!
# Concrete SPPA Parameter Schedules and Nonsmooth Intended-Domain Witness

This module formalizes the concrete discrete parameter schedules from Section 3 of Yuan–Zhang
(`arXiv:2412.09077v1`) together with an explicit nonsmooth 2D intended-domain witness:

1. Constant proximal ratio schedule (`Papers.arxiv_2412_09077.constStepA`,
   `Papers.arxiv_2412_09077.constStepB`, `Papers.arxiv_2412_09077.constStepC`,
   `Papers.arxiv_2412_09077.constStepBigA`), including the factor-of-2 discrepancy
   `Papers.arxiv_2412_09077.constStepBigA_discrepancy`, $O(1 / k^2)$ (`r ≥ 2`,
   `Papers.arxiv_2412_09077.constStep_rate_bound`), and $o(1 / k^2)$ (`r > 2`,
   `Papers.arxiv_2412_09077.constStep_tendsto_zero_sq`).
2. Rising-factorial $p$-th order polynomial schedule (`Papers.arxiv_2412_09077.risingFact`,
   `Papers.arxiv_2412_09077.risingFactA`, `Papers.arxiv_2412_09077.risingFactB`,
   `Papers.arxiv_2412_09077.risingFactC`) with $O(1 / k^{(p)})$ (`d ∈ (0, 1]`,
   `Papers.arxiv_2412_09077.risingFact_rate_bound`) and $o(1 / k^{(p)})$ (`d ∈ (0, 1)`,
   `Papers.arxiv_2412_09077.risingFact_tendsto_zero`).
3. Exponential schedule (`Papers.arxiv_2412_09077.expStepA`,
   `Papers.arxiv_2412_09077.expStepB`, `Papers.arxiv_2412_09077.expStepC`,
   `Papers.arxiv_2412_09077.expStepBigA`) with $O(\rho^{-k})$ (`d ∈ (0, 1]`,
   `Papers.arxiv_2412_09077.expStep_rate_bound`) and $o(\rho^{-k})$ (`d ∈ (0, 1)`,
   `Papers.arxiv_2412_09077.expStep_tendsto_zero`).
4. Nonsmooth 2D witness `Papers.arxiv_2412_09077.nonsmoothEuclideanNorm_sppa_witness` for
   `f(x) = ‖x‖₂` on `EuclideanSpace ℝ (Fin 2)` with anisotropic positive definite `diagPosDefOp2`.

## Main declarations

* `Papers.arxiv_2412_09077.constStepA`, `Papers.arxiv_2412_09077.constStepB`,
  `Papers.arxiv_2412_09077.constStepC`, `Papers.arxiv_2412_09077.constStepBigA`,
  `Papers.arxiv_2412_09077.constStepBigA_discrepancy`,
  `Papers.arxiv_2412_09077.constStep_rate_bound`,
  `Papers.arxiv_2412_09077.constStep_tendsto_zero_sq`.
* `Papers.arxiv_2412_09077.risingFact`, `Papers.arxiv_2412_09077.risingFactA`,
  `Papers.arxiv_2412_09077.risingFactB`, `Papers.arxiv_2412_09077.risingFactC`,
  `Papers.arxiv_2412_09077.risingFact_rate_bound`,
  `Papers.arxiv_2412_09077.risingFact_tendsto_zero`.
* `Papers.arxiv_2412_09077.expStepA`, `Papers.arxiv_2412_09077.expStepB`,
  `Papers.arxiv_2412_09077.expStepC`, `Papers.arxiv_2412_09077.expStepBigA`,
  `Papers.arxiv_2412_09077.expStep_rate_bound`,
  `Papers.arxiv_2412_09077.expStep_tendsto_zero`.
* `Papers.arxiv_2412_09077.nonsmoothEuclideanNorm_sppa_witness`.

## Source correspondence

* Section 3 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 641–653):
  `Papers.arxiv_2412_09077.constStepA`, `Papers.arxiv_2412_09077.constStepB`,
  `Papers.arxiv_2412_09077.constStepC`, `Papers.arxiv_2412_09077.constStepBigA`,
  `Papers.arxiv_2412_09077.constStepBigA_discrepancy`,
  `Papers.arxiv_2412_09077.constStep_rate_bound`,
  `Papers.arxiv_2412_09077.constStep_tendsto_zero_sq`.
* Section 3 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 655–664, rising-factorial schedule):
  `Papers.arxiv_2412_09077.risingFact`, `Papers.arxiv_2412_09077.risingFact_rate_bound`,
  `Papers.arxiv_2412_09077.risingFact_tendsto_zero`.
* Section 3 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 666–675, exponential schedule):
  `Papers.arxiv_2412_09077.expStep_rate_bound`,
  `Papers.arxiv_2412_09077.expStep_tendsto_zero`.

## Formalization Notes

* `\label{ex:constant}` (Section 3, lines 643–651) sets `A_k = c k (k + r) / (2 r^2)` alongside
  `a_k = c (k + r) / r` and `b_k = k / r`, which yields `a_k b_k = c k (k + r) / r^2` (off by a
  factor of `1/2`, disproved in `Papers.arxiv_2412_09077.constStepBigA_discrepancy`). Using the
  exact product `A_k = c k (k + r) / r^2` satisfies `A_{k+1} - A_k ≤ (2 / r) a_k` and gives the
  stated `O(1/k²)` (`r ≥ 2`) and `o(1/k²)` (`r > 2`) rates.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2412_09077

section Schedules

/-- Constant-ratio SPPA parameter sequence `a k = c * ((k : ℝ) + r) / r`. -/
def constStepA (c r : ℝ) (k : ℕ) : ℝ := c * ((k : ℝ) + r) / r

/-- Definitional formula for `Papers.arxiv_2412_09077.constStepA`. -/
theorem constStepA_def (c r : ℝ) (k : ℕ) :
    constStepA c r k = c * ((k : ℝ) + r) / r := (rfl)

/-- Constant-ratio SPPA parameter sequence `b k = (k : ℝ) / r`. -/
def constStepB (r : ℝ) (k : ℕ) : ℝ := (k : ℝ) / r

/-- Definitional formula for `Papers.arxiv_2412_09077.constStepB`. -/
theorem constStepB_def (r : ℝ) (k : ℕ) :
    constStepB r k = (k : ℝ) / r := (rfl)

/-- Constant-ratio SPPA parameter sequence `c k = c * ((k : ℝ) + r) / r`. -/
def constStepC (c r : ℝ) (k : ℕ) : ℝ := c * ((k : ℝ) + r) / r

/-- Definitional formula for `Papers.arxiv_2412_09077.constStepC`. -/
theorem constStepC_def (c r : ℝ) (k : ℕ) :
    constStepC c r k = c * ((k : ℝ) + r) / r := (rfl)

/-- Repaired weight sequence `A k = c * k * (k + r) / r ^ 2 = constStepA c r k * constStepB r k`
for the constant proximal step-size schedule. -/
def constStepBigA (c r : ℝ) (k : ℕ) : ℝ := c * (k : ℝ) * ((k : ℝ) + r) / r ^ 2

/-- Definitional formula for `Papers.arxiv_2412_09077.constStepBigA`. -/
theorem constStepBigA_def (c r : ℝ) (k : ℕ) :
    constStepBigA c r k = c * (k : ℝ) * ((k : ℝ) + r) / r ^ 2 := (rfl)

/-- Proximal step-size ratio identity `constStepC c r k / (constStepB r k + 1) = c` for `r ≠ 0`
and `(k : ℝ) + r ≠ 0`. -/
theorem constStepC_div_b_add_one {c r : ℝ} (hr : r ≠ 0) {k : ℕ} (hkr : (k : ℝ) + r ≠ 0) :
    constStepC c r k / (constStepB r k + 1) = c := by
  rw [constStepC_def, constStepB_def]
  field_simp [hr, hkr]

/-- Exact product identity `constStepBigA c r k = constStepA c r k * constStepB r k`. -/
theorem constStepBigA_eq_mul (c r : ℝ) (k : ℕ) :
    constStepBigA c r k = constStepA c r k * constStepB r k := by
  rw [constStepBigA_def, constStepA_def, constStepB_def]; ring

/-- **Erratum witness for the constant-step schedule:** for any `c > 0`, `r > 0`, and `k ≥ 1`,
`constStepA c r k * constStepB r k ≠ c * k * (k + r) / (2 * r ^ 2)`. -/
theorem constStepBigA_discrepancy {c r : ℝ} (hc : 0 < c) (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) :
    constStepA c r k * constStepB r k ≠ c * (k : ℝ) * ((k : ℝ) + r) / (2 * r ^ 2) := by
  rw [← constStepBigA_eq_mul, constStepBigA_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hnum : 0 < c * (k : ℝ) * ((k : ℝ) + r) := by positivity
  intro heq
  have h2 : c * (k : ℝ) * ((k : ℝ) + r) / r ^ 2 =
      2 * (c * (k : ℝ) * ((k : ℝ) + r) / (2 * r ^ 2)) := by
    field_simp [hr.ne']
  rw [heq] at h2
  have hpos : 0 < c * (k : ℝ) * ((k : ℝ) + r) / (2 * r ^ 2) := by positivity
  linarith

/-- First difference bound
`constStepBigA c r (k + 1) - constStepBigA c r k ≤ (2 / r) * constStepA c r k`
when `0 < c` and `2 ≤ r`. -/
theorem constStepBigA_succ_sub_le {c r : ℝ} (hc : 0 < c) (hr : 2 ≤ r) (k : ℕ) :
    0 ≤ constStepBigA c r (k + 1) - constStepBigA c r k ∧
      constStepBigA c r (k + 1) - constStepBigA c r k ≤ (2 / r) * constStepA c r k := by
  have hr_pos : 0 < r := by linarith
  rw [constStepBigA_def, constStepBigA_def, constStepA_def]
  push_cast
  have hdiff : c * ((k : ℝ) + 1) * ((k : ℝ) + 1 + r) / r ^ 2 -
      c * (k : ℝ) * ((k : ℝ) + r) / r ^ 2 = c * (2 * (k : ℝ) + r + 1) / r ^ 2 := by ring
  rw [hdiff]
  refine ⟨by positivity, ?_⟩
  rw [show (2 / r) * (c * ((k : ℝ) + r) / r) = c * (2 * (k : ℝ) + 2 * r) / r ^ 2 by ring]
  apply div_le_div_of_nonneg_right ?_ (sq_nonneg r)
  nlinarith

/-- Rising factorial `k^{(p)} = ∏ i < p, ((k : ℝ) + i)`. -/
def risingFact (p k : ℕ) : ℝ := ∏ i ∈ Finset.range p, ((k : ℝ) + (i : ℝ))

/-- Definitional formula for `Papers.arxiv_2412_09077.risingFact`. -/
theorem risingFact_def (p k : ℕ) :
    risingFact p k = ∏ i ∈ Finset.range p, ((k : ℝ) + (i : ℝ)) := (rfl)

private lemma risingFact_zero_left (k : ℕ) : risingFact 0 k = 1 := by simp [risingFact_def]

private lemma risingFact_succ_left (p k : ℕ) :
    risingFact (p + 1) k = risingFact p k * ((k : ℝ) + (p : ℝ)) := by
  simp [risingFact_def, Finset.prod_range_succ]

private lemma risingFact_succ_mul_left (p k : ℕ) :
    risingFact (p + 1) k = (k : ℝ) * risingFact p (k + 1) := by
  rw [risingFact_def, Finset.prod_range_succ', risingFact_def]
  push_cast
  simp only [add_zero, mul_comm (k : ℝ)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring

private lemma risingFact_succ_sub_eq {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    risingFact p (k + 1) - risingFact p k = (p : ℝ) * risingFact (p - 1) (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [show m + 1 - 1 = m by omega, risingFact_succ_left m (k + 1), risingFact_succ_mul_left m k]
  push_cast; ring

private lemma risingFact_nonneg (p k : ℕ) : 0 ≤ risingFact p k :=
  Finset.prod_nonneg fun _ _ ↦ by positivity

private lemma risingFact_pos {p k : ℕ} (hk : 1 ≤ k) : 0 < risingFact p k :=
  Finset.prod_pos fun _ _ ↦ by
    have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    linarith [Nat.cast_nonneg (α := ℝ) ‹_›]

/-- Rising-factorial `p`-th order parameter sequence `a_k = p d⁻¹ (k + 1)^{(p - 1)}`. -/
def risingFactA (p : ℕ) (d : ℝ) (k : ℕ) : ℝ :=
  (p : ℝ) * d⁻¹ * risingFact (p - 1) (k + 1)

/-- Definitional formula for `Papers.arxiv_2412_09077.risingFactA`. -/
theorem risingFactA_def (p : ℕ) (d : ℝ) (k : ℕ) :
    risingFactA p d k = (p : ℝ) * d⁻¹ * risingFact (p - 1) (k + 1) := (rfl)

/-- Rising-factorial `p`-th order parameter sequence `b_k = d p⁻¹ k`. -/
def risingFactB (p : ℕ) (d : ℝ) (k : ℕ) : ℝ :=
  d * (p : ℝ)⁻¹ * (k : ℝ)

/-- Definitional formula for `Papers.arxiv_2412_09077.risingFactB`. -/
theorem risingFactB_def (p : ℕ) (d : ℝ) (k : ℕ) :
    risingFactB p d k = d * (p : ℝ)⁻¹ * (k : ℝ) := (rfl)

/-- Rising-factorial `p`-th order parameter sequence `c_k = a_k`. -/
def risingFactC (p : ℕ) (d : ℝ) (k : ℕ) : ℝ :=
  risingFactA p d k

/-- Definitional formula for `Papers.arxiv_2412_09077.risingFactC`. -/
theorem risingFactC_def (p : ℕ) (d : ℝ) (k : ℕ) :
    risingFactC p d k = risingFactA p d k := (rfl)

/-- Exponential-rate SPPA parameter sequence `a_k = d⁻¹ (ρ - 1) ρ^k`. -/
def expStepA (ρ d : ℝ) (k : ℕ) : ℝ := d⁻¹ * (ρ - 1) * ρ ^ k

/-- Definitional formula for `Papers.arxiv_2412_09077.expStepA`. -/
theorem expStepA_def (ρ d : ℝ) (k : ℕ) :
    expStepA ρ d k = d⁻¹ * (ρ - 1) * ρ ^ k := (rfl)

/-- Exponential-rate SPPA parameter sequence `b_k = d (ρ - 1)⁻¹`. -/
def expStepB (ρ d : ℝ) (_ : ℕ) : ℝ := d * (ρ - 1)⁻¹

/-- Definitional formula for `Papers.arxiv_2412_09077.expStepB`. -/
theorem expStepB_def (ρ d : ℝ) (k : ℕ) :
    expStepB ρ d k = d * (ρ - 1)⁻¹ := (rfl)

/-- Exponential-rate SPPA parameter sequence `c_k = a_k`. -/
def expStepC (ρ d : ℝ) (k : ℕ) : ℝ := expStepA ρ d k

/-- Definitional formula for `Papers.arxiv_2412_09077.expStepC`. -/
theorem expStepC_def (ρ d : ℝ) (k : ℕ) :
    expStepC ρ d k = expStepA ρ d k := (rfl)

/-- Exponential-rate SPPA weight sequence `A_k = ρ^k`. -/
def expStepBigA (ρ : ℝ) (k : ℕ) : ℝ := ρ ^ k

/-- Definitional formula for `Papers.arxiv_2412_09077.expStepBigA`. -/
theorem expStepBigA_def (ρ : ℝ) (k : ℕ) :
    expStepBigA ρ k = ρ ^ k := (rfl)

section ScheduleTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **$O(1 / k^2)$ convergence rate for the constant-step SPPA schedule** (`r ≥ 2`, `c > 0`):
for all `k ≥ 1`,
`(f (sppaX ... k)).toReal - minValue f ≤
  distL L x₀ (minimizerSet f) ^ 2 * r ^ 2 / (2 * c * k * (k + r))`. -/
theorem constStep_rate_bound {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) (hΩ : (minimizerSet f).Nonempty)
    {c r : ℝ} (hc : 0 < c) (hr : 2 ≤ r) {x₀ : H} (hx₀ : f x₀ ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    (f (sppaX L f (constStepA c r) (constStepB r) (constStepC c r) x₀ k)).toReal - minValue f ≤
      distL L x₀ (minimizerSet f) ^ 2 * r ^ 2 / (2 * c * (k : ℝ) * ((k : ℝ) + r)) := by
  have hr_pos : 0 < r := by linarith
  have hparam : IsSPPAParamSeq (constStepA c r) (constStepB r) (constStepC c r) := by
    rw [isSPPAParamSeq_iff]
    refine ⟨?_, ?_, fun j hj ↦ ⟨?_, ?_⟩, fun j ↦ ?_⟩
    · simp only [constStepA_def, Nat.cast_zero, zero_add, mul_div_cancel_right₀ _ hr_pos.ne']
      exact hc.le
    · simp [constStepB_def]
    · rw [constStepA_def]; positivity
    · have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [constStepB_def]; positivity
    · rw [constStepC_def]; positivity
  have hA_le : ∀ j, constStepBigA c r (j + 1) - constStepBigA c r j ≤ constStepA c r j := fun j ↦ by
    have hle := (constStepBigA_succ_sub_le hc hr j).2
    have h2r : 2 / r ≤ 1 := (div_le_one hr_pos).2 hr
    exact hle.trans (mul_le_of_le_one_left
      (by rw [constStepA_def]; positivity) h2r)
  have hrate := sppa_rate_bound hL hf hΩ hparam (constStepBigA_eq_mul c r)
    (fun j ↦ (constStepBigA_succ_sub_le hc hr j).1) hA_le
    (fun j ↦ by
      rw [constStepC_def, constStepA_def]
      linarith [show (0 : ℝ) ≤ c * ((j : ℝ) + r) / r by positivity])
    hx₀ hk
  have hA0 : constStepBigA c r 0 = 0 := by simp [constStepBigA_def]
  rw [hA0, zero_div, zero_mul, zero_add, constStepBigA_def] at hrate
  refine hrate.trans_eq ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  field_simp [hc.ne', hr_pos.ne', hk_pos.ne', (by positivity : (k : ℝ) + r ≠ 0)]

/-- **$o(1 / k^2)$ convergence rate for the constant-step SPPA schedule when `r > 2`**. -/
theorem constStep_tendsto_zero_sq {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) (hΩ : (minimizerSet f).Nonempty)
    {c r : ℝ} (hc : 0 < c) (hr : 2 < r) {x₀ : H} (hx₀ : f x₀ ≠ ⊤) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 *
        ((f (sppaX L f (constStepA c r) (constStepB r) (constStepC c r) x₀ k)).toReal -
          minValue f)) atTop (𝓝 0) := by
  have hr_pos : 0 < r := by linarith
  have hparam : IsSPPAParamSeq (constStepA c r) (constStepB r) (constStepC c r) := by
    rw [isSPPAParamSeq_iff]
    refine ⟨?_, ?_, fun j hj ↦ ⟨?_, ?_⟩, fun j ↦ ?_⟩
    · simp only [constStepA_def, Nat.cast_zero, zero_add, mul_div_cancel_right₀ _ hr_pos.ne']
      exact hc.le
    · simp [constStepB_def]
    · rw [constStepA_def]; positivity
    · have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [constStepB_def]; positivity
    · rw [constStepC_def]; positivity
  have hc_diff_bdd : BddAbove (Set.range fun j : {j : ℕ // 1 ≤ j} ↦
      (constStepC c r (j.1 + 1) - constStepC c r j.1) / constStepA c r j.1) := by
    refine ⟨1, fun y ⟨j, hy⟩ ↦ ?_⟩
    dsimp only at hy
    rw [← hy, constStepC_def, constStepC_def, constStepA_def]
    push_cast
    have hj_pos : (0 : ℝ) < (j.1 : ℝ) + r := by positivity
    have hdiv : (c * ((j.1 : ℝ) + 1 + r) / r - c * ((j.1 : ℝ) + r) / r) /
        (c * ((j.1 : ℝ) + r) / r) = 1 / ((j.1 : ℝ) + r) := by
      field_simp [hc.ne', hr_pos.ne', hj_pos.ne']; ring
    rw [hdiv]
    exact (div_le_one hj_pos).2 (by linarith [j.2, hr, (by exact_mod_cast j.2 : (1 : ℝ) ≤ j.1)])
  have hb_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) / constStepB r k) atTop (𝓝 r) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := (by exact_mod_cast hk : (0 : ℝ) < (k : ℝ)).ne'
    rw [constStepB_def]; field_simp [hr_pos.ne', hk_ne]
  have hmain := sppa_tendsto_zero_of_sublinear_b hL hf hΩ hparam (constStepBigA_eq_mul c r)
    (d := 2 / r) ⟨by positivity, (div_lt_one hr_pos).2 hr⟩
    (fun j ↦ (constStepBigA_succ_sub_le hc hr.le j).1)
    (fun j ↦ (constStepBigA_succ_sub_le hc hr.le j).2)
    hc_diff_bdd (by linarith : 1 < r) hb_lim (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_one (K := 0)
    (fun j _ ↦ by simp only [constStepC_def, constStepA_def, one_mul]; exact ⟨le_rfl, le_rfl⟩) hx₀
  have hratio : Tendsto (fun k : ℕ ↦ (r ^ 2 / c) *
      (constStepBigA c r k * ((f (sppaX L f (constStepA c r) (constStepB r) (constStepC c r)
        x₀ k)).toReal - minValue f))) atTop (𝓝 0) := by
    simpa [mul_zero] using hmain.const_mul (r ^ 2 / c)
  have hgap_nn : ∀ k ≥ 1, 0 ≤ (f (sppaX L f (constStepA c r) (constStepB r)
      (constStepC c r) x₀ k)).toReal - minValue f := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact sub_minValue_nonneg hf.isProper hΩ
      (apply_sppaX_succ_ne_top (a := constStepA c r) hL hf x₀
        (hparam.b_nonneg m) (hparam.c_pos m))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio
    ((eventually_ge_atTop 1).mono fun k hk ↦ mul_nonneg (sq_nonneg _) (hgap_nn k hk))
    ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hle : (k : ℝ) ^ 2 ≤ (r ^ 2 / c) * constStepBigA c r k := by
    rw [constStepBigA_def]
    have heq : (r ^ 2 / c) * (c * (k : ℝ) * ((k : ℝ) + r) / r ^ 2) = (k : ℝ) * ((k : ℝ) + r) := by
      field_simp [hc.ne', hr_pos.ne']
    rw [heq]; nlinarith
  have := mul_le_mul_of_nonneg_right hle (hgap_nn k hk)
  linarith

/-- **$O(1 / k^{(p)})$ convergence rate for the rising-factorial $p$-th order SPPA schedule**
(`p ≥ 1`, `d ∈ (0, 1]`). -/
theorem risingFact_rate_bound {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) (hΩ : (minimizerSet f).Nonempty)
    {p : ℕ} (hp : 1 ≤ p) {d : ℝ} (hd : d ∈ Set.Ioc 0 1) {x₀ : H} (hx₀ : f x₀ ≠ ⊤)
    {k : ℕ} (hk : 1 ≤ k) :
    (f (sppaX L f (risingFactA p d) (risingFactB p d) (risingFactC p d) x₀ k)).toReal -
        minValue f ≤
      (risingFact p 0 / risingFact p k) * ((f x₀).toReal - minValue f) +
        distL L x₀ (minimizerSet f) ^ 2 / (2 * risingFact p k) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hparam : IsSPPAParamSeq (risingFactA p d) (risingFactB p d) (risingFactC p d) := by
    rw [isSPPAParamSeq_iff]
    refine ⟨?_, ?_, fun j hj ↦ ⟨?_, ?_⟩, fun j ↦ ?_⟩
    · rw [risingFactA_def]
      exact mul_nonneg (mul_nonneg hp_pos.le (inv_nonneg.2 hd.1.le)) (risingFact_nonneg _ _)
    · simp [risingFactB_def]
    · rw [risingFactA_def]
      exact mul_pos (mul_pos hp_pos (inv_pos.2 hd.1))
        (risingFact_pos (Nat.succ_le_succ (Nat.zero_le j)))
    · have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [risingFactB_def]; exact mul_pos (mul_pos hd.1 (inv_pos.2 hp_pos)) hj_pos
    · rw [risingFactC_def, risingFactA_def]
      exact mul_pos (mul_pos hp_pos (inv_pos.2 hd.1))
        (risingFact_pos (Nat.succ_le_succ (Nat.zero_le j)))
  have hA : ∀ j, risingFact p j = risingFactA p d j * risingFactB p d j := fun j ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
    rw [risingFactA_def, risingFactB_def, show m + 1 - 1 = m by omega,
      risingFact_succ_mul_left m j]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm_ne, hd.1.ne']
  have hdiff : ∀ j, risingFact p (j + 1) - risingFact p j = d * risingFactA p d j := fun j ↦ by
    rw [risingFact_succ_sub_eq hp j, risingFactA_def]
    field_simp [hd.1.ne']
  exact sppa_rate_bound hL hf hΩ hparam hA
    (fun j ↦ by rw [hdiff j]; exact mul_nonneg hd.1.le (hparam.a_nonneg j))
    (fun j ↦ by rw [hdiff j]; exact mul_le_of_le_one_left (hparam.a_nonneg j) hd.2)
    (fun j ↦ by rw [risingFactC_def]; linarith [hparam.a_nonneg j]) hx₀ hk

/-- **$o(1 / k^{(p)})$ convergence rate for the rising-factorial $p$-th order SPPA schedule when
`d ∈ (0, 1)`**. -/
theorem risingFact_tendsto_zero {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) (hΩ : (minimizerSet f).Nonempty)
    {p : ℕ} (hp : 1 ≤ p) {d : ℝ} (hd : d ∈ Set.Ioo 0 1) {x₀ : H} (hx₀ : f x₀ ≠ ⊤) :
    Tendsto (fun k : ℕ ↦ risingFact p k *
        ((f (sppaX L f (risingFactA p d) (risingFactB p d) (risingFactC p d) x₀ k)).toReal -
          minValue f)) atTop (𝓝 0) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hparam : IsSPPAParamSeq (risingFactA p d) (risingFactB p d) (risingFactC p d) := by
    rw [isSPPAParamSeq_iff]
    refine ⟨?_, ?_, fun j hj ↦ ⟨?_, ?_⟩, fun j ↦ ?_⟩
    · rw [risingFactA_def]
      exact mul_nonneg (mul_nonneg hp_pos.le (inv_nonneg.2 hd.1.le)) (risingFact_nonneg _ _)
    · simp [risingFactB_def]
    · rw [risingFactA_def]
      exact mul_pos (mul_pos hp_pos (inv_pos.2 hd.1))
        (risingFact_pos (Nat.succ_le_succ (Nat.zero_le j)))
    · have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [risingFactB_def]; exact mul_pos (mul_pos hd.1 (inv_pos.2 hp_pos)) hj_pos
    · rw [risingFactC_def, risingFactA_def]
      exact mul_pos (mul_pos hp_pos (inv_pos.2 hd.1))
        (risingFact_pos (Nat.succ_le_succ (Nat.zero_le j)))
  have hA : ∀ j, risingFact p j = risingFactA p d j * risingFactB p d j := fun j ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
    rw [risingFactA_def, risingFactB_def, show m + 1 - 1 = m by omega,
      risingFact_succ_mul_left m j]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm_ne, hd.1.ne']
  have hdiff : ∀ j, risingFact p (j + 1) - risingFact p j = d * risingFactA p d j := fun j ↦ by
    rw [risingFact_succ_sub_eq hp j, risingFactA_def]
    field_simp [hd.1.ne']
  have hc_diff_bdd : BddAbove (Set.range fun j : {j : ℕ // 1 ≤ j} ↦
      (risingFactC p d (j.1 + 1) - risingFactC p d j.1) / risingFactA p d j.1) := by
    refine ⟨p, fun y ⟨j, hy⟩ ↦ ?_⟩
    dsimp only at hy
    rw [← hy, risingFactC_def, risingFactC_def, risingFactA_def, risingFactA_def]
    have hr_pos : 0 < risingFact (p - 1) (j.1 + 1) := risingFact_pos (by omega)
    have hprod_le :
        risingFact (p - 1) (j.1 + 2) ≤ ((p : ℝ) + 1) * risingFact (p - 1) (j.1 + 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
      rw [show m + 1 - 1 = m by omega]
      have hrel : risingFact m (j.1 + 2) * ((j.1 : ℝ) + 1) =
          risingFact m (j.1 + 1) * ((j.1 : ℝ) + 1 + m) := by
        have h1 := risingFact_succ_mul_left m (j.1 + 1)
        have h2 := risingFact_succ_left m (j.1 + 1)
        push_cast at h1 h2
        linarith
      have hj1_pos : (0 : ℝ) < (j.1 : ℝ) + 1 := by positivity
      have hm_pos : 0 < risingFact m (j.1 + 1) := risingFact_pos (by omega)
      have hdiv : risingFact m (j.1 + 2) / risingFact m (j.1 + 1) =
          ((j.1 : ℝ) + 1 + m) / ((j.1 : ℝ) + 1) := by
        field_simp [hm_pos.ne', hj1_pos.ne']; linarith [hrel]
      have hle_p : ((j.1 : ℝ) + 1 + m) / ((j.1 : ℝ) + 1) ≤ (m : ℝ) + 1 + 1 := by
        rw [div_le_iff₀ hj1_pos]
        have hj1 : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast j.2
        nlinarith
      rw [← div_le_iff₀ hm_pos]
      push_cast; exact hdiv ▸ hle_p
    have hquot : ((p : ℝ) * d⁻¹ * risingFact (p - 1) (j.1 + 1 + 1) -
        (p : ℝ) * d⁻¹ * risingFact (p - 1) (j.1 + 1)) /
        ((p : ℝ) * d⁻¹ * risingFact (p - 1) (j.1 + 1)) =
        risingFact (p - 1) (j.1 + 2) / risingFact (p - 1) (j.1 + 1) - 1 := by
      field_simp [hp_pos.ne', hd.1.ne', hr_pos.ne']
    rw [hquot]
    have := (div_le_iff₀ hr_pos).2 hprod_le
    linarith
  have hb_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) / risingFactB p d k) atTop (𝓝 ((p : ℝ) / d)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := (by exact_mod_cast hk : (0 : ℝ) < (k : ℝ)).ne'
    rw [risingFactB_def]; field_simp [hp_pos.ne', hd.1.ne', hk_ne]
  have hβ_gt1 : 1 < (p : ℝ) / d :=
    (one_lt_div hd.1).2 (by linarith [(by exact_mod_cast hp : (1 : ℝ) ≤ p), hd.2])
  exact sppa_tendsto_zero_of_sublinear_b hL hf hΩ hparam hA hd
    (fun j ↦ by rw [hdiff j]; exact mul_nonneg hd.1.le (hparam.a_nonneg j))
    (fun j ↦ by rw [hdiff j]) hc_diff_bdd hβ_gt1 hb_lim
    (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_one (K := 0)
    (fun j _ ↦ by simp only [risingFactC_def, one_mul]; exact ⟨le_rfl, le_rfl⟩) hx₀

/-- **$O(\rho^{-k})$ convergence rate for the exponential-rate SPPA schedule**
(`ρ > 1`, `d ∈ (0, 1]`). -/
theorem expStep_rate_bound {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) (hΩ : (minimizerSet f).Nonempty)
    {ρ d : ℝ} (hρ : 1 < ρ) (hd : d ∈ Set.Ioc 0 1) {x₀ : H} (hx₀ : f x₀ ≠ ⊤)
    {k : ℕ} (hk : 1 ≤ k) :
    (f (sppaX L f (expStepA ρ d) (expStepB ρ d) (expStepC ρ d) x₀ k)).toReal - minValue f ≤
      ρ ^ (-((k : ℝ))) * (((f x₀).toReal - minValue f) + distL L x₀ (minimizerSet f) ^ 2 / 2) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρ1 : 0 < ρ - 1 := sub_pos.2 hρ
  have hparam : IsSPPAParamSeq (expStepA ρ d) (expStepB ρ d) (expStepC ρ d) := by
    rw [isSPPAParamSeq_iff]
    refine ⟨?_, ?_, fun j _ ↦ ⟨?_, ?_⟩, fun j ↦ ?_⟩
    · rw [expStepA_def]
      exact mul_nonneg (mul_nonneg (inv_nonneg.2 hd.1.le) hρ1.le) (pow_nonneg hρ_pos.le 0)
    · rw [expStepB_def]; exact mul_nonneg hd.1.le (inv_nonneg.2 hρ1.le)
    · rw [expStepA_def]; exact mul_pos (mul_pos (inv_pos.2 hd.1) hρ1) (pow_pos hρ_pos j)
    · rw [expStepB_def]; exact mul_pos hd.1 (inv_pos.2 hρ1)
    · rw [expStepC_def, expStepA_def]
      exact mul_pos (mul_pos (inv_pos.2 hd.1) hρ1) (pow_pos hρ_pos j)
  have hA : ∀ j, expStepBigA ρ j = expStepA ρ d j * expStepB ρ d j := fun j ↦ by
    rw [expStepBigA_def, expStepA_def, expStepB_def]
    field_simp [hd.1.ne', hρ1.ne']
  have hdiff : ∀ j, expStepBigA ρ (j + 1) - expStepBigA ρ j = d * expStepA ρ d j := fun j ↦ by
    rw [expStepBigA_def, expStepBigA_def, expStepA_def, pow_succ]
    field_simp [hd.1.ne']
  have hrate := sppa_rate_bound hL hf hΩ hparam hA
    (fun j ↦ by rw [hdiff j]; exact mul_nonneg hd.1.le (hparam.a_nonneg j))
    (fun j ↦ by rw [hdiff j]; exact mul_le_of_le_one_left (hparam.a_nonneg j) hd.2)
    (fun j ↦ by rw [expStepC_def]; linarith [hparam.a_nonneg j]) hx₀ hk
  rw [show expStepBigA ρ 0 = 1 by simp [expStepBigA_def], expStepBigA_def, one_div] at hrate
  refine hrate.trans_eq ?_
  rw [Real.rpow_neg hρ_pos.le, Real.rpow_natCast]
  ring

/-- **$o(\rho^{-k})$ convergence rate for the exponential-rate SPPA schedule when `d ∈ (0, 1)`**. -/
theorem expStep_tendsto_zero {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) (hΩ : (minimizerSet f).Nonempty)
    {ρ d : ℝ} (hρ : 1 < ρ) (hd : d ∈ Set.Ioo 0 1) {x₀ : H} (hx₀ : f x₀ ≠ ⊤) :
    Tendsto (fun k : ℕ ↦ ρ ^ k *
        ((f (sppaX L f (expStepA ρ d) (expStepB ρ d) (expStepC ρ d) x₀ k)).toReal -
          minValue f)) atTop (𝓝 0) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρ1 : 0 < ρ - 1 := sub_pos.2 hρ
  have hparam : IsSPPAParamSeq (expStepA ρ d) (expStepB ρ d) (expStepC ρ d) := by
    rw [isSPPAParamSeq_iff]
    refine ⟨?_, ?_, fun j _ ↦ ⟨?_, ?_⟩, fun j ↦ ?_⟩
    · rw [expStepA_def]
      exact mul_nonneg (mul_nonneg (inv_nonneg.2 hd.1.le) hρ1.le) (pow_nonneg hρ_pos.le 0)
    · rw [expStepB_def]; exact mul_nonneg hd.1.le (inv_nonneg.2 hρ1.le)
    · rw [expStepA_def]; exact mul_pos (mul_pos (inv_pos.2 hd.1) hρ1) (pow_pos hρ_pos j)
    · rw [expStepB_def]; exact mul_pos hd.1 (inv_pos.2 hρ1)
    · rw [expStepC_def, expStepA_def]
      exact mul_pos (mul_pos (inv_pos.2 hd.1) hρ1) (pow_pos hρ_pos j)
  have hA : ∀ j, expStepBigA ρ j = expStepA ρ d j * expStepB ρ d j := fun j ↦ by
    rw [expStepBigA_def, expStepA_def, expStepB_def]; field_simp [hd.1.ne', hρ1.ne']
  have hdiff : ∀ j, expStepBigA ρ (j + 1) - expStepBigA ρ j = d * expStepA ρ d j := fun j ↦ by
    rw [expStepBigA_def, expStepBigA_def, expStepA_def, pow_succ]; field_simp [hd.1.ne']
  exact sppa_tendsto_zero_of_linear_growth hL hf hΩ hparam hA hd
    (fun j ↦ by rw [hdiff j]; exact mul_nonneg hd.1.le (hparam.a_nonneg j))
    (fun j ↦ by rw [hdiff j])
    (fun j ↦ by rw [expStepC_def]; linarith [hparam.a_nonneg j])
    (γ := d⁻¹ * (ρ - 1)) (mul_pos (inv_pos.2 hd.1) hρ1)
    (fun j ↦ by rw [expStepBigA_def, expStepA_def]) hx₀

end ScheduleTheorems

end Schedules

section NonsmoothWitness

/-- **Intended-domain nonsmooth 2D witness:** on `H = EuclideanSpace ℝ (Fin 2)` with the
anisotropic positive definite operator `diagPosDefOp2` (`diag(5, 2)`) and the nonsmooth convex
function `f(x) = ‖x‖₂` (`0 ∈ Ω`), `f` is closed proper convex, not differentiable at `0`, and the
constant-step SPPA schedule (`c = 1`, `r = 3 > 2`) satisfies `k^2 (f(x_k) - minValue f) → 0`. -/
theorem nonsmoothEuclideanNorm_sppa_witness :
    let H := EuclideanSpace ℝ (Fin 2)
    let L : H →L[ℝ] H := diagPosDefOp2
    let f : H → EReal := fun x ↦ (‖x‖ : EReal)
    let x₀ : H := EuclideanSpace.single 0 1 + (2 : ℝ) • EuclideanSpace.single 1 1
    IsPosDefOp L ∧ IsClosedProperConvex f ∧ (0 : H) ∈ minimizerSet f ∧ f x₀ ≠ ⊤ ∧
      ¬ DifferentiableAt ℝ (fun x : H ↦ ‖x‖) 0 ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 *
        ((f (sppaX L f (constStepA 1 3) (constStepB 3) (constStepC 1 3) x₀ k)).toReal -
          minValue f)) atTop (𝓝 0) := by
  intro H L f x₀
  have hL : IsPosDefOp L := isPosDefOp_diagPosDefOp2_and_nonscalar.1
  have hconv : ConvexOn ℝ Set.univ (fun x : H ↦ ‖x‖) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
      (norm_add_le (a • x) (b • y)).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; rfl)⟩
  have hf : IsClosedProperConvex f := isClosedProperConvex_coe continuous_norm hconv
  have h0_min : (0 : H) ∈ minimizerSet f := by
    rw [mem_minimizerSet_iff]
    intro y
    change ((‖(0 : H)‖ : ℝ) : EReal) ≤ ((‖y‖ : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff, norm_zero]
    exact norm_nonneg y
  have hx₀ : f x₀ ≠ ⊤ := EReal.coe_ne_top _
  have hnd : ¬ DifferentiableAt ℝ (fun x : H ↦ ‖x‖) 0 := not_differentiableAt_norm_zero H
  exact ⟨hL, hf, h0_min, hx₀, hnd,
    constStep_tendsto_zero_sq hL hf ⟨0, h0_min⟩ zero_lt_one (by norm_num) hx₀⟩

end NonsmoothWitness

end Papers.arxiv_2412_09077

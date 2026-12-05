module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Juan C. Muñoz-Sánchez, J. Tomás Lázaro, Julia Hillung, María J. Olmo-Uceda, Josep Sardanyés, and
Santiago F. Elena, "Quasineutral multistability in an epidemiological-like model for
defective-helper betacoronavirus infection in cell cultures", arXiv:2402.08620 (v2),
https://arxiv.org/abs/2402.08620. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_08620.Model
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Boundedness, Positive Invariance, and Biological Lyapunov Function

This module establishes a priori monotonicity, positive invariance of the biological nonnegative
orthant, global forward existence of trajectories, and uniform boundedness for the defective-helper
betacoronavirus ODE system (Section 3 & Section 4.1).

## Main declarations

* `Papers.arxiv_2402_08620.totalParticleEnergy`: the biological Lyapunov function
  $L(x) = V + D + B (C + C_V + C_D + C_{DV})$.
* `Papers.arxiv_2402_08620.hasDerivAt_totalParticleEnergy`: exact derivative identity
  $\frac{d}{dt} L(x(t)) = -\iota (V (C + C_D) + D (C + C_V))$.
* `Papers.arxiv_2402_08620.antitoneOn_totalCells`,
  `Papers.arxiv_2402_08620.antitoneOn_totalParticleEnergy`: monotonic decrease of total cell count
  $C_T(t)$ and total particle-cell energy $L(x(t))$ along any nonnegative solution on $[0, T]$.
* `Papers.arxiv_2402_08620.viral_load_le_initial_energy`: uniform upper bound
  $V(t) + D(t) \le V(0) + D(0) + B C_T(0)$ and $C_T(t) \le C_T(0)$ for all $t \in [0, T]$ along any
  nonnegative solution.
* `Papers.arxiv_2402_08620.globalForwardSolution`: for every initial state
  $x_0 \in [0, \infty)^6$, the unique global forward solution $x(t)$ defined for all $t \ge 0$,
  staying inside $[0, \infty)^6$ (`mem_nonnegOrthant_globalForwardSolution`), solving
  `IsSolutionOn p x (Ici 0)` (`isSolutionOn_globalForwardSolution`), and satisfying the uniform
  energy bound.
* `Papers.arxiv_2402_08620.nonnegOrthant_invariant_of_solution`: every continuous ODE solution on
  $[0, T]$ starting in $[0, \infty)^6$ remains in $[0, \infty)^6$ on $[0, T]$.
* `Papers.arxiv_2402_08620.paper_benchmark_witness`: joint intended-domain inhabitation check on
  the benchmark parameters ($B = 100, \beta = 0.2, \delta = 2, \iota = 10, \alpha = 1$), standard
  initial condition $(1, 0, 0, 0, m q_{V_0}, m(1 - q_{V_0}))$, equilibrium planes, and global
  forward ODE solution.

## Source correspondence

All references are to `MunozLazHillOlmSardElena24_v2.tex`
(`arXiv:2402.08620v2`), Sections 3 and 4.1–4.2:
* Boundedness and orthant invariance in $[0, \infty)^6$ (lines 298, 561, 660–663):
  `totalParticleEnergy`, `hasDerivAt_totalParticleEnergy`, `antitoneOn_totalCells`,
  `antitoneOn_totalParticleEnergy`, `viral_load_le_initial_energy`, `globalForwardSolution`,
  `nonnegOrthant_invariant_of_solution`.

## Formalization Notes

None in this module. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2402_08620

open Set Metric Filter
open scoped Topology

/-- Total particle-cell Lyapunov energy
$L(x) = V + D + B (C + C_V + C_D + C_{DV})$. -/
def totalParticleEnergy (p : Params) (x : State) : ℝ :=
  stateV x + stateD x + p.B * totalCells x

/-- Definitional equation for `totalParticleEnergy`. -/
lemma totalParticleEnergy_def (p : Params) (x : State) :
    totalParticleEnergy p x = stateV x + stateD x + p.B * totalCells x := rfl

/-- Exact derivative of $L(x(t))$ along any ODE solution:
$\frac{d}{dt}(V + D + B C_T) = -\iota (V (C + C_D) + D (C + C_V))$. -/
theorem hasDerivAt_totalParticleEnergy {p : Params} {x : ℝ → State} {I : Set ℝ}
    (hx : IsSolutionOn p x I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => totalParticleEnergy p (x s))
      (-p.ι * (stateV (x t) * (stateC (x t) + stateCD (x t)) +
        stateD (x t) * (stateC (x t) + stateCV (x t)))) t := by
  have hV := hx.hasDerivAt_V ht
  have hD := hx.hasDerivAt_D ht
  have hCT := (hx.hasDerivAt_totalCells ht).const_mul p.B
  have hsum := (hV.add hD).add hCT
  have hB1 : p.eta * (1 + p.β) = p.B := p.eta_mul_one_add_β
  have hB2 : (1 + p.β + p.δ) * (p.eta / p.kappa) = p.B := p.coinfected_burst_size
  refine hsum.congr_deriv ?_
  have halg : (p.α * p.eta * (stateCV (x t) + stateCDV (x t) / p.kappa) -
      p.ι * stateV (x t) * (stateC (x t) + stateCD (x t)) +
      (p.α * p.β * p.eta * (stateCV (x t) + stateCDV (x t) / p.kappa) +
        p.α * p.δ * p.eta * (stateCDV (x t) / p.kappa) -
        p.ι * stateD (x t) * (stateC (x t) + stateCV (x t)))) +
      p.B * (-p.α * (stateCV (x t) + stateCDV (x t))) =
      -p.ι * (stateV (x t) * (stateC (x t) + stateCD (x t)) +
        stateD (x t) * (stateC (x t) + stateCV (x t))) := by
    linear_combination p.α * stateCV (x t) * hB1 + p.α * stateCDV (x t) * hB2
  exact halg

private lemma continuousOn_coord_state {x : ℝ → State} {s : Set ℝ} (hcont : ContinuousOn x s)
    (i : Fin 6) : ContinuousOn (fun t => x t i) s :=
  (continuous_apply i).comp_continuousOn
    ((EuclideanSpace.equiv (Fin 6) ℝ).continuous.comp_continuousOn hcont)

/-- Monotonic decrease of total cell population $C_T(t)$ along any nonnegative continuous
solution on $[0, T]$. -/
theorem antitoneOn_totalCells {p : Params} {x : ℝ → State} {T : ℝ}
    (hsol : IsSolutionOn p x (Icc 0 T)) (hcont : ContinuousOn x (Icc 0 T))
    (hnn : ∀ t ∈ Icc 0 T, x t ∈ nonnegOrthant) :
    AntitoneOn (fun t => totalCells (x t)) (Icc 0 T) := by
  have hmono : MonotoneOn (fun t => -(totalCells (x t))) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (f' := fun t => p.α * (stateCV (x t) + stateCDV (x t))) ?_ ?_ ?_
    · have hC := continuousOn_coord_state hcont 0
      have hCV := continuousOn_coord_state hcont 1
      have hCD := continuousOn_coord_state hcont 2
      have hCDV := continuousOn_coord_state hcont 3
      exact (((hC.add hCV).add hCD).add hCDV).neg
    · intro t ht
      exact ((hsol.hasDerivAt_totalCells (interior_subset ht)).neg.congr_deriv
        (by ring)).hasDerivWithinAt
    · intro t ht
      have hmem := (mem_nonnegOrthant_iff (x t)).mp (hnn t (interior_subset ht))
      nlinarith [p.α_pos, hmem.2.1, hmem.2.2.2.1]
  intro a ha b hb hab
  have := hmono ha hb hab
  linarith

/-- Monotonic decrease of the Lyapunov energy $L(x(t)) = V(t) + D(t) + B C_T(t)$ along any
nonnegative continuous solution on $[0, T]$. -/
theorem antitoneOn_totalParticleEnergy {p : Params} {x : ℝ → State} {T : ℝ}
    (hsol : IsSolutionOn p x (Icc 0 T)) (hcont : ContinuousOn x (Icc 0 T))
    (hnn : ∀ t ∈ Icc 0 T, x t ∈ nonnegOrthant) :
    AntitoneOn (fun t => totalParticleEnergy p (x t)) (Icc 0 T) := by
  have hmono : MonotoneOn (fun t => -(totalParticleEnergy p (x t))) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (f' := fun t => p.ι * (stateV (x t) * (stateC (x t) + stateCD (x t)) +
        stateD (x t) * (stateC (x t) + stateCV (x t)))) ?_ ?_ ?_
    · have hC := continuousOn_coord_state hcont 0
      have hCV := continuousOn_coord_state hcont 1
      have hCD := continuousOn_coord_state hcont 2
      have hCDV := continuousOn_coord_state hcont 3
      have hV := continuousOn_coord_state hcont 4
      have hD := continuousOn_coord_state hcont 5
      exact ((hV.add hD).add (continuousOn_const.mul (((hC.add hCV).add hCD).add hCDV))).neg
    · intro t ht
      exact ((hasDerivAt_totalParticleEnergy hsol (interior_subset ht)).neg.congr_deriv
        (by ring)).hasDerivWithinAt
    · intro t ht
      have hmem := (mem_nonnegOrthant_iff (x t)).mp (hnn t (interior_subset ht))
      have hc : 0 ≤ stateC (x t) := hmem.1
      have hcv : 0 ≤ stateCV (x t) := hmem.2.1
      have hcd : 0 ≤ stateCD (x t) := hmem.2.2.1
      have hv : 0 ≤ stateV (x t) := hmem.2.2.2.2.1
      have hd : 0 ≤ stateD (x t) := hmem.2.2.2.2.2
      have hι : 0 < p.ι := p.ι_pos
      positivity
  intro a ha b hb hab
  have := hmono ha hb hab
  linarith

/-- Uniform a priori upper bounds on cell and viral populations for any nonnegative solution:
for all $t \in [0, T]$, $C_T(t) \le C_T(0)$ and
$V(t) + D(t) \le V(0) + D(0) + B C_T(0)$. -/
theorem viral_load_le_initial_energy {p : Params} {x : ℝ → State} {T : ℝ}
    (hsol : IsSolutionOn p x (Icc 0 T)) (hcont : ContinuousOn x (Icc 0 T))
    (hnn : ∀ t ∈ Icc 0 T, x t ∈ nonnegOrthant) {t : ℝ} (ht : t ∈ Icc 0 T) :
    totalCells (x t) ≤ totalCells (x 0) ∧
    stateV (x t) + stateD (x t) ≤ stateV (x 0) + stateD (x 0) + p.B * totalCells (x 0) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hCT : totalCells (x t) ≤ totalCells (x 0) :=
    antitoneOn_totalCells hsol hcont hnn h0 ht ht.1
  have hL : totalParticleEnergy p (x t) ≤ totalParticleEnergy p (x 0) :=
    antitoneOn_totalParticleEnergy hsol hcont hnn h0 ht ht.1
  have hmem := (mem_nonnegOrthant_iff (x t)).mp (hnn t ht)
  have hCT_nn : 0 ≤ totalCells (x t) := by
    rw [totalCells_def]
    linarith [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1]
  have hB_CT_nn : 0 ≤ p.B * totalCells (x t) := mul_nonneg p.B_pos.le hCT_nn
  rw [totalParticleEnergy_def, totalParticleEnergy_def] at hL
  exact ⟨hCT, by linarith⟩

/-! ### Global forward existence and positive invariance of the nonnegative orthant -/

/-- Coordinatewise projection of a state onto the nonnegative orthant $[0, \infty)^6$. -/
noncomputable def clampNonneg (x : State) : State :=
  mkState (max (stateC x) 0) (max (stateCV x) 0) (max (stateCD x) 0)
    (max (stateCDV x) 0) (max (stateV x) 0) (max (stateD x) 0)

@[simp]
lemma clampNonneg_apply (x : State) (i : Fin 6) : clampNonneg x i = max (x i) 0 := by
  fin_cases i <;> rfl

/-- `clampNonneg x` always lies in `nonnegOrthant`. -/
lemma clampNonneg_mem (x : State) : clampNonneg x ∈ nonnegOrthant := by
  rw [mem_nonnegOrthant_iff]
  simp [clampNonneg]

/-- `clampNonneg` fixes every point of `nonnegOrthant`. -/
lemma clampNonneg_of_mem {x : State} (hx : x ∈ nonnegOrthant) : clampNonneg x = x := by
  rw [mem_nonnegOrthant_iff] at hx
  apply state_ext <;> simp [clampNonneg, hx]

/-- `clampNonneg` is $1$-Lipschitz on `State = EuclideanSpace ℝ (Fin 6)`. -/
lemma lipschitzWith_clampNonneg : LipschitzWith 1 clampNonneg := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖clampNonneg x - clampNonneg y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcoord : |clampNonneg x i - clampNonneg y i| ≤ |x i - y i| := by
      have hmax : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b => by
        rw [abs_le]
        rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
        · simp [max_eq_right ha, max_eq_right hb]
        · simp only [max_eq_right ha, max_eq_left hb, zero_sub]
          constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
        · simp only [max_eq_left ha, max_eq_right hb, sub_zero]
          constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
        · simp only [max_eq_left ha, max_eq_left hb]
          exact ⟨neg_abs_le _, le_abs_self _⟩
      fin_cases i <;> exact hmax _ _
    simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcoord 2
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- The Euclidean norm of a nonnegative state is bounded above by its $\ell^1$ sum
$C_T(x) + V(x) + D(x)$. -/
lemma norm_le_totalCells_add_VD {x : State} (hx : x ∈ nonnegOrthant) :
    ‖x‖ ≤ totalCells x + stateV x + stateD x := by
  rw [mem_nonnegOrthant_iff, stateC_eq, stateCV_eq, stateCD_eq, stateCDV_eq, stateV_eq,
    stateD_eq] at hx
  have hsum_nn : 0 ≤ totalCells x + stateV x + stateD x := by
    rw [totalCells_def, stateC_eq, stateCV_eq, stateCD_eq, stateCDV_eq, stateV_eq, stateD_eq]
    linarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2]
  have hsq : ‖x‖ ^ 2 ≤ (totalCells x + stateV x + stateD x) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]
    simp only [Real.norm_eq_abs, sq_abs, totalCells_def, stateC_eq, stateCV_eq, stateCD_eq,
      stateCDV_eq, stateV_eq, stateD_eq]
    nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hsum_nn] at hsqrt

/-- The betacoronavirus vector field `vectorField p` is $C^1$ (in fact $C^\infty$) everywhere. -/
theorem contDiff_vectorField (p : Params) : ContDiff ℝ 1 (vectorField p) := by
  have hcoord : ∀ j : Fin 6, ContDiff ℝ 1 (fun x : State => x j) := fun j =>
    ((ContinuousLinearMap.proj j).comp
      (EuclideanSpace.equiv (Fin 6) ℝ).toContinuousLinearMap).contDiff
  have hpi : ContDiff ℝ 1
      (fun x : State => (EuclideanSpace.equiv (Fin 6) ℝ) (vectorField p x)) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact ((contDiff_const.mul (hcoord 0)).mul ((hcoord 4).add (hcoord 5)))
    · exact (((contDiff_const.mul (hcoord 0)).mul (hcoord 4)).sub
        ((hcoord 1).mul ((contDiff_const.mul (hcoord 5)).add contDiff_const)))
    · exact (contDiff_const.mul (((hcoord 0).mul (hcoord 5)).sub ((hcoord 2).mul (hcoord 4))))
    · exact ((contDiff_const.mul
        (((hcoord 2).mul (hcoord 4)).add ((hcoord 1).mul (hcoord 5)))).sub
        (contDiff_const.mul (hcoord 3)))
    · exact ((contDiff_const.mul ((hcoord 1).add ((hcoord 3).div_const p.kappa))).sub
        ((contDiff_const.mul (hcoord 4)).mul ((hcoord 0).add (hcoord 2))))
    · exact (((contDiff_const.mul ((hcoord 1).add ((hcoord 3).div_const p.kappa))).add
        (contDiff_const.mul ((hcoord 3).div_const p.kappa))).sub
        ((contDiff_const.mul (hcoord 5)).mul ((hcoord 0).add (hcoord 1))))
  exact (EuclideanSpace.equiv (Fin 6) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi

/-- On every closed ball `closedBall 0 R`, `vectorField p` is Lipschitz. -/
theorem exists_lipschitzOnWith_vectorField_closedBall (p : Params) (R : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K (vectorField p) (closedBall (0 : State) R) :=
  (contDiff_vectorField p).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 R) (isCompact_closedBall 0 R)

/-- Nonnegative-clamped, radially-retracted cutoff vector field on `State`. -/
noncomputable def nonnegCutoffField (p : Params) (R : ℝ) (x : State) : State :=
  vectorField p (TauCeti.radialRetraction R (clampNonneg x))

/-- Definitional equation for `nonnegCutoffField`. -/
lemma nonnegCutoffField_def (p : Params) (R : ℝ) (x : State) :
    nonnegCutoffField p R x = vectorField p (TauCeti.radialRetraction R (clampNonneg x)) := rfl

/-- `nonnegCutoffField p R` is globally Lipschitz whenever `0 ≤ R`. -/
lemma exists_lipschitzWith_nonnegCutoffField (p : Params) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : NNReal, LipschitzWith K (nonnegCutoffField p R) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_vectorField_closedBall p R
  refine ⟨K * 2 * 1, ?_⟩
  exact (hK.comp_radialRetraction hR).comp lipschitzWith_clampNonneg

/-- On the boundary of `nonnegOrthant`, every vanishing coordinate has nonnegative vector-field
velocity (inward-pointing / tangent condition). -/
lemma vectorField_coord_nonneg_of_eq_zero {p : Params} {u : State}
    (hu : u ∈ nonnegOrthant) {i : Fin 6} (hi : u i = 0) :
    0 ≤ vectorField p u i := by
  rw [mem_nonnegOrthant_iff] at hu
  rcases hu with ⟨hc, hcv, hcd, hcdv, hv, hd⟩
  have hα := p.α_pos.le
  have hβ := p.β_nonneg
  have hδ := p.δ_pos.le
  have hι := p.ι_pos.le
  have hη := p.eta_pos.le
  have hκ := p.kappa_pos.le
  fin_cases i
  · change -p.ι * stateC u * (stateV u + stateD u) ≥ 0
    have h0 : stateC u = 0 := hi
    rw [h0]; simp
  · change p.ι * stateC u * stateV u - stateCV u * (p.ι * stateD u + p.α) ≥ 0
    have h1 : stateCV u = 0 := hi
    rw [h1]; simp only [zero_mul, sub_zero]; positivity
  · change p.ι * (stateC u * stateD u - stateCD u * stateV u) ≥ 0
    have h2 : stateCD u = 0 := hi
    rw [h2]; simp only [zero_mul, sub_zero]; positivity
  · change p.ι * (stateCD u * stateV u + stateCV u * stateD u) - p.α * stateCDV u ≥ 0
    have h3 : stateCDV u = 0 := hi
    rw [h3]; simp only [mul_zero, sub_zero]; positivity
  · change p.α * p.eta * (stateCV u + stateCDV u / p.kappa) -
        p.ι * stateV u * (stateC u + stateCD u) ≥ 0
    have h4 : stateV u = 0 := hi
    rw [h4]; simp only [mul_zero, zero_mul, sub_zero]; positivity
  · change p.α * p.β * p.eta * (stateCV u + stateCDV u / p.kappa) +
        p.α * p.δ * p.eta * (stateCDV u / p.kappa) -
        p.ι * stateD u * (stateC u + stateCV u) ≥ 0
    have h5 : stateD u = 0 := hi
    rw [h5]; simp only [mul_zero, zero_mul, sub_zero]; positivity

/-- Positive invariance of `nonnegOrthant` for any flow of `nonnegCutoffField p R`. -/
private lemma nonnegOrthant_invariant_of_cutoff {p : Params} {R : ℝ} (hR : 0 ≤ R)
    {y : ℝ → State} (hy_sol : ∀ t, HasDerivAt y (nonnegCutoffField p R (y t)) t)
    (hy0 : y 0 ∈ nonnegOrthant) :
    ∀ t : ℝ, 0 ≤ t → y t ∈ nonnegOrthant := by
  intro t ht i
  by_contra hneg
  push Not at hneg
  have ht_pos : 0 < t :=
    lt_of_le_of_ne ht (fun h => by subst h; exact absurd (hy0 i) (not_le.mpr hneg))
  let S : Set ℝ := {s ∈ Icc 0 t | 0 ≤ y s i}
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht⟩, hy0 i⟩
  have hSbdd : BddAbove S := ⟨t, fun _ hs => hs.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_le : t₀ ≤ t := csSup_le ⟨0, hS0⟩ fun _ hs => hs.1.2
  have h0_le_t₀ : 0 ≤ t₀ := le_csSup hSbdd hS0
  have hy_cont : Continuous (fun s => y s i) :=
    (continuous_apply i).comp ((EuclideanSpace.equiv (Fin 6) ℝ).continuous.comp
      (continuous_iff_continuousAt.mpr fun s => (hy_sol s).continuousAt))
  have hclosed : IsClosed S :=
    isClosed_Icc.inter (isClosed_Ici.preimage hy_cont)
  have ht₀_mem : t₀ ∈ S := hclosed.csSup_mem ⟨0, hS0⟩ hSbdd
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_le fun h => by
    have := ht₀_mem.2
    rw [h] at this
    linarith
  have hlt_on : ∀ s ∈ Ioc t₀ t, y s i < 0 := by
    intro s hs
    by_contra hle
    push Not at hle
    have hs_mem : s ∈ S := ⟨⟨h0_le_t₀.trans hs.1.le, hs.2⟩, hle⟩
    exact absurd (le_csSup hSbdd hs_mem) (not_le.mpr hs.1)
  have ht₀_le0 : y t₀ i ≤ 0 := by
    have htend : Tendsto (fun s => y s i) (𝓝[>] t₀) (𝓝 (y t₀ i)) :=
      hy_cont.continuousWithinAt
    have hev : ∀ᶠ s in 𝓝[>] t₀, y s i ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
      exact (hlt_on s ⟨hs.1, hs.2.le⟩).le
    exact le_of_tendsto htend hev
  have ht₀_eq0 : y t₀ i = 0 := le_antisymm ht₀_le0 ht₀_mem.2
  have hmono : MonotoneOn (fun s => y s i) (Icc t₀ t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t) hy_cont.continuousOn
      (f' := fun s => nonnegCutoffField p R (y s) i) (fun s _ => ?_) (fun s hs => ?_)
    · exact (((ContinuousLinearMap.proj i).comp
        (EuclideanSpace.equiv (Fin 6) ℝ).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt
          s (hy_sol s)).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have hs_lt : y s i < 0 := hlt_on s ⟨hs.1, hs.2.le⟩
      have hclamp_nn : clampNonneg (y s) ∈ nonnegOrthant := clampNonneg_mem (y s)
      have hclamp_zero : clampNonneg (y s) i = 0 := by
        rw [clampNonneg_apply, max_eq_right hs_lt.le]
      let u := TauCeti.radialRetraction R (clampNonneg (y s))
      have hu_nn : u ∈ nonnegOrthant := by
        intro j
        have hfac : 0 ≤ min 1 (R / ‖clampNonneg (y s)‖) := by positivity
        dsimp only [u]
        rw [TauCeti.radialRetraction_def, PiLp.smul_apply, smul_eq_mul]
        exact mul_nonneg hfac (hclamp_nn j)
      have hu_zero : u i = 0 := by
        dsimp only [u]
        rw [TauCeti.radialRetraction_def, PiLp.smul_apply, smul_eq_mul, hclamp_zero, mul_zero]
      exact vectorField_coord_nonneg_of_eq_zero hu_nn hu_zero
  have hle : y t₀ i ≤ y t i := hmono (left_mem_Icc.mpr ht₀_lt.le) (right_mem_Icc.mpr ht₀_lt.le)
    ht₀_lt.le
  linarith

/-- Cutoff radius guaranteed to strictly contain the entire forward orbit starting at `x₀`. -/
noncomputable def cutoffRadius (p : Params) (x₀ : State) : ℝ :=
  totalCells x₀ + stateV x₀ + stateD x₀ + p.B * totalCells x₀ + 1

/-- Definitional equation for `cutoffRadius`. -/
lemma cutoffRadius_def (p : Params) (x₀ : State) :
    cutoffRadius p x₀ = totalCells x₀ + stateV x₀ + stateD x₀ + p.B * totalCells x₀ + 1 := rfl

lemma cutoffRadius_pos (p : Params) {x₀ : State} (hx₀ : x₀ ∈ nonnegOrthant) :
    1 ≤ cutoffRadius p x₀ := by
  rw [mem_nonnegOrthant_iff] at hx₀
  have hCT : 0 ≤ totalCells x₀ := by
    rw [totalCells_def]
    linarith [hx₀.1, hx₀.2.1, hx₀.2.2.1, hx₀.2.2.2.1]
  have hB : 0 ≤ p.B * totalCells x₀ := mul_nonneg p.B_pos.le hCT
  rw [cutoffRadius_def]
  linarith [hx₀.2.2.2.2.1, hx₀.2.2.2.2.2]

/-- Global forward ODE solution through any initial state $x_0 \in [0, \infty)^6$.
Constructed via `TauCeti.flowOfLipschitz` on a nonnegative-clamped, radially-retracted cutoff;
since `nonnegOrthant` is positively invariant and the Lyapunov bound keeps the orbit strictly
inside `ball 0 (cutoffRadius p x₀)`, this curve solves the unmodified ODE `vectorField p` for all
$t \ge 0$. -/
noncomputable def globalForwardSolution (p : Params) (x₀ : State) (hx₀ : x₀ ∈ nonnegOrthant) :
    ℝ → State :=
  let R := cutoffRadius p x₀
  let hLip := Classical.choose_spec
    (exists_lipschitzWith_nonnegCutoffField p (by linarith [cutoffRadius_pos p hx₀] : 0 ≤ R))
  fun t => TauCeti.flowOfLipschitz (nonnegCutoffField p R) hLip t x₀

/-- Initial value of `globalForwardSolution`: `x 0 = x₀`. -/
@[simp]
theorem globalForwardSolution_zero (p : Params) (x₀ : State) (hx₀ : x₀ ∈ nonnegOrthant) :
    globalForwardSolution p x₀ hx₀ 0 = x₀ := by
  dsimp only [globalForwardSolution]
  exact Flow.map_zero_apply _ x₀

/-- Continuity of `globalForwardSolution` on all of `ℝ`. -/
theorem continuous_globalForwardSolution (p : Params) (x₀ : State) (hx₀ : x₀ ∈ nonnegOrthant) :
    Continuous (globalForwardSolution p x₀ hx₀) := by
  dsimp only [globalForwardSolution]
  exact continuous_iff_continuousAt.mpr fun t =>
    (TauCeti.hasDerivAt_flowOfLipschitz _ x₀ t).continuousAt

/-- Positive invariance of $[0, \infty)^6$ along `globalForwardSolution`: for all $t \ge 0$,
`globalForwardSolution p x₀ hx₀ t ∈ nonnegOrthant`. -/
theorem mem_nonnegOrthant_globalForwardSolution (p : Params) (x₀ : State)
    (hx₀ : x₀ ∈ nonnegOrthant) {t : ℝ} (ht : 0 ≤ t) :
    globalForwardSolution p x₀ hx₀ t ∈ nonnegOrthant := by
  dsimp only [globalForwardSolution]
  set R := cutoffRadius p x₀
  have hR : 0 ≤ R := by linarith [cutoffRadius_pos p hx₀]
  exact nonnegOrthant_invariant_of_cutoff hR
    (fun s => TauCeti.hasDerivAt_flowOfLipschitz _ x₀ s)
    (by simpa [Flow.map_zero_apply] using hx₀) t ht

/-- The global forward solution remains strictly inside the cutoff ball `ball 0 (cutoffRadius p x₀)`
for all $t \ge 0$, with $L^1$ bound $C_T + V + D \le \text{cutoffRadius} - 1$. -/
theorem norm_lt_cutoffRadius_globalForwardSolution (p : Params) (x₀ : State)
    (hx₀ : x₀ ∈ nonnegOrthant) {t : ℝ} (ht : 0 ≤ t) :
    ‖globalForwardSolution p x₀ hx₀ t‖ < cutoffRadius p x₀ := by
  set y := globalForwardSolution p x₀ hx₀
  set R := cutoffRadius p x₀
  have hR : 0 ≤ R := by linarith [cutoffRadius_pos p hx₀]
  have hy0_eq : y 0 = x₀ := globalForwardSolution_zero p x₀ hx₀
  by_contra hge
  push Not at hge
  let Tset : Set ℝ := {s ∈ Icc 0 t | R ≤ ‖y s‖}
  have hTt : t ∈ Tset := ⟨⟨ht, le_rfl⟩, hge⟩
  have hTbdd : BddBelow Tset := ⟨0, fun _ hs => hs.1.1⟩
  let tStar : ℝ := sInf Tset
  have hy_cont : Continuous y := continuous_globalForwardSolution p x₀ hx₀
  have hclosed : IsClosed Tset :=
    isClosed_Icc.inter (isClosed_Ici.preimage hy_cont.norm)
  have htStar_mem : tStar ∈ Tset := hclosed.csInf_mem ⟨t, hTt⟩ hTbdd
  have h0_le_tStar : 0 ≤ tStar := htStar_mem.1.1
  have hnorm_bound : ∀ s ∈ Icc 0 tStar, ‖y s‖ ≤ R := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · have hy0_norm : ‖y 0‖ < R := by
        rw [hy0_eq]
        have h1 := norm_le_totalCells_add_VD hx₀
        have hCT_nn : 0 ≤ totalCells x₀ := by
          rw [totalCells_def]
          have := (mem_nonnegOrthant_iff x₀).mp hx₀
          linarith [this.1, this.2.1, this.2.2.1, this.2.2.2.1]
        have hB : 0 ≤ p.B * totalCells x₀ := mul_nonneg p.B_pos.le hCT_nn
        change ‖x₀‖ < totalCells x₀ + stateV x₀ + stateD x₀ + p.B * totalCells x₀ + 1
        linarith
      have htStar_pos : 0 < tStar := lt_of_le_of_ne h0_le_tStar fun h => by
        have := htStar_mem.2
        rw [← h] at this
        linarith
      have hleft : ∀ u ∈ Ico 0 tStar, ‖y u‖ ≤ R := fun u hu => by
        by_contra hgt
        push Not at hgt
        have hu_mem : u ∈ Tset := ⟨⟨hu.1, hu.2.le.trans htStar_mem.1.2⟩, hgt.le⟩
        exact absurd (csInf_le hTbdd hu_mem) (not_le.mpr hu.2)
      have htend : Tendsto (fun u => ‖y u‖) (𝓝[<] tStar) (𝓝 ‖y tStar‖) :=
        hy_cont.norm.continuousWithinAt
      exact le_of_tendsto htend (by
        filter_upwards [Ioo_mem_nhdsLT htStar_pos] with u hu
        exact hleft u ⟨hu.1.le, hu.2⟩)
    · by_contra hgt
      push Not at hgt
      have hs_mem : s ∈ Tset := ⟨⟨hs.1, hs.2.trans htStar_mem.1.2⟩, hgt.le⟩
      exact absurd (csInf_le hTbdd hs_mem) (not_le.mpr hlt)
  have hsol_seg : IsSolutionOn p y (Icc 0 tStar) := by
    intro s hs
    have hraw : HasDerivAt y (nonnegCutoffField p R (y s)) s := by
      dsimp only [y, globalForwardSolution]
      exact TauCeti.hasDerivAt_flowOfLipschitz _ x₀ s
    have hclamp : clampNonneg (y s) = y s :=
      clampNonneg_of_mem (mem_nonnegOrthant_globalForwardSolution p x₀ hx₀ hs.1)
    have hret : TauCeti.radialRetraction R (clampNonneg (y s)) = y s := by
      rw [hclamp]
      exact TauCeti.radialRetraction_of_norm_le (hnorm_bound s hs)
    have hfield : nonnegCutoffField p R (y s) = vectorField p (y s) := by
      rw [nonnegCutoffField, hret]
    rwa [hfield] at hraw
  have hbd := viral_load_le_initial_energy hsol_seg hy_cont.continuousOn
    (fun s hs => mem_nonnegOrthant_globalForwardSolution p x₀ hx₀ hs.1)
    (right_mem_Icc.mpr h0_le_tStar)
  rw [hy0_eq] at hbd
  have hnorm_tStar := norm_le_totalCells_add_VD
    (mem_nonnegOrthant_globalForwardSolution p x₀ hx₀ h0_le_tStar)
  have hlt_R : ‖y tStar‖ < R := by
    change ‖y tStar‖ < totalCells x₀ + stateV x₀ + stateD x₀ + p.B * totalCells x₀ + 1
    linarith [hbd.1, hbd.2, hnorm_tStar]
  linarith [htStar_mem.2]

/-- `globalForwardSolution p x₀ hx₀` solves the exact unmodified ODE system $\dot{x} = F(x)$
on all of $[0, \infty)$. -/
theorem isSolutionOn_globalForwardSolution (p : Params) (x₀ : State) (hx₀ : x₀ ∈ nonnegOrthant) :
    IsSolutionOn p (globalForwardSolution p x₀ hx₀) (Ici 0) := by
  intro t ht
  have hraw : HasDerivAt (globalForwardSolution p x₀ hx₀)
      (nonnegCutoffField p (cutoffRadius p x₀) (globalForwardSolution p x₀ hx₀ t)) t := by
    dsimp only [globalForwardSolution]
    exact TauCeti.hasDerivAt_flowOfLipschitz _ x₀ t
  have hclamp : clampNonneg (globalForwardSolution p x₀ hx₀ t) =
      globalForwardSolution p x₀ hx₀ t :=
    clampNonneg_of_mem (mem_nonnegOrthant_globalForwardSolution p x₀ hx₀ ht)
  have hret : TauCeti.radialRetraction (cutoffRadius p x₀)
      (clampNonneg (globalForwardSolution p x₀ hx₀ t)) = globalForwardSolution p x₀ hx₀ t := by
    rw [hclamp]
    exact TauCeti.radialRetraction_of_norm_le
      (norm_lt_cutoffRadius_globalForwardSolution p x₀ hx₀ ht).le
  rwa [nonnegCutoffField, hret] at hraw

/-- Any continuous ODE solution on $[0, T]$ starting in `nonnegOrthant` remains in `nonnegOrthant`
throughout $[0, T]$ (and in fact agrees with `globalForwardSolution p (x 0) hx0` on $[0, T]$). -/
theorem nonnegOrthant_invariant_of_solution {p : Params} {x : ℝ → State} {T : ℝ}
    (hsol : IsSolutionOn p x (Icc 0 T)) (hcont : ContinuousOn x (Icc 0 T))
    (hx0 : x 0 ∈ nonnegOrthant) :
    ∀ t ∈ Icc 0 T, x t ∈ nonnegOrthant := by
  intro t ht
  have h0T : 0 ≤ T := ht.1.trans ht.2
  have himg : IsCompact ((fun s => ‖x s‖) '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn hcont)
  obtain ⟨Knorm, hKnorm⟩ := himg.bddAbove
  let R : ℝ := max Knorm (cutoffRadius p (x 0)) + 1
  have hR : 0 ≤ R := by linarith [cutoffRadius_pos p hx0, le_max_right Knorm (cutoffRadius p (x 0))]
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_vectorField_closedBall p R
  let g : State → State := vectorField p ∘ TauCeti.radialRetraction R
  have hgLip : LipschitzWith (K * 2) g := hK.comp_radialRetraction hR
  let y := globalForwardSolution p (x 0) hx0
  have hx_g : ∀ s ∈ Ico 0 T, HasDerivWithinAt x (g (x s)) (Ici s) s := by
    intro s hs
    have hnorm : ‖x s‖ ≤ R := by
      have hmem : ‖x s‖ ≤ Knorm := hKnorm ⟨s, Ico_subset_Icc_self hs, rfl⟩
      linarith [le_max_left Knorm (cutoffRadius p (x 0))]
    have hg_eq : g (x s) = vectorField p (x s) := by
      simp only [g, Function.comp_apply, TauCeti.radialRetraction_of_norm_le hnorm]
    rw [hg_eq]
    exact (hsol s (Ico_subset_Icc_self hs)).hasDerivWithinAt
  have hy_g : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (g (y s)) (Ici s) s := by
    intro s hs
    have hnorm : ‖y s‖ ≤ R := by
      have hlt := norm_lt_cutoffRadius_globalForwardSolution p (x 0) hx0 hs.1
      linarith [le_max_right Knorm (cutoffRadius p (x 0))]
    have hg_eq : g (y s) = vectorField p (y s) := by
      simp only [g, Function.comp_apply, TauCeti.radialRetraction_of_norm_le hnorm]
    rw [hg_eq]
    exact (isSolutionOn_globalForwardSolution p (x 0) hx0 s hs.1).hasDerivWithinAt
  have heq : x t = y t :=
    ODE_solution_unique (v := fun _ z => g z) (K := K * 2) (a := 0) (b := T)
      (fun _ => hgLip) hcont hx_g (continuous_globalForwardSolution p (x 0) hx0).continuousOn
      hy_g (globalForwardSolution_zero p (x 0) hx0).symm ht
  rw [heq]
  exact mem_nonnegOrthant_globalForwardSolution p (x 0) hx0 ht.1

/-- Concrete intended-domain witness verifying joint satisfiability of the three stability regimes,
equilibrium planes, initial conditions Eq. `\label{eq:condIni_qV0moi}`, and an actual global
nonnegative ODE trajectory on the paper's benchmark parameters (`B = 100, β = 0.2, δ = 2, ι = 10,
α = 1`). -/
theorem paper_benchmark_witness :
    let p1 := Params.exampleGlobalAttractor
    let p2 := Params.exampleIntermediateTristability
    let p3 := Params.exampleLowBurstTristability
    let x₀ := mkState 1 0 0 0 (10 * (3 / 4)) (10 * (1 - 3 / 4))
    (1 + p1.β + p1.δ < p1.B) ∧
    (1 + p2.β < p2.B ∧ p2.B < 1 + p2.β + p2.δ) ∧
    (p3.B < 1 + p3.β) ∧
    (x₀ ∈ nonnegOrthant) ∧
    (∃ x : ℝ → State, x 0 = x₀ ∧ IsSolutionOn p1 x (Ici 0) ∧ Continuous x ∧
      (∀ t ≥ 0, x t ∈ nonnegOrthant) ∧
      (∀ t ≥ 0, totalCells (x t) ≤ totalCells x₀ ∧
        stateV (x t) + stateD (x t) ≤ stateV x₀ + stateD x₀ + p1.B * totalCells x₀)) ∧
    (mkState 0 0 0 0 5 7 ∈ planeVD ∧ vectorField p1 (mkState 0 0 0 0 5 7) = 0) ∧
    (mkState 5 0 7 0 0 0 ∈ planeCCD ∧ vectorField p2 (mkState 5 0 7 0 0 0) = 0) ∧
    (mkState 0 0 5 0 0 7 ∈ planeCDD ∧ vectorField p3 (mkState 0 0 5 0 0 7) = 0) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [Params.exampleGlobalAttractor_B, Params.exampleGlobalAttractor_β,
      Params.exampleGlobalAttractor_δ]
    norm_num
  · simp only [Params.exampleIntermediateTristability_B, Params.exampleIntermediateTristability_β]
    norm_num
  · simp only [Params.exampleIntermediateTristability_B, Params.exampleIntermediateTristability_β,
      Params.exampleIntermediateTristability_δ]
    norm_num
  · simp only [Params.exampleLowBurstTristability_B, Params.exampleLowBurstTristability_β]
    norm_num
  · rw [mem_nonnegOrthant_iff]; simp; norm_num
  · have hx₀ : mkState 1 0 0 0 (10 * (3 / 4)) (10 * (1 - 3 / 4)) ∈ nonnegOrthant := by
      rw [mem_nonnegOrthant_iff]; simp; norm_num
    refine ⟨globalForwardSolution Params.exampleGlobalAttractor _ hx₀,
      globalForwardSolution_zero _ _ hx₀, isSolutionOn_globalForwardSolution _ _ hx₀,
      continuous_globalForwardSolution _ _ hx₀,
      fun t ht => mem_nonnegOrthant_globalForwardSolution _ _ hx₀ ht, fun t ht => ?_⟩
    have hbd := viral_load_le_initial_energy (p := Params.exampleGlobalAttractor)
      (fun s hs => isSolutionOn_globalForwardSolution _ _ hx₀ s hs.1)
      (continuous_globalForwardSolution _ _ hx₀).continuousOn
      (fun s hs => mem_nonnegOrthant_globalForwardSolution _ _ hx₀ hs.1)
      (right_mem_Icc.mpr ht)
    simpa [globalForwardSolution_zero] using hbd
  · exact ⟨5, 7, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact vectorField_eq_zero_of_mem_planeVD _ ⟨5, 7, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact ⟨5, 7, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact vectorField_eq_zero_of_mem_planeCCD _ ⟨5, 7, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact ⟨5, 7, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact vectorField_eq_zero_of_mem_planeCDD _ ⟨5, 7, by norm_num, by norm_num, by norm_num, rfl⟩

end Papers.arxiv_2402_08620

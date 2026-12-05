module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Sara Bicego, Michael Herty,
   Yuyang Huang, Dante Kalise, Chiara Segala, "Data/moment-driven approaches for fast predictive
   control of collective dynamics", arXiv:2402.15611, https://arxiv.org/abs/2402.15611. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Optimal Control for Collective Dynamics (Cucker-Smale Consensus, PMP, HJB, and SDRE)

Formalization of Section 2 (`\label{sec:oc_collectivedyn}`) of Giacomo Albi, Sara Bicego,
Michael Herty, Yuyang Huang, Dante Kalise, and Chiara Segala,
"Data/moment-driven approaches for fast predictive control of collective dynamics"
(`arXiv:2402.15611`, `main_preprint.tex`).

## Main declarations

- `cuckerSmaleKernel`, `standardCuckerSmaleKernel`, `cuckerSmaleMeanVel`, `cuckerSmaleVelDrift`,
  `IsUncontrolledCuckerSmaleTraj`, `IsControlledCuckerSmaleTraj`, `cuckerSmale_meanVel_const`,
  `cuckerSmaleConsensusCost`: second-order Cucker-Smale multi-agent dynamics, conservation of
  mean velocity, and quadratic consensus cost functional.
- `cuckerSmaleHamiltonian`, `IsCuckerSmalePMPExtremal`, `cuckerSmale_pmp_optimal_control`:
  Pontryagin Maximum Principle Hamiltonian, optimal control characterization, and two-point
  boundary value optimality system.
- `finiteHorizonHJBHamiltonian`, `finiteHorizonOptimalFeedback`, `finiteHorizonHJBHamiltonian_min`,
  `infiniteHorizonHJBHamiltonian`, `infiniteHorizonOptimalFeedback`,
  `infiniteHorizonHJBHamiltonian_min`: control-affine HJB Hamiltonian minimization.
- `IsSDRE`, `sdreFeedback`, `sdre_hjb_reduction`, `sdre_value_grad`, `frozenRiccatiStep`,
  `cuckerSmaleAvgProj`, `cuckerSmaleConsensusQ`, `cuckerSmale_vel_variance_eq_quadForm`,
  `cuckerSmaleSemilinearVelMat`, `cuckerSmale_semilinear_vel_drift`: State-Dependent Riccati
  Equation, frozen discrete ARE, and Cucker-Smale semilinearization.

## Source correspondence

Corresponds to `main_preprint.tex`, Section
`\label{sec:oc_collectivedyn}`:
- Eqs. (1)-(4) (`\label{kernel}`, `\label{eq:csdyn-control}`, `\label{cscost}`):
  `cuckerSmaleKernel`, `standardCuckerSmaleKernel`, `cuckerSmaleMeanVel`,
  `cuckerSmaleVelDrift`, `IsUncontrolledCuckerSmaleTraj`, `IsControlledCuckerSmaleTraj`,
  `cuckerSmale_meanVel_const`, `cuckerSmaleConsensusCost`.
- Eqs. (5)-(6), (11)-(13) (`\label{PMP_CS}`, `\label{opt_cond_CS}`, `\label{PMP}`,
  `\label{PMP_close}`): `cuckerSmaleHamiltonian`, `IsCuckerSmalePMPExtremal`,
  `cuckerSmale_pmp_optimal_control`.
- Eqs. (7)-(10), (14)-(17) (`\label{HJB1}`, `\label{opt_cond_HJB1}`, `\label{HJB}`,
  `\label{opt_cond_HJB}`): `finiteHorizonHJBHamiltonian`, `finiteHorizonOptimalFeedback`,
  `finiteHorizonHJBHamiltonian_min`, `infiniteHorizonHJBHamiltonian`,
  `infiniteHorizonOptimalFeedback`, `infiniteHorizonHJBHamiltonian_min`.
- Eqs. (18)-(25) (`\label{sdre}`, `\label{opt_cond_SDRE}`, `\label{are}`,
  `\label{cost_operators}`): `IsSDRE`, `sdreFeedback`, `sdre_hjb_reduction`,
  `sdre_value_grad`, `frozenRiccatiStep`, `cuckerSmaleAvgProj`, `cuckerSmaleConsensusQ`,
  `cuckerSmale_vel_variance_eq_quadForm`, `cuckerSmaleSemilinearVelMat`,
  `cuckerSmale_semilinear_vel_drift`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2402_15611

/-! ### 1. Second-Order Cucker-Smale Dynamics and Consensus Cost -/

/-- General Cucker-Smale interaction kernel `a(r) = K / (1 + r ^ 2) ^ β`. -/
noncomputable def cuckerSmaleKernel (K β r : ℝ) : ℝ :=
  K / (1 + r ^ 2) ^ β

/-- Definitional formula for `cuckerSmaleKernel`. -/
theorem cuckerSmaleKernel_def (K β r : ℝ) :
    cuckerSmaleKernel K β r = K / (1 + r ^ 2) ^ β := rfl

/-- Standard normalized Cucker-Smale kernel `a(r) = 1 / (1 + r ^ 2)` (`K = β = 1`). -/
noncomputable def standardCuckerSmaleKernel (r : ℝ) : ℝ :=
  cuckerSmaleKernel 1 1 r

/-- Definitional formula for `standardCuckerSmaleKernel`. -/
theorem standardCuckerSmaleKernel_def (r : ℝ) :
    standardCuckerSmaleKernel r = 1 / (1 + r ^ 2) := by
  simp [standardCuckerSmaleKernel, cuckerSmaleKernel]

/-- Positivity of `cuckerSmaleKernel` for `0 < K`. -/
theorem cuckerSmaleKernel_pos {K : ℝ} (hK : 0 < K) (β r : ℝ) :
    0 < cuckerSmaleKernel K β r := by
  rw [cuckerSmaleKernel_def]
  exact div_pos hK (Real.rpow_pos_of_pos (by positivity) β)

/-- Antitonicity of `cuckerSmaleKernel` on `r ≥ 0` for `0 ≤ K` and `0 ≤ β`. -/
theorem cuckerSmaleKernel_antitone_nonneg {K β r₁ r₂ : ℝ}
    (hK : 0 ≤ K) (hβ : 0 ≤ β) (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    cuckerSmaleKernel K β r₂ ≤ cuckerSmaleKernel K β r₁ := by
  rw [cuckerSmaleKernel_def, cuckerSmaleKernel_def]
  have h1 : 0 < (1 + r₁ ^ 2) ^ β := Real.rpow_pos_of_pos (by positivity) β
  have h2 : (1 + r₁ ^ 2) ^ β ≤ (1 + r₂ ^ 2) ^ β :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) hβ
  exact div_le_div_of_nonneg_left hK h1 h2

/-- Positivity of `standardCuckerSmaleKernel`. -/
theorem standardCuckerSmaleKernel_pos (r : ℝ) : 0 < standardCuckerSmaleKernel r := by
  rw [standardCuckerSmaleKernel_def]; positivity

/-- Upper bound `standardCuckerSmaleKernel r ≤ 1`. -/
theorem standardCuckerSmaleKernel_le_one (r : ℝ) : standardCuckerSmaleKernel r ≤ 1 := by
  rw [standardCuckerSmaleKernel_def]
  exact div_le_one_of_le₀ (by nlinarith) (by positivity)

/-- Ensemble mean velocity `v̄ = (1 / N) • ∑ j, v j` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def cuckerSmaleMeanVel {N d : ℕ}
    (v : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (N : ℝ)) • ∑ j : Fin N, v j

/-- Definitional formula for `cuckerSmaleMeanVel`. -/
theorem cuckerSmaleMeanVel_def {N d : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    cuckerSmaleMeanVel v = (1 / (N : ℝ)) • ∑ j : Fin N, v j := rfl

/-- Pairwise alignment acceleration `(1 / N) • ∑ j, a ‖x j - x i‖ • (v j - v i)`
for agent `i`. -/
noncomputable def cuckerSmaleVelDrift {N d : ℕ} (a : ℝ → ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (1 / (N : ℝ)) • ∑ j : Fin N, a ‖x j - x i‖ • (v j - v i)

/-- Definitional formula for `cuckerSmaleVelDrift`. -/
theorem cuckerSmaleVelDrift_def {N d : ℕ} (a : ℝ → ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    cuckerSmaleVelDrift a x v i =
      (1 / (N : ℝ)) • ∑ j : Fin N, a ‖x j - x i‖ • (v j - v i) := rfl

/-- Total Cucker-Smale alignment force vanishes by antisymmetry of pairwise interactions. -/
theorem cuckerSmaleVelDrift_sum_eq_zero {N d : ℕ} (a : ℝ → ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin N, cuckerSmaleVelDrift a x v i = 0 := by
  simp only [cuckerSmaleVelDrift, ← Finset.smul_sum]
  suffices h : ∑ i : Fin N, ∑ j : Fin N, a ‖x j - x i‖ • (v j - v i) = 0 by
    rw [h, smul_zero]
  have hswap : ∑ i : Fin N, ∑ j : Fin N, a ‖x j - x i‖ • (v j - v i) =
      ∑ i : Fin N, ∑ j : Fin N, a ‖x i - x j‖ • (v i - v j) :=
    Finset.sum_comm
  have hneg : ∀ i j : Fin N,
      a ‖x i - x j‖ • (v i - v j) = -(a ‖x j - x i‖ • (v j - v i)) := by
    intro i j
    rw [norm_sub_rev, ← neg_sub (v j) (v i), smul_neg]
  have hsum_neg : ∑ i : Fin N, ∑ j : Fin N, a ‖x i - x j‖ • (v i - v j) =
      -(∑ i : Fin N, ∑ j : Fin N, a ‖x j - x i‖ • (v j - v i)) := by
    calc
      ∑ i : Fin N, ∑ j : Fin N, a ‖x i - x j‖ • (v i - v j)
        = ∑ i : Fin N, ∑ j : Fin N, -(a ‖x j - x i‖ • (v j - v i)) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hneg i j
      _ = -(∑ i : Fin N, ∑ j : Fin N, a ‖x j - x i‖ • (v j - v i)) := by
            simp only [Finset.sum_neg_distrib]
  have htwo : (2 : ℝ) • (∑ i : Fin N, ∑ j : Fin N, a ‖x j - x i‖ • (v j - v i)) = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [hswap, hsum_neg]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Uncontrolled second-order Cucker-Smale trajectory `(x, v)` on `ℝ`. -/
def IsUncontrolledCuckerSmaleTraj {N d : ℕ} (a : ℝ → ℝ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t : ℝ, ∀ i : Fin N,
    HasDerivAt (fun τ ↦ x τ i) (v t i) t ∧
    HasDerivAt (fun τ ↦ v τ i) (cuckerSmaleVelDrift a (x t) (v t) i) t

/-- Controlled second-order Cucker-Smale trajectory `(x, v)` with external controls `u`. -/
def IsControlledCuckerSmaleTraj {N d : ℕ} (a : ℝ → ℝ)
    (x v u : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t : ℝ, ∀ i : Fin N,
    HasDerivAt (fun τ ↦ x τ i) (v t i) t ∧
    HasDerivAt (fun τ ↦ v τ i) (cuckerSmaleVelDrift a (x t) (v t) i + u t i) t

/-- Conservation of ensemble mean velocity along any uncontrolled Cucker-Smale trajectory. -/
theorem cuckerSmale_meanVel_const {N d : ℕ} {a : ℝ → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj : IsUncontrolledCuckerSmaleTraj a x v) (t : ℝ) :
    cuckerSmaleMeanVel (v t) = cuckerSmaleMeanVel (v 0) := by
  ext k
  have hcoord : ∀ τ : ℝ,
      HasDerivAt (fun s ↦ (cuckerSmaleMeanVel (v s)).ofLp k) 0 τ := by
    intro τ
    have hproj : ∀ j : Fin N,
        HasDerivAt (fun s ↦ (v s j).ofLp k) ((cuckerSmaleVelDrift a (x τ) (v τ) j).ofLp k) τ := by
      intro j
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) k).hasFDerivAt).comp_hasDerivAt τ
        (htraj τ j).2
    have hsum : HasDerivAt (fun s ↦ ∑ j : Fin N, (v s j).ofLp k)
        (∑ j : Fin N, (cuckerSmaleVelDrift a (x τ) (v τ) j).ofLp k) τ :=
      HasDerivAt.fun_sum fun j _ ↦ hproj j
    have hzero : ∑ j : Fin N, (cuckerSmaleVelDrift a (x τ) (v τ) j).ofLp k = 0 := by
      have hvec : (∑ j : Fin N, cuckerSmaleVelDrift a (x τ) (v τ) j).ofLp k = 0 := by
        rw [cuckerSmaleVelDrift_sum_eq_zero]; rfl
      simpa using hvec
    rw [hzero] at hsum
    have hscaled : HasDerivAt (fun s ↦ (1 / (N : ℝ)) * ∑ j : Fin N, (v s j).ofLp k) 0 τ := by
      simpa using hsum.const_mul (1 / (N : ℝ))
    convert hscaled using 1
    ext s
    simp [cuckerSmaleMeanVel, Finset.sum_apply]
  have hmono : Monotone (fun s ↦ (cuckerSmaleMeanVel (v s)).ofLp k) :=
    monotone_of_deriv_nonneg (fun τ ↦ (hcoord τ).differentiableAt)
      (fun τ ↦ by rw [(hcoord τ).deriv])
  have hanti : Antitone (fun s ↦ (cuckerSmaleMeanVel (v s)).ofLp k) :=
    antitone_of_deriv_nonpos (fun τ ↦ (hcoord τ).differentiableAt)
      (fun τ ↦ by rw [(hcoord τ).deriv])
  rcases le_total 0 t with ht | ht
  · exact le_antisymm (hanti ht) (hmono ht)
  · exact le_antisymm (hmono ht) (hanti ht)

/-- Finite-horizon Cucker-Smale consensus cost functional
`∫_0^T (1/N) ∑_j (‖v̄(t) - v_j(t)‖^2 + γ ‖u_j(t)‖^2) dt`. -/
noncomputable def cuckerSmaleConsensusCost (N d : ℕ) (γ T : ℝ)
    (v u : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in (0 : ℝ)..T, (1 / (N : ℝ)) *
    ∑ j : Fin N, (‖cuckerSmaleMeanVel (v t) - v t j‖ ^ 2 + γ * ‖u t j‖ ^ 2)

/-- Nonnegativity of `cuckerSmaleConsensusCost` for `0 ≤ γ` and `0 ≤ T`. -/
theorem cuckerSmaleConsensusCost_nonneg {N d : ℕ} {γ T : ℝ}
    (hγ : 0 ≤ γ) (hT : 0 ≤ T)
    (v u : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ cuckerSmaleConsensusCost N d γ T v u := by
  rw [cuckerSmaleConsensusCost]
  refine intervalIntegral.integral_nonneg hT fun t _ ↦ ?_
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  positivity

/-! ### 2. Pontryagin Maximum Principle for Cucker-Smale Consensus -/

/-- Pontryagin Hamiltonian for the Cucker-Smale consensus optimal control problem. -/
noncomputable def cuckerSmaleHamiltonian {N d : ℕ} (γ : ℝ)
    (x v p q u : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin N, inner ℝ (p i) (v i)) +
  (∑ i : Fin N, inner ℝ (q i)
    (cuckerSmaleVelDrift standardCuckerSmaleKernel x v i + u i)) +
  (1 / (N : ℝ)) * ∑ i : Fin N, (‖cuckerSmaleMeanVel v - v i‖ ^ 2 + γ * ‖u i‖ ^ 2)

/-- Exact pointwise Pontryagin optimality condition `u*_i = -(N / (2γ)) • q_i`
minimizing the Cucker-Smale Hamiltonian with respect to control `u`. -/
theorem cuckerSmale_pmp_optimal_control {N d : ℕ} {γ : ℝ}
    (hN : 0 < N) (hγ : 0 < γ)
    (x v p q u : Fin N → EuclideanSpace ℝ (Fin d)) :
    let uStar : Fin N → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ -((N : ℝ) / (2 * γ)) • q i
    cuckerSmaleHamiltonian γ x v p q uStar ≤ cuckerSmaleHamiltonian γ x v p q u := by
  intro uStar
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsplit : ∀ i : Fin N,
      inner ℝ (q i) (cuckerSmaleVelDrift standardCuckerSmaleKernel x v i + u i) -
      inner ℝ (q i) (cuckerSmaleVelDrift standardCuckerSmaleKernel x v i + uStar i) =
      inner ℝ (q i) (u i - uStar i) := by
    intro i
    rw [inner_add_right, inner_add_right, inner_sub_right]
    ring
  have hquad : ∀ i : Fin N,
      inner ℝ (q i) (u i - uStar i) +
      (1 / (N : ℝ)) * (γ * ‖u i‖ ^ 2 - γ * ‖uStar i‖ ^ 2) =
      (γ / (N : ℝ)) * ‖u i - uStar i‖ ^ 2 := by
    intro i
    have hnorm : ‖u i‖ ^ 2 = ‖(u i - uStar i) + uStar i‖ ^ 2 := by
      rw [sub_add_cancel]
    rw [hnorm, norm_add_sq_real]
    have hq : q i = (-((2 * γ) / (N : ℝ))) • uStar i := by
      dsimp only [uStar]
      rw [smul_smul]
      have hfac : (-((2 * γ) / (N : ℝ))) * (-((N : ℝ) / (2 * γ))) = 1 := by
        field_simp [hNpos.ne', hγ.ne']
      rw [hfac, one_smul]
    rw [hq, inner_smul_left, real_inner_comm (uStar i) (u i - uStar i)]
    simp only [conj_trivial]
    field_simp [hNpos.ne']
    ring
  have hdiff : cuckerSmaleHamiltonian γ x v p q u -
      cuckerSmaleHamiltonian γ x v p q uStar =
      (γ / (N : ℝ)) * ∑ i : Fin N, ‖u i - uStar i‖ ^ 2 := by
    simp only [cuckerSmaleHamiltonian]
    have hsum1 :
        (∑ i : Fin N, inner ℝ (q i)
          (cuckerSmaleVelDrift standardCuckerSmaleKernel x v i + u i)) -
        (∑ i : Fin N, inner ℝ (q i)
          (cuckerSmaleVelDrift standardCuckerSmaleKernel x v i + uStar i)) =
        ∑ i : Fin N, inner ℝ (q i) (u i - uStar i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hsplit i
    have hsum2 :
        (1 / (N : ℝ)) * ∑ i : Fin N, (‖cuckerSmaleMeanVel v - v i‖ ^ 2 + γ * ‖u i‖ ^ 2) -
        (1 / (N : ℝ)) * ∑ i : Fin N, (‖cuckerSmaleMeanVel v - v i‖ ^ 2 + γ * ‖uStar i‖ ^ 2) =
        ∑ i : Fin N, (1 / (N : ℝ)) * (γ * ‖u i‖ ^ 2 - γ * ‖uStar i‖ ^ 2) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith [hsum1, hsum2,
      (Finset.sum_add_distrib (s := Finset.univ)
        (f := fun i ↦ inner ℝ (q i) (u i - uStar i))
        (g := fun i ↦ (1 / (N : ℝ)) * (γ * ‖u i‖ ^ 2 - γ * ‖uStar i‖ ^ 2))).symm,
      (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hquad i),
      (Finset.mul_sum Finset.univ (fun i ↦ ‖u i - uStar i‖ ^ 2) (γ / (N : ℝ))).symm]
  have hnonneg : 0 ≤ (γ / (N : ℝ)) * ∑ i : Fin N, ‖u i - uStar i‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  linarith

/-- Two-point boundary value Pontryagin optimality system for the Cucker-Smale model
on `[0, T]` with terminal adjoint condition `(p(T), q(T)) = (0, 0)`. -/
def IsCuckerSmalePMPExtremal {N d : ℕ} (γ T : ℝ)
    (x v p q u : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsControlledCuckerSmaleTraj standardCuckerSmaleKernel x v u ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin N,
    HasDerivAt (fun τ ↦ p τ i)
      (-(1 / (N : ℝ)) • ∑ j : Fin N,
        ((2 : ℝ) / (1 + ‖x t j - x t i‖ ^ 2) ^ 2 *
          inner ℝ (q t j - q t i) (v t j - v t i)) • (x t i - x t j)) t ∧
    HasDerivAt (fun τ ↦ q τ i)
      (-(1 / (N : ℝ)) • ∑ j : Fin N,
          (1 / (1 + ‖x t i - x t j‖ ^ 2)) • (q t j - q t i) +
        (2 / (N : ℝ)) • (cuckerSmaleMeanVel (v t) - v t i) - p t i) t) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin N,
    u t i = -((N : ℝ) / (2 * γ)) • q t i) ∧
  (∀ i : Fin N, p T i = 0 ∧ q T i = 0)

/-! ### 3. Control-Affine HJB Hamiltonian Minimization -/

/-- Finite-horizon control-affine HJB Hamiltonian
`gradV ⬝ᵥ (f + g *ᵥ u) + l + (γ / N) * ‖u‖^2`. -/
noncomputable def finiteHorizonHJBHamiltonian {n m : ℕ} (N : ℕ) (γ : ℝ)
    (f : Fin n → ℝ) (g : Matrix (Fin n) (Fin m) ℝ) (l : ℝ)
    (gradV : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  Matrix.quadAffineHamiltonian f g l ((γ / (N : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) gradV u

/-- Optimal finite-horizon feedback control `u* = -(N / (2γ)) • (gᵀ *ᵥ gradV)`. -/
noncomputable def finiteHorizonOptimalFeedback {n m : ℕ} (N : ℕ) (γ : ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) (gradV : Fin n → ℝ) : Fin m → ℝ :=
  -((N : ℝ) / (2 * γ)) • (gᵀ *ᵥ gradV)

/-- Exact minimization of `finiteHorizonHJBHamiltonian`, proving that the minimum value
has quadratic term `-(N / (4γ)) * (gradV ⬝ᵥ ((g * gᵀ) *ᵥ gradV))`. -/
theorem finiteHorizonHJBHamiltonian_min {n m : ℕ} {N : ℕ} {γ : ℝ}
    (hN : 0 < N) (hγ : 0 < γ)
    (f : Fin n → ℝ) (g : Matrix (Fin n) (Fin m) ℝ) (l : ℝ) (gradV : Fin n → ℝ) :
    sInf (Set.range (finiteHorizonHJBHamiltonian N γ f g l gradV)) =
      gradV ⬝ᵥ f - ((N : ℝ) / (4 * γ)) * (gradV ⬝ᵥ ((g * gᵀ) *ᵥ gradV)) + l := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hRpos : ((γ / (N : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  have hinv : ((γ / (N : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ =
      ((N : ℝ) / γ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    have hfac : (γ / (N : ℝ)) * ((N : ℝ) / γ) = 1 := by field_simp [hNpos.ne', hγ.ne']
    rw [hfac, one_smul]
  change sInf (Set.range
      (Matrix.quadAffineHamiltonian f g l ((γ / (N : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) gradV)) =
    gradV ⬝ᵥ f - ((N : ℝ) / (4 * γ)) * (gradV ⬝ᵥ ((g * gᵀ) *ᵥ gradV)) + l
  rw [Matrix.sInf_range_quadAffineHamiltonian f g l hRpos gradV, hinv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  ring

/-- Pointwise optimality of `finiteHorizonOptimalFeedback N γ g gradV` for
`finiteHorizonHJBHamiltonian` (`0 < N`, `0 < γ`). -/
theorem finiteHorizonHJBHamiltonian_minimizer_le {n m : ℕ} {N : ℕ} {γ : ℝ}
    (hN : 0 < N) (hγ : 0 < γ)
    (f : Fin n → ℝ) (g : Matrix (Fin n) (Fin m) ℝ) (l : ℝ)
    (gradV : Fin n → ℝ) (u : Fin m → ℝ) :
    finiteHorizonHJBHamiltonian N γ f g l gradV (finiteHorizonOptimalFeedback N γ g gradV) ≤
      finiteHorizonHJBHamiltonian N γ f g l gradV u := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hRpos : ((γ / (N : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  have hinv : ((γ / (N : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ =
      ((N : ℝ) / γ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    have hfac : (γ / (N : ℝ)) * ((N : ℝ) / γ) = 1 := by field_simp [hNpos.ne', hγ.ne']
    rw [hfac, one_smul]
  have hmin_eq : finiteHorizonOptimalFeedback N γ g gradV =
      Matrix.quadAffineMinimizer g ((γ / (N : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) gradV := by
    rw [finiteHorizonOptimalFeedback, Matrix.quadAffineMinimizer_def, hinv]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    congr 1
    field_simp [hNpos.ne', hγ.ne']
  rw [hmin_eq]
  exact Matrix.quadAffineHamiltonian_minimizer_le f g l hRpos gradV u

/-- Infinite-horizon quadratic HJB Hamiltonian
`gradV ⬝ᵥ (f + g *ᵥ u) + s ⬝ᵥ (Q *ᵥ s) + u ⬝ᵥ (R *ᵥ u)`. -/
noncomputable def infiniteHorizonHJBHamiltonian {n m : ℕ}
    (f : Fin n → ℝ) (g : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (s gradV : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  Matrix.quadAffineHamiltonian f g (s ⬝ᵥ (Q *ᵥ s)) R gradV u

/-- Optimal infinite-horizon feedback control `u* = -(1/2) • (R⁻¹ *ᵥ (gᵀ *ᵥ gradV))`. -/
noncomputable def infiniteHorizonOptimalFeedback {n m : ℕ}
    (g : Matrix (Fin n) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (gradV : Fin n → ℝ) : Fin m → ℝ :=
  Matrix.quadAffineMinimizer g R gradV

/-- Exact minimization of `infiniteHorizonHJBHamiltonian` (`R.PosDef`). -/
theorem infiniteHorizonHJBHamiltonian_min {n m : ℕ}
    (f : Fin n → ℝ) (g : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (s gradV : Fin n → ℝ) :
    sInf (Set.range (infiniteHorizonHJBHamiltonian f g Q R s gradV)) =
      gradV ⬝ᵥ f - (1 / 4 : ℝ) * (gradV ⬝ᵥ ((g * R⁻¹ * gᵀ) *ᵥ gradV)) +
        s ⬝ᵥ (Q *ᵥ s) := by
  change sInf (Set.range (Matrix.quadAffineHamiltonian f g (s ⬝ᵥ (Q *ᵥ s)) R gradV)) =
    gradV ⬝ᵥ f - (1 / 4 : ℝ) * (gradV ⬝ᵥ ((g * R⁻¹ * gᵀ) *ᵥ gradV)) + s ⬝ᵥ (Q *ᵥ s)
  rw [Matrix.sInf_range_quadAffineHamiltonian f g (s ⬝ᵥ (Q *ᵥ s)) hR gradV]

/-! ### 4. State-Dependent Riccati Equation, Frozen Riccati, and Semilinearization -/

/-- State-Dependent Riccati Equation (SDRE) predicate: at each state `s`, `Pi s` solves
the continuous-time algebraic Riccati equation for `(A s, B s, R, Q)`. -/
def IsSDRE {n m : ℕ}
    (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (B : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Pi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ s : Fin n → ℝ, Matrix.IsContinuousARE (A s) (B s) R Q (Pi s)

/-- SDRE feedback law `u(s) = -(R⁻¹ * (B s)ᵀ * Pi s) *ᵥ s`. -/
noncomputable def sdreFeedback {n m : ℕ}
    (B : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Pi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) : Fin m → ℝ :=
  -(Matrix.careGain (B s) R (Pi s) *ᵥ s)

/-- HJB-to-SDRE reduction: for quadratic ansatz `V(s) = s ⬝ᵥ (Pi s *ᵥ s)` with
frozen gradient `2 • (Pi s *ᵥ s)`, the reduced HJB residual vanishes if `Pi s` solves
the SDRE at `s`. -/
theorem sdre_hjb_reduction {n m : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {B : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {Pi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hsdre : IsSDRE A B Q R Pi) (s : Fin n → ℝ) :
    let gradV := (2 : ℝ) • (Pi s *ᵥ s)
    gradV ⬝ᵥ (A s *ᵥ s) - (1 / 4 : ℝ) * (gradV ⬝ᵥ ((B s * R⁻¹ * (B s)ᵀ) *ᵥ gradV)) +
      s ⬝ᵥ (Q *ᵥ s) = 0 := by
  obtain ⟨hPsymm, hcare⟩ := hsdre s
  dsimp only
  rw [Matrix.reducedHamiltonian_two_smul_eq_careResidual (A s) (B s) R Q hPsymm s,
    hcare, Matrix.zero_mulVec, dotProduct_zero]

/-- Chain-rule partial derivative of `V(s) = s ⬝ᵥ (Pi s *ᵥ s)` along coordinate `k`:
`∂_{s_k} V(s) = 2 (Pi s *ᵥ s)_k + s ⬝ᵥ (Pi_k *ᵥ s)`. -/
theorem sdre_value_grad {n : ℕ}
    {Pi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Pi_k : Matrix (Fin n) (Fin n) ℝ}
    (s : Fin n → ℝ) (k : Fin n) (hPsymm : (Pi s).IsSymm)
    (hPderiv : HasDerivAt (fun τ ↦ Pi (Function.update s k τ)) Pi_k (s k)) :
    HasDerivAt (fun τ ↦ let y := Function.update s k τ; y ⬝ᵥ (Pi y *ᵥ y))
      (2 * (Pi s *ᵥ s) k + s ⬝ᵥ (Pi_k *ᵥ s)) (s k) :=
  Matrix.hasDerivAt_update_quadForm s k hPsymm hPderiv

/-- Frozen Riccati discrete algebraic Riccati operator at state `s`. -/
noncomputable def frozenRiccatiStep {n m : ℕ}
    (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (B : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Pi : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.riccatiStep (A s) (B s) Q R Pi

/-- Averaging projection matrix `C ∈ ℝ^{N × N}` with entries `C_{ij} = 1 / N`. -/
noncomputable def cuckerSmaleAvgProj (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun _ _ ↦ 1 / (N : ℝ)

/-- Symmetry of `cuckerSmaleAvgProj N`. -/
theorem cuckerSmaleAvgProj_isSymm (N : ℕ) : (cuckerSmaleAvgProj N).IsSymm := by
  ext i j; simp [cuckerSmaleAvgProj]

/-- Idempotence `C * C = C` of `cuckerSmaleAvgProj N` for `N ≠ 0`. -/
theorem cuckerSmaleAvgProj_mul_self {N : ℕ} (hN : N ≠ 0) :
    cuckerSmaleAvgProj N * cuckerSmaleAvgProj N = cuckerSmaleAvgProj N := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  ext i j
  simp only [Matrix.mul_apply, cuckerSmaleAvgProj, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNne]

/-- Consensus quadratic weight matrix `Q = I_N + Cᵀ C - 2 C`. -/
noncomputable def cuckerSmaleConsensusQ (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  1 + (cuckerSmaleAvgProj N)ᵀ * cuckerSmaleAvgProj N - (2 : ℝ) • cuckerSmaleAvgProj N

/-- Simplification `I_N + Cᵀ C - 2 C = I_N - C` for `N ≠ 0`. -/
theorem cuckerSmaleConsensusQ_eq_one_sub {N : ℕ} (hN : N ≠ 0) :
    cuckerSmaleConsensusQ N = 1 - cuckerSmaleAvgProj N := by
  rw [cuckerSmaleConsensusQ, (cuckerSmaleAvgProj_isSymm N).eq,
    cuckerSmaleAvgProj_mul_self hN, two_smul]
  abel

/-- Quadratic form identity `∑ i, (v i - mean v)^2 = v ⬝ᵥ (Q *ᵥ v)` for scalar velocities. -/
theorem cuckerSmale_vel_variance_eq_quadForm {N : ℕ} (hN : N ≠ 0) (v : Fin N → ℝ) :
    let vBar := (1 / (N : ℝ)) * ∑ j : Fin N, v j
    ∑ i : Fin N, (v i - vBar) ^ 2 = v ⬝ᵥ (cuckerSmaleConsensusQ N *ᵥ v) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  intro vBar
  rw [cuckerSmaleConsensusQ_eq_one_sub hN, Matrix.sub_mulVec, Matrix.one_mulVec,
    dotProduct_sub]
  have hCv : ∀ i : Fin N, (cuckerSmaleAvgProj N *ᵥ v) i = vBar := by
    intro i
    simp [Matrix.mulVec, dotProduct, cuckerSmaleAvgProj, vBar, Finset.mul_sum]
  have hvCv : v ⬝ᵥ (cuckerSmaleAvgProj N *ᵥ v) = (N : ℝ) * vBar ^ 2 := by
    simp only [dotProduct, hCv, ← Finset.sum_mul, vBar]
    field_simp [hNne]
  rw [hvCv]
  have hexp : ∑ i : Fin N, (v i - vBar) ^ 2 =
      (∑ i : Fin N, v i ^ 2) - 2 * vBar * (∑ i : Fin N, v i) + (N : ℝ) * vBar ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hsumv : ∑ i : Fin N, v i = (N : ℝ) * vBar := by
    simp only [vBar]; field_simp [hNne]
  rw [hexp, hsumv]
  simp only [dotProduct, sq]
  ring

/-- Corrected state-dependent Cucker-Smale velocity coupling matrix `Ã(x) ∈ ℝ^{N × N}`
with off-diagonal `(1/N) a(‖x_j - x_i‖)` and diagonal `-(1/N) ∑_{k ≠ i} a(‖x_k - x_i‖)`. -/
noncomputable def cuckerSmaleSemilinearVelMat {N d : ℕ} (a : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ if i = j then -(1 / (N : ℝ)) * ∑ k ∈ Finset.univ.erase i, a ‖x k - x i‖
    else (1 / (N : ℝ)) * a ‖x j - x i‖

/-- Exact semilinear representation `(Ã(x) *ᵥ v)_i = (1/N) ∑_j a(‖x_j - x_i‖) (v_j - v_i)`
for scalar agent velocities. -/
theorem cuckerSmale_semilinear_vel_drift {N d : ℕ} (a : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (v : Fin N → ℝ) (i : Fin N) :
    (cuckerSmaleSemilinearVelMat a x *ᵥ v) i =
      (1 / (N : ℝ)) * ∑ j : Fin N, a ‖x j - x i‖ * (v j - v i) := by
  simp only [Matrix.mulVec, dotProduct, cuckerSmaleSemilinearVelMat]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hdiag_rhs : ∑ j : Fin N, a ‖x j - x i‖ * (v j - v i) =
      ∑ j ∈ Finset.univ.erase i, a ‖x j - x i‖ * (v j - v i) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp
  rw [hdiag_rhs]
  have herase : ∑ j ∈ Finset.univ.erase i,
      (if i = j then -(1 / (N : ℝ)) * ∑ k ∈ Finset.univ.erase i, a ‖x k - x i‖
       else (1 / (N : ℝ)) * a ‖x j - x i‖) * v j =
      ∑ j ∈ Finset.univ.erase i, (1 / (N : ℝ)) * a ‖x j - x i‖ * v j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [hij, ↓reduceIte]
  rw [herase, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Counterexample demonstrating that the paper's literal odd/even neighbor ansatz in Eq. (22)
(`Ã_{ij} = a(‖x_j - x_i‖)` for `(i, j) = (0, 1)` and `-a(0)` on the diagonal) fails to match
the Cucker-Smale velocity drift for `N = 2` agents in `ℝ²` with `a ≡ 1`. -/
theorem errata_semilinear_odd_even_disproof :
    let v : Fin 4 → ℝ := ![1, 2, 10, 20]
    let litRow0 : Fin 4 → ℝ := ![-1, 1, 0, 0]
    (litRow0 ⬝ᵥ v) ≠ (1 / (2 : ℝ)) * ((v 2 - v 0) + (v 3 - v 1)) := by
  norm_num [dotProduct, Fin.sum_univ_four]

end Papers.arxiv_2402_15611

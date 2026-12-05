module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kushal Chakrabarti, Mayank Baranwal,
   "Distributed Optimization via Energy Conservation Laws in Dilated Coordinates",
   arXiv:2409.19279, https://arxiv.org/abs/2409.19279. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2409_19279.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Primal--Dual Accelerated Gradient Flow and Conserved Energy

Continuous-time accelerated primal--dual dynamics, time-dilated coordinates, Euler--Lagrange
variational structure, completed scaled Hamiltonian conservation law, and $\mathcal{O}(t^{-2})$
convergence rates from Section 3 of Kushal Chakrabarti and
Mayank Baranwal, *Distributed Optimization via Energy Conservation Laws in Dilated Coordinates*
(`arXiv:2409.19279`).

## Main declarations

- `Papers.arxiv_2409_19279.IsPrimalDualFlow`: coupled second-order primal--dual accelerated
  flow (`\eqref{eq:HBDist}`, `\eqref{eq:X-ODE}`, `\eqref{eq:Lambda-ODE}`) and its agentwise
  component equivalence (`main.tex:150-158`).
- `Papers.arxiv_2409_19279.dilatedCoord`, `Papers.arxiv_2409_19279.dilatedVel`,
  `Papers.arxiv_2409_19279.dilatedAcc`, `Papers.arxiv_2409_19279.IsDilatedFlow`:
  time-dilated coordinates (`\eqref{eq:dilated-coordinates}`) and dilated ODE
  (`\eqref{eq:WS-ODE}`, `\eqref{eq:W-ODE}`, `\eqref{eq:S-ODE}`).
- `Papers.arxiv_2409_19279.kineticEnergy`, `Papers.arxiv_2409_19279.potentialEnergy`,
  `Papers.arxiv_2409_19279.pdLagrangian`, `Papers.arxiv_2409_19279.eulerLagrange_recovery`:
  Lagrangian representation (`\eqref{eq:pd-lagrangian}`) and Lemma 1.
- `Papers.arxiv_2409_19279.pdHamiltonian`, `Papers.arxiv_2409_19279.scaledHamiltonian`,
  `Papers.arxiv_2409_19279.conservedEnergy`,
  `Papers.arxiv_2409_19279.conservedEnergy_eq_initial`:
  Hamiltonian (`\eqref{eq:Hamiltonian}`), scaled Hamiltonian $V(t)$, conserved energy $E(t)$
  (`\eqref{eq:conserved-energy}`), and Lemma 2.
- `Papers.arxiv_2409_19279.dualFirstIntegral`,
  `Papers.arxiv_2409_19279.dualFirstIntegral_eq_initial`:
  dual momentum first integral $C_S$ (`\eqref{eq:S-first-integral}`).
- `Papers.arxiv_2409_19279.main_convergence_rates`:
  Theorem 1 (`\label{thm:MainThm}`, `\eqref{eq:aggregate-objective-rate}`,
  `\eqref{eq:squared-consensus-rate}`).
- `Papers.arxiv_2409_19279.agentwise_and_disagreement_rates`:
  Corollary 1 (`\label{cor:agentwise-and-disagreement-rates}`,
  `\eqref{eq:cor-agentwise-objective-rate}`, `\eqref{eq:cor-disagreement-rate}`).

## Source correspondence

- Section 3: `\eqref{eq:HBDist}`, `\eqref{eq:X-ODE}`,
  `\eqref{eq:Lambda-ODE}`, `\eqref{eq:dilated-coordinates}`, `\eqref{eq:WS-ODE}`,
  `\eqref{eq:W-ODE}`, `\eqref{eq:S-ODE}`, `\eqref{eq:pd-lagrangian}`, Lemma 1,
  `\eqref{eq:Hamiltonian}`, Lemma 2, `\eqref{eq:S-first-integral}`, Theorem 1, Corollary 1.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_19279

open Matrix PaperLib
open scoped InnerProductSpace
open intervalIntegral MeasureTheory

public section

/-! ### Coupled Primal--Dual Accelerated Flow -/

/-- Coupled second-order primal--dual accelerated flow (`\eqref{eq:HBDist}`,
`\eqref{eq:X-ODE}`, `\eqref{eq:Lambda-ODE}`) on $[t_0, \infty)$ with $t_0 > 0$. -/
structure IsPrimalDualFlow {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (t₀ : ℝ) (X dX ddX Λ dΛ ddΛ : ℝ → AgentVec m d) : Prop where
  /-- Initial time positivity $t_0 > 0$. -/
  t₀_pos : 0 < t₀
  /-- First time derivative $\dot X(t)$ for $t \ge t_0$. -/
  hasDerivAt_X : ∀ t : ℝ, t₀ ≤ t → HasDerivAt X (dX t) t
  /-- Second time derivative $\ddot X(t)$ for $t \ge t_0$. -/
  hasDerivAt_dX : ∀ t : ℝ, t₀ ≤ t → HasDerivAt dX (ddX t) t
  /-- Continuity of $\ddot X$ on $[t_0, \infty)$. -/
  continuousOn_ddX : ContinuousOn ddX (Set.Ici t₀)
  /-- First time derivative $\dot \Lambda(t)$ for $t \ge t_0$. -/
  hasDerivAt_Λ : ∀ t : ℝ, t₀ ≤ t → HasDerivAt Λ (dΛ t) t
  /-- Second time derivative $\ddot \Lambda(t)$ for $t \ge t_0$. -/
  hasDerivAt_dΛ : ∀ t : ℝ, t₀ ≤ t → HasDerivAt dΛ (ddΛ t) t
  /-- Continuity of $\ddot \Lambda$ on $[t_0, \infty)$. -/
  continuousOn_ddΛ : ContinuousOn ddΛ (Set.Ici t₀)
  /-- Primal dynamics `\eqref{eq:X-ODE}` for $t \ge t_0$. -/
  primal_eq : ∀ t : ℝ, t₀ ≤ t →
    ddX t + (3 / t) • dX t + gradient (aggObj P.f) (X t) +
      P.laplacianKron (X t) + P.laplacianKron (Λ t) + (t / 2) • P.laplacianKron (dΛ t) = 0
  /-- Dual dynamics `\eqref{eq:Lambda-ODE}` for $t \ge t_0$. -/
  dual_eq : ∀ t : ℝ, t₀ ≤ t →
    ddΛ t + (3 / t) • dΛ t - P.laplacianKron (X t) - (t / 2) • P.laplacianKron (dX t) = 0

private theorem laplacianKron_agent_eq_neighbor_sum {m d : ℕ} [NeZero m]
    (P : DistributedOptProblem m d) [DecidableRel P.graph.graph.Adj]
    (Y : AgentVec m d) (i : Fin m) :
    P.laplacianKron Y i =
      ∑ j ∈ P.graph.graph.neighborFinset i, P.graph.weight i j • (Y i - Y j) := by
  ext r
  have hrow := P.graph.laplacian_mulVec_apply (fun j : Fin m ↦ Y j r) i
  have hmv : (P.graph.laplacian *ᵥ fun j : Fin m ↦ Y j r) i =
      ∑ j : Fin m, P.graph.laplacian i j * Y j r := rfl
  rw [hmv] at hrow
  have hlhs : P.laplacianKron Y i r = ∑ j : Fin m, P.graph.laplacian i j * Y j r := by
    rw [P.laplacianKron_def]
    simp only [kronId_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  rw [hlhs, hrow]
  simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Equivalence between the stacked primal--dual flow equations (`\eqref{eq:X-ODE}`,
`\eqref{eq:Lambda-ODE}`) and the distributed agentwise equations (`main.tex:150-158`). -/
theorem primal_dual_eq_iff_agentwise {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    [DecidableRel P.graph.graph.Adj] (X dX ddX Λ dΛ ddΛ : ℝ → AgentVec m d) (t : ℝ) :
    (ddX t + (3 / t) • dX t + gradient (aggObj P.f) (X t) +
        P.laplacianKron (X t) + P.laplacianKron (Λ t) + (t / 2) • P.laplacianKron (dΛ t) = 0 ∧
      ddΛ t + (3 / t) • dΛ t - P.laplacianKron (X t) - (t / 2) • P.laplacianKron (dX t) = 0) ↔
    ∀ i : Fin m,
      (ddX t i + (3 / t) • dX t i + gradient (P.f i) (X t i) +
          ∑ j ∈ P.graph.graph.neighborFinset i, P.graph.weight i j •
            ((X t i - X t j) + (Λ t i - Λ t j) + (t / 2) • (dΛ t i - dΛ t j)) = 0 ∧
        ddΛ t i + (3 / t) • dΛ t i -
          ∑ j ∈ P.graph.graph.neighborFinset i, P.graph.weight i j •
            ((X t i - X t j) + (t / 2) • (dX t i - dX t j)) = 0) := by
  have hL : ∀ Y : AgentVec m d, ∀ i : Fin m, P.laplacianKron Y i =
      ∑ j ∈ P.graph.graph.neighborFinset i, P.graph.weight i j • (Y i - Y j) :=
    laplacianKron_agent_eq_neighbor_sum P
  have hid1 : ∀ i : Fin m,
      ddX t i + (3 / t) • dX t i + gradient (P.f i) (X t i) +
          ∑ j ∈ P.graph.graph.neighborFinset i, P.graph.weight i j •
            ((X t i - X t j) + (Λ t i - Λ t j) + (t / 2) • (dΛ t i - dΛ t j)) =
        (ddX t + (3 / t) • dX t + gradient (aggObj P.f) (X t) +
          P.laplacianKron (X t) + P.laplacianKron (Λ t) +
          (t / 2) • P.laplacianKron (dΛ t)) i := by
    intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, gradient_aggObj_apply P.f_differentiable, hL]
    simp only [smul_add, smul_smul, Finset.sum_add_distrib]
    have hsum :
        (t / 2) • ∑ x ∈ P.graph.graph.neighborFinset i,
            P.graph.weight i x • (dΛ t i - dΛ t x) =
          ∑ x ∈ P.graph.graph.neighborFinset i,
            (P.graph.weight i x * (t / 2)) • (dΛ t i - dΛ t x) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [smul_smul, mul_comm]
    rw [hsum]
    abel
  have hid2 : ∀ i : Fin m,
      ddΛ t i + (3 / t) • dΛ t i -
          ∑ j ∈ P.graph.graph.neighborFinset i, P.graph.weight i j •
            ((X t i - X t j) + (t / 2) • (dX t i - dX t j)) =
        (ddΛ t + (3 / t) • dΛ t - P.laplacianKron (X t) -
          (t / 2) • P.laplacianKron (dX t)) i := by
    intro i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, hL]
    simp only [smul_add, smul_smul, Finset.sum_add_distrib]
    have hsum :
        (t / 2) • ∑ x ∈ P.graph.graph.neighborFinset i,
            P.graph.weight i x • (dX t i - dX t x) =
          ∑ x ∈ P.graph.graph.neighborFinset i,
            (P.graph.weight i x * (t / 2)) • (dX t i - dX t x) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [smul_smul, mul_comm]
    rw [hsum]
    abel
  constructor
  · rintro ⟨hp, hd⟩ i
    exact ⟨by rw [hid1 i, hp]; rfl, by rw [hid2 i, hd]; rfl⟩
  · intro h
    refine ⟨?_, ?_⟩
    · ext i r
      have hi := (h i).1
      rw [hid1 i] at hi
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v r) hi
    · ext i r
      have hi := (h i).2
      rw [hid2 i] at hi
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v r) hi

/-! ### Time-Dilated Coordinates and Dilated Flow -/

/-- Time-dilated coordinate transformation $W(t) = t^2 (X(t) - X_\star)$
(`\eqref{eq:dilated-coordinates}`). -/
@[expose] def dilatedCoord {m d : ℕ} (XStar : AgentVec m d) (X : ℝ → AgentVec m d)
    (t : ℝ) : AgentVec m d :=
  (t ^ 2) • (X t - XStar)

theorem dilatedCoord_def {m d : ℕ} (XStar : AgentVec m d) (X : ℝ → AgentVec m d) (t : ℝ) :
    dilatedCoord XStar X t = (t ^ 2) • (X t - XStar) := rfl

/-- First time derivative of the dilated trajectory:
$\dot W(t) = 2 t (X(t) - X_\star) + t^2 \dot X(t)$. -/
@[expose] def dilatedVel {m d : ℕ} (XStar : AgentVec m d) (X dX : ℝ → AgentVec m d)
    (t : ℝ) : AgentVec m d :=
  (2 * t) • (X t - XStar) + (t ^ 2) • dX t

theorem dilatedVel_def {m d : ℕ} (XStar : AgentVec m d) (X dX : ℝ → AgentVec m d) (t : ℝ) :
    dilatedVel XStar X dX t = (2 * t) • (X t - XStar) + (t ^ 2) • dX t := rfl

/-- Second time derivative of the dilated trajectory:
$\ddot W(t) = 2 (X(t) - X_\star) + 4 t \dot X(t) + t^2 \ddot X(t)$. -/
@[expose] def dilatedAcc {m d : ℕ} (XStar : AgentVec m d) (X dX ddX : ℝ → AgentVec m d)
    (t : ℝ) : AgentVec m d :=
  (2 : ℝ) • (X t - XStar) + (4 * t) • dX t + (t ^ 2) • ddX t

theorem dilatedAcc_def {m d : ℕ} (XStar : AgentVec m d) (X dX ddX : ℝ → AgentVec m d)
    (t : ℝ) :
    dilatedAcc XStar X dX ddX t = (2 : ℝ) • (X t - XStar) + (4 * t) • dX t + (t ^ 2) • ddX t :=
  rfl

theorem dilatedCoord_hasDerivAt {m d : ℕ} (XStar : AgentVec m d) {X dX : ℝ → AgentVec m d}
    {t : ℝ} (hX : HasDerivAt X (dX t) t) :
    HasDerivAt (dilatedCoord XStar X) (dilatedVel XStar X dX t) t := by
  have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hsub : HasDerivAt (fun s : ℝ ↦ X s - XStar) (dX t) t := hX.sub_const XStar
  have hd := ht2.smul hsub
  have hfn : dilatedCoord XStar X = fun s : ℝ ↦ s ^ 2 • (X s - XStar) := rfl
  rw [hfn]
  refine hd.congr_deriv ?_
  rw [dilatedVel_def]
  module

theorem dilatedVel_hasDerivAt {m d : ℕ} (XStar : AgentVec m d) {X dX ddX : ℝ → AgentVec m d}
    {t : ℝ} (hX : HasDerivAt X (dX t) t) (hdX : HasDerivAt dX (ddX t) t) :
    HasDerivAt (dilatedVel XStar X dX) (dilatedAcc XStar X dX ddX t) t := by
  have h2t : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hsum := (h2t.smul (hX.sub_const XStar)).add (ht2.smul hdX)
  have hfn : dilatedVel XStar X dX =
      fun s : ℝ ↦ (2 * s) • (X s - XStar) + (s ^ 2) • dX s := rfl
  rw [hfn]
  refine hsum.congr_deriv ?_
  rw [dilatedAcc_def]
  module

theorem dilatedCoord_inv_smul_add {m d : ℕ} (XStar : AgentVec m d) (X : ℝ → AgentVec m d)
    {t : ℝ} (ht : t ≠ 0) :
    (t ^ 2)⁻¹ • dilatedCoord XStar X t + XStar = X t := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  rw [dilatedCoord_def, smul_smul, inv_mul_cancel₀ ht2, one_smul, sub_add_cancel]

/-- Dilated primal--dual flow (`\eqref{eq:WS-ODE}`, `\eqref{eq:W-ODE}`, `\eqref{eq:S-ODE}`)
on $[t_0, \infty)$ with $t_0 > 0$. -/
structure IsDilatedFlow {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (t₀ : ℝ) (W dW ddW S dS ddS : ℝ → AgentVec m d) : Prop where
  /-- Initial time positivity $t_0 > 0$. -/
  t₀_pos : 0 < t₀
  /-- First time derivative $\dot W(t)$ for $t \ge t_0$. -/
  hasDerivAt_W : ∀ t : ℝ, t₀ ≤ t → HasDerivAt W (dW t) t
  /-- Second time derivative $\ddot W(t)$ for $t \ge t_0$. -/
  hasDerivAt_dW : ∀ t : ℝ, t₀ ≤ t → HasDerivAt dW (ddW t) t
  /-- Continuity of $\ddot W$ on $[t_0, \infty)$. -/
  continuousOn_ddW : ContinuousOn ddW (Set.Ici t₀)
  /-- First time derivative $\dot S(t)$ for $t \ge t_0$. -/
  hasDerivAt_S : ∀ t : ℝ, t₀ ≤ t → HasDerivAt S (dS t) t
  /-- Second time derivative $\ddot S(t)$ for $t \ge t_0$. -/
  hasDerivAt_dS : ∀ t : ℝ, t₀ ≤ t → HasDerivAt dS (ddS t) t
  /-- Continuity of $\ddot S$ on $[t_0, \infty)$. -/
  continuousOn_ddS : ContinuousOn ddS (Set.Ici t₀)
  /-- Dilated primal equation `\eqref{eq:W-ODE}` for $t \ge t_0$. -/
  dilated_primal_eq : ∀ t : ℝ, t₀ ≤ t →
    (t ^ 2)⁻¹ • ddW t - (t ^ 3)⁻¹ • dW t +
      (gradient (aggObj P.f) ((t ^ 2)⁻¹ • W t + P.XStar) - gradient (aggObj P.f) P.XStar) +
      (t ^ 2)⁻¹ • P.laplacianKron (W t) + (2 * t)⁻¹ • P.laplacianKron (dS t) = 0
  /-- Dilated dual equation `\eqref{eq:S-ODE}` for $t \ge t_0$. -/
  dilated_dual_eq : ∀ t : ℝ, t₀ ≤ t →
    (t ^ 2)⁻¹ • ddS t - (t ^ 3)⁻¹ • dS t - (2 * t)⁻¹ • P.laplacianKron (dW t) = 0

private theorem dilatedAcc_sub_dilatedVel {m d : ℕ} (XStar : AgentVec m d)
    (X dX ddX : ℝ → AgentVec m d) {t : ℝ} (ht_ne : t ≠ 0) :
    (t ^ 2)⁻¹ • dilatedAcc XStar X dX ddX t - (t ^ 3)⁻¹ • dilatedVel XStar X dX t =
      ddX t + (3 / t) • dX t := by
  have ht2_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_ne
  rw [dilatedAcc_def, dilatedVel_def]
  simp only [smul_add, smul_smul]
  have c1 : (t ^ 2)⁻¹ * 2 - (t ^ 3)⁻¹ * (2 * t) = 0 := by field_simp; ring
  have c2 : (t ^ 2)⁻¹ * (4 * t) - (t ^ 3)⁻¹ * t ^ 2 = 3 / t := by field_simp; ring
  have c3 : (t ^ 2)⁻¹ * t ^ 2 = 1 := inv_mul_cancel₀ ht2_ne
  calc
    ((t ^ 2)⁻¹ * 2) • (X t - XStar) + ((t ^ 2)⁻¹ * (4 * t)) • dX t +
        ((t ^ 2)⁻¹ * t ^ 2) • ddX t -
        (((t ^ 3)⁻¹ * (2 * t)) • (X t - XStar) + ((t ^ 3)⁻¹ * t ^ 2) • dX t)
      = ((t ^ 2)⁻¹ * 2 - (t ^ 3)⁻¹ * (2 * t)) • (X t - XStar) +
        ((t ^ 2)⁻¹ * (4 * t) - (t ^ 3)⁻¹ * t ^ 2) • dX t +
        ((t ^ 2)⁻¹ * t ^ 2) • ddX t := by module
    _ = ddX t + (3 / t) • dX t := by rw [c1, c2, c3, zero_smul, one_smul, zero_add, add_comm]

private theorem continuousOn_dilatedAcc {m d : ℕ} (XStar : AgentVec m d)
    {t₀ : ℝ} {X dX ddX : ℝ → AgentVec m d}
    (hX : ∀ t : ℝ, t₀ ≤ t → HasDerivAt X (dX t) t)
    (hdX : ∀ t : ℝ, t₀ ≤ t → HasDerivAt dX (ddX t) t)
    (hddX : ContinuousOn ddX (Set.Ici t₀)) :
    ContinuousOn (dilatedAcc XStar X dX ddX) (Set.Ici t₀) := by
  have hXc : ContinuousOn X (Set.Ici t₀) := fun t ht ↦
    (hX t ht).continuousAt.continuousWithinAt
  have hdXc : ContinuousOn dX (Set.Ici t₀) := fun t ht ↦
    (hdX t ht).continuousAt.continuousWithinAt
  have h1 : ContinuousOn (fun t : ℝ ↦ (2 : ℝ) • (X t - XStar)) (Set.Ici t₀) :=
    (continuousOn_const (c := (2 : ℝ))).smul (hXc.sub continuousOn_const)
  have h2 : ContinuousOn (fun t : ℝ ↦ (4 * t) • dX t) (Set.Ici t₀) :=
    (continuous_const.mul continuous_id).continuousOn.smul hdXc
  have h3 : ContinuousOn (fun t : ℝ ↦ (t ^ 2) • ddX t) (Set.Ici t₀) :=
    (continuous_pow 2).continuousOn.smul hddX
  exact (h1.add h2).add h3

/-- Transformation of the primal--dual accelerated flow (`\eqref{eq:HBDist}`) into the
time-dilated system (`\eqref{eq:WS-ODE}`) under primal--dual optimality
(`\eqref{eq:pd-optimality}`). -/
theorem IsPrimalDualFlow.isDilatedFlow {m d : ℕ} [NeZero m] {P : DistributedOptProblem m d}
    {t₀ : ℝ} {X dX ddX Λ dΛ ddΛ : ℝ → AgentVec m d}
    (hflow : IsPrimalDualFlow P t₀ X dX ddX Λ dΛ ddΛ)
    {ΛStar : AgentVec m d} (hΛStar : P.IsPrimalDualOptimal ΛStar) :
    IsDilatedFlow P t₀
      (dilatedCoord P.XStar X) (dilatedVel P.XStar X dX) (dilatedAcc P.XStar X dX ddX)
      (dilatedCoord ΛStar Λ) (dilatedVel ΛStar Λ dΛ) (dilatedAcc ΛStar Λ dΛ ddΛ) where
  t₀_pos := hflow.t₀_pos
  hasDerivAt_W t ht := dilatedCoord_hasDerivAt P.XStar (hflow.hasDerivAt_X t ht)
  hasDerivAt_dW t ht :=
    dilatedVel_hasDerivAt P.XStar (hflow.hasDerivAt_X t ht) (hflow.hasDerivAt_dX t ht)
  continuousOn_ddW :=
    continuousOn_dilatedAcc P.XStar hflow.hasDerivAt_X hflow.hasDerivAt_dX hflow.continuousOn_ddX
  hasDerivAt_S t ht := dilatedCoord_hasDerivAt ΛStar (hflow.hasDerivAt_Λ t ht)
  hasDerivAt_dS t ht :=
    dilatedVel_hasDerivAt ΛStar (hflow.hasDerivAt_Λ t ht) (hflow.hasDerivAt_dΛ t ht)
  continuousOn_ddS :=
    continuousOn_dilatedAcc ΛStar hflow.hasDerivAt_Λ hflow.hasDerivAt_dΛ hflow.continuousOn_ddΛ
  dilated_primal_eq t ht := by
    have ht_pos : 0 < t := lt_of_lt_of_le hflow.t₀_pos ht
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have ht2_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_ne
    have hW_X : (t ^ 2)⁻¹ • dilatedCoord P.XStar X t + P.XStar = X t :=
      dilatedCoord_inv_smul_add P.XStar X ht_ne
    have hacc := dilatedAcc_sub_dilatedVel P.XStar X dX ddX ht_ne
    have hLW :
        (t ^ 2)⁻¹ • P.laplacianKron (dilatedCoord P.XStar X t) = P.laplacianKron (X t) := by
      rw [dilatedCoord_def, map_smul, smul_smul, inv_mul_cancel₀ ht2_ne, one_smul, map_sub,
        P.laplacianKron_XStar, sub_zero]
    have hLS : (2 * t)⁻¹ • P.laplacianKron (dilatedVel ΛStar Λ dΛ t) =
        P.laplacianKron (Λ t) - P.laplacianKron ΛStar + (t / 2) • P.laplacianKron (dΛ t) := by
      rw [dilatedVel_def, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul, map_sub]
      have s1 : (2 * t)⁻¹ * (2 * t) = 1 := inv_mul_cancel₀ (mul_ne_zero two_ne_zero ht_ne)
      have s2 : (2 * t)⁻¹ * t ^ 2 = t / 2 := by field_simp
      rw [s1, s2, one_smul]
    have hopt : -gradient (aggObj P.f) P.XStar - P.laplacianKron ΛStar = 0 := by
      have h := congr_arg Neg.neg ((P.isPrimalDualOptimal_iff ΛStar).mp hΛStar).2
      simp only [neg_add, neg_zero] at h
      exact h
    rw [hW_X, hacc, hLW, hLS]
    calc
      ddX t + (3 / t) • dX t + (gradient (aggObj P.f) (X t) - gradient (aggObj P.f) P.XStar) +
          P.laplacianKron (X t) +
          (P.laplacianKron (Λ t) - P.laplacianKron ΛStar + (t / 2) • P.laplacianKron (dΛ t))
        = (ddX t + (3 / t) • dX t + gradient (aggObj P.f) (X t) +
            P.laplacianKron (X t) + P.laplacianKron (Λ t) + (t / 2) • P.laplacianKron (dΛ t)) +
          (-gradient (aggObj P.f) P.XStar - P.laplacianKron ΛStar) := by abel
      _ = 0 := by rw [hflow.primal_eq t ht, hopt, add_zero]
  dilated_dual_eq t ht := by
    have ht_pos : 0 < t := lt_of_lt_of_le hflow.t₀_pos ht
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hacc := dilatedAcc_sub_dilatedVel ΛStar Λ dΛ ddΛ ht_ne
    have hLW : (2 * t)⁻¹ • P.laplacianKron (dilatedVel P.XStar X dX t) =
        P.laplacianKron (X t) + (t / 2) • P.laplacianKron (dX t) := by
      rw [dilatedVel_def, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul, map_sub,
        P.laplacianKron_XStar, sub_zero]
      have s1 : (2 * t)⁻¹ * (2 * t) = 1 := inv_mul_cancel₀ (mul_ne_zero two_ne_zero ht_ne)
      have s2 : (2 * t)⁻¹ * t ^ 2 = t / 2 := by field_simp
      rw [s1, s2, one_smul]
    rw [hacc, hLW]
    calc
      ddΛ t + (3 / t) • dΛ t - (P.laplacianKron (X t) + (t / 2) • P.laplacianKron (dX t))
        = ddΛ t + (3 / t) • dΛ t - P.laplacianKron (X t) - (t / 2) • P.laplacianKron (dX t) :=
          by abel
      _ = 0 := hflow.dual_eq t ht

/-! ### Lagrangian Representation and Euler--Lagrange Recovery (Lemma 1) -/

/-- Kinetic energy-like term $T(W, S, \dot W, \dot S, t)$ (`main.tex:184-188`). -/
noncomputable def kineticEnergy {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (W S dW dS : AgentVec m d) (t : ℝ) : ℝ :=
  (1 / (2 * t)) * (‖dW‖ ^ 2 + ‖dS‖ ^ 2) +
    (1 / 4 : ℝ) * ⟪dW, P.laplacianKron S⟫_ℝ -
    (1 / 4 : ℝ) * ⟪W, P.laplacianKron dS⟫_ℝ

/-- Potential energy-like term $U(W, t)$ (`main.tex:189-193`). -/
noncomputable def potentialEnergy {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (W : AgentVec m d) (t : ℝ) : ℝ :=
  t ^ 3 * bregmanDiv (aggObj P.f) ((t ^ 2)⁻¹ • W + P.XStar) P.XStar +
    (1 / (2 * t)) * ⟪P.laplacianKron W, W⟫_ℝ

/-- Time-dependent primal--dual Lagrangian $\mathscr{L} = T - U$ (`\eqref{eq:pd-lagrangian}`). -/
noncomputable def pdLagrangian {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (W S dW dS : AgentVec m d) (t : ℝ) : ℝ :=
  kineticEnergy P W S dW dS t - potentialEnergy P W t

/-- Partial gradient $\partial\mathscr{L}/\partial \dot W$ (`main.tex:216-217`). -/
noncomputable def partialLagrangianVelW {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (S dW : AgentVec m d) (t : ℝ) : AgentVec m d :=
  t⁻¹ • dW + (1 / 4 : ℝ) • P.laplacianKron S

/-- Partial gradient $\partial\mathscr{L}/\partial W$ (`main.tex:219-221`). -/
noncomputable def partialLagrangianW {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (W dS : AgentVec m d) (t : ℝ) : AgentVec m d :=
  -(1 / 4 : ℝ) • P.laplacianKron dS -
    t • (gradient (aggObj P.f) ((t ^ 2)⁻¹ • W + P.XStar) - gradient (aggObj P.f) P.XStar) -
    t⁻¹ • P.laplacianKron W

/-- Partial gradient $\partial\mathscr{L}/\partial \dot S$ (`main.tex:222-223`). -/
noncomputable def partialLagrangianVelS {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (W dS : AgentVec m d) (t : ℝ) : AgentVec m d :=
  t⁻¹ • dS - (1 / 4 : ℝ) • P.laplacianKron W

/-- Partial gradient $\partial\mathscr{L}/\partial S$ (`main.tex:225-226`). -/
noncomputable def partialLagrangianS {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (dW : AgentVec m d) : AgentVec m d :=
  (1 / 4 : ℝ) • P.laplacianKron dW

private theorem hasGradientAt_const_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ} {g' : E} {x : E}
    (hg : HasGradientAt g g' x) (c : ℝ) :
    HasGradientAt (fun y ↦ c * g y) (c • g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  have hf : HasFDerivAt (fun y ↦ c • g y) (c • InnerProductSpace.toDual ℝ E g') x :=
    hg.const_smul c
  convert hf using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply, smul_eq_mul]

private theorem hasGradientAt_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u : E) :
    HasGradientAt (fun x : E ↦ ‖x‖ ^ 2) ((2 : ℝ) • u) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf := (hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)
  have hfn : (fun x : E ↦ ⟪id x, id x⟫_ℝ) = (fun x : E ↦ ‖x‖ ^ 2) := by
    ext x
    exact real_inner_self_eq_norm_sq x
  rw [hfn] at hf
  convert hf using 1
  ext v
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, Function.comp_apply, id_eq, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, inner_smul_left, starRingEnd_apply, star_trivial,
    real_inner_comm v u]
  ring

private theorem hasGradientAt_inner_self_clm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E)
    (hA : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (u : E) :
    HasGradientAt (fun x : E ↦ ⟪A x, x⟫_ℝ) ((2 : ℝ) • A u) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (A.hasFDerivAt.inner ℝ (hasFDerivAt_id u)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, Function.comp_apply, id_eq, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, inner_smul_left, starRingEnd_apply, star_trivial]
  rw [hA v u, real_inner_comm (A u) v]
  ring

private theorem hasGradientAt_inner_const_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (y : E) (u : E) :
    HasGradientAt (fun x : E ↦ ⟪x, y⟫_ℝ) y u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_const y u)).congr_fderiv ?_
  ext v
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_comm]

private theorem hasGradientAt_inner_clm_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (y : E) (A : E →L[ℝ] E)
    (hA : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (u : E) :
    HasGradientAt (fun x : E ↦ ⟪y, A x⟫_ℝ) (A y) u := by
  have hfn : (fun x : E ↦ ⟪y, A x⟫_ℝ) = (fun x : E ↦ ⟪x, A y⟫_ℝ) := by
    ext x
    rw [real_inner_comm, hA]
  rw [hfn]
  exact hasGradientAt_inner_const_right (A y) u

/-- Partial gradient of $\mathscr{L}$ with respect to $\dot W$ (`main.tex:216-217`). -/
theorem pdLagrangian_hasGradientAt_velW {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (W S dW dS : AgentVec m d) (t : ℝ) :
    HasGradientAt (fun v ↦ pdLagrangian P W S v dS t) (partialLagrangianVelW P S dW t) dW := by
  have h1 : HasGradientAt (fun v ↦ (1 / (2 * t)) * (‖v‖ ^ 2 + ‖dS‖ ^ 2)) (t⁻¹ • dW) dW := by
    have hg := hasGradientAt_const_mul ((hasGradientAt_norm_sq dW).add_const (‖dS‖ ^ 2))
      (1 / (2 * t))
    convert hg using 1
    rw [smul_smul]; congr 1; ring
  have h2 : HasGradientAt (fun v ↦ (1 / 4 : ℝ) * ⟪v, P.laplacianKron S⟫_ℝ)
      ((1 / 4 : ℝ) • P.laplacianKron S) dW :=
    hasGradientAt_const_mul (hasGradientAt_inner_const_right (P.laplacianKron S) dW) (1 / 4 : ℝ)
  have h3 : HasGradientAt (fun _ : AgentVec m d ↦
      (1 / 4 : ℝ) * ⟪W, P.laplacianKron dS⟫_ℝ + potentialEnergy P W t) 0 dW :=
    hasGradientAt_const (𝕜 := ℝ) (x := dW) _
  have hfn : (fun v ↦ pdLagrangian P W S v dS t) =
      fun v ↦ ((1 / (2 * t)) * (‖v‖ ^ 2 + ‖dS‖ ^ 2) + (1 / 4 : ℝ) * ⟪v, P.laplacianKron S⟫_ℝ) -
        ((1 / 4 : ℝ) * ⟪W, P.laplacianKron dS⟫_ℝ + potentialEnergy P W t) := by
    ext v; simp only [pdLagrangian, kineticEnergy]; ring
  rw [hfn, hasGradientAt_iff_hasFDerivAt]
  refine ((h1.hasFDerivAt.add h2.hasFDerivAt).sub h3.hasFDerivAt).congr_fderiv ?_
  simp [partialLagrangianVelW]

/-- Partial gradient of $\mathscr{L}$ with respect to $\dot S$ (`main.tex:222-223`). -/
theorem pdLagrangian_hasGradientAt_velS {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (W S dW dS : AgentVec m d) (t : ℝ) :
    HasGradientAt (fun v ↦ pdLagrangian P W S dW v t) (partialLagrangianVelS P W dS t) dS := by
  have h1 : HasGradientAt (fun v ↦ (1 / (2 * t)) * (‖dW‖ ^ 2 + ‖v‖ ^ 2)) (t⁻¹ • dS) dS := by
    have hg := hasGradientAt_const_mul ((hasGradientAt_norm_sq dS).const_add (‖dW‖ ^ 2))
      (1 / (2 * t))
    convert hg using 1
    rw [smul_smul]; congr 1; ring
  have h2 : HasGradientAt (fun v ↦ (1 / 4 : ℝ) * ⟪W, P.laplacianKron v⟫_ℝ)
      ((1 / 4 : ℝ) • P.laplacianKron W) dS :=
    hasGradientAt_const_mul
      (hasGradientAt_inner_clm_right W P.laplacianKron P.laplacianKron_symm dS) (1 / 4 : ℝ)
  have h3 : HasGradientAt (fun _ : AgentVec m d ↦
      (1 / 4 : ℝ) * ⟪dW, P.laplacianKron S⟫_ℝ - potentialEnergy P W t) 0 dS :=
    hasGradientAt_const (𝕜 := ℝ) (x := dS) _
  have hfn : (fun v ↦ pdLagrangian P W S dW v t) =
      fun v ↦ ((1 / (2 * t)) * (‖dW‖ ^ 2 + ‖v‖ ^ 2) - (1 / 4 : ℝ) * ⟪W, P.laplacianKron v⟫_ℝ) +
        ((1 / 4 : ℝ) * ⟪dW, P.laplacianKron S⟫_ℝ - potentialEnergy P W t) := by
    ext v; simp only [pdLagrangian, kineticEnergy]; ring
  rw [hfn, hasGradientAt_iff_hasFDerivAt]
  refine ((h1.hasFDerivAt.sub h2.hasFDerivAt).add h3.hasFDerivAt).congr_fderiv ?_
  simp [partialLagrangianVelS]

/-- Partial gradient of $\mathscr{L}$ with respect to $S$ (`main.tex:225-226`). -/
theorem pdLagrangian_hasGradientAt_S {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (W S dW dS : AgentVec m d) (t : ℝ) :
    HasGradientAt (fun s ↦ pdLagrangian P W s dW dS t) (partialLagrangianS P dW) S := by
  have h1 : HasGradientAt (fun s ↦ (1 / 4 : ℝ) * ⟪dW, P.laplacianKron s⟫_ℝ)
      ((1 / 4 : ℝ) • P.laplacianKron dW) S :=
    hasGradientAt_const_mul
      (hasGradientAt_inner_clm_right dW P.laplacianKron P.laplacianKron_symm S) (1 / 4 : ℝ)
  have h2 : HasGradientAt (fun _ : AgentVec m d ↦
      (1 / (2 * t)) * (‖dW‖ ^ 2 + ‖dS‖ ^ 2) -
        (1 / 4 : ℝ) * ⟪W, P.laplacianKron dS⟫_ℝ - potentialEnergy P W t) 0 S :=
    hasGradientAt_const (𝕜 := ℝ) (x := S) _
  have hfn : (fun s ↦ pdLagrangian P W s dW dS t) =
      fun s ↦ (1 / 4 : ℝ) * ⟪dW, P.laplacianKron s⟫_ℝ +
        ((1 / (2 * t)) * (‖dW‖ ^ 2 + ‖dS‖ ^ 2) -
          (1 / 4 : ℝ) * ⟪W, P.laplacianKron dS⟫_ℝ - potentialEnergy P W t) := by
    ext s; simp only [pdLagrangian, kineticEnergy]; ring
  rw [hfn, hasGradientAt_iff_hasFDerivAt]
  refine (h1.hasFDerivAt.add h2.hasFDerivAt).congr_fderiv ?_
  simp [partialLagrangianS]

/-- Partial gradient of $\mathscr{L}$ with respect to $W$ (`main.tex:219-221`). -/
theorem pdLagrangian_hasGradientAt_W {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (W S dW dS : AgentVec m d) {t : ℝ} (ht : t ≠ 0) :
    HasGradientAt (fun w ↦ pdLagrangian P w S dW dS t) (partialLagrangianW P W dS t) W := by
  have h1 : HasGradientAt (fun w ↦ (1 / 4 : ℝ) * ⟪w, P.laplacianKron dS⟫_ℝ)
      ((1 / 4 : ℝ) • P.laplacianKron dS) W :=
    hasGradientAt_const_mul (hasGradientAt_inner_const_right (P.laplacianKron dS) W) (1 / 4 : ℝ)
  have hbreg : HasGradientAt (fun w ↦ bregmanDiv (aggObj P.f) ((t ^ 2)⁻¹ • w + P.XStar) P.XStar)
      ((t ^ 2)⁻¹ • (gradient (aggObj P.f) ((t ^ 2)⁻¹ • W + P.XStar) -
        gradient (aggObj P.f) P.XStar)) W := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have haff : HasFDerivAt (fun w : AgentVec m d ↦ (t ^ 2)⁻¹ • w + P.XStar)
        ((t ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (AgentVec m d)) W :=
      ((hasFDerivAt_id W).const_smul (t ^ 2)⁻¹).add_const P.XStar
    have hf : HasFDerivAt (aggObj P.f)
        (InnerProductSpace.toDual ℝ (AgentVec m d)
          (gradient (aggObj P.f) ((t ^ 2)⁻¹ • W + P.XStar)))
        ((t ^ 2)⁻¹ • W + P.XStar) :=
      (P.aggObj_differentiable _).hasGradientAt.hasFDerivAt
    have hlin : HasFDerivAt
        (fun w : AgentVec m d ↦
          ⟪gradient (aggObj P.f) P.XStar, ((t ^ 2)⁻¹ • w + P.XStar) - P.XStar⟫_ℝ)
        ((InnerProductSpace.toDual ℝ (AgentVec m d)
          (gradient (aggObj P.f) P.XStar)).comp
          ((t ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (AgentVec m d))) W := by
      have hconst := hasFDerivAt_const (𝕜 := ℝ) (gradient (aggObj P.f) P.XStar) W
      refine (hconst.inner ℝ (haff.sub_const P.XStar)).congr_fderiv ?_
      ext v
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply]
    have htot := ((hf.comp W haff).sub_const (aggObj P.f P.XStar)).sub hlin
    have hfn : (fun w ↦ bregmanDiv (aggObj P.f) ((t ^ 2)⁻¹ • w + P.XStar) P.XStar) =
        fun w ↦ (aggObj P.f ((t ^ 2)⁻¹ • w + P.XStar) - aggObj P.f P.XStar) -
          ⟪gradient (aggObj P.f) P.XStar, ((t ^ 2)⁻¹ • w + P.XStar) - P.XStar⟫_ℝ := by
      ext w; rw [bregmanDiv_def]
    rw [hfn]
    refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      simp [Function.comp_apply])).congr_fderiv ?_
    ext v
    simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.toDual_apply_apply, inner_sub_left, inner_smul_left, starRingEnd_apply,
      star_trivial, real_inner_smul_right]
    ring
  have h2 : HasGradientAt
      (fun w ↦ t ^ 3 * bregmanDiv (aggObj P.f) ((t ^ 2)⁻¹ • w + P.XStar) P.XStar)
      (t • (gradient (aggObj P.f) ((t ^ 2)⁻¹ • W + P.XStar) -
        gradient (aggObj P.f) P.XStar)) W := by
    have hg := hasGradientAt_const_mul hbreg (t ^ 3)
    convert hg using 1; rw [smul_smul]; congr 1; field_simp
  have h3 : HasGradientAt (fun w ↦ (1 / (2 * t)) * ⟪P.laplacianKron w, w⟫_ℝ)
      (t⁻¹ • P.laplacianKron W) W := by
    have hg := hasGradientAt_const_mul
      (hasGradientAt_inner_self_clm P.laplacianKron P.laplacianKron_symm W) (1 / (2 * t))
    convert hg using 1; rw [smul_smul]; congr 1; ring
  have h4 : HasGradientAt (fun _ : AgentVec m d ↦
      (1 / (2 * t)) * (‖dW‖ ^ 2 + ‖dS‖ ^ 2) + (1 / 4 : ℝ) * ⟪dW, P.laplacianKron S⟫_ℝ) 0 W :=
    hasGradientAt_const (𝕜 := ℝ) (x := W) _
  have hfn : (fun w ↦ pdLagrangian P w S dW dS t) =
      fun w ↦ (((1 / (2 * t)) * (‖dW‖ ^ 2 + ‖dS‖ ^ 2) + (1 / 4 : ℝ) * ⟪dW, P.laplacianKron S⟫_ℝ) -
          (1 / 4 : ℝ) * ⟪w, P.laplacianKron dS⟫_ℝ) -
        t ^ 3 * bregmanDiv (aggObj P.f) ((t ^ 2)⁻¹ • w + P.XStar) P.XStar -
        (1 / (2 * t)) * ⟪P.laplacianKron w, w⟫_ℝ := by
    ext w; simp only [pdLagrangian, kineticEnergy, potentialEnergy]; ring
  rw [hfn, hasGradientAt_iff_hasFDerivAt]
  refine (((h4.hasFDerivAt.sub h1.hasFDerivAt).sub h2.hasFDerivAt).sub
    h3.hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [partialLagrangianW, map_sub, map_zero, zero_sub, sub_apply, neg_apply,
    InnerProductSpace.toDual_apply_apply, inner_sub_left, inner_smul_left, starRingEnd_apply,
    star_trivial]
  ring

/-- Lemma 1: along any twice-differentiable trajectory $(W, S)$ for
$t > 0$, the Euler--Lagrange equations associated with `\eqref{eq:pd-lagrangian}` coincide
identically with the time-dilated flow equations `\eqref{eq:W-ODE}` and `\eqref{eq:S-ODE}`. -/
theorem eulerLagrange_recovery {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    {W dW ddW S dS ddS : ℝ → AgentVec m d} {t : ℝ} (ht : t ≠ 0)
    (hW : HasDerivAt W (dW t) t) (hdW : HasDerivAt dW (ddW t) t)
    (hS : HasDerivAt S (dS t) t) (hdS : HasDerivAt dS (ddS t) t) :
    HasDerivAt (fun s ↦ partialLagrangianVelW P (S s) (dW s) s)
        (t⁻¹ • ddW t - (t ^ 2)⁻¹ • dW t + (1 / 4 : ℝ) • P.laplacianKron (dS t)) t ∧
      HasDerivAt (fun s ↦ partialLagrangianVelS P (W s) (dS s) s)
        (t⁻¹ • ddS t - (t ^ 2)⁻¹ • dS t - (1 / 4 : ℝ) • P.laplacianKron (dW t)) t ∧
      t⁻¹ • ((t⁻¹ • ddW t - (t ^ 2)⁻¹ • dW t + (1 / 4 : ℝ) • P.laplacianKron (dS t)) -
        partialLagrangianW P (W t) (dS t) t) =
        (t ^ 2)⁻¹ • ddW t - (t ^ 3)⁻¹ • dW t +
          (gradient (aggObj P.f) ((t ^ 2)⁻¹ • W t + P.XStar) - gradient (aggObj P.f) P.XStar) +
          (t ^ 2)⁻¹ • P.laplacianKron (W t) + (2 * t)⁻¹ • P.laplacianKron (dS t) ∧
      t⁻¹ • ((t⁻¹ • ddS t - (t ^ 2)⁻¹ • dS t - (1 / 4 : ℝ) • P.laplacianKron (dW t)) -
        partialLagrangianS P (dW t)) =
        (t ^ 2)⁻¹ • ddS t - (t ^ 3)⁻¹ • dS t - (2 * t)⁻¹ • P.laplacianKron (dW t) := by
  have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht
  have h1 : HasDerivAt (fun s ↦ partialLagrangianVelW P (S s) (dW s) s)
      (t⁻¹ • ddW t - (t ^ 2)⁻¹ • dW t + (1 / 4 : ℝ) • P.laplacianKron (dS t)) t := by
    have ha := (hinv.smul hdW).add ((P.laplacianKron.hasFDerivAt.comp_hasDerivAt t hS).const_smul
      (1 / 4 : ℝ))
    refine ha.congr_deriv ?_; module
  have h2 : HasDerivAt (fun s ↦ partialLagrangianVelS P (W s) (dS s) s)
      (t⁻¹ • ddS t - (t ^ 2)⁻¹ • dS t - (1 / 4 : ℝ) • P.laplacianKron (dW t)) t := by
    have ha := (hinv.smul hdS).sub ((P.laplacianKron.hasFDerivAt.comp_hasDerivAt t hW).const_smul
      (1 / 4 : ℝ))
    refine ha.congr_deriv ?_; module
  refine ⟨h1, h2, ?_, ?_⟩
  · dsimp only [partialLagrangianW]
    have c1 : t⁻¹ * t⁻¹ = (t ^ 2)⁻¹ := by field_simp
    have c2 : t⁻¹ * (t ^ 2)⁻¹ = (t ^ 3)⁻¹ := by field_simp
    have c3 : t⁻¹ * (1 / 4 : ℝ) + t⁻¹ * (1 / 4 : ℝ) = (2 * t)⁻¹ := by field_simp; ring
    have c4 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
    calc
      t⁻¹ • ((t⁻¹ • ddW t - (t ^ 2)⁻¹ • dW t + (1 / 4 : ℝ) • P.laplacianKron (dS t)) -
          (-(1 / 4 : ℝ) • P.laplacianKron (dS t) -
            t • (gradient (aggObj P.f) ((t ^ 2)⁻¹ • W t + P.XStar) -
              gradient (aggObj P.f) P.XStar) -
            t⁻¹ • P.laplacianKron (W t)))
        = (t⁻¹ * t⁻¹) • ddW t - (t⁻¹ * (t ^ 2)⁻¹) • dW t +
          (t⁻¹ * t) • (gradient (aggObj P.f) ((t ^ 2)⁻¹ • W t + P.XStar) -
            gradient (aggObj P.f) P.XStar) +
          (t⁻¹ * t⁻¹) • P.laplacianKron (W t) +
          (t⁻¹ * (1 / 4 : ℝ) + t⁻¹ * (1 / 4 : ℝ)) • P.laplacianKron (dS t) := by module
      _ = (t ^ 2)⁻¹ • ddW t - (t ^ 3)⁻¹ • dW t +
          (gradient (aggObj P.f) ((t ^ 2)⁻¹ • W t + P.XStar) - gradient (aggObj P.f) P.XStar) +
          (t ^ 2)⁻¹ • P.laplacianKron (W t) + (2 * t)⁻¹ • P.laplacianKron (dS t) := by
        rw [c1, c2, c3, c4, one_smul]
  · dsimp only [partialLagrangianS]
    have c1 : t⁻¹ * t⁻¹ = (t ^ 2)⁻¹ := by field_simp
    have c2 : t⁻¹ * (t ^ 2)⁻¹ = (t ^ 3)⁻¹ := by field_simp
    have c3 : t⁻¹ * (1 / 4 : ℝ) + t⁻¹ * (1 / 4 : ℝ) = (2 * t)⁻¹ := by field_simp; ring
    calc
      t⁻¹ • ((t⁻¹ • ddS t - (t ^ 2)⁻¹ • dS t - (1 / 4 : ℝ) • P.laplacianKron (dW t)) -
          (1 / 4 : ℝ) • P.laplacianKron (dW t))
        = (t⁻¹ * t⁻¹) • ddS t - (t⁻¹ * (t ^ 2)⁻¹) • dS t -
          (t⁻¹ * (1 / 4 : ℝ) + t⁻¹ * (1 / 4 : ℝ)) • P.laplacianKron (dW t) := by module
      _ = (t ^ 2)⁻¹ • ddS t - (t ^ 3)⁻¹ • dS t - (2 * t)⁻¹ • P.laplacianKron (dW t) := by
        rw [c1, c2, c3]

/-! ### Hamiltonian, Scaled Hamiltonian, and Energy Conservation (Lemma 2) -/

/-- Primal--dual Hamiltonian $H(t)$ (`\eqref{eq:Hamiltonian}`). -/
noncomputable def pdHamiltonian {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (W dW dS : AgentVec m d) (t : ℝ) : ℝ :=
  (1 / (2 * t)) * (‖dW‖ ^ 2 + ‖dS‖ ^ 2) +
    t ^ 3 * bregmanDiv (aggObj P.f) ((t ^ 2)⁻¹ • W + P.XStar) P.XStar +
    (1 / (2 * t)) * ⟪P.laplacianKron W, W⟫_ℝ

/-- Legendre identity relating $H(t)$ to the conjugate momenta $p_W, p_S$ and Lagrangian
$\mathscr{L}$ (`\eqref{eq:Hamiltonian}`). -/
theorem pdHamiltonian_eq_legendre {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (W S dW dS : AgentVec m d) (t : ℝ) :
    ⟪dW, partialLagrangianVelW P S dW t⟫_ℝ + ⟪dS, partialLagrangianVelS P W dS t⟫_ℝ -
      pdLagrangian P W S dW dS t = pdHamiltonian P W dW dS t := by
  have hsym : ⟪dS, P.laplacianKron W⟫_ℝ = ⟪W, P.laplacianKron dS⟫_ℝ := by
    rw [real_inner_comm, P.laplacianKron_symm]
  simp only [partialLagrangianVelW, partialLagrangianVelS, pdLagrangian, kineticEnergy,
    potentialEnergy, pdHamiltonian, inner_add_right, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hsym]
  ring

/-- Scaled Hamiltonian $V(t) = H(t) / t$ (`main.tex:265-270`). -/
noncomputable def scaledHamiltonian {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (W dW dS : AgentVec m d) (t : ℝ) : ℝ :=
  pdHamiltonian P W dW dS t / t

theorem scaledHamiltonian_eq {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (W dW dS : AgentVec m d) {t : ℝ} (ht : t ≠ 0) :
    scaledHamiltonian P W dW dS t =
      (‖dW‖ ^ 2 + ‖dS‖ ^ 2) / (2 * t ^ 2) +
        t ^ 2 * bregmanDiv (aggObj P.f) ((t ^ 2)⁻¹ • W + P.XStar) P.XStar +
        ⟪P.laplacianKron W, W⟫_ℝ / (2 * t ^ 2) := by
  simp only [scaledHamiltonian, pdHamiltonian]
  field_simp

/-- Completed conserved energy $E(t)$ (`\eqref{eq:conserved-energy}`). -/
noncomputable def conservedEnergy {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (t₀ : ℝ) (W dW dS : ℝ → AgentVec m d) (t : ℝ) : ℝ :=
  scaledHamiltonian P (W t) (dW t) (dS t) t +
    (∫ s in t₀..t, 2 * s * bregmanDiv (aggObj P.f) P.XStar ((s ^ 2)⁻¹ • W s + P.XStar)) +
    (∫ s in t₀..t, (s ^ 3)⁻¹ * ⟪P.laplacianKron (W s), W s⟫_ℝ)

/-- Perfect-derivative identity (`\eqref{eq:perfect-derivative}`) for the scaled Hamiltonian
$V(t) = H(t) / t$ along any solution of `\eqref{eq:WS-ODE}`. -/
theorem scaledHamiltonian_hasDerivAt {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    {W dW ddW dS ddS : ℝ → AgentVec m d} {t : ℝ} (ht : t ≠ 0)
    (hW : HasDerivAt W (dW t) t) (hdW : HasDerivAt dW (ddW t) t)
    (hdS : HasDerivAt dS (ddS t) t)
    (hW_ode : (t ^ 2)⁻¹ • ddW t - (t ^ 3)⁻¹ • dW t +
      (gradient (aggObj P.f) ((t ^ 2)⁻¹ • W t + P.XStar) - gradient (aggObj P.f) P.XStar) +
      (t ^ 2)⁻¹ • P.laplacianKron (W t) + (2 * t)⁻¹ • P.laplacianKron (dS t) = 0)
    (hS_ode : (t ^ 2)⁻¹ • ddS t - (t ^ 3)⁻¹ • dS t - (2 * t)⁻¹ • P.laplacianKron (dW t) = 0) :
    HasDerivAt (fun s ↦ scaledHamiltonian P (W s) (dW s) (dS s) s)
      (-2 * t * bregmanDiv (aggObj P.f) P.XStar ((t ^ 2)⁻¹ • W t + P.XStar) -
        (t ^ 3)⁻¹ * ⟪P.laplacianKron (W t), W t⟫_ℝ) t := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hpow2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    convert hasDerivAt_pow 2 t using 1; ring
  have hinv_t2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-2 * (t ^ 3)⁻¹) t := by
    have hc := (hasDerivAt_pow 2 t).inv ht2
    convert hc using 1; field_simp; ring
  have hnormW : HasDerivAt (fun s : ℝ ↦ ‖dW s‖ ^ 2) (2 * ⟪ddW t, dW t⟫_ℝ) t := by
    have hn : (fun s : ℝ ↦ ‖dW s‖ ^ 2) = (fun s : ℝ ↦ ⟪dW s, dW s⟫_ℝ) := by
      ext s; exact (real_inner_self_eq_norm_sq (dW s)).symm
    rw [hn]
    convert (hdW.inner ℝ hdW) using 1; rw [real_inner_comm (dW t) (ddW t)]; ring
  have hnormS : HasDerivAt (fun s : ℝ ↦ ‖dS s‖ ^ 2) (2 * ⟪ddS t, dS t⟫_ℝ) t := by
    have hn : (fun s : ℝ ↦ ‖dS s‖ ^ 2) = (fun s : ℝ ↦ ⟪dS s, dS s⟫_ℝ) := by
      ext s; exact (real_inner_self_eq_norm_sq (dS s)).symm
    rw [hn]
    convert (hdS.inner ℝ hdS) using 1; rw [real_inner_comm (dS t) (ddS t)]; ring
  have hterm1 : HasDerivAt (fun s : ℝ ↦ (‖dW s‖ ^ 2 + ‖dS s‖ ^ 2) / (2 * s ^ 2))
      (⟪(t ^ 2)⁻¹ • ddW t - (t ^ 3)⁻¹ • dW t, dW t⟫_ℝ +
        ⟪(t ^ 2)⁻¹ • ddS t - (t ^ 3)⁻¹ • dS t, dS t⟫_ℝ) t := by
    have hfn : (fun s : ℝ ↦ (‖dW s‖ ^ 2 + ‖dS s‖ ^ 2) / (2 * s ^ 2)) =
        (fun s : ℝ ↦ (1 / 2 : ℝ) * ((s ^ 2)⁻¹ * (‖dW s‖ ^ 2 + ‖dS s‖ ^ 2))) := by ext s; ring
    rw [hfn]
    have hsum : HasDerivAt (fun s : ℝ ↦ ‖dW s‖ ^ 2 + ‖dS s‖ ^ 2)
        (2 * ⟪ddW t, dW t⟫_ℝ + 2 * ⟪ddS t, dS t⟫_ℝ) t := hnormW.add hnormS
    convert ((hinv_t2.mul hsum).const_mul (1 / 2 : ℝ)) using 1
    simp only [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq]
    field_simp; ring
  set X : ℝ → AgentVec m d := fun s ↦ (s ^ 2)⁻¹ • W s + P.XStar
  set dX : AgentVec m d := (-2 * (t ^ 3)⁻¹) • W t + (t ^ 2)⁻¹ • dW t
  have hX : HasDerivAt X dX t := by
    refine ((hinv_t2.smul hW).add_const P.XStar).congr_deriv ?_
    dsimp [dX]; abel
  have hF : HasDerivAt (fun s : ℝ ↦ aggObj P.f (X s))
      ⟪gradient (aggObj P.f) (X t), dX⟫_ℝ t := by
    have hf := (P.aggObj_differentiable (X t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hX
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hf
  have hlin : HasDerivAt (fun s : ℝ ↦ ⟪gradient (aggObj P.f) P.XStar, X s - P.XStar⟫_ℝ)
      ⟪gradient (aggObj P.f) P.XStar, dX⟫_ℝ t := by
    simpa using (hasDerivAt_const t (gradient (aggObj P.f) P.XStar)).inner ℝ (hX.sub_const P.XStar)
  have hbreg : HasDerivAt (fun s : ℝ ↦ bregmanDiv (aggObj P.f) (X s) P.XStar)
      ⟪gradient (aggObj P.f) (X t) - gradient (aggObj P.f) P.XStar, dX⟫_ℝ t := by
    have hfn : (fun s : ℝ ↦ bregmanDiv (aggObj P.f) (X s) P.XStar) =
        (fun s : ℝ ↦ aggObj P.f (X s) - aggObj P.f P.XStar -
          ⟪gradient (aggObj P.f) P.XStar, X s - P.XStar⟫_ℝ) := by
      ext s; rw [bregmanDiv_def]
    rw [hfn]
    convert ((hF.sub_const (aggObj P.f P.XStar)).sub hlin) using 1
    rw [inner_sub_left]
  have hterm2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * bregmanDiv (aggObj P.f) (X s) P.XStar)
      (-2 * t * bregmanDiv (aggObj P.f) P.XStar (X t) +
        ⟪gradient (aggObj P.f) (X t) - gradient (aggObj P.f) P.XStar, dW t⟫_ℝ) t := by
    have hd := hpow2.mul hbreg
    have hrev := bregmanDiv_sub_inner_gradient_sub (aggObj P.f) (X t) P.XStar
    have hdiff_eq : X t - P.XStar = (t ^ 2)⁻¹ • W t := add_sub_cancel_right _ _
    have hinner_dX : ⟪gradient (aggObj P.f) (X t) - gradient (aggObj P.f) P.XStar, dX⟫_ℝ =
        (-2 * (t ^ 3)⁻¹) *
          ⟪gradient (aggObj P.f) (X t) - gradient (aggObj P.f) P.XStar, W t⟫_ℝ +
        (t ^ 2)⁻¹ *
          ⟪gradient (aggObj P.f) (X t) - gradient (aggObj P.f) P.XStar, dW t⟫_ℝ := by
      simp only [dX, inner_add_right, inner_smul_right]
    have hinner_W : ⟪gradient (aggObj P.f) (X t) - gradient (aggObj P.f) P.XStar, W t⟫_ℝ =
        t ^ 2 * (bregmanDiv (aggObj P.f) (X t) P.XStar +
          bregmanDiv (aggObj P.f) P.XStar (X t)) := by
      have h1 : ⟪gradient (aggObj P.f) (X t) - gradient (aggObj P.f) P.XStar,
          (t ^ 2)⁻¹ • W t⟫_ℝ =
          bregmanDiv (aggObj P.f) (X t) P.XStar + bregmanDiv (aggObj P.f) P.XStar (X t) := by
        rw [← hdiff_eq]; linarith
      rw [inner_smul_right] at h1
      have h2 := congr_arg (fun z : ℝ ↦ t ^ 2 * z) h1
      change t ^ 2 * ((t ^ 2)⁻¹ * _) = _ at h2
      rwa [← mul_assoc, mul_inv_cancel₀ ht2, one_mul] at h2
    convert hd using 1
    rw [hinner_dX, hinner_W]; field_simp; ring
  have hLW : HasDerivAt (fun s : ℝ ↦ P.laplacianKron (W s)) (P.laplacianKron (dW t)) t :=
    P.laplacianKron.hasFDerivAt.comp_hasDerivAt t hW
  have hquad : HasDerivAt (fun s : ℝ ↦ ⟪P.laplacianKron (W s), W s⟫_ℝ)
      (2 * ⟪P.laplacianKron (W t), dW t⟫_ℝ) t := by
    convert (hLW.inner ℝ hW) using 1
    rw [P.laplacianKron_symm (dW t) (W t), real_inner_comm (dW t) (P.laplacianKron (W t))]; ring
  have hterm3 : HasDerivAt (fun s : ℝ ↦ ⟪P.laplacianKron (W s), W s⟫_ℝ / (2 * s ^ 2))
      (⟪(t ^ 2)⁻¹ • P.laplacianKron (W t), dW t⟫_ℝ -
        (t ^ 3)⁻¹ * ⟪P.laplacianKron (W t), W t⟫_ℝ) t := by
    have hfn : (fun s : ℝ ↦ ⟪P.laplacianKron (W s), W s⟫_ℝ / (2 * s ^ 2)) =
        (fun s : ℝ ↦ (1 / 2 : ℝ) * ((s ^ 2)⁻¹ * ⟪P.laplacianKron (W s), W s⟫_ℝ)) := by ext s; ring
    rw [hfn]
    convert ((hinv_t2.mul hquad).const_mul (1 / 2 : ℝ)) using 1
    simp only [inner_smul_left, starRingEnd_apply, star_trivial]; field_simp; ring
  have hV_eq : (fun s : ℝ ↦ scaledHamiltonian P (W s) (dW s) (dS s) s) =
      (fun s : ℝ ↦ (‖dW s‖ ^ 2 + ‖dS s‖ ^ 2) / (2 * s ^ 2) +
        s ^ 2 * bregmanDiv (aggObj P.f) (X s) P.XStar +
        ⟪P.laplacianKron (W s), W s⟫_ℝ / (2 * s ^ 2)) := by
    ext s
    by_cases hs : s = 0
    · subst hs
      simp [scaledHamiltonian, pdHamiltonian, X]
    · exact scaledHamiltonian_eq P (W s) (dW s) (dS s) hs
  rw [hV_eq]
  convert ((hterm1.add hterm2).add hterm3) using 1
  have hW_sub : (t ^ 2)⁻¹ • ddW t - (t ^ 3)⁻¹ • dW t +
      (gradient (aggObj P.f) (X t) - gradient (aggObj P.f) P.XStar) +
      (t ^ 2)⁻¹ • P.laplacianKron (W t) = -((2 * t)⁻¹ • P.laplacianKron (dS t)) :=
    eq_neg_of_add_eq_zero_left hW_ode
  have hS_sub : (t ^ 2)⁻¹ • ddS t - (t ^ 3)⁻¹ • dS t = (2 * t)⁻¹ • P.laplacianKron (dW t) :=
    sub_eq_zero.mp hS_ode
  have hcross : ⟪-((2 * t)⁻¹ • P.laplacianKron (dS t)), dW t⟫_ℝ +
      ⟪(2 * t)⁻¹ • P.laplacianKron (dW t), dS t⟫_ℝ = 0 := by
    simp only [inner_neg_left, inner_smul_left, starRingEnd_apply, star_trivial]
    rw [P.laplacianKron_symm (dS t) (dW t), real_inner_comm (dS t) (P.laplacianKron (dW t))]
    ring
  calc
    -2 * t * bregmanDiv (aggObj P.f) P.XStar (X t) -
        (t ^ 3)⁻¹ * ⟪P.laplacianKron (W t), W t⟫_ℝ
      = (⟪-((2 * t)⁻¹ • P.laplacianKron (dS t)), dW t⟫_ℝ +
          ⟪(2 * t)⁻¹ • P.laplacianKron (dW t), dS t⟫_ℝ) +
        (-2 * t * bregmanDiv (aggObj P.f) P.XStar (X t) -
          (t ^ 3)⁻¹ * ⟪P.laplacianKron (W t), W t⟫_ℝ) := by rw [hcross, zero_add]
    _ = ⟪(t ^ 2)⁻¹ • ddW t - (t ^ 3)⁻¹ • dW t +
          (gradient (aggObj P.f) (X t) - gradient (aggObj P.f) P.XStar) +
          (t ^ 2)⁻¹ • P.laplacianKron (W t), dW t⟫_ℝ +
        ⟪(t ^ 2)⁻¹ • ddS t - (t ^ 3)⁻¹ • dS t, dS t⟫_ℝ -
        2 * t * bregmanDiv (aggObj P.f) P.XStar (X t) -
        (t ^ 3)⁻¹ * ⟪P.laplacianKron (W t), W t⟫_ℝ := by rw [hW_sub, hS_sub]; ring
    _ = ⟪(t ^ 2)⁻¹ • ddW t - (t ^ 3)⁻¹ • dW t, dW t⟫_ℝ +
        ⟪(t ^ 2)⁻¹ • ddS t - (t ^ 3)⁻¹ • dS t, dS t⟫_ℝ +
        (-2 * t * bregmanDiv (aggObj P.f) P.XStar (X t) +
          ⟪gradient (aggObj P.f) (X t) - gradient (aggObj P.f) P.XStar, dW t⟫_ℝ) +
        (⟪(t ^ 2)⁻¹ • P.laplacianKron (W t), dW t⟫_ℝ -
          (t ^ 3)⁻¹ * ⟪P.laplacianKron (W t), W t⟫_ℝ) := by
      simp only [inner_add_left]; ring

private theorem continuousOn_bregman_integrand {m d : ℕ} [NeZero m]
    (P : DistributedOptProblem m d) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {W dW : ℝ → AgentVec m d} (hW : ∀ t : ℝ, t₀ ≤ t → HasDerivAt W (dW t) t) :
    ContinuousOn
      (fun s : ℝ ↦ 2 * s * bregmanDiv (aggObj P.f) P.XStar ((s ^ 2)⁻¹ • W s + P.XStar))
      (Set.Ici t₀) := by
  have hW_cont : ContinuousOn W (Set.Ici t₀) := fun t ht ↦
    (hW t ht).continuousAt.continuousWithinAt
  have ht2_ne : ∀ s ∈ Set.Ici t₀, s ^ 2 ≠ 0 := fun s hs ↦
    pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ht₀ hs))
  have hX_cont : ContinuousOn (fun s : ℝ ↦ (s ^ 2)⁻¹ • W s + P.XStar) (Set.Ici t₀) :=
    ((ContinuousOn.inv₀ (continuous_pow 2).continuousOn ht2_ne).smul hW_cont).add
      continuousOn_const
  have hlip : LipschitzWith ⟨P.L_f, le_of_lt P.L_f_pos⟩ (gradient (aggObj P.f)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact P.aggObj_smooth x y
  have hgrad_cont : Continuous (gradient (aggObj P.f)) := hlip.continuous
  have hF_cont : Continuous (aggObj P.f) := P.aggObj_differentiable.continuous
  have hbreg_cont : ContinuousOn
      (fun s : ℝ ↦ bregmanDiv (aggObj P.f) P.XStar ((s ^ 2)⁻¹ • W s + P.XStar)) (Set.Ici t₀) := by
    have hfn :
        (fun s : ℝ ↦ bregmanDiv (aggObj P.f) P.XStar ((s ^ 2)⁻¹ • W s + P.XStar)) =
        (fun s : ℝ ↦ aggObj P.f P.XStar - aggObj P.f ((s ^ 2)⁻¹ • W s + P.XStar) -
          ⟪gradient (aggObj P.f) ((s ^ 2)⁻¹ • W s + P.XStar),
            P.XStar - ((s ^ 2)⁻¹ • W s + P.XStar)⟫_ℝ) := by
      ext s; rw [bregmanDiv_def]
    rw [hfn]
    exact (continuousOn_const.sub (hF_cont.comp_continuousOn hX_cont)).sub
      ((hgrad_cont.comp_continuousOn hX_cont).inner (continuousOn_const.sub hX_cont))
  exact (continuous_const.mul continuous_id).continuousOn.mul hbreg_cont

private theorem continuousOn_laplacian_integrand {m d : ℕ} [NeZero m]
    (P : DistributedOptProblem m d) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {W dW : ℝ → AgentVec m d} (hW : ∀ t : ℝ, t₀ ≤ t → HasDerivAt W (dW t) t) :
    ContinuousOn (fun s : ℝ ↦ (s ^ 3)⁻¹ * ⟪P.laplacianKron (W s), W s⟫_ℝ) (Set.Ici t₀) := by
  have hW_cont : ContinuousOn W (Set.Ici t₀) := fun t ht ↦
    (hW t ht).continuousAt.continuousWithinAt
  have ht3_ne : ∀ s ∈ Set.Ici t₀, s ^ 3 ≠ 0 := fun s hs ↦
    pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le ht₀ hs))
  exact (ContinuousOn.inv₀ (continuous_pow 3).continuousOn ht3_ne).mul
    ((P.laplacianKron.continuous.comp_continuousOn hW_cont).inner hW_cont)

private theorem eq_of_continuousOn_Icc_of_hasDerivAt_zero {f : ℝ → ℝ} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hcont : ContinuousOn f (Set.Icc t₀ t))
    (hderiv : ∀ u ∈ interior (Set.Icc t₀ t), HasDerivAt f 0 u) :
    f t = f t₀ := by
  have hmono : MonotoneOn f (Set.Icc t₀ t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc t₀ t) hcont
      (fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [(hderiv u hu).deriv])
  have hanti : MonotoneOn (fun x ↦ -f x) (Set.Icc t₀ t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc t₀ t) hcont.neg
      (fun u hu ↦ (hderiv u hu).neg.differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        have hd : HasDerivAt (fun x ↦ -f x) 0 u := (hderiv u hu).neg.congr_deriv (neg_zero)
        rw [hd.deriv])
  have hle1 : f t₀ ≤ f t := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have hle2 : -f t₀ ≤ -f t := hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  linarith

/-- Lemma 2: along every solution of the dilated flow
`\eqref{eq:WS-ODE}`, the completed energy $E(t)$ (`\eqref{eq:conserved-energy}`) is conserved for
all $t \ge t_0$, i.e., $E(t) = E(t_0) \eqqcolon E_0$, and $0 \le E(t_0)$. -/
theorem conservedEnergy_eq_initial {m d : ℕ} [NeZero m] {P : DistributedOptProblem m d}
    {t₀ : ℝ} {W dW ddW S dS ddS : ℝ → AgentVec m d}
    (hflow : IsDilatedFlow P t₀ W dW ddW S dS ddS) {t : ℝ} (ht : t₀ ≤ t) :
    conservedEnergy P t₀ W dW dS t = conservedEnergy P t₀ W dW dS t₀ ∧
      0 ≤ conservedEnergy P t₀ W dW dS t₀ := by
  set g₁ : ℝ → ℝ :=
    fun s ↦ 2 * s * bregmanDiv (aggObj P.f) P.XStar ((s ^ 2)⁻¹ • W s + P.XStar)
  set g₂ : ℝ → ℝ := fun s ↦ (s ^ 3)⁻¹ * ⟪P.laplacianKron (W s), W s⟫_ℝ
  have hg₁_cont : ContinuousOn g₁ (Set.Ici t₀) :=
    continuousOn_bregman_integrand P hflow.t₀_pos hflow.hasDerivAt_W
  have hg₂_cont : ContinuousOn g₂ (Set.Ici t₀) :=
    continuousOn_laplacian_integrand P hflow.t₀_pos hflow.hasDerivAt_W
  have hsub_t : Set.uIcc t₀ t ⊆ Set.Ici t₀ := by
    rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self
  have hint₁_cont : ContinuousOn (fun u : ℝ ↦ ∫ s in t₀..u, g₁ s) (Set.Icc t₀ t) := by
    rw [← Set.uIcc_of_le ht]
    exact continuousOn_primitive_interval (hg₁_cont.mono hsub_t).integrableOn_uIcc
  have hint₂_cont : ContinuousOn (fun u : ℝ ↦ ∫ s in t₀..u, g₂ s) (Set.Icc t₀ t) := by
    rw [← Set.uIcc_of_le ht]
    exact continuousOn_primitive_interval (hg₂_cont.mono hsub_t).integrableOn_uIcc
  have hV_cont : ContinuousOn (fun u : ℝ ↦ scaledHamiltonian P (W u) (dW u) (dS u) u)
      (Set.Icc t₀ t) := fun u hu ↦ by
    have hu_le : t₀ ≤ u := hu.1
    have hu_pos : 0 < u := lt_of_lt_of_le hflow.t₀_pos hu_le
    exact (scaledHamiltonian_hasDerivAt P (ne_of_gt hu_pos)
      (hflow.hasDerivAt_W u hu_le) (hflow.hasDerivAt_dW u hu_le) (hflow.hasDerivAt_dS u hu_le)
      (hflow.dilated_primal_eq u hu_le) (hflow.dilated_dual_eq u hu_le)).continuousAt
      |>.continuousWithinAt
  have hE_cont : ContinuousOn (conservedEnergy P t₀ W dW dS) (Set.Icc t₀ t) :=
    (hV_cont.add hint₁_cont).add hint₂_cont
  have hE_deriv : ∀ u ∈ interior (Set.Icc t₀ t),
      HasDerivAt (conservedEnergy P t₀ W dW dS) 0 u := by
    intro u hu
    rw [interior_Icc] at hu
    have hu_le : t₀ ≤ u := le_of_lt hu.1
    have hu_pos : 0 < u := lt_of_lt_of_le hflow.t₀_pos hu_le
    have hsub : Set.uIcc t₀ u ⊆ Set.Ici t₀ := by
      rw [Set.uIcc_of_le hu_le]; exact Set.Icc_subset_Ici_self
    have hnhds : Set.Ici t₀ ∈ nhds u := Ici_mem_nhds hu.1
    have hg₁_at : ContinuousAt g₁ u := hg₁_cont.continuousAt hnhds
    have hg₂_at : ContinuousAt g₂ u := hg₂_cont.continuousAt hnhds
    have hg₁_sm : StronglyMeasurableAtFilter g₁ (nhds u) volume :=
      (hg₁_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi u hu.1
    have hg₂_sm : StronglyMeasurableAtFilter g₂ (nhds u) volume :=
      (hg₂_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi u hu.1
    have hd₁ : HasDerivAt (fun x : ℝ ↦ ∫ s in t₀..x, g₁ s) (g₁ u) u :=
      integral_hasDerivAt_right (hg₁_cont.mono hsub).intervalIntegrable hg₁_sm hg₁_at
    have hd₂ : HasDerivAt (fun x : ℝ ↦ ∫ s in t₀..x, g₂ s) (g₂ u) u :=
      integral_hasDerivAt_right (hg₂_cont.mono hsub).intervalIntegrable hg₂_sm hg₂_at
    have hV_deriv := scaledHamiltonian_hasDerivAt P (ne_of_gt hu_pos)
      (hflow.hasDerivAt_W u hu_le) (hflow.hasDerivAt_dW u hu_le) (hflow.hasDerivAt_dS u hu_le)
      (hflow.dilated_primal_eq u hu_le) (hflow.dilated_dual_eq u hu_le)
    refine ((hV_deriv.add hd₁).add hd₂).congr_deriv ?_
    simp only [g₁, g₂]; ring
  have hconst : conservedEnergy P t₀ W dW dS t = conservedEnergy P t₀ W dW dS t₀ :=
    eq_of_continuousOn_Icc_of_hasDerivAt_zero ht hE_cont hE_deriv
  refine ⟨hconst, ?_⟩
  simp only [conservedEnergy, integral_same, add_zero,
    scaledHamiltonian_eq P (W t₀) (dW t₀) (dS t₀) (ne_of_gt hflow.t₀_pos)]
  have h1 : 0 ≤ (‖dW t₀‖ ^ 2 + ‖dS t₀‖ ^ 2) / (2 * t₀ ^ 2) := by positivity
  have h2 : 0 ≤ t₀ ^ 2 *
      bregmanDiv (aggObj P.f) ((t₀ ^ 2)⁻¹ • W t₀ + P.XStar) P.XStar :=
    mul_nonneg (sq_nonneg t₀)
      (bregmanDiv_nonneg_of_convexOn P.aggObj_convex P.aggObj_differentiable _ _)
  have h3 : 0 ≤ ⟪P.laplacianKron (W t₀), W t₀⟫_ℝ / (2 * t₀ ^ 2) :=
    div_nonneg (P.laplacianKron_nonneg (W t₀)) (by positivity)
  linarith

/-! ### Dual Momentum First Integral, Theorem 1, and Corollary 1 -/

/-- Dual momentum first integral $C_S(t) = t^{-1}\dot S(t) - \frac{1}{2}\tilde{\mathcal{L}}W(t)$
(`\eqref{eq:S-first-integral}`). -/
noncomputable def dualFirstIntegral {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (W dS : ℝ → AgentVec m d) (t : ℝ) : AgentVec m d :=
  t⁻¹ • dS t - (1 / 2 : ℝ) • P.laplacianKron (W t)

/-- Conservation of the dual momentum first integral (`\eqref{eq:S-first-integral}`):
$t^{-1}\dot S(t) - \frac{1}{2}\tilde{\mathcal{L}}W(t) = C_S$ for all $t \ge t_0$. -/
theorem dualFirstIntegral_eq_initial {m d : ℕ} [NeZero m] {P : DistributedOptProblem m d}
    {t₀ : ℝ} {W dW ddW S dS ddS : ℝ → AgentVec m d}
    (hflow : IsDilatedFlow P t₀ W dW ddW S dS ddS) {t : ℝ} (ht : t₀ ≤ t) :
    dualFirstIntegral P W dS t = dualFirstIntegral P W dS t₀ := by
  have hderiv : ∀ u : ℝ, t₀ ≤ u → HasDerivAt (dualFirstIntegral P W dS) 0 u := by
    intro u hu_le
    have hu_pos : 0 < u := lt_of_lt_of_le hflow.t₀_pos hu_le
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have h1 := (hasDerivAt_inv hu_ne).smul (hflow.hasDerivAt_dS u hu_le)
    have h2 := (P.laplacianKron.hasFDerivAt.comp_hasDerivAt u
      (hflow.hasDerivAt_W u hu_le)).const_smul (1 / 2 : ℝ)
    refine (h1.sub h2).congr_deriv ?_
    have hode := congr_arg (fun Z : AgentVec m d ↦ u • Z) (hflow.dilated_dual_eq u hu_le)
    simp only [smul_sub, smul_smul, smul_zero] at hode
    have c1 : u * (u ^ 2)⁻¹ = u⁻¹ := by field_simp
    have c2 : u * (u ^ 3)⁻¹ = (u ^ 2)⁻¹ := by field_simp
    have c3 : u * (2 * u)⁻¹ = (1 / 2 : ℝ) := by field_simp
    rw [c1, c2, c3] at hode
    calc
      u⁻¹ • ddS u + -(u ^ 2)⁻¹ • dS u - (1 / 2 : ℝ) • P.laplacianKron (dW u)
        = u⁻¹ • ddS u - (u ^ 2)⁻¹ • dS u - (1 / 2 : ℝ) • P.laplacianKron (dW u) := by module
      _ = 0 := hode
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rfl
  · exact Convex.is_const_of_fderivWithin_eq_zero (convex_Icc t₀ t)
      (fun u hu ↦ (hderiv u hu.1).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc hlt u hu)
          (hderiv u hu.1).differentiableAt, (hderiv u hu.1).hasFDerivAt.fderiv]
        simp)
      (Set.right_mem_Icc.mpr ht) (Set.left_mem_Icc.mpr ht)

private theorem bregmanDiv_intermediate_bound {m d : ℕ} [NeZero m]
    {P : DistributedOptProblem m d} {t₀ : ℝ} {W dW ddW S dS ddS : ℝ → AgentVec m d}
    (hflow : IsDilatedFlow P t₀ W dW ddW S dS ddS) {t : ℝ} (ht : t₀ ≤ t) :
    let E₀ := conservedEnergy P t₀ W dW dS t₀
    bregmanDiv (aggObj P.f) ((t ^ 2)⁻¹ • W t + P.XStar) P.XStar ≤ E₀ / t ^ 2 ∧
      (‖dW t‖ ^ 2 + ‖dS t‖ ^ 2) / (2 * t ^ 2) ≤ E₀ ∧
      ⟪P.laplacianKron (W t), W t⟫_ℝ / (2 * t ^ 2) ≤ E₀ := by
  intro E₀
  have ht_pos : 0 < t := lt_of_lt_of_le hflow.t₀_pos ht
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have hcons := (conservedEnergy_eq_initial hflow ht).1
  have hint₁_nonneg : 0 ≤ ∫ s in t₀..t,
      2 * s * bregmanDiv (aggObj P.f) P.XStar ((s ^ 2)⁻¹ • W s + P.XStar) := by
    refine integral_nonneg ht fun s hs ↦ ?_
    have hs_pos : 0 < s := lt_of_lt_of_le hflow.t₀_pos hs.1
    exact mul_nonneg (by positivity)
      (bregmanDiv_nonneg_of_convexOn P.aggObj_convex P.aggObj_differentiable _ _)
  have hint₂_nonneg : 0 ≤ ∫ s in t₀..t, (s ^ 3)⁻¹ * ⟪P.laplacianKron (W s), W s⟫_ℝ := by
    refine integral_nonneg ht fun s hs ↦ ?_
    have hs_pos : 0 < s := lt_of_lt_of_le hflow.t₀_pos hs.1
    exact mul_nonneg (by positivity) (P.laplacianKron_nonneg (W s))
  have hV_le : scaledHamiltonian P (W t) (dW t) (dS t) t ≤ E₀ := by
    dsimp only [E₀]; rw [← hcons, conservedEnergy]; linarith
  rw [scaledHamiltonian_eq P (W t) (dW t) (dS t) ht_ne] at hV_le
  have hk_nonneg : 0 ≤ (‖dW t‖ ^ 2 + ‖dS t‖ ^ 2) / (2 * t ^ 2) := by positivity
  have hb_nonneg : 0 ≤ t ^ 2 *
      bregmanDiv (aggObj P.f) ((t ^ 2)⁻¹ • W t + P.XStar) P.XStar :=
    mul_nonneg (sq_nonneg t)
      (bregmanDiv_nonneg_of_convexOn P.aggObj_convex P.aggObj_differentiable _ _)
  have hl_nonneg : 0 ≤ ⟪P.laplacianKron (W t), W t⟫_ℝ / (2 * t ^ 2) :=
    div_nonneg (P.laplacianKron_nonneg (W t)) (by positivity)
  refine ⟨?_, by linarith, by linarith⟩
  rw [le_div_iff₀' ht2_pos]; linarith

/-- Theorem 1: along any solution $(X, \Lambda)$ of the primal--dual
accelerated flow (`\eqref{eq:HBDist}`), for every $t \ge t_0$, both the aggregate objective gap
(`\eqref{eq:aggregate-objective-rate}`) and the squared Laplacian consensus error
(`\eqref{eq:squared-consensus-rate}`) decay at rate $\mathcal{O}(t^{-2})$. -/
theorem main_convergence_rates {m d : ℕ} [NeZero m] {P : DistributedOptProblem m d}
    {t₀ : ℝ} {X dX ddX Λ dΛ ddΛ : ℝ → AgentVec m d}
    (hflow : IsPrimalDualFlow P t₀ X dX ddX Λ dΛ ddΛ)
    {ΛStar : AgentVec m d} (hΛStar : P.IsPrimalDualOptimal ΛStar)
    {t : ℝ} (ht : t₀ ≤ t) :
    let W := dilatedCoord P.XStar X
    let dW := dilatedVel P.XStar X dX
    let dS := dilatedVel ΛStar Λ dΛ
    let E₀ := conservedEnergy P t₀ W dW dS t₀
    let C_S := dualFirstIntegral P W dS t₀
    |aggObj P.f (X t) - P.fStar| ≤
        (E₀ + 2 * ‖ΛStar‖ * (Real.sqrt (2 * E₀) + ‖C_S‖)) / t ^ 2 ∧
      ⟪P.laplacianKron (X t), X t⟫_ℝ ≤ 2 * E₀ / t ^ 2 := by
  intro W dW dS E₀ C_S
  have hdil := hflow.isDilatedFlow hΛStar
  have ht_pos : 0 < t := lt_of_lt_of_le hflow.t₀_pos ht
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have ht2_ne : t ^ 2 ≠ 0 := ne_of_gt ht2_pos
  have hW_X : (t ^ 2)⁻¹ • W t + P.XStar = X t := dilatedCoord_inv_smul_add P.XStar X ht_ne
  obtain ⟨hbreg_le, _, hlap_le⟩ := bregmanDiv_intermediate_bound hdil ht
  rw [hW_X] at hbreg_le
  have hdS_sq : ‖t⁻¹ • dS t‖ ^ 2 ≤ 2 * E₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), mul_pow, inv_pow,
      inv_mul_eq_div]
    have h1 : ‖dS t‖ ^ 2 / (2 * t ^ 2) ≤ E₀ := by
      have hk : 0 ≤ ‖dW t‖ ^ 2 / (2 * t ^ 2) := by positivity
      linarith [show (‖dW t‖ ^ 2 + ‖dS t‖ ^ 2) / (2 * t ^ 2) =
        ‖dW t‖ ^ 2 / (2 * t ^ 2) + ‖dS t‖ ^ 2 / (2 * t ^ 2) by ring]
    rw [div_le_iff₀ (by positivity : 0 < 2 * t ^ 2)] at h1
    rw [div_le_iff₀ ht2_pos]; linarith
  have hdS_norm : ‖t⁻¹ • dS t‖ ≤ Real.sqrt (2 * E₀) := by
    calc
      ‖t⁻¹ • dS t‖ = Real.sqrt (‖t⁻¹ • dS t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * E₀) := Real.sqrt_le_sqrt hdS_sq
  have hCS_eq := dualFirstIntegral_eq_initial hdil ht
  have hLW_eq : P.laplacianKron (W t) = (2 : ℝ) • (t⁻¹ • dS t - C_S) := by
    have h1 : (1 / 2 : ℝ) • P.laplacianKron (W t) = t⁻¹ • dS t - C_S := by
      change (1 / 2 : ℝ) • P.laplacianKron (W t) = t⁻¹ • dS t - dualFirstIntegral P W dS t₀
      rw [← hCS_eq, dualFirstIntegral]; abel
    have h2 := congr_arg (fun Z : AgentVec m d ↦ (2 : ℝ) • Z) h1
    change (2 : ℝ) • ((1 / 2 : ℝ) • P.laplacianKron (W t)) = _ at h2
    rwa [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] at h2
  have hLW_norm : ‖P.laplacianKron (W t)‖ ≤ 2 * (Real.sqrt (2 * E₀) + ‖C_S‖) := by
    rw [hLW_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have htri : ‖t⁻¹ • dS t - C_S‖ ≤ ‖t⁻¹ • dS t‖ + ‖C_S‖ := norm_sub_le _ _
    linarith
  have hLX_eq : P.laplacianKron (X t) = (t ^ 2)⁻¹ • P.laplacianKron (W t) := by
    have hLW : P.laplacianKron (W t) = (t ^ 2) • P.laplacianKron (X t) := by
      simp only [W, dilatedCoord_def, map_smul, map_sub, P.laplacianKron_XStar, sub_zero]
    rw [hLW, smul_smul, inv_mul_cancel₀ ht2_ne, one_smul]
  have hLX_norm : ‖P.laplacianKron (X t)‖ ≤ 2 * (Real.sqrt (2 * E₀) + ‖C_S‖) / t ^ 2 := by
    rw [hLX_eq, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hLW_norm (le_of_lt ht2_pos)
  have hgap_id : aggObj P.f (X t) - P.fStar =
      bregmanDiv (aggObj P.f) (X t) P.XStar - ⟪ΛStar, P.laplacianKron (X t)⟫_ℝ := by
    have hgrad_star : gradient (aggObj P.f) P.XStar = -P.laplacianKron ΛStar :=
      eq_neg_of_add_eq_zero_left ((P.isPrimalDualOptimal_iff ΛStar).mp hΛStar).2
    have hinner : ⟪gradient (aggObj P.f) P.XStar, X t - P.XStar⟫_ℝ =
        -⟪ΛStar, P.laplacianKron (X t)⟫_ℝ := by
      rw [hgrad_star, inner_neg_left, P.laplacianKron_symm, map_sub, P.laplacianKron_XStar,
        sub_zero]
    rw [bregmanDiv_def, hinner]
    have hfstar : P.fStar = aggObj P.f P.XStar := by
      change sumObj P.f P.xStar = aggObj P.f P.XStar
      exact (aggObj_constAgent P.f P.xStar).symm
    rw [hfstar]
    ring
  refine ⟨?_, ?_⟩
  · have hbreg_nonneg : 0 ≤ bregmanDiv (aggObj P.f) (X t) P.XStar :=
      bregmanDiv_nonneg_of_convexOn P.aggObj_convex P.aggObj_differentiable _ _
    calc
      |aggObj P.f (X t) - P.fStar|
        = |bregmanDiv (aggObj P.f) (X t) P.XStar - ⟪ΛStar, P.laplacianKron (X t)⟫_ℝ| := by
          rw [hgap_id]
      _ ≤ |bregmanDiv (aggObj P.f) (X t) P.XStar| + |⟪ΛStar, P.laplacianKron (X t)⟫_ℝ| :=
          abs_sub _ _
      _ = bregmanDiv (aggObj P.f) (X t) P.XStar + |⟪ΛStar, P.laplacianKron (X t)⟫_ℝ| := by
          rw [abs_of_nonneg hbreg_nonneg]
      _ ≤ bregmanDiv (aggObj P.f) (X t) P.XStar + ‖ΛStar‖ * ‖P.laplacianKron (X t)‖ := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ E₀ / t ^ 2 + ‖ΛStar‖ * (2 * (Real.sqrt (2 * E₀) + ‖C_S‖) / t ^ 2) := by
          gcongr
      _ = (E₀ + 2 * ‖ΛStar‖ * (Real.sqrt (2 * E₀) + ‖C_S‖)) / t ^ 2 := by ring
  · have hquad_W : ⟪P.laplacianKron (W t), W t⟫_ℝ = t ^ 4 * ⟪P.laplacianKron (X t), X t⟫_ℝ := by
      have hLW : P.laplacianKron (W t) = (t ^ 2) • P.laplacianKron (X t) := by
        simp only [W, dilatedCoord_def, map_smul, map_sub, P.laplacianKron_XStar, sub_zero]
      have hW_vec : W t = (t ^ 2) • (X t - P.XStar) := rfl
      rw [hLW, hW_vec, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        inner_sub_right]
      have horth : ⟪P.laplacianKron (X t), P.XStar⟫_ℝ = 0 := by
        rw [P.laplacianKron_symm, P.laplacianKron_XStar, inner_zero_right]
      rw [horth, sub_zero]; ring
    rw [hquad_W] at hlap_le
    have h1 : (t ^ 2 / 2) * ⟪P.laplacianKron (X t), X t⟫_ℝ ≤ E₀ := by
      convert hlap_le using 1; field_simp
    rw [le_div_iff₀ ht2_pos]; linarith

private theorem cocoercivity_at_xStar {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    (X : AgentVec m d) :
    (1 / (2 * P.L_f)) * ‖gradient (aggObj P.f) X - gradient (aggObj P.f) P.XStar‖ ^ 2 ≤
      bregmanDiv (aggObj P.f) X P.XStar := by
  set gStar := gradient (aggObj P.f) P.XStar
  set φ : AgentVec m d → ℝ := fun Z ↦ aggObj P.f Z - ⟪gStar, Z⟫_ℝ
  set dφ : AgentVec m d → AgentVec m d := fun Z ↦ gradient (aggObj P.f) Z - gStar
  have hdφ : ∀ Z : AgentVec m d, HasGradientAt φ (dφ Z) Z := fun Z ↦ by
    have hl : HasGradientAt (fun W : AgentVec m d ↦ ⟪gStar, W⟫_ℝ) gStar Z := by
      have hfn : (fun W : AgentVec m d ↦ ⟪gStar, W⟫_ℝ) = (fun W ↦ ⟪W, gStar⟫_ℝ) := by
        ext W; exact real_inner_comm W gStar
      rw [hfn]; exact hasGradientAt_inner_const_right gStar Z
    have hf1 := (P.aggObj_differentiable Z).hasGradientAt.hasFDerivAt
    have hf2 := hl.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hf1.sub hf2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      ).congr_fderiv ?_
    simp [dφ, map_sub]
  have hlip : ∀ Y Z : AgentVec m d,
      ‖InnerProductSpace.toDual ℝ (AgentVec m d) (dφ Y) -
        InnerProductSpace.toDual ℝ (AgentVec m d) (dφ Z)‖ ≤ P.L_f * ‖Y - Z‖ := fun Y Z ↦ by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    have hsub : dφ Y - dφ Z = gradient (aggObj P.f) Y - gradient (aggObj P.f) Z := by
      simp only [dφ]; abel
    rw [hsub]; exact P.aggObj_smooth Y Z
  have hconv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun Y _ Z _ a b ha hb hab ↦ ?_⟩
    have hF := P.aggObj_convex.2 (Set.mem_univ Y) (Set.mem_univ Z) ha hb hab
    have hl : ⟪gStar, a • Y + b • Z⟫_ℝ = a * ⟪gStar, Y⟫_ℝ + b * ⟪gStar, Z⟫_ℝ := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    simp only [smul_eq_mul] at hF
    simp only [φ, smul_eq_mul, hl]; linarith
  have hmin : ∀ Z : AgentVec m d, φ P.XStar ≤ φ Z := fun Z ↦ by
    have h1 := (convexOn_iff_gradient_inner_le (fun Y ↦ (hdφ Y).differentiableAt)).mp hconv
      P.XStar Z
    have hgrad0 : gradient φ P.XStar = 0 := by rw [(hdφ P.XStar).gradient]; simp [dφ, gStar]
    rw [hgrad0, inner_zero_left] at h1; linarith
  set Z : AgentVec m d := X - P.L_f⁻¹ • dφ X
  have hup : φ Z ≤ φ X + ⟪dφ X, Z - X⟫_ℝ + (P.L_f / 2) * ‖Z - X‖ ^ 2 := by
    have hbd := bregmanDiv_le_half_mul_norm_sq (g := φ) (L := P.L_f)
      (fun Y ↦ (hdφ Y).differentiableAt)
      (fun Y W ↦ by
        rw [(hdφ Y).gradient, (hdφ W).gradient]
        have h := hlip Y W
        rwa [← map_sub, LinearIsometryEquiv.norm_map] at h) Z X
    rw [bregmanDiv_def, (hdφ X).gradient] at hbd
    linarith
  have hZX : Z - X = -(P.L_f⁻¹ • dφ X) := sub_sub_cancel_left X (P.L_f⁻¹ • dφ X)
  have hL_ne : P.L_f ≠ 0 := ne_of_gt P.L_f_pos
  have hL_nonneg : 0 ≤ P.L_f := le_of_lt P.L_f_pos
  have hinner : ⟪dφ X, Z - X⟫_ℝ = -P.L_f⁻¹ * ‖dφ X‖ ^ 2 := by
    rw [hZX, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hnorm_sq : ‖Z - X‖ ^ 2 = (P.L_f⁻¹) ^ 2 * ‖dφ X‖ ^ 2 := by
    rw [hZX, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_nonneg), mul_pow]
  have hφ_diff : φ X - φ P.XStar = bregmanDiv (aggObj P.f) X P.XStar := by
    simp only [φ, bregmanDiv_def, gStar, inner_sub_right]; ring
  have hbound : φ P.XStar ≤ φ X - (1 / (2 * P.L_f)) * ‖dφ X‖ ^ 2 := by
    calc
      φ P.XStar ≤ φ Z := hmin Z
      _ ≤ φ X + ⟪dφ X, Z - X⟫_ℝ + (P.L_f / 2) * ‖Z - X‖ ^ 2 := hup
      _ = φ X - (1 / (2 * P.L_f)) * ‖dφ X‖ ^ 2 := by
        rw [hinner, hnorm_sq]; field_simp; ring
  have hbound' : (1 / (2 * P.L_f)) * ‖dφ X‖ ^ 2 ≤ φ X - φ P.XStar := by linarith
  simpa [dφ, gStar, hφ_diff] using hbound'

private theorem sumObj_sub_fStar_le_bregman_add_disagreement {m d : ℕ} [NeZero m]
    (P : DistributedOptProblem m d) (X : AgentVec m d) (i : Fin m) :
    sumObj P.f (X i) - P.fStar ≤
      2 * bregmanDiv (aggObj P.f) X P.XStar +
        (m : ℝ) * P.L_f * ‖X - consensusProj X‖ ^ 2 := by
  set Xic := constAgent (X i)
  have hthree := bregmanDiv_three_point (aggObj P.f) Xic X P.XStar
  have hsmooth : bregmanDiv (aggObj P.f) Xic X ≤ (P.L_f / 2) * ‖Xic - X‖ ^ 2 :=
    bregmanDiv_le_half_mul_norm_sq P.aggObj_differentiable P.aggObj_smooth Xic X
  have hcauchy : ⟪gradient (aggObj P.f) X - gradient (aggObj P.f) P.XStar, Xic - X⟫_ℝ ≤
      ‖gradient (aggObj P.f) X - gradient (aggObj P.f) P.XStar‖ * ‖Xic - X‖ :=
    real_inner_le_norm _ _
  have hL_pos : 0 < P.L_f := P.L_f_pos
  have hyoung : ‖gradient (aggObj P.f) X - gradient (aggObj P.f) P.XStar‖ * ‖Xic - X‖ ≤
      (1 / (2 * P.L_f)) * ‖gradient (aggObj P.f) X - gradient (aggObj P.f) P.XStar‖ ^ 2 +
        (P.L_f / 2) * ‖Xic - X‖ ^ 2 := by
    have hsq : 0 ≤ (‖gradient (aggObj P.f) X - gradient (aggObj P.f) P.XStar‖ -
        P.L_f * ‖Xic - X‖) ^ 2 := sq_nonneg _
    have hmul := mul_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * P.L_f)) hsq
    have hid : (2 * P.L_f)⁻¹ * (‖gradient (aggObj P.f) X - gradient (aggObj P.f) P.XStar‖ -
        P.L_f * ‖Xic - X‖) ^ 2 =
        (1 / (2 * P.L_f)) * ‖gradient (aggObj P.f) X - gradient (aggObj P.f) P.XStar‖ ^ 2 +
          (P.L_f / 2) * ‖Xic - X‖ ^ 2 -
          ‖gradient (aggObj P.f) X - gradient (aggObj P.f) P.XStar‖ * ‖Xic - X‖ := by
      field_simp; ring
    linarith
  have hcoerc := cocoercivity_at_xStar P X
  have hcons_norm : P.L_f * ‖Xic - X‖ ^ 2 ≤ (m : ℝ) * P.L_f * ‖X - consensusProj X‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (norm_constAgent_sub_sq_le X i) (le_of_lt hL_pos)
    linarith [show P.L_f * ((m : ℝ) * ‖X - consensusProj X‖ ^ 2) =
      (m : ℝ) * P.L_f * ‖X - consensusProj X‖ ^ 2 by ring]
  rw [← P.bregmanDiv_constAgent_eq (X i)]
  change bregmanDiv (aggObj P.f) Xic P.XStar ≤ _
  linarith

/-- Corollary 1: along any solution
$(X, \Lambda)$ of the primal--dual accelerated flow (`\eqref{eq:HBDist}`), for every $t \ge t_0$
and every agent $i \in \{1, \ldots, m\}$, the agent-wise objective residual
(`\eqref{eq:cor-agentwise-objective-rate}`) and squared consensus disagreement
(`\eqref{eq:cor-disagreement-rate}`) decay at rate $\mathcal{O}(t^{-2})$. -/
theorem agentwise_and_disagreement_rates {m d : ℕ} [NeZero m] {P : DistributedOptProblem m d}
    {t₀ : ℝ} {X dX ddX Λ dΛ ddΛ : ℝ → AgentVec m d}
    (hflow : IsPrimalDualFlow P t₀ X dX ddX Λ dΛ ddΛ)
    {ΛStar : AgentVec m d} (hΛStar : P.IsPrimalDualOptimal ΛStar)
    {t : ℝ} (ht : t₀ ≤ t) (i : Fin m) :
    let W := dilatedCoord P.XStar X
    let dW := dilatedVel P.XStar X dX
    let dS := dilatedVel ΛStar Λ dΛ
    let E₀ := conservedEnergy P t₀ W dW dS t₀
    sumObj P.f (X t i) - P.fStar ≤
        (2 * E₀ / t ^ 2) * (1 + (m : ℝ) * P.L_f / P.graph.algebraicConnectivity) ∧
      ‖X t - consensusProj (X t)‖ ^ 2 ≤
        2 * E₀ / (P.graph.algebraicConnectivity * t ^ 2) := by
  intro W dW dS E₀
  have hdil := hflow.isDilatedFlow hΛStar
  have ht_pos : 0 < t := lt_of_lt_of_le hflow.t₀_pos ht
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have hW_X : (t ^ 2)⁻¹ • W t + P.XStar = X t := dilatedCoord_inv_smul_add P.XStar X ht_ne
  obtain ⟨hbreg_le, _, _⟩ := bregmanDiv_intermediate_bound hdil ht
  rw [hW_X] at hbreg_le
  have hE₀_nonneg : 0 ≤ E₀ := (conservedEnergy_eq_initial hdil ht).2
  have hquad_le := (main_convergence_rates hflow hΛStar ht).2
  have hdis_le : ‖X t - consensusProj (X t)‖ ^ 2 ≤
      2 * E₀ / (P.graph.algebraicConnectivity * t ^ 2) := by
    by_cases hm : 2 ≤ m
    · have hcard : 2 ≤ Fintype.card (Fin m) := by simpa using hm
      have hlam_pos : 0 < P.graph.algebraicConnectivity :=
        P.graph.algebraicConnectivity_pos P.graph_connected hcard
      have hray := P.algebraicConnectivity_mul_norm_sub_consensusProj_sq_le (X t)
      have h1 :
          P.graph.algebraicConnectivity * ‖X t - consensusProj (X t)‖ ^ 2 ≤ 2 * E₀ / t ^ 2 :=
        hray.trans hquad_le
      rw [le_div_iff₀' (mul_pos hlam_pos ht2_pos)]
      rw [le_div_iff₀ ht2_pos] at h1
      linarith [show P.graph.algebraicConnectivity * t ^ 2 * ‖X t - consensusProj (X t)‖ ^ 2 =
        (P.graph.algebraicConnectivity * ‖X t - consensusProj (X t)‖ ^ 2) * t ^ 2 by ring]
    · have hm1 : m = 1 := by
        have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
        omega
      subst hm1
      have hzero : X t - consensusProj (X t) = 0 := by
        ext j r; have hj : j = 0 := Subsingleton.elim j 0; subst hj
        simp [consensusProj_apply, agentAvg_def]
      rw [hzero, norm_zero, zero_pow two_ne_zero]
      exact div_nonneg (by positivity)
        (mul_nonneg P.graph.algebraicConnectivity_nonneg (sq_nonneg t))
  refine ⟨?_, hdis_le⟩
  have hagent := sumObj_sub_fStar_le_bregman_add_disagreement P (X t) i
  have hmL_nonneg : 0 ≤ (m : ℝ) * P.L_f := by positivity [le_of_lt P.L_f_pos]
  have hterm2 : (m : ℝ) * P.L_f * ‖X t - consensusProj (X t)‖ ^ 2 ≤
      (2 * E₀ / t ^ 2) * ((m : ℝ) * P.L_f / P.graph.algebraicConnectivity) := by
    calc
      (m : ℝ) * P.L_f * ‖X t - consensusProj (X t)‖ ^ 2
        ≤ (m : ℝ) * P.L_f * (2 * E₀ / (P.graph.algebraicConnectivity * t ^ 2)) :=
          mul_le_mul_of_nonneg_left hdis_le hmL_nonneg
      _ = (2 * E₀ / t ^ 2) * ((m : ℝ) * P.L_f / P.graph.algebraicConnectivity) := by ring
  calc
    sumObj P.f (X t i) - P.fStar
      ≤ 2 * bregmanDiv (aggObj P.f) (X t) P.XStar +
          (m : ℝ) * P.L_f * ‖X t - consensusProj (X t)‖ ^ 2 := hagent
    _ ≤ 2 * (E₀ / t ^ 2) +
          (2 * E₀ / t ^ 2) * ((m : ℝ) * P.L_f / P.graph.algebraicConnectivity) := by
        gcongr
    _ = (2 * E₀ / t ^ 2) * (1 + (m : ℝ) * P.L_f / P.graph.algebraicConnectivity) := by ring

/-! ### Non-Vacuity Stationary Equilibrium Witness -/

/-- Stationary equilibrium solution $(X(t), \Lambda(t)) \equiv (X_\star, \Lambda_\star)$ of the
primal--dual accelerated flow (`\eqref{eq:HBDist}`). -/
theorem IsPrimalDualFlow.stationary {m d : ℕ} [NeZero m] (P : DistributedOptProblem m d)
    {ΛStar : AgentVec m d} (hΛStar : P.IsPrimalDualOptimal ΛStar)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    IsPrimalDualFlow P t₀ (fun _ ↦ P.XStar) 0 0 (fun _ ↦ ΛStar) 0 0 where
  t₀_pos := ht₀
  hasDerivAt_X t _ := hasDerivAt_const t P.XStar
  hasDerivAt_dX t _ := hasDerivAt_const t 0
  continuousOn_ddX := continuousOn_const
  hasDerivAt_Λ t _ := hasDerivAt_const t ΛStar
  hasDerivAt_dΛ t _ := hasDerivAt_const t 0
  continuousOn_ddΛ := continuousOn_const
  primal_eq t _ := by
    simp only [Pi.zero_apply, smul_zero, add_zero, map_zero, zero_add]
    rw [P.laplacianKron_XStar, add_zero]
    exact ((P.isPrimalDualOptimal_iff ΛStar).mp hΛStar).2
  dual_eq t _ := by
    simp only [Pi.zero_apply, smul_zero, add_zero, map_zero]
    rw [P.laplacianKron_XStar, sub_zero, sub_self]

/-- Non-vacuity witness: there exists a 2-agent 1-dimensional smooth convex distributed
optimization problem with positive algebraic connectivity admitting a primal--dual accelerated
flow trajectory on $[1, \infty)$. -/
theorem exists_isPrimalDualFlow_witness :
    ∃ (P : DistributedOptProblem 2 1) (X dX ddX Λ dΛ ddΛ : ℝ → AgentVec 2 1),
      0 < P.graph.algebraicConnectivity ∧ IsPrimalDualFlow P 1 X dX ddX Λ dΛ ddΛ := by
  let quad : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hquad_grad : ∀ x : EuclideanSpace ℝ (Fin 1), HasGradientAt quad x x := fun x ↦ by
    have hg := hasGradientAt_const_mul (hasGradientAt_norm_sq x) (1 / 2 : ℝ)
    convert hg using 1
    rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  have hquad_cd : ContDiff ℝ 1 quad := by
    have hfn : quad = fun x ↦ (1 / 2 : ℝ) • ⟪x, x⟫_ℝ := by
      ext x; rw [real_inner_self_eq_norm_sq, smul_eq_mul]
    rw [hfn]
    exact (contDiff_id.inner ℝ contDiff_id).const_smul (1 / 2 : ℝ)
  have hquad_conv : ConvexOn ℝ Set.univ quad := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc
        ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hquad_ineq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 + (1 - a - b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) := by ring
      have h1ab : 1 - a - b = 0 := by linarith
      rw [h1ab, zero_mul, add_zero] at hid
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
    simp only [quad, smul_eq_mul]; nlinarith
  let P : DistributedOptProblem 2 1 :=
    { graph := SimpleGraph.WeightedGraph.weightedK2 1 zero_lt_one
      graph_connected := SimpleGraph.WeightedGraph.connected_weightedK2 1 zero_lt_one
      f := fun _ ↦ quad
      f_contDiff := fun _ ↦ hquad_cd
      f_convex := fun _ ↦ hquad_conv
      xStar := 0
      isMinOn_sumObj := fun x _ ↦ by
        change ∑ _ : Fin 2, quad 0 ≤ ∑ _ : Fin 2, quad x
        simp only [quad, norm_zero, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero]
        exact Finset.sum_nonneg fun _ _ ↦ by positivity
      L_f := 1
      L_f_pos := zero_lt_one
      aggObj_smooth := fun X Y ↦ by
        have hgrad : ∀ Z : AgentVec 2 1, gradient (aggObj (fun _ : Fin 2 ↦ quad)) Z = Z := by
          intro Z; ext i r
          have hg := (hquad_grad (Z i)).gradient
          rw [gradient_aggObj_apply (fun _ ↦ hquad_cd.differentiable one_ne_zero)]
          exact congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v r) hg
        rw [hgrad X, hgrad Y, one_mul] }
  have hlam : 0 < P.graph.algebraicConnectivity := by
    change 0 < (SimpleGraph.WeightedGraph.weightedK2 1 zero_lt_one).algebraicConnectivity
    rw [SimpleGraph.WeightedGraph.algebraicConnectivity_weightedK2 zero_lt_one]
    norm_num
  have hgrad0 : gradient (aggObj P.f) P.XStar = 0 := by
    ext i r
    rw [gradient_aggObj_apply (fun _ ↦ hquad_cd.differentiable one_ne_zero)]
    have hxi : P.XStar i = 0 := rfl
    have hg0 : gradient quad 0 = 0 := (hquad_grad 0).gradient
    change (gradient (P.f i) (P.XStar i)) r = (0 : AgentVec 2 1) i r
    have hfi : P.f i = quad := rfl
    rw [hxi, hfi, hg0]
    rfl
  have hΛ0 : P.IsPrimalDualOptimal 0 :=
    (P.isPrimalDualOptimal_iff 0).mpr ⟨P.laplacianKron_XStar, by rw [hgrad0, map_zero, add_zero]⟩
  exact ⟨P, fun _ ↦ P.XStar, 0, 0, fun _ ↦ 0, 0, 0, hlam,
    IsPrimalDualFlow.stationary P hΛ0 zero_lt_one⟩

end

end Papers.arxiv_2409_19279

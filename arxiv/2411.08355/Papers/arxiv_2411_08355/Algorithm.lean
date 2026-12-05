module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Debankur Mukherjee, Adam
   Wierman, "Optimal Decentralized Smoothed Online Convex Optimization", arXiv:2411.08355 (v1),
   https://arxiv.org/abs/2411.08355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SignlessBlockIncidence
public import PaperLib.Optimization.FirstOrder.BlockAlternating
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2411_08355.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# ACORD Algorithm, Decoupled Objective, Spectral Parameters, and Network Crawl

This module formalizes the coupled ROBD surrogate objective `coupledF`, the edge-decoupled ACORD
objective `decoupledF` and local agent subproblem `localAgentObj`, the online sequence predicates
`IsDecoupledRobdSeq` and `IsAcordSeq`, the strong-convexity curvature parameters `acordSigma` and
`acordMaxDegSigma`, the inner-loop iteration budgets `acordKtSteps` and `acordKtUnboundedSteps`,
the `D`-step decentralized consensus routine `networkCrawlVec` (Sub-routine 1), and a concrete
non-vacuity witness on `K₂` from:

* Neelkamal Bhuyan, Debankur Mukherjee, and Adam Wierman, *Optimal Decentralized Smoothed Online
  Convex Optimization*, arXiv:2411.08355v1.

## Main declarations

* **Objectives**: `coupledF`, `localAgentObj`, `decoupledF`, `decoupledF_eq_sum_edges`,
  `decoupledF_eq_sum_edges_of_orientation`, `decoupledF_zero`.
* **Online algorithm predicates**: `IsDecoupledRobdSeq`, `IsAcordRoundIteratesFrom`,
  `IsAcordRoundIterates`, `IsAcordSeqFrom`, `IsAcordSeq`.
* **Curvature parameters and iteration counts**: `acordSigma`, `acordMaxDegSigma`, `acordKappa`,
  `acordKt`, `acordKtSteps`, `acordKtUnbounded`, `acordKtUnboundedSteps`.
* **Decentralized Network Crawl (Sub-routine 1)**: `networkCrawlVisited`, `networkCrawlVec`,
  `sum_networkCrawlVec_eq_decoupledF_zero`.
* **Non-vacuity witness**: `acord_k2_witness`.

## Source correspondence

From `main.tex` (`arXiv:2411.08355v1`):

* Algorithm `\ref{alg:ACORD}` and Section `\ref{subsec:acord}` (`\eqref{eqn:Kt_value}`):
  `localAgentObj`, `IsAcordRoundIterates`, `IsAcordSeq`, `acordKt`, `acordKtSteps`.
* Section `\ref{sec: main_results}` (`\eqref{eqn: K_t_value_unbounded}`, Sub-routine
  `\ref{alg:consensus}`): `acordKtUnbounded`, `acordKtUnboundedSteps`, `networkCrawlVisited`,
  `networkCrawlVec`, `sum_networkCrawlVec_eq_decoupledF_zero`.
* Appendix `\ref{appendix_sec: decoup_robd}` (Theorem `\ref{main_thm: decoup_robd}`): `coupledF`,
  `IsDecoupledRobdSeq`.
* Appendix `\ref{appendix_sec: analytical_contribs}` (`\eqref{eqn: decentralized_robd_obj}`):
  `decoupledF`, `acordSigma`, `acordMaxDegSigma`.
* Appendix `\ref{appendix_sec: graph_dependence}` (`\eqref{eqn15}`, `\eqref{eqn16}`): `acordKappa`.

## Formalization Notes

* In `\eqref{eqn: K_t_value_unbounded}` (`main.tex:272`), the factor `max_i (μ_i + λ_1^i)` is
  omitted in the numerator (it is present in `\eqref{eqn:Kt_value}` at `main.tex:206` and in
  Sub-routine 1 at `main.tex:288`), while Sub-routine 1 (`main.tex:288`) writes `32` in place of
  `128`; `acordKtUnbounded` uses the consistent numerator `T^4 * 128 * β * l * F_0 * max_i(...)`
  required by the proof of Theorem `\ref{main_thm:CR}`, and `acordKtSteps` /
  `acordKtUnboundedSteps` take `1 + ⌈...⌉₊` so that `K_t - 1` inner steps meet the target accuracy.
-/

public section

noncomputable section

open Filter Module Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2411_08355

/-! ### 1. Coupled ROBD and Decoupled ACORD Round Objectives -/

section RoundObjectives

variable {N d r : ℕ} {E : Type*} [Fintype E]

/-- Coupled per-round ROBD surrogate objective `F_t(x)`. -/
def coupledF (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ) (β : ℝ)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin N, (f i (x i) + (lam i / 2) * ‖x i - xPrev i‖ ^ 2)) +
    roundDissimCost A src tgt β x

/-- Definitional unfolding of `coupledF`. -/
theorem coupledF_def (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ) (β : ℝ)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev x : Fin N → EuclideanSpace ℝ (Fin d)) :
    coupledF f lam β A src tgt xPrev x =
      (∑ i : Fin N, (f i (x i) + (lam i / 2) * ‖x i - xPrev i‖ ^ 2)) +
        roundDissimCost A src tgt β x := by rfl

/-- Decomposition of `coupledF` into `roundHittingPlusDissim` plus `λ`-weighted switching. -/
theorem coupledF_eq_roundHittingPlusDissim_add (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin N → ℝ) (β : ℝ) (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev x : Fin N → EuclideanSpace ℝ (Fin d)) :
    coupledF f lam β A src tgt xPrev x =
      roundHittingPlusDissim f A src tgt β x + ∑ i : Fin N, (lam i / 2) * ‖x i - xPrev i‖ ^ 2 := by
  simp only [coupledF_def, roundHittingPlusDissim_def, Finset.sum_add_distrib]; ring

/-- Agent `i`'s decoupled local subproblem objective in ACORD given auxiliary variables `z`. -/
def localAgentObj (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ) (β : ℝ)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (z : E → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f i x + (lam i / 2) * ‖x - xPrev i‖ ^ 2 +
    β * ∑ e ∈ Finset.univ.filter (fun e ↦ i = src e ∨ i = tgt e),
      ‖(A e).toEuclideanLin x - (A e).toEuclideanLin (z e)‖ ^ 2

/-- Definitional unfolding of `localAgentObj`. -/
theorem localAgentObj_def (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ) (β : ℝ)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (z : E → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    localAgentObj f lam β A src tgt xPrev z i x =
      f i x + (lam i / 2) * ‖x - xPrev i‖ ^ 2 +
        β * ∑ e ∈ Finset.univ.filter (fun e ↦ i = src e ∨ i = tgt e),
          ‖(A e).toEuclideanLin x - (A e).toEuclideanLin (z e)‖ ^ 2 := by rfl

/-- Decoupled ACORD joint objective `𝔽_t(x, z)` on `WithLp 2 (AgentSpace N d × EdgeSpace E d)`. -/
def decoupledF (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ) (β : ℝ)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d))
    (w : WithLp 2 (AgentSpace N d × EdgeSpace E d)) : ℝ :=
  ∑ i : Fin N, localAgentObj f lam β A src tgt xPrev (fun e ↦ w.snd e) i (w.fst i)

/-- Definitional unfolding of `decoupledF`. -/
theorem decoupledF_def (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ) (β : ℝ)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (w : WithLp 2 (AgentSpace N d × EdgeSpace E d)) :
    decoupledF f lam β A src tgt xPrev w =
      ∑ i : Fin N, localAgentObj f lam β A src tgt xPrev (fun e ↦ w.snd e) i (w.fst i) := by rfl

/-- Evaluation of `decoupledF` on `WithLp.toLp 2 (x, z)`. -/
@[simp, grind =]
theorem decoupledF_toLp (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ) (β : ℝ)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (x : AgentSpace N d) (z : EdgeSpace E d) :
    decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z)) =
      ∑ i : Fin N, localAgentObj f lam β A src tgt xPrev (fun e ↦ z e) i (x i) := by rfl

/-- Rewriting `decoupledF` as a sum over edges whenever every edge has distinct endpoints. -/
theorem decoupledF_eq_sum_edges (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ)
    (β : ℝ) (A : E → Matrix (Fin r) (Fin d) ℝ) {src tgt : E → Fin N} (hne : ∀ e, src e ≠ tgt e)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (w : WithLp 2 (AgentSpace N d × EdgeSpace E d)) :
    decoupledF f lam β A src tgt xPrev w =
      (∑ i : Fin N, (f i (w.fst i) + (lam i / 2) * ‖w.fst i - xPrev i‖ ^ 2)) +
        β * ∑ e : E,
          (‖(A e).toEuclideanLin (w.fst (src e)) - (A e).toEuclideanLin (w.snd e)‖ ^ 2 +
            ‖(A e).toEuclideanLin (w.fst (tgt e)) - (A e).toEuclideanLin (w.snd e)‖ ^ 2) := by
  rw [decoupledF_def]
  simp_rw [localAgentObj_def]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  apply congrArg (_ + ·)
  apply congrArg (β * ·)
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hsplit : ∀ i : Fin N,
      (if i = src e ∨ i = tgt e then
        ‖(A e).toEuclideanLin (w.fst i) - (A e).toEuclideanLin (w.snd e)‖ ^ 2 else 0) =
        (if i = src e then
          ‖(A e).toEuclideanLin (w.fst i) - (A e).toEuclideanLin (w.snd e)‖ ^ 2 else 0) +
        (if i = tgt e then
          ‖(A e).toEuclideanLin (w.fst i) - (A e).toEuclideanLin (w.snd e)‖ ^ 2 else 0) :=
    fun i ↦ by
      by_cases hs : i = src e
      · subst hs; simp [hne e]
      · by_cases ht : i = tgt e
        · subst ht; simp [(hne e).symm]
        · simp [hs, ht]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Orientation-indexed form of `decoupledF_eq_sum_edges`. -/
theorem decoupledF_eq_sum_edges_of_orientation {G : SimpleGraph (Fin N)} {src tgt : E → Fin N}
    (horient : G.IsGraphOrientation src tgt)
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ) (β : ℝ)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (xPrev : Fin N → EuclideanSpace ℝ (Fin d))
    (w : WithLp 2 (AgentSpace N d × EdgeSpace E d)) :
    decoupledF f lam β A src tgt xPrev w =
      (∑ i : Fin N, (f i (w.fst i) + (lam i / 2) * ‖w.fst i - xPrev i‖ ^ 2)) +
        β * ∑ e : E,
          (‖(A e).toEuclideanLin (w.fst (src e)) - (A e).toEuclideanLin (w.snd e)‖ ^ 2 +
            ‖(A e).toEuclideanLin (w.fst (tgt e)) - (A e).toEuclideanLin (w.snd e)‖ ^ 2) :=
  decoupledF_eq_sum_edges f lam β A horient.src_ne_tgt xPrev w

/-- Evaluation of `decoupledF` at the zero initial state `(0, 0)`. -/
@[simp]
theorem decoupledF_zero (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ) (β : ℝ)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) :
    decoupledF f lam β A src tgt xPrev 0 = ∑ i : Fin N, (f i 0 + (lam i / 2) * ‖xPrev i‖ ^ 2) := by
  simp only [decoupledF_def, localAgentObj_def, WithLp.zero_fst, WithLp.zero_snd,
    PiLp.zero_apply, zero_sub, norm_neg, map_zero, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, add_zero]

/-- Per-round ACORD alternating minimization iterates initialized at `(xInit, zInit)`. -/
def IsAcordRoundIteratesFrom (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (μ : Fin N → ℝ) (β : ℝ)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (xInit : AgentSpace N d) (zInit : EdgeSpace E d)
    (xSeq : ℕ → AgentSpace N d) (zSeq : ℕ → EdgeSpace E d) : Prop :=
  xSeq 0 = xInit ∧ zSeq 0 = zInit ∧
    Optimization.IsBlockAltMinSeq
      (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev) xSeq zSeq

/-- Definitional unfolding of `IsAcordRoundIteratesFrom`. -/
theorem isAcordRoundIteratesFrom_def (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (μ : Fin N → ℝ)
    (β : ℝ) (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (xInit : AgentSpace N d) (zInit : EdgeSpace E d)
    (xSeq : ℕ → AgentSpace N d) (zSeq : ℕ → EdgeSpace E d) :
    IsAcordRoundIteratesFrom f μ β A src tgt xPrev xInit zInit xSeq zSeq =
      (xSeq 0 = xInit ∧ zSeq 0 = zInit ∧
        Optimization.IsBlockAltMinSeq
          (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev) xSeq zSeq) := by rfl

/-- Characterization of `IsAcordRoundIteratesFrom`. -/
@[simp, grind =]
theorem isAcordRoundIteratesFrom_iff {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ}
    {β : ℝ} {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N}
    {xPrev : Fin N → EuclideanSpace ℝ (Fin d)} {xInit : AgentSpace N d} {zInit : EdgeSpace E d}
    {xSeq : ℕ → AgentSpace N d} {zSeq : ℕ → EdgeSpace E d} :
    IsAcordRoundIteratesFrom f μ β A src tgt xPrev xInit zInit xSeq zSeq ↔
      xSeq 0 = xInit ∧ zSeq 0 = zInit ∧
        Optimization.IsBlockAltMinSeq
          (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev) xSeq zSeq := by rfl

/-- Per-round ACORD alternating minimization iterates initialized at `(0, 0)`. -/
def IsAcordRoundIterates (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (μ : Fin N → ℝ) (β : ℝ)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d))
    (xSeq : ℕ → AgentSpace N d) (zSeq : ℕ → EdgeSpace E d) : Prop :=
  IsAcordRoundIteratesFrom f μ β A src tgt xPrev 0 0 xSeq zSeq

/-- Definitional unfolding of `IsAcordRoundIterates`. -/
theorem isAcordRoundIterates_def (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (μ : Fin N → ℝ)
    (β : ℝ) (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d))
    (xSeq : ℕ → AgentSpace N d) (zSeq : ℕ → EdgeSpace E d) :
    IsAcordRoundIterates f μ β A src tgt xPrev xSeq zSeq =
      (xSeq 0 = 0 ∧ zSeq 0 = 0 ∧
        Optimization.IsBlockAltMinSeq
          (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev) xSeq zSeq) := by rfl

/-- Characterization of `IsAcordRoundIterates`. -/
@[simp, grind =]
theorem isAcordRoundIterates_iff {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ}
    {β : ℝ} {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N}
    {xPrev : Fin N → EuclideanSpace ℝ (Fin d)}
    {xSeq : ℕ → AgentSpace N d} {zSeq : ℕ → EdgeSpace E d} :
    IsAcordRoundIterates f μ β A src tgt xPrev xSeq zSeq ↔
      xSeq 0 = 0 ∧ zSeq 0 = 0 ∧
        Optimization.IsBlockAltMinSeq
          (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev) xSeq zSeq := by rfl

end RoundObjectives

/-! ### 2. Online Trajectory Predicates for Decoupled ROBD and ACORD -/

section Sequences

variable {T N d : ℕ} {r : Fin T → ℕ} {E : Fin T → Type*} [∀ t, Fintype (E t)]

/-- Online sequence predicate for decoupled ROBD (exact per-round minimization of `coupledF`). -/
def IsDecoupledRobdSeq (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (μ : Fin N → ℝ) (β : ℝ)
    (A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ)
    (src tgt : ∀ t : Fin T, E t → Fin N) (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t : Fin T,
    IsMinOn
      (coupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t) (prevAction x x0 t))
      Set.univ (x t)

/-- Definitional unfolding of `IsDecoupledRobdSeq`. -/
theorem isDecoupledRobdSeq_def (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (μ : Fin N → ℝ)
    (β : ℝ) (A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ)
    (src tgt : ∀ t : Fin T, E t → Fin N) (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsDecoupledRobdSeq f μ β A src tgt x0 x =
      (∀ t : Fin T, IsMinOn (coupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t)
        (prevAction x x0 t)) Set.univ (x t)) := by rfl

/-- Characterization of `IsDecoupledRobdSeq`. -/
@[simp, grind =]
theorem isDecoupledRobdSeq_iff {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ}
    {β : ℝ} {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
    {src tgt : ∀ t : Fin T, E t → Fin N} {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)} :
    IsDecoupledRobdSeq f μ β A src tgt x0 x ↔
      ∀ t : Fin T, IsMinOn (coupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t)
        (prevAction x x0 t)) Set.univ (x t) := by rfl

/-- Per-round optimality property extracted from `IsDecoupledRobdSeq`. -/
theorem IsDecoupledRobdSeq.isMinOn {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Fin N → ℝ} {β : ℝ} {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
    {src tgt : ∀ t : Fin T, E t → Fin N} {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hseq : IsDecoupledRobdSeq f μ β A src tgt x0 x) (t : Fin T) :
    IsMinOn
      (coupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t) (prevAction x x0 t))
      Set.univ (x t) := hseq t

/-- Online ACORD sequence with round-dependent iteration count `K t` and initialization
`(xInit t, zInit t)`. -/
def IsAcordSeqFrom (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (μ : Fin N → ℝ) (β : ℝ)
    (A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ)
    (src tgt : ∀ t : Fin T, E t → Fin N) (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (xInit : Fin T → AgentSpace N d) (zInit : ∀ t : Fin T, EdgeSpace (E t) d)
    (K : Fin T → ℕ) (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t : Fin T, ∃ (xSeq : ℕ → AgentSpace N d) (zSeq : ℕ → EdgeSpace (E t) d),
    IsAcordRoundIteratesFrom (f t) μ β (A t) (src t) (tgt t) (prevAction x x0 t)
      (xInit t) (zInit t) xSeq zSeq ∧ x t = fun i ↦ xSeq (K t) i

/-- Definitional unfolding of `IsAcordSeqFrom`. -/
theorem isAcordSeqFrom_def (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (μ : Fin N → ℝ)
    (β : ℝ) (A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ)
    (src tgt : ∀ t : Fin T, E t → Fin N) (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (xInit : Fin T → AgentSpace N d) (zInit : ∀ t : Fin T, EdgeSpace (E t) d)
    (K : Fin T → ℕ) (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsAcordSeqFrom f μ β A src tgt x0 xInit zInit K x =
      (∀ t : Fin T, ∃ (xSeq : ℕ → AgentSpace N d) (zSeq : ℕ → EdgeSpace (E t) d),
        IsAcordRoundIteratesFrom (f t) μ β (A t) (src t) (tgt t) (prevAction x x0 t)
          (xInit t) (zInit t) xSeq zSeq ∧ x t = fun i ↦ xSeq (K t) i) := by rfl

/-- Characterization of `IsAcordSeqFrom`. -/
@[simp, grind =]
theorem isAcordSeqFrom_iff {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ}
    {β : ℝ} {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
    {src tgt : ∀ t : Fin T, E t → Fin N} {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {xInit : Fin T → AgentSpace N d} {zInit : ∀ t : Fin T, EdgeSpace (E t) d}
    {K : Fin T → ℕ} {x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)} :
    IsAcordSeqFrom f μ β A src tgt x0 xInit zInit K x ↔
      ∀ t : Fin T, ∃ (xSeq : ℕ → AgentSpace N d) (zSeq : ℕ → EdgeSpace (E t) d),
        IsAcordRoundIteratesFrom (f t) μ β (A t) (src t) (tgt t) (prevAction x x0 t)
          (xInit t) (zInit t) xSeq zSeq ∧ x t = fun i ↦ xSeq (K t) i := by rfl

/-- Online ACORD sequence initialized at `(0, 0)` each round with iteration count `K t`. -/
def IsAcordSeq (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (μ : Fin N → ℝ) (β : ℝ)
    (A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ)
    (src tgt : ∀ t : Fin T, E t → Fin N) (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (K : Fin T → ℕ) (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsAcordSeqFrom f μ β A src tgt x0 (fun _ ↦ 0) (fun _ ↦ 0) K x

/-- Definitional unfolding of `IsAcordSeq`. -/
theorem isAcordSeq_def (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (μ : Fin N → ℝ) (β : ℝ)
    (A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ)
    (src tgt : ∀ t : Fin T, E t → Fin N) (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (K : Fin T → ℕ) (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsAcordSeq f μ β A src tgt x0 K x =
      (∀ t : Fin T, ∃ (xSeq : ℕ → AgentSpace N d) (zSeq : ℕ → EdgeSpace (E t) d),
        IsAcordRoundIterates (f t) μ β (A t) (src t) (tgt t) (prevAction x x0 t)
          xSeq zSeq ∧ x t = fun i ↦ xSeq (K t) i) := by rfl

/-- Characterization of `IsAcordSeq`. -/
@[simp, grind =]
theorem isAcordSeq_iff {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ}
    {β : ℝ} {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
    {src tgt : ∀ t : Fin T, E t → Fin N} {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {K : Fin T → ℕ} {x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)} :
    IsAcordSeq f μ β A src tgt x0 K x ↔
      ∀ t : Fin T, ∃ (xSeq : ℕ → AgentSpace N d) (zSeq : ℕ → EdgeSpace (E t) d),
        IsAcordRoundIterates (f t) μ β (A t) (src t) (tgt t) (prevAction x x0 t)
          xSeq zSeq ∧ x t = fun i ↦ xSeq (K t) i := by rfl

end Sequences

/-! ### 3. Spectral Strong-Convexity Parameters and Iteration Budgets -/

section AcordParameters

/-- Signless-Laplacian spectral curvature formula `σ_t`. -/
def acordSigma {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (μ : Fin N → ℝ) (β m : ℝ) : ℝ :=
  Real.diagQuadMinEig
    (Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ μ i + robdLambda (μ i) + 2 * β * m * (G.degree i : ℝ)))
    (-2 * β * m) (4 * β * m) G.signlessLapSpectralRadius

/-- Definitional unfolding of `acordSigma`. -/
theorem acordSigma_def {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (μ : Fin N → ℝ) (β m : ℝ) :
    acordSigma G μ β m =
      Real.diagQuadMinEig
        (Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ μ i + robdLambda (μ i) + 2 * β * m * (G.degree i : ℝ)))
        (-2 * β * m) (4 * β * m) G.signlessLapSpectralRadius := by rfl

/-- Upper bound `acordSigma G μ β m ≤ 4 * β * m`. -/
theorem acordSigma_le_four_mul {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (μ : Fin N → ℝ) (β m : ℝ) : acordSigma G μ β m ≤ 4 * β * m :=
  Real.diagQuadMinEig_le_right G.signlessLapSpectralRadius_nonneg

/-- Upper bound `acordSigma G μ β m ≤ inf_i (μ_i + robdLambda (μ_i) + 2 * β * m * deg(i))`. -/
theorem acordSigma_le_left {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (μ : Fin N → ℝ) (β m : ℝ) :
    acordSigma G μ β m ≤
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ μ i + robdLambda (μ i) + 2 * β * m * (G.degree i : ℝ)) :=
  Real.diagQuadMinEig_le_left G.signlessLapSpectralRadius_nonneg

/-- Evaluation of `acordSigma` on the edgeless graph `⊥`. -/
theorem acordSigma_bot {N : ℕ} [NeZero N] (μ : Fin N → ℝ) (β m : ℝ)
    [DecidableRel (⊥ : SimpleGraph (Fin N)).Adj] :
    acordSigma (⊥ : SimpleGraph (Fin N)) μ β m =
      min (minMuPlusRobdLambda μ) (4 * β * m) := by
  simp [acordSigma_def, minMuPlusRobdLambda_def, SimpleGraph.signlessLapSpectralRadius_bot,
    Real.diagQuadMinEig_zero_right]

/-- Simplification of `acordSigma` on a `D`-regular graph. -/
theorem acordSigma_eq_of_isRegularOfDegree {N D : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hd : G.IsRegularOfDegree D) (μ : Fin N → ℝ) (β m : ℝ) :
    acordSigma G μ β m =
      Real.diagQuadMinEig
        (minMuPlusRobdLambda μ + 2 * β * m * (D : ℝ))
        (-2 * β * m) (4 * β * m) (2 * (D : ℝ)) := by
  rw [acordSigma_def, minMuPlusRobdLambda_def, hd.signlessLapSpectralRadius_eq]
  have hfun : (fun i ↦ μ i + robdLambda (μ i) + 2 * β * m * (G.degree i : ℝ)) =
      fun i ↦ (μ i + robdLambda (μ i)) + 2 * β * m * (D : ℝ) := by ext i; rw [hd.degree_eq i]
  rw [hfun]
  congr 1
  refine le_antisymm ?_ ((Finset.le_inf'_iff Finset.univ_nonempty _).2 fun i _ ↦
    add_le_add_left (Finset.inf'_le (fun i ↦ μ i + robdLambda (μ i)) (Finset.mem_univ i)) _)
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ μ i + robdLambda (μ i))
  calc
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ i + robdLambda (μ i) + 2 * β * m * D)
        ≤ μ i₀ + robdLambda (μ i₀) + 2 * β * m * D :=
          Finset.inf'_le (fun i ↦ μ i + robdLambda (μ i) + 2 * β * m * D) (Finset.mem_univ i₀)
    _ = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ i + robdLambda (μ i)) +
          2 * β * m * D := by rw [← hi₀]

/-- Strict positivity of `acordSigma` when `β * m * q(G)` lies below the minimum vertex diagonal
curvature. -/
theorem acordSigma_pos_of_lt {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {μ : Fin N → ℝ} {β m : ℝ} (hμ : ∀ i, 0 < μ i) (hβ : 0 < β) (hm : 0 < m)
    (hlt : β * m * G.signlessLapSpectralRadius <
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ μ i + robdLambda (μ i) + 2 * β * m * (G.degree i : ℝ))) :
    0 < acordSigma G μ β m := by
  rw [acordSigma_def]
  set a := Finset.univ.inf' Finset.univ_nonempty
    (fun i ↦ μ i + robdLambda (μ i) + 2 * β * m * (G.degree i : ℝ))
  have ha_pos : 0 < a := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ by
    have := robdLambda_pos (hμ i)
    have : 0 ≤ 2 * β * m * (G.degree i : ℝ) := by positivity
    linarith [hμ i]
  have hd_pos : 0 < 4 * β * m := by positivity
  refine Real.diagQuadMinEig_pos (add_pos ha_pos hd_pos) ?_
  calc
    (-2 * β * m) ^ 2 * G.signlessLapSpectralRadius
        = (4 * β * m) * (β * m * G.signlessLapSpectralRadius) := by ring
    _ < (4 * β * m) * a := mul_lt_mul_of_pos_left hlt hd_pos
    _ = a * (4 * β * m) := mul_comm _ _

/-- Strict positivity of `acordSigma` on every `D`-regular graph when `∀ i, 0 < μ i`, `0 < β`,
and `0 < m`. -/
theorem acordSigma_pos_of_isRegularOfDegree {N D : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hd : G.IsRegularOfDegree D) {μ : Fin N → ℝ} {β m : ℝ}
    (hμ : ∀ i, 0 < μ i) (hβ : 0 < β) (hm : 0 < m) :
    0 < acordSigma G μ β m := by
  rw [acordSigma_eq_of_isRegularOfDegree G hd]
  have hs_pos : 0 < minMuPlusRobdLambda μ := minMuPlusRobdLambda_pos hμ
  refine Real.diagQuadMinEig_pos (add_pos (by positivity) (by positivity)) ?_
  have h4 : 0 < 4 * β * m * minMuPlusRobdLambda μ := by positivity
  calc
    (-2 * β * m) ^ 2 * (2 * (D : ℝ)) = 8 * β ^ 2 * m ^ 2 * (D : ℝ) := by ring
    _ < 8 * β ^ 2 * m ^ 2 * (D : ℝ) + 4 * β * m * minMuPlusRobdLambda μ :=
        lt_add_of_pos_right _ h4
    _ = (minMuPlusRobdLambda μ + 2 * β * m * (D : ℝ)) * (4 * β * m) := by ring

/-- Unconditional joint strong-convexity parameter `σ_t^{\max}` on an arbitrary finite simple graph
`G` (replacing heterogeneous vertex degrees with `G.maxDegree`), strictly positive for every `G`
and coinciding with `acordSigma` on all `D`-regular graphs. -/
def acordMaxDegSigma {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (μ : Fin N → ℝ) (β m : ℝ) : ℝ :=
  Real.diagQuadMinEig
    (minMuPlusRobdLambda μ + 2 * β * m * (G.maxDegree : ℝ))
    (-2 * β * m) (4 * β * m) (2 * (G.maxDegree : ℝ))

/-- Definitional unfolding of `acordMaxDegSigma`. -/
theorem acordMaxDegSigma_def {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (μ : Fin N → ℝ) (β m : ℝ) :
    acordMaxDegSigma G μ β m =
      Real.diagQuadMinEig
        (minMuPlusRobdLambda μ + 2 * β * m * (G.maxDegree : ℝ))
        (-2 * β * m) (4 * β * m) (2 * (G.maxDegree : ℝ)) := by rfl

/-- Upper bound `acordMaxDegSigma G μ β m ≤ 4 * β * m`. -/
theorem acordMaxDegSigma_le_four_mul {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (μ : Fin N → ℝ) (β m : ℝ) :
    acordMaxDegSigma G μ β m ≤ 4 * β * m :=
  Real.diagQuadMinEig_le_right (by positivity)

/-- Strict positivity `0 < acordMaxDegSigma G μ β m` for **every** finite simple graph `G`
whenever `∀ i, 0 < μ i`, `0 < β`, and `0 < m`. -/
theorem acordMaxDegSigma_pos {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {μ : Fin N → ℝ} {β m : ℝ} (hμ : ∀ i, 0 < μ i) (hβ : 0 < β) (hm : 0 < m) :
    0 < acordMaxDegSigma G μ β m := by
  rw [acordMaxDegSigma_def]
  have hs_pos : 0 < minMuPlusRobdLambda μ := minMuPlusRobdLambda_pos hμ
  refine Real.diagQuadMinEig_pos (add_pos (by positivity) (by positivity)) ?_
  have h4 : 0 < 4 * β * m * minMuPlusRobdLambda μ := by positivity
  calc
    (-2 * β * m) ^ 2 * (2 * (G.maxDegree : ℝ)) = 8 * β ^ 2 * m ^ 2 * (G.maxDegree : ℝ) := by ring
    _ < 8 * β ^ 2 * m ^ 2 * (G.maxDegree : ℝ) + 4 * β * m * minMuPlusRobdLambda μ :=
        lt_add_of_pos_right _ h4
    _ = (minMuPlusRobdLambda μ + 2 * β * m * (G.maxDegree : ℝ)) * (4 * β * m) := by ring

/-- Exact coincidence `acordMaxDegSigma G μ β m = acordSigma G μ β m` on every `D`-regular graph. -/
theorem acordMaxDegSigma_eq_acordSigma_of_isRegularOfDegree {N D : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hd : G.IsRegularOfDegree D)
    (μ : Fin N → ℝ) (β m : ℝ) :
    acordMaxDegSigma G μ β m = acordSigma G μ β m := by
  have hmax : G.maxDegree = D := by
    refine le_antisymm (G.maxDegree_le_of_forall_degree_le D fun v ↦ (hd v).le) ?_
    simpa only [hd (0 : Fin N)] using G.degree_le_maxDegree (0 : Fin N)
  rw [acordMaxDegSigma_def, acordSigma_eq_of_isRegularOfDegree G hd, hmax]

/-- Relative local-to-dissimilarity curvature ratio
`κ(μ, β, m) = (μ + robdLambda μ) / (2 * β * m)`. -/
def acordKappa (μ β m : ℝ) : ℝ := (μ + robdLambda μ) / (2 * β * m)

/-- Definitional unfolding of `acordKappa`. -/
theorem acordKappa_def (μ β m : ℝ) : acordKappa μ β m = (μ + robdLambda μ) / (2 * β * m) := by rfl

/-- Positivity of `acordKappa` for `0 < μ`, `0 < β`, `0 < m`. -/
theorem acordKappa_pos {μ β m : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hm : 0 < m) :
    0 < acordKappa μ β m := div_pos (add_pos hμ (robdLambda_pos hμ)) (by positivity)

/-- Real-valued ACORD inner-iteration logarithmic formula for bounded costs and action space. -/
def acordKt (N T : ℕ) [NeZero N] (μ : Fin N → ℝ) (β l σ Mf Ms : ℝ) : ℝ :=
  Real.log
      ((T : ℝ) ^ 4 * 128 * β * l * (N : ℝ) * (Mf + Ms ^ 2 / 2) * maxMuPlusRobdLambda μ /
        (σ * minRobdLambda μ) ^ 2) /
    Real.log (4 * β * l / (4 * β * l - σ))

/-- Definitional unfolding of `acordKt`. -/
theorem acordKt_def (N T : ℕ) [NeZero N] (μ : Fin N → ℝ) (β l σ Mf Ms : ℝ) :
    acordKt N T μ β l σ Mf Ms =
      Real.log
          ((T : ℝ) ^ 4 * 128 * β * l * (N : ℝ) * (Mf + Ms ^ 2 / 2) * maxMuPlusRobdLambda μ /
            (σ * minRobdLambda μ) ^ 2) /
        Real.log (4 * β * l / (4 * β * l - σ)) := by rfl

/-- Integer ACORD inner-iteration count `1 + ⌈acordKt ...⌉₊`. -/
def acordKtSteps (N T : ℕ) [NeZero N] (μ : Fin N → ℝ) (β l σ Mf Ms : ℝ) : ℕ :=
  1 + Nat.ceil (acordKt N T μ β l σ Mf Ms)

/-- Definitional unfolding of `acordKtSteps`. -/
theorem acordKtSteps_def (N T : ℕ) [NeZero N] (μ : Fin N → ℝ) (β l σ Mf Ms : ℝ) :
    acordKtSteps N T μ β l σ Mf Ms = 1 + Nat.ceil (acordKt N T μ β l σ Mf Ms) := by rfl

/-- At least one inner step is taken by `acordKtSteps`. -/
theorem one_le_acordKtSteps (N T : ℕ) [NeZero N] (μ : Fin N → ℝ) (β l σ Mf Ms : ℝ) :
    1 ≤ acordKtSteps N T μ β l σ Mf Ms := Nat.le_add_right 1 _

/-- Lower bound `1 + acordKt ... ≤ (acordKtSteps ... : ℝ)`. -/
theorem one_add_acordKt_le_acordKtSteps (N T : ℕ) [NeZero N] (μ : Fin N → ℝ) (β l σ Mf Ms : ℝ) :
    1 + acordKt N T μ β l σ Mf Ms ≤ (acordKtSteps N T μ β l σ Mf Ms : ℝ) := by
  rw [acordKtSteps_def, Nat.cast_add, Nat.cast_one]
  linarith [Nat.le_ceil (acordKt N T μ β l σ Mf Ms)]

/-- Real-valued ACORD inner-iteration logarithmic formula for unbounded costs parameterized by the
initial decoupled objective value `F0`. -/
def acordKtUnbounded {N : ℕ} [NeZero N] (T : ℕ) (μ : Fin N → ℝ) (β l σ F0 : ℝ) : ℝ :=
  Real.log
      ((T : ℝ) ^ 4 * 128 * β * l * F0 * maxMuPlusRobdLambda μ /
        (σ * minRobdLambda μ) ^ 2) /
    Real.log (4 * β * l / (4 * β * l - σ))

/-- Definitional unfolding of `acordKtUnbounded`. -/
theorem acordKtUnbounded_def {N : ℕ} [NeZero N] (T : ℕ) (μ : Fin N → ℝ) (β l σ F0 : ℝ) :
    acordKtUnbounded T μ β l σ F0 =
      Real.log
          ((T : ℝ) ^ 4 * 128 * β * l * F0 * maxMuPlusRobdLambda μ /
            (σ * minRobdLambda μ) ^ 2) /
        Real.log (4 * β * l / (4 * β * l - σ)) := by rfl

/-- Specialization of `acordKtUnbounded` at `F0 = N * (Mf + Ms ^ 2 / 2)` recovers `acordKt`. -/
theorem acordKt_eq_acordKtUnbounded (N T : ℕ) [NeZero N] (μ : Fin N → ℝ) (β l σ Mf Ms : ℝ) :
    acordKt N T μ β l σ Mf Ms = acordKtUnbounded T μ β l σ ((N : ℝ) * (Mf + Ms ^ 2 / 2)) := by
  rw [acordKt_def, acordKtUnbounded_def]; ring_nf

/-- Integer ACORD inner-iteration count `1 + ⌈acordKtUnbounded ...⌉₊`. -/
def acordKtUnboundedSteps {N : ℕ} [NeZero N] (T : ℕ) (μ : Fin N → ℝ) (β l σ F0 : ℝ) : ℕ :=
  1 + Nat.ceil (acordKtUnbounded T μ β l σ F0)

/-- Definitional unfolding of `acordKtUnboundedSteps`. -/
theorem acordKtUnboundedSteps_def {N : ℕ} [NeZero N] (T : ℕ) (μ : Fin N → ℝ) (β l σ F0 : ℝ) :
    acordKtUnboundedSteps T μ β l σ F0 = 1 + Nat.ceil (acordKtUnbounded T μ β l σ F0) := by rfl

/-- At least one inner step is taken by `acordKtUnboundedSteps`. -/
theorem one_le_acordKtUnboundedSteps {N : ℕ} [NeZero N] (T : ℕ) (μ : Fin N → ℝ)
    (β l σ F0 : ℝ) : 1 ≤ acordKtUnboundedSteps T μ β l σ F0 := Nat.le_add_right 1 _

/-- Lower bound `1 + acordKtUnbounded ... ≤ (acordKtUnboundedSteps ... : ℝ)`. -/
theorem one_add_acordKtUnbounded_le_acordKtUnboundedSteps {N : ℕ} [NeZero N] (T : ℕ)
    (μ : Fin N → ℝ) (β l σ F0 : ℝ) :
    1 + acordKtUnbounded T μ β l σ F0 ≤ (acordKtUnboundedSteps T μ β l σ F0 : ℝ) := by
  rw [acordKtUnboundedSteps_def, Nat.cast_add, Nat.cast_one]
  linarith [Nat.le_ceil (acordKtUnbounded T μ β l σ F0)]

end AcordParameters

/-! ### 4. Decentralized Network Crawl -/

section NetworkCrawl

/-- Set of agents discovered by agent `i` after `m` immediate-neighbor message-passing rounds in
`G`. -/
def networkCrawlVisited {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ℕ → Fin N → Finset (Fin N)
  | 0, i => {i}
  | m + 1, i =>
      networkCrawlVisited G m i ∪
        (G.neighborFinset i).biUnion (fun k ↦ networkCrawlVisited G m k)

/-- At step `0`, agent `i` knows only `{i}`. -/
@[simp]
theorem networkCrawlVisited_zero {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i : Fin N) : networkCrawlVisited G 0 i = {i} := by rfl

/-- At step `m + 1`, agent `i` merges its step-`m` set with those of its immediate neighbors. -/
theorem networkCrawlVisited_succ {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (m : ℕ) (i : Fin N) :
    networkCrawlVisited G (m + 1) i =
      networkCrawlVisited G m i ∪
        (G.neighborFinset i).biUnion (fun k ↦ networkCrawlVisited G m k) := by rfl

/-- Every walk of length at most `m` from `i` to `j` places `j` in `networkCrawlVisited G m i`. -/
theorem mem_networkCrawlVisited_of_walk {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] :
    ∀ {m : ℕ} {i j : Fin N} (p : G.Walk i j), p.length ≤ m → j ∈ networkCrawlVisited G m i
  | 0, i, _, p, hp => by
      cases p with
      | nil => simp [networkCrawlVisited_zero]
      | cons _ _ => simp at hp
  | m + 1, i, j, p, hp => by
      cases p with
      | nil =>
          rw [networkCrawlVisited_succ]
          exact Finset.mem_union_left _ (mem_networkCrawlVisited_of_walk SimpleGraph.Walk.nil
            (Nat.zero_le m))
      | @cons _ k _ hadj q =>
          rw [networkCrawlVisited_succ]
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k, ?_, ?_⟩)
          · exact (G.mem_neighborFinset i k).2 hadj
          · exact mem_networkCrawlVisited_of_walk q (Nat.le_of_succ_le_succ hp)

/-- Vector `Y^i_m : Fin N → ℝ` maintained by agent `i` after `m` immediate-neighbor gossip rounds
from initial local values `initVal`. -/
def networkCrawlVec {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (initVal : Fin N → ℝ) (m : ℕ) (i j : Fin N) : ℝ :=
  if j ∈ networkCrawlVisited G m i then initVal j else 0

/-- Definitional unfolding of `networkCrawlVec`. -/
theorem networkCrawlVec_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (initVal : Fin N → ℝ) (m : ℕ) (i j : Fin N) :
    networkCrawlVec G initVal m i j =
      if j ∈ networkCrawlVisited G m i then initVal j else 0 := by rfl

/-- At round `m = 0`, `networkCrawlVec` equals `initVal i` at coordinate `i` and `0` elsewhere. -/
@[simp]
theorem networkCrawlVec_zero {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (initVal : Fin N → ℝ) (i j : Fin N) :
    networkCrawlVec G initVal 0 i j = if j = i then initVal i else 0 := by
  by_cases hji : j = i <;> simp [networkCrawlVec_def, hji]

/-- On any connected graph `G` whose pairwise distances are at most `D`, after `D`
immediate-neighbor rounds every agent `i` recovers the exact global initial decoupled objective
`decoupledF ... 0`. -/
theorem sum_networkCrawlVec_eq_decoupledF_zero {N d r : ℕ} {E : Type*} [Fintype E]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (D : ℕ)
    (hdiam : ∀ i j : Fin N, G.Reachable i j ∧ G.dist i j ≤ D)
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (μ : Fin N → ℝ) (β : ℝ)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (∑ j : Fin N,
      networkCrawlVec G (fun j ↦ f j 0 + (robdLambda (μ j) / 2) * ‖xPrev j‖ ^ 2) D i j) =
      decoupledF f (fun j ↦ robdLambda (μ j)) β A src tgt xPrev 0 := by
  rw [decoupledF_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨hreach, hdist⟩ := hdiam i j
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hmem : j ∈ networkCrawlVisited G D i :=
    mem_networkCrawlVisited_of_walk p (hp.trans_le hdist)
  simp [networkCrawlVec_def, hmem]

end NetworkCrawl

/-! ### 5. Non-Vacuity Witness on `K₂` -/

section NonVacuityWitness

private lemma norm_smul_add_smul_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p q : F) {a b : ℝ} (hab : a + b = 1) :
    ‖a • p + b • q‖ ^ 2 = a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 - a * b * ‖p - q‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    inner_smul_right]
  simp only [mul_pow, Real.norm_eq_abs, sq_abs]
  obtain rfl := eq_sub_of_add_eq hab
  ring

private lemma norm_linear_sub_sq_comb {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : E →ₗ[ℝ] F) (v : F) (x y : E)
    {a b : ℝ} (hab : a + b = 1) :
    ‖L (a • x + b • y) - v‖ ^ 2 =
      a * ‖L x - v‖ ^ 2 + b * ‖L y - v‖ ^ 2 - a * b * ‖L (x - y)‖ ^ 2 := by
  have h1 : L (a • x + b • y) - v = a • (L x - v) + b • (L y - v) := by
    rw [map_add, map_smul, map_smul]
    calc
      a • L x + b • L y - v = a • L x + b • L y - (a + b) • v := by rw [hab, one_smul]
      _ = a • (L x - v) + b • (L y - v) := by rw [add_smul]; module
  have h2 : L (x - y) = (L x - v) - (L y - v) := by rw [map_sub]; module
  rw [h1, h2]
  exact norm_smul_add_smul_sq (L x - v) (L y - v) hab

private lemma agent_norm_sq_comb {N d : ℕ} (x y : AgentSpace N d) (i : Fin N)
    (v : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (hab : a + b = 1) :
    ‖(a • x + b • y) i - v‖ ^ 2 =
      a * ‖x i - v‖ ^ 2 + b * ‖y i - v‖ ^ 2 - a * b * ‖x i - y i‖ ^ 2 :=
  norm_linear_sub_sq_comb
    { toFun := fun z : AgentSpace N d ↦ z i, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl } v x y hab

private lemma lin_sub_lin_sq_comb {d r : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
    (u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (hab : a + b = 1) :
    ‖T (a • u₁ + b • u₂) - T (a • v₁ + b • v₂)‖ ^ 2 =
      a * ‖T u₁ - T v₁‖ ^ 2 + b * ‖T u₂ - T v₂‖ ^ 2 -
        a * b * ‖T ((u₁ - u₂) - (v₁ - v₂))‖ ^ 2 := by
  have h1 : T (a • u₁ + b • u₂) - T (a • v₁ + b • v₂) =
      a • (T u₁ - T v₁) + b • (T u₂ - T v₂) := by
    simp only [map_add, map_smul]; module
  have h2 : T ((u₁ - u₂) - (v₁ - v₂)) = (T u₁ - T v₁) - (T u₂ - T v₂) := by
    simp only [map_sub]; module
  rw [h1, h2]
  exact norm_smul_add_smul_sq (T u₁ - T v₁) (T u₂ - T v₂) hab

private lemma strongConvexOn_coupledF_quad {N d r : ℕ} {E : Type*} [Fintype E]
    (μ : Fin N → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin d)) (hμ : ∀ i, 0 < μ i) {μmin : ℝ}
    (hμmin : ∀ i, μmin ≤ μ i) {β : ℝ} (hβ : 0 ≤ β)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ μmin (fun x : AgentSpace N d ↦
      coupledF (fun i y ↦ (μ i / 2) * ‖y - v i‖ ^ 2) (fun i ↦ robdLambda (μ i)) β
        A src tgt xPrev x.ofLp) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [coupledF_def, roundDissimCost_def, smul_eq_mul]
  have h1 : ∀ i : Fin N, (μ i / 2) * ‖(a • x + b • y).ofLp i - v i‖ ^ 2 =
      a * ((μ i / 2) * ‖x.ofLp i - v i‖ ^ 2) + b * ((μ i / 2) * ‖y.ofLp i - v i‖ ^ 2) -
        a * b * ((μ i / 2) * ‖x.ofLp i - y.ofLp i‖ ^ 2) := fun i ↦ by
    rw [agent_norm_sq_comb x y i (v i) hab]; ring
  have h2 : ∀ i : Fin N, (robdLambda (μ i) / 2) * ‖(a • x + b • y).ofLp i - xPrev i‖ ^ 2 =
      a * ((robdLambda (μ i) / 2) * ‖x.ofLp i - xPrev i‖ ^ 2) +
        b * ((robdLambda (μ i) / 2) * ‖y.ofLp i - xPrev i‖ ^ 2) -
        a * b * ((robdLambda (μ i) / 2) * ‖x.ofLp i - y.ofLp i‖ ^ 2) := fun i ↦ by
    rw [agent_norm_sq_comb x y i (xPrev i) hab]; ring
  have h3 : ∀ e : E,
      ‖(A e).toEuclideanLin ((a • x + b • y).ofLp (src e)) -
          (A e).toEuclideanLin ((a • x + b • y).ofLp (tgt e))‖ ^ 2 ≤
        a * ‖(A e).toEuclideanLin (x.ofLp (src e)) - (A e).toEuclideanLin (x.ofLp (tgt e))‖ ^ 2 +
          b * ‖(A e).toEuclideanLin (y.ofLp (src e)) - (A e).toEuclideanLin (y.ofLp (tgt e))‖ ^ 2 :=
    fun e ↦ by
      change ‖(A e).toEuclideanLin (a • x.ofLp (src e) + b • y.ofLp (src e)) -
        (A e).toEuclideanLin (a • x.ofLp (tgt e) + b • y.ofLp (tgt e))‖ ^ 2 ≤ _
      rw [lin_sub_lin_sq_comb (A e).toEuclideanLin (x.ofLp (src e)) (y.ofLp (src e))
        (x.ofLp (tgt e)) (y.ofLp (tgt e)) hab]
      exact sub_le_self _ (by positivity)
  have hsum_ge : μmin / 2 * ‖x - y‖ ^ 2 ≤ ∑ i : Fin N, (μ i / 2) * ‖x.ofLp i - y.ofLp i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : μmin / 2 * ‖x.ofLp i - y.ofLp i‖ ^ 2 ≤ μ i / 2 * ‖x.ofLp i - y.ofLp i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hμmin i]) (sq_nonneg _)
    simpa [Real.norm_eq_abs] using hle
  have hsw_nn : 0 ≤ ∑ i : Fin N, (robdLambda (μ i) / 2) * ‖x.ofLp i - y.ofLp i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (robdLambda_pos (hμ i)).le (by norm_num))
      (sq_nonneg _)
  have hcurv := mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg hsum_ge hsw_nn)
    (mul_nonneg ha hb)
  have hdis : (β / 2) * ∑ e : E,
      ‖(A e).toEuclideanLin ((a • x + b • y).ofLp (src e)) -
          (A e).toEuclideanLin ((a • x + b • y).ofLp (tgt e))‖ ^ 2 ≤
      a * ((β / 2) * ∑ e : E,
          ‖(A e).toEuclideanLin (x.ofLp (src e)) - (A e).toEuclideanLin (x.ofLp (tgt e))‖ ^ 2) +
        b * ((β / 2) * ∑ e : E,
          ‖(A e).toEuclideanLin (y.ofLp (src e)) - (A e).toEuclideanLin (y.ofLp (tgt e))‖ ^ 2) := by
    calc (β / 2) * ∑ e : E,
          ‖(A e).toEuclideanLin ((a • x + b • y).ofLp (src e)) -
              (A e).toEuclideanLin ((a • x + b • y).ofLp (tgt e))‖ ^ 2
        ≤ (β / 2) * ∑ e : E,
            (a * ‖(A e).toEuclideanLin (x.ofLp (src e)) -
                  (A e).toEuclideanLin (x.ofLp (tgt e))‖ ^ 2 +
              b * ‖(A e).toEuclideanLin (y.ofLp (src e)) -
                  (A e).toEuclideanLin (y.ofLp (tgt e))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ h3 e)
            (div_nonneg hβ (by norm_num : (0 : ℝ) ≤ 2))
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  simp_rw [h1, h2]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

private lemma exists_isMinOn_coupledF_quad {N d r : ℕ} {E : Type*} [Fintype E]
    (μ : Fin N → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin d)) (hμ : ∀ i, 0 < μ i) {μmin : ℝ}
    (hμmin_pos : 0 < μmin) (hμmin : ∀ i, μmin ≤ μ i) {β : ℝ} (hβ : 0 ≤ β)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ xStar : Fin N → EuclideanSpace ℝ (Fin d),
      IsMinOn (coupledF (fun i y ↦ (μ i / 2) * ‖y - v i‖ ^ 2) (fun i ↦ robdLambda (μ i)) β
        A src tgt xPrev) Set.univ xStar := by
  have hsc := strongConvexOn_coupledF_quad μ v hμ hμmin hβ A src tgt xPrev
  have hfd : FiniteDimensional ℝ (AgentSpace N d) :=
    (WithLp.linearEquiv 2 ℝ (Fin N → EuclideanSpace ℝ (Fin d))).symm.finiteDimensional
  obtain ⟨xStar, hxStar, _⟩ :=
    PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn hμmin_pos hsc
  exact ⟨xStar.ofLp, fun y _ ↦ hxStar (mem_univ (WithLp.toLp 2 y))⟩

private lemma exists_acordRoundIterates_quad {N D d r : ℕ} [NeZero N] {E : Type*} [Fintype E]
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {src tgt : E → Fin N}
    (horient : G.IsGraphOrientation src tgt) (hreg : G.IsRegularOfDegree D)
    (μ : Fin N → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin d)) {β m l : ℝ}
    (hσ : 0 < acordSigma G μ β m) (hβ : 0 ≤ β) (A : E → Matrix (Fin r) (Fin d) ℝ)
    (hA : ∀ e, IsDissimilarityMatrix m l (A e)) (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ (xSeq : ℕ → AgentSpace N d) (zSeq : ℕ → EdgeSpace E d),
      IsAcordRoundIterates (fun i y ↦ (μ i / 2) * ‖y - v i‖ ^ 2) μ β A src tgt xPrev xSeq
        zSeq := by
  have hconv : StrongConvexOn Set.univ (acordSigma G μ β m)
      (decoupledF (fun i y ↦ (μ i / 2) * ‖y - v i‖ ^ 2) (fun i ↦ robdLambda (μ i)) β
        A src tgt xPrev) := by
    refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
    simp_rw [decoupledF_eq_sum_edges_of_orientation horient]
    have h1 : ∀ i : Fin N, (μ i / 2) * ‖(a • w₁ + b • w₂).fst i - v i‖ ^ 2 =
        a * ((μ i / 2) * ‖w₁.fst i - v i‖ ^ 2) + b * ((μ i / 2) * ‖w₂.fst i - v i‖ ^ 2) -
          a * b * ((μ i / 2) * ‖w₁.fst i - w₂.fst i‖ ^ 2) := fun i ↦ by
      change (μ i / 2) * ‖(a • w₁.fst + b • w₂.fst) i - v i‖ ^ 2 = _
      rw [agent_norm_sq_comb w₁.fst w₂.fst i (v i) hab]; ring
    have h2 : ∀ i : Fin N, (robdLambda (μ i) / 2) * ‖(a • w₁ + b • w₂).fst i - xPrev i‖ ^ 2 =
        a * ((robdLambda (μ i) / 2) * ‖w₁.fst i - xPrev i‖ ^ 2) +
          b * ((robdLambda (μ i) / 2) * ‖w₂.fst i - xPrev i‖ ^ 2) -
          a * b * ((robdLambda (μ i) / 2) * ‖w₁.fst i - w₂.fst i‖ ^ 2) := fun i ↦ by
      change (robdLambda (μ i) / 2) * ‖(a • w₁.fst + b • w₂.fst) i - xPrev i‖ ^ 2 = _
      rw [agent_norm_sq_comb w₁.fst w₂.fst i (xPrev i) hab]; ring
    have hedge : ∀ (k : E → Fin N) (e : E),
        ‖(A e).toEuclideanLin ((a • w₁ + b • w₂).fst (k e)) -
            (A e).toEuclideanLin ((a • w₁ + b • w₂).snd e)‖ ^ 2 =
          a * ‖(A e).toEuclideanLin (w₁.fst (k e)) - (A e).toEuclideanLin (w₁.snd e)‖ ^ 2 +
            b * ‖(A e).toEuclideanLin (w₂.fst (k e)) - (A e).toEuclideanLin (w₂.snd e)‖ ^ 2 -
            a * b *
              ‖(A e).toEuclideanLin ((w₁.fst - w₂.fst) (k e) - (w₁.snd - w₂.snd) e)‖ ^ 2 :=
      fun k e ↦ by
        change ‖(A e).toEuclideanLin (a • w₁.fst (k e) + b • w₂.fst (k e)) -
          (A e).toEuclideanLin (a • w₁.snd e + b • w₂.snd e)‖ ^ 2 = _
        rw [lin_sub_lin_sq_comb (A e).toEuclideanLin (w₁.fst (k e)) (w₂.fst (k e))
          (w₁.snd e) (w₂.snd e) hab]
        rfl
    have hcoer : acordSigma G μ β m / 2 * ‖w₁ - w₂‖ ^ 2 ≤
        ∑ i : Fin N, ((μ i / 2) * ‖w₁.fst i - w₂.fst i‖ ^ 2 +
          (robdLambda (μ i) / 2) * ‖w₁.fst i - w₂.fst i‖ ^ 2) +
          β * ∑ e : E,
            (‖(A e).toEuclideanLin ((w₁.fst - w₂.fst) (src e) - (w₁.snd - w₂.snd) e)‖ ^ 2 +
              ‖(A e).toEuclideanLin ((w₁.fst - w₂.fst) (tgt e) - (w₁.snd - w₂.snd) e)‖ ^ 2) := by
      let s : ℝ := minMuPlusRobdLambda μ
      have hreg_coer := horient.diagQuadMinEig_add_norm_sub_edge_sq_of_regular hreg s 0 (β * m)
        (fun i ↦ (w₁.fst - w₂.fst) i) (fun e ↦ (w₁.snd - w₂.snd) e)
      have hsig : acordSigma G μ β m =
          Real.diagQuadMinEig (s + 0 + 2 * (β * m) * (D : ℝ)) (-2 * (β * m)) (4 * (β * m))
            (2 * (D : ℝ)) := by
        rw [acordSigma_eq_of_isRegularOfDegree G hreg]; dsimp only [s]; congr 1 <;> ring
      have hnorm : ‖w₁ - w₂‖ ^ 2 =
          ∑ i : Fin N, ‖(w₁.fst - w₂.fst) i‖ ^ 2 + ∑ e : E, ‖(w₁.snd - w₂.snd) e‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        rfl
      rw [← hsig, ← hnorm] at hreg_coer
      have hs_sum : s * ∑ i : Fin N, ‖(w₁.fst - w₂.fst) i‖ ^ 2 ≤
          ∑ i : Fin N, (μ i + robdLambda (μ i)) * ‖w₁.fst i - w₂.fst i‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (minMuPlusRobdLambda_le μ i) (sq_nonneg _)
      have hm_sum : m * ∑ e : E, (‖(w₁.fst - w₂.fst) (src e) - (w₁.snd - w₂.snd) e‖ ^ 2 +
            ‖(w₁.fst - w₂.fst) (tgt e) - (w₁.snd - w₂.snd) e‖ ^ 2) ≤
          ∑ e : E, (‖(A e).toEuclideanLin ((w₁.fst - w₂.fst) (src e) - (w₁.snd - w₂.snd) e)‖ ^ 2 +
            ‖(A e).toEuclideanLin ((w₁.fst - w₂.fst) (tgt e) - (w₁.snd - w₂.snd) e)‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        rw [mul_add]; exact add_le_add ((hA e).norm_sq_ge _) ((hA e).norm_sq_ge _)
      have hbeta := mul_le_mul_of_nonneg_left hm_sum (by positivity : 0 ≤ 2 * β)
      have hdiv : ∑ i : Fin N, ((μ i / 2) * ‖w₁.fst i - w₂.fst i‖ ^ 2 +
            (robdLambda (μ i) / 2) * ‖w₁.fst i - w₂.fst i‖ ^ 2) =
          (1 / 2 : ℝ) * ∑ i : Fin N, (μ i + robdLambda (μ i)) * ‖w₁.fst i - w₂.fst i‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      rw [hdiv]; linarith [hreg_coer, hs_sum, hbeta]
    have hcurv := mul_le_mul_of_nonneg_left hcoer (mul_nonneg ha hb)
    simp_rw [h1, h2, hedge src, hedge tgt]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul,
      mul_add, mul_sub] at hcurv ⊢
    linarith
  have hfd1 : FiniteDimensional ℝ (AgentSpace N d) :=
    (WithLp.linearEquiv 2 ℝ (Fin N → EuclideanSpace ℝ (Fin d))).symm.finiteDimensional
  have hfdE : FiniteDimensional ℝ (EdgeSpace E d) :=
    (WithLp.linearEquiv 2 ℝ (E → EuclideanSpace ℝ (Fin d))).symm.finiteDimensional
  exact Optimization.exists_isBlockAltMinSeq_of_strongConvexOn hσ hconv 0 0

private lemma exists_trajectory_of_step {T N d : ℕ} (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (P : Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) → Prop)
    (hstep : ∀ (t : Fin T) (prev : Fin N → EuclideanSpace ℝ (Fin d)), ∃ cur, P t prev cur) :
    ∃ x : Fin T → Fin N → EuclideanSpace ℝ (Fin d), ∀ t : Fin T, P t (prevAction x x0 t) (x t) := by
  let step : Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun t prev ↦ Classical.choose (hstep t prev)
  let seq : ℕ → Fin N → EuclideanSpace ℝ (Fin d) :=
    Nat.rec x0 fun k prev ↦ if hk : k < T then step ⟨k, hk⟩ prev else 0
  refine ⟨fun t ↦ seq (t.val + 1), fun t ↦ ?_⟩
  have hprev : prevAction (fun s ↦ seq (s.val + 1)) x0 t = seq t.val := by
    by_cases ht0 : t.val = 0
    · simp [prevAction_def, ht0, seq]
    · simp only [prevAction_def, ht0, ↓reduceIte]
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)]
  have hcur : seq (t.val + 1) = step t (seq t.val) := by
    change (if hk : t.val < T then step ⟨t.val, hk⟩ (seq t.val) else 0) = _
    simp [t.isLt]
  dsimp only
  rw [hprev, hcur]
  exact Classical.choose_spec (hstep t (seq t.val))

/-- Non-vacuity witness on `K₂` (`N = 2, d = 2, r = 3, T = 2`) with heterogeneous strong
convexity `μ = ![1, 4]`, non-identity `3 × 2` dissimilarity matrix `A`, nonzero quadratic hitting
cost centers, strictly positive `acordSigma` and `acordMaxDegSigma`, nonnegative `optTotalCost`,
and existence of both decoupled ROBD (`IsDecoupledRobdSeq`) and ACORD (`IsAcordSeq`)
trajectories. -/
theorem acord_k2_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let src : ∀ _ : Fin 2, Fin 1 → Fin 2 := fun _ _ ↦ 0
    let tgt : ∀ _ : Fin 2, Fin 1 → Fin 2 := fun _ _ ↦ 1
    let μ : Fin 2 → ℝ := ![1, 4]
    let A : ∀ _ : Fin 2, Fin 1 → Matrix (Fin 3) (Fin 2) ℝ :=
      fun _ _ ↦ Matrix.of ![![(2 : ℝ), 0], ![0, 1], ![0, 0]]
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ if i = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]
    let f : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ i y ↦ (μ i / 2) * ‖y - v i‖ ^ 2
    let x0 : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    (∀ t : Fin 2, G.IsGraphOrientation (src t) (tgt t)) ∧
      (∀ (t : Fin 2) (e : Fin 1), IsDissimilarityMatrix 1 4 (A t e)) ∧
      0 < acordSigma G μ 1 1 ∧
      acordMaxDegSigma G μ 1 1 = acordSigma G μ 1 1 ∧
      0 ≤ optTotalCost f A src tgt 1 x0 ∧
      (∃ xRobd : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2),
        IsDecoupledRobdSeq f μ 1 A src tgt x0 xRobd) ∧
      (∀ K : Fin 2 → ℕ, ∃ xAcord : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2),
        IsAcordSeq f μ 1 A src tgt x0 K xAcord) := by
  intro G src tgt μ A v f x0
  have horient : ∀ t : Fin 2, G.IsGraphOrientation (src t) (tgt t) := fun _ ↦
    SimpleGraph.isGraphOrientation_top_fin_two
  have hA : ∀ (t : Fin 2) (e : Fin 1), IsDissimilarityMatrix 1 4 (A t e) := fun _ _ ↦
    isDissimilarityMatrix_rect_witness
  have hμ : ∀ i : Fin 2, 0 < μ i := fun i ↦ by fin_cases i <;> norm_num [μ]
  have hμ_ge : ∀ i : Fin 2, 1 ≤ μ i := fun i ↦ by fin_cases i <;> norm_num [μ]
  have hreg : G.IsRegularOfDegree 1 := fun u ↦ by fin_cases u <;> decide
  have hσ : 0 < acordSigma G μ 1 1 :=
    acordSigma_pos_of_isRegularOfDegree G hreg hμ zero_lt_one zero_lt_one
  have hf_nn : ∀ t i y, 0 ≤ f t i y := fun _ i y ↦
    mul_nonneg (div_nonneg (hμ i).le (by norm_num)) (sq_nonneg _)
  have hex_robd : ∃ xRobd : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2),
      IsDecoupledRobdSeq f μ 1 A src tgt x0 xRobd :=
    exists_trajectory_of_step x0
      (fun t prev cur ↦ IsMinOn
        (coupledF (f t) (fun i ↦ robdLambda (μ i)) 1 (A t) (src t) (tgt t) prev) Set.univ cur)
      fun t prev ↦ exists_isMinOn_coupledF_quad μ v hμ zero_lt_one hμ_ge zero_le_one
        (A t) (src t) (tgt t) prev
  refine ⟨horient, hA, hσ, acordMaxDegSigma_eq_acordSigma_of_isRegularOfDegree G hreg μ 1 1,
    optTotalCost_nonneg hf_nn A src tgt zero_le_one x0, hex_robd, fun K ↦ ?_⟩
  refine exists_trajectory_of_step x0
    (fun t prev cur ↦ ∃ (xSeq : ℕ → AgentSpace 2 2) (zSeq : ℕ → EdgeSpace (Fin 1) 2),
      IsAcordRoundIterates (f t) μ 1 (A t) (src t) (tgt t) prev xSeq zSeq ∧
      cur = fun i ↦ xSeq (K t) i)
    fun t prev ↦ ?_
  obtain ⟨xSeq, zSeq, hseq⟩ :=
    exists_acordRoundIterates_quad (horient t) hreg μ v hσ zero_le_one (A t) (hA t) prev
  exact ⟨fun i ↦ xSeq (K t) i, xSeq, zSeq, hseq, rfl⟩

end NonVacuityWitness

end Papers.arxiv_2411_08355

end

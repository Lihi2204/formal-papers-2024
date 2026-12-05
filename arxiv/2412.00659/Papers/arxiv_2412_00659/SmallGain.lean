module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhui Li, Shi Pu, Jianqi Chen, Junfeng
   Wu, "Linear Convergence Analysis of Single-loop Algorithm for Bilevel Optimization via
   Small-gain Theorem", arXiv:2412.00659 (v1), https://arxiv.org/abs/2412.00659. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_2412_00659.LinearSystems

import PaperLib.Optimization.Control.Controllability.Steering
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete-Time $\ell_2$ Small-Gain Theorem and Exponential Stability Conversion

This module formalizes under standard Lean axioms the negative-feedback interconnection $[P, K]$,
well-posedness, internal and rate-$\rho$ exponential stability, bounded-input-bounded-output
(BIBO) stability, the discrete-time $\ell_2$ small-gain theorem, and the Boczar–Lessard–Recht
exponential stability conversion theorem for `arXiv:2412.00659v1`.

## Main declarations

* `Papers.arxiv_2412_00659.IsClosedLoopSol`, `Papers.arxiv_2412_00659.closedLoopState`,
  `Papers.arxiv_2412_00659.closedLoopInput`, `Papers.arxiv_2412_00659.closedLoopOutput`,
  `Papers.arxiv_2412_00659.closedLoopIOMap`, `Papers.arxiv_2412_00659.IsWellPosed`,
  `Papers.arxiv_2412_00659.isWellPosed_of_D_eq_zero`.
* `Papers.arxiv_2412_00659.IsInternallyStable`,
  `Papers.arxiv_2412_00659.IsExpStableWithRate`, `Papers.arxiv_2412_00659.IsBIBOStable`,
  `Papers.arxiv_2412_00659.small_gain_bibo`,
  `Papers.arxiv_2412_00659.exp_stable_of_expModified_bibo`.

## Source correspondence

* `main.tex`, Section 3.1: Figure 1(a) and Figure 1(c)
  interconnections (`block.pdf`), `\label{def:exp_stable}` (`IsInternallyStable`,
  `IsExpStableWithRate`), `\label{def:bibo_stable}` (`IsBIBOStable`),
  `\label{lemma:CDC15_system_stbility_conversion}` (`exp_stable_of_expModified_bibo`), and the
  small-gain theorem at `lines 339–341` (`small_gain_bibo`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_00659

open scoped Matrix

/-! ### Closed-loop feedback interconnection, stability notions, and small-gain theorems -/

section FeedbackInterconnection
variable {d p q : ℕ}

/-- Trajectory predicate for the negative-feedback interconnection $[P, K]$:
$x = P.\mathrm{stateTraj}\; x_0\; (s - u)$, $y = P.\mathrm{outTraj}\; x_0\; (s - u)$, and
$u = K(r + y)$. -/
def IsClosedLoopSol (P : DiscreteLTI d p q)
    (K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p)))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (r : ℕ → EuclideanSpace ℝ (Fin q)) (s : ℕ → EuclideanSpace ℝ (Fin p))
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (u : ℕ → EuclideanSpace ℝ (Fin p))
    (y : ℕ → EuclideanSpace ℝ (Fin q)) : Prop :=
  x = P.stateTraj x₀ (fun k ↦ s k - u k) ∧
    y = P.outTraj x₀ (fun k ↦ s k - u k) ∧
    u = K (fun k ↦ r k + y k)

/-- Closed-loop state trajectory $x : \mathbb{N} \to \mathbb{R}^d$ of $[P, K]$. -/
noncomputable def closedLoopState (P : DiscreteLTI d p q)
    (K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p)))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (r : ℕ → EuclideanSpace ℝ (Fin q)) (s : ℕ → EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ sol : (ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → EuclideanSpace ℝ (Fin p)) ×
      (ℕ → EuclideanSpace ℝ (Fin q)), IsClosedLoopSol P K x₀ r s sol.1 sol.2.1 sol.2.2
    then h.choose.1 else 0

/-- Closed-loop control input sequence $u : \mathbb{N} \to \mathbb{R}^p$ of $[P, K]$. -/
noncomputable def closedLoopInput (P : DiscreteLTI d p q)
    (K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p)))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (r : ℕ → EuclideanSpace ℝ (Fin q)) (s : ℕ → EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin p) := by
  classical
  exact if h : ∃ sol : (ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → EuclideanSpace ℝ (Fin p)) ×
      (ℕ → EuclideanSpace ℝ (Fin q)), IsClosedLoopSol P K x₀ r s sol.1 sol.2.1 sol.2.2
    then h.choose.2.1 else 0

/-- Closed-loop output sequence $y : \mathbb{N} \to \mathbb{R}^q$ of $[P, K]$. -/
noncomputable def closedLoopOutput (P : DiscreteLTI d p q)
    (K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p)))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (r : ℕ → EuclideanSpace ℝ (Fin q)) (s : ℕ → EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin q) := by
  classical
  exact if h : ∃ sol : (ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → EuclideanSpace ℝ (Fin p)) ×
      (ℕ → EuclideanSpace ℝ (Fin q)), IsClosedLoopSol P K x₀ r s sol.1 sol.2.1 sol.2.2
    then h.choose.2.2 else 0

/-- Zero-initial-state closed-loop operator $(r, s) \mapsto (u, y)$ equipped with Euclidean
product norms `WithLp 2`. -/
noncomputable def closedLoopIOMap (P : DiscreteLTI d p q)
    (K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p)))
    (w : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p))) (k : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
  WithLp.toLp 2
    (closedLoopInput P K 0 (fun j ↦ (w j).fst) (fun j ↦ (w j).snd) k,
     closedLoopOutput P K 0 (fun j ↦ (w j).fst) (fun j ↦ (w j).snd) k)

@[simp]
lemma closedLoopIOMap_fst (P : DiscreteLTI d p q)
    (K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p)))
    (w : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p))) (k : ℕ) :
    (closedLoopIOMap P K w k).fst =
      closedLoopInput P K 0 (fun j ↦ (w j).fst) (fun j ↦ (w j).snd) k := rfl

@[simp]
lemma closedLoopIOMap_snd (P : DiscreteLTI d p q)
    (K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p)))
    (w : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p))) (k : ℕ) :
    (closedLoopIOMap P K w k).snd =
      closedLoopOutput P K 0 (fun j ↦ (w j).fst) (fun j ↦ (w j).snd) k := rfl

/-- Well-posedness of $[P, K]$: unique closed-loop trajectories exist for all $(x_0, r, s)$ and
`closedLoopIOMap P K` is causal. -/
def IsWellPosed (P : DiscreteLTI d p q)
    (K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p))) : Prop :=
  (∀ (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℕ → EuclideanSpace ℝ (Fin q))
      (s : ℕ → EuclideanSpace ℝ (Fin p)),
    ∃! sol : (ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → EuclideanSpace ℝ (Fin p)) ×
        (ℕ → EuclideanSpace ℝ (Fin q)),
      IsClosedLoopSol P K x₀ r s sol.1 sol.2.1 sol.2.2) ∧
    IsCausal (closedLoopIOMap P K)

private lemma isClosedLoopSol_of_existsUnique {P : DiscreteLTI d p q}
    {K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℕ → EuclideanSpace ℝ (Fin q)}
    {s : ℕ → EuclideanSpace ℝ (Fin p)}
    (hEx : ∃! sol : (ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → EuclideanSpace ℝ (Fin p)) ×
        (ℕ → EuclideanSpace ℝ (Fin q)),
      IsClosedLoopSol P K x₀ r s sol.1 sol.2.1 sol.2.2) :
    IsClosedLoopSol P K x₀ r s (closedLoopState P K x₀ r s) (closedLoopInput P K x₀ r s)
      (closedLoopOutput P K x₀ r s) := by
  classical
  have hex := hEx.exists
  simp only [closedLoopState, closedLoopInput, closedLoopOutput, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Under `IsWellPosed P K`, `(closedLoopState, closedLoopInput, closedLoopOutput)` solves the
closed-loop equations. -/
theorem isClosedLoopSol_closedLoop {P : DiscreteLTI d p q}
    {K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p))}
    (hWP : IsWellPosed P K) (x₀ : EuclideanSpace ℝ (Fin d))
    (r : ℕ → EuclideanSpace ℝ (Fin q)) (s : ℕ → EuclideanSpace ℝ (Fin p)) :
    IsClosedLoopSol P K x₀ r s (closedLoopState P K x₀ r s) (closedLoopInput P K x₀ r s)
      (closedLoopOutput P K x₀ r s) :=
  isClosedLoopSol_of_existsUnique (hWP.1 x₀ r s)

/-- Uniqueness elimination for `IsClosedLoopSol` under `IsWellPosed P K`. -/
theorem IsClosedLoopSol.eq_closedLoop {P : DiscreteLTI d p q}
    {K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℕ → EuclideanSpace ℝ (Fin q)}
    {s : ℕ → EuclideanSpace ℝ (Fin p)} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {u : ℕ → EuclideanSpace ℝ (Fin p)} {y : ℕ → EuclideanSpace ℝ (Fin q)}
    (hWP : IsWellPosed P K) (hSol : IsClosedLoopSol P K x₀ r s x u y) :
    x = closedLoopState P K x₀ r s ∧ u = closedLoopInput P K x₀ r s ∧
      y = closedLoopOutput P K x₀ r s := by
  have heq : (x, u, y) =
      (closedLoopState P K x₀ r s, closedLoopInput P K x₀ r s, closedLoopOutput P K x₀ r s) :=
    (hWP.1 x₀ r s).unique hSol (isClosedLoopSol_closedLoop hWP x₀ r s)
  exact ⟨congrArg Prod.fst heq, congrArg (Prod.fst ∘ Prod.snd) heq,
    congrArg (Prod.snd ∘ Prod.snd) heq⟩

private lemma closedLoop_congr_of_D_eq_zero {P : DiscreteLTI d p q}
    {K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p))}
    (hD : P.D = 0) (hK : IsCausal K) {x₀ : EuclideanSpace ℝ (Fin d)}
    {r r' : ℕ → EuclideanSpace ℝ (Fin q)} {s s' : ℕ → EuclideanSpace ℝ (Fin p)}
    {x x' : ℕ → EuclideanSpace ℝ (Fin d)} {u u' : ℕ → EuclideanSpace ℝ (Fin p)}
    {y y' : ℕ → EuclideanSpace ℝ (Fin q)}
    (hSol : IsClosedLoopSol P K x₀ r s x u y) (hSol' : IsClosedLoopSol P K x₀ r' s' x' u' y') :
    ∀ N : ℕ, (∀ k < N, r k = r' k ∧ s k = s' k) →
      (∀ k ≤ N, x k = x' k) ∧ (∀ k < N, y k = y' k ∧ u k = u' k)
  | 0, _ => ⟨fun k hk ↦ by obtain rfl := Nat.le_zero.mp hk; rw [hSol.1, hSol'.1]; rfl,
      fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
  | N + 1, hrs => by
    obtain ⟨hxN, hyuN⟩ := closedLoop_congr_of_D_eq_zero hD hK hSol hSol' N
      fun k hk ↦ hrs k (Nat.lt_succ_of_lt hk)
    have hyN : y N = y' N := by
      rw [hSol.2.1, hSol'.2.1]
      simp only [DiscreteLTI.outTraj_def, hD, map_zero, LinearMap.zero_apply, add_zero,
        ← hSol.1, ← hSol'.1, hxN N le_rfl]
    have hy_all : ∀ k < N + 1, y k = y' k := fun k hk ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact (hyuN k hlt).1
      · exact hyN
    have hu_all : ∀ k < N + 1, u k = u' k := by
      rw [hSol.2.2, hSol'.2.2]
      exact hK (N + 1) _ _ fun k hk ↦ by rw [(hrs k hk).1, hy_all k hk]
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ⟨hy_all k hk, hu_all k hk⟩⟩
    rcases Nat.le_or_eq_of_le_succ hk with hle | rfl
    · exact hxN k hle
    · rw [hSol.1, hSol'.1]
      exact P.stateTraj_congr x₀ fun j hj ↦ by rw [(hrs j hj).2, hu_all j hj]

/-- Well-posedness criterion: if $P.D = 0$ and $K$ is causal, then `IsWellPosed P K` holds. -/
theorem isWellPosed_of_D_eq_zero {P : DiscreteLTI d p q}
    {K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p))}
    (hD : P.D = 0) (hK : IsCausal K) : IsWellPosed P K := by
  have hExU : ∀ x₀ r s, ∃! sol : (ℕ → EuclideanSpace ℝ (Fin d)) ×
      (ℕ → EuclideanSpace ℝ (Fin p)) × (ℕ → EuclideanSpace ℝ (Fin q)),
      IsClosedLoopSol P K x₀ r s sol.1 sol.2.1 sol.2.2 := by
    intro x₀ r s
    let uSeq : ℕ → ℕ → EuclideanSpace ℝ (Fin p) :=
      Nat.rec 0 fun _ uM ↦ K fun k ↦ r k + P.outTraj x₀ (fun j ↦ s j - uM j) k
    have huSeq_succ : ∀ M, uSeq (M + 1) =
        K fun k ↦ r k + P.outTraj x₀ (fun j ↦ s j - uSeq M j) k := fun _ ↦ rfl
    have hout0 : ∀ uM l, P.outTraj x₀ uM l = Matrix.toEuclideanLin P.C (P.stateTraj x₀ uM l) :=
      fun uM l ↦ by simp [DiscreteLTI.outTraj_def, hD]
    have hstab : ∀ M : ℕ, ∀ k < M, uSeq (M + 1) k = uSeq M k := by
      intro M; induction M with
      | zero => exact fun k hk ↦ (Nat.not_lt_zero k hk).elim
      | succ M ih =>
        intro k hk; rw [huSeq_succ (M + 1), huSeq_succ M]
        refine hK (M + 1) _ _ (fun l hl ↦ ?_) k hk
        rw [hout0, hout0]; congr 2
        exact P.stateTraj_congr x₀ fun j hj ↦ by
          change s j - uSeq (M + 1) j = s j - uSeq M j
          rw [ih j (lt_of_lt_of_le hj (Nat.lt_succ_iff.mp hl))]
    have hstab_le : ∀ {a b k : ℕ}, k < a → a ≤ b → uSeq b k = uSeq a k := by
      intro a b k hka hab; induction hab with
      | refl => rfl
      | @step m ham ihm => rw [hstab m k (lt_of_lt_of_le hka ham), ihm]
    let u : ℕ → EuclideanSpace ℝ (Fin p) := fun k ↦ uSeq (k + 1) k
    let x : ℕ → EuclideanSpace ℝ (Fin d) := P.stateTraj x₀ fun k ↦ s k - u k
    let y : ℕ → EuclideanSpace ℝ (Fin q) := P.outTraj x₀ fun k ↦ s k - u k
    have hSol : IsClosedLoopSol P K x₀ r s x u y := by
      refine ⟨rfl, rfl, funext fun k ↦ ?_⟩
      change uSeq (k + 1) k = K (fun l ↦ r l + y l) k
      rw [huSeq_succ k]
      refine hK (k + 1) _ _ (fun l hl ↦ ?_) k (Nat.lt_succ_self k)
      simp only [y, DiscreteLTI.outTraj_def, hD, map_zero, LinearMap.zero_apply, add_zero]
      congr 2
      refine P.stateTraj_congr x₀ fun j hj ↦ ?_
      change s j - uSeq k j = s j - uSeq (j + 1) j
      rw [hstab_le (Nat.lt_succ_self j) (lt_of_lt_of_le hj (Nat.lt_succ_iff.mp hl))]
    refine ⟨(x, u, y), hSol, fun sol' hSol' ↦ Prod.ext (funext fun k ↦ ?_)
      (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_))⟩
    · exact (closedLoop_congr_of_D_eq_zero hD hK hSol' hSol k fun _ _ ↦ ⟨rfl, rfl⟩).1 k le_rfl
    · exact ((closedLoop_congr_of_D_eq_zero hD hK hSol' hSol (k + 1)
        fun _ _ ↦ ⟨rfl, rfl⟩).2 k (Nat.lt_succ_self k)).2
    · exact ((closedLoop_congr_of_D_eq_zero hD hK hSol' hSol (k + 1)
        fun _ _ ↦ ⟨rfl, rfl⟩).2 k (Nat.lt_succ_self k)).1
  refine ⟨hExU, fun N w w' hw k hk ↦ ?_⟩
  have hSol := isClosedLoopSol_of_existsUnique (hExU 0 (fun j ↦ (w j).fst) (fun j ↦ (w j).snd))
  have hSol' := isClosedLoopSol_of_existsUnique (hExU 0 (fun j ↦ (w' j).fst) (fun j ↦ (w' j).snd))
  have hyu := (closedLoop_congr_of_D_eq_zero hD hK hSol hSol' N fun j hj ↦
    ⟨congrArg WithLp.fst (hw j hj), congrArg WithLp.snd (hw j hj)⟩).2 k hk
  exact (WithLp.ofLp_injective 2) (Prod.ext hyu.2 hyu.1)

/-- Internal stability of $[P, K]$: well-posedness and $x_k \to 0$ as $k \to \infty$ for every
initial state $x_0$ under zero exogenous inputs $(r, s) = (0, 0)$. -/
def IsInternallyStable (P : DiscreteLTI d p q)
    (K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p))) : Prop :=
  IsWellPosed P K ∧ ∀ x₀, Filter.Tendsto (closedLoopState P K x₀ 0 0) Filter.atTop (nhds 0)

/-- Exponential stability of $[P, K]$ with rate $\rho \in (0, 1)$: well-posedness and existence of
$c > 0$ with $\|x_k\|_2 \le c \rho^k \|x_0\|_2$ for all $x_0$ and $k \ge 0$ when $r = s = 0$. -/
def IsExpStableWithRate (P : DiscreteLTI d p q)
    (K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p))) (ρ : ℝ) : Prop :=
  IsWellPosed P K ∧ ρ ∈ Set.Ioo 0 1 ∧
    ∃ c > 0, ∀ x₀ k, ‖closedLoopState P K x₀ 0 0 k‖ ≤ c * ρ ^ k * ‖x₀‖

/-- Exponential stability with rate $\rho \in (0, 1)$ implies internal stability. -/
theorem IsExpStableWithRate.isInternallyStable {P : DiscreteLTI d p q}
    {K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p))} {ρ : ℝ}
    (hExp : IsExpStableWithRate P K ρ) : IsInternallyStable P K := by
  obtain ⟨hWP, hρ, c, _, hc⟩ := hExp
  refine ⟨hWP, fun x₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simp only [sub_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (hc x₀)
    (by simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul c).mul_const ‖x₀‖)

/-- Bounded-input-bounded-output (BIBO) stability of $[P, K]$: well-posedness and bounded causality
of `closedLoopIOMap P K`. -/
def IsBIBOStable (P : DiscreteLTI d p q)
    (K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p))) : Prop :=
  IsWellPosed P K ∧ IsBoundedCausal (closedLoopIOMap P K)

private lemma norm_sq_withLp_two {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] (z : WithLp 2 (α × β)) :
    ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := by
  have hnn : 0 ≤ ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [WithLp.prod_norm_eq_of_nat 2 (by norm_num) z, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hnn]
  norm_num

/-- Discrete-time $\ell_2$ small-gain theorem: if $[P, K]$ is well-posed, `P.ioMap` and $K$ are
bounded causal operators, and `operatorGain K * operatorGain P.ioMap < 1`, then $[P, K]$ is BIBO
stable. -/
theorem small_gain_bibo {d p q : ℕ} {P : DiscreteLTI d p q}
    {K : (ℕ → EuclideanSpace ℝ (Fin q)) → (ℕ → EuclideanSpace ℝ (Fin p))}
    (hWP : IsWellPosed P K)
    (hP : IsBoundedCausal P.ioMap)
    (hK : IsBoundedCausal K)
    (hGain : operatorGain K * operatorGain P.ioMap < 1) :
    IsBIBOStable P K := by
  set γP := operatorGain P.ioMap; set γK := operatorGain K
  have hγP : 0 ≤ γP := operatorGain_nonneg _; have hγK : 0 ≤ γK := operatorGain_nonneg _
  set δ := 1 - γK * γP; have hδ : 0 < δ := sub_pos.mpr hGain
  let Cu : ℝ := (γK + γK * γP) / δ; let Cy : ℝ := γP * (1 + Cu); let γ : ℝ := Cu + Cy
  have hCu : 0 ≤ Cu := div_nonneg (by positivity) hδ.le
  have hγ : 0 ≤ γ := add_nonneg hCu (mul_nonneg hγP (by linarith))
  have hTruncBound : ∀ w : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)),
      IsL2Seq w → ∀ N : ℕ, truncL2Norm N (closedLoopIOMap P K w) ≤ γ * l2Norm w := by
    intro w hw N
    let r : ℕ → EuclideanSpace ℝ (Fin q) := fun k ↦ (w k).fst
    let s : ℕ → EuclideanSpace ℝ (Fin p) := fun k ↦ (w k).snd
    let u := closedLoopInput P K 0 r s; let y := closedLoopOutput P K 0 r s
    have hSol : IsClosedLoopSol P K 0 r s (closedLoopState P K 0 r s) u y :=
      isClosedLoopSol_closedLoop hWP 0 r s
    have hy_eq : y = P.ioMap (s - u) := hSol.2.1
    have hu_eq : u = K (r + y) := hSol.2.2
    have hRN : truncL2Norm N r ≤ l2Norm w :=
      (Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ by
        linarith [norm_sq_withLp_two (w k), sq_nonneg ‖(w k).snd‖])).trans
        (truncL2Norm_le_l2Norm hw N)
    have hSN : truncL2Norm N s ≤ l2Norm w :=
      (Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ by
        linarith [norm_sq_withLp_two (w k), sq_nonneg ‖(w k).fst‖])).trans
        (truncL2Norm_le_l2Norm hw N)
    have hY : truncL2Norm N y ≤ γP * (truncL2Norm N s + truncL2Norm N u) := by
      rw [hy_eq]
      exact (truncL2Norm_apply_le_operatorGain hP N (s - u)).trans
        (mul_le_mul_of_nonneg_left (truncL2Norm_sub_le N s u) hγP)
    have hU : truncL2Norm N u ≤ γK * (truncL2Norm N r + truncL2Norm N y) := by
      rw [hu_eq]
      exact (truncL2Norm_apply_le_operatorGain hK N (r + y)).trans
        (mul_le_mul_of_nonneg_left (truncL2Norm_add_le N r y) hγK)
    have hU_closed : δ * truncL2Norm N u ≤ (γK + γK * γP) * l2Norm w := by
      have h1 := hU.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hY) hγK)
      have h2 : γK * truncL2Norm N r + γK * γP * truncL2Norm N s ≤ (γK + γK * γP) * l2Norm w := by
        nlinarith [mul_le_mul_of_nonneg_left hRN hγK,
          mul_le_mul_of_nonneg_left hSN (mul_nonneg hγK hγP)]
      linarith
    have hU_le : truncL2Norm N u ≤ Cu * l2Norm w := by
      rw [show Cu * l2Norm w = ((γK + γK * γP) * l2Norm w) / δ by simp [Cu, div_mul_eq_mul_div],
        le_div_iff₀ hδ, mul_comm]
      exact hU_closed
    have hY_le : truncL2Norm N y ≤ Cy * l2Norm w :=
      (hY.trans (mul_le_mul_of_nonneg_left (add_le_add hSN hU_le) hγP)).trans_eq
        (by simp [Cy]; ring)
    have hstack : truncL2Norm N (closedLoopIOMap P K w) ≤ truncL2Norm N u + truncL2Norm N y := by
      rw [← Real.sqrt_sq (add_nonneg (truncL2Norm_nonneg _ _) (truncL2Norm_nonneg _ _))]
      apply Real.sqrt_le_sqrt
      have hsum_eq : (∑ k ∈ Finset.range N, ‖closedLoopIOMap P K w k‖ ^ 2) =
          truncL2Norm N u ^ 2 + truncL2Norm N y ^ 2 := by
        simp_rw [norm_sq_withLp_two, closedLoopIOMap_fst, closedLoopIOMap_snd]
        rw [Finset.sum_add_distrib, ← truncL2Norm_sq, ← truncL2Norm_sq]
      rw [hsum_eq]; nlinarith [truncL2Norm_nonneg N u, truncL2Norm_nonneg N y]
    exact (hstack.trans (add_le_add hU_le hY_le)).trans_eq (add_mul Cu Cy (l2Norm w)).symm
  exact ⟨hWP, hWP.2, fun w hw ↦ isL2Seq_of_forall_truncL2Norm_le (hTruncBound w hw),
    ⟨γ, hγ, fun w hw ↦ l2Norm_le_of_forall_truncL2Norm_le (hTruncBound w hw)⟩⟩

private lemma isClosedLoopSol_iff_expModified {P : DiscreteLTI d p q}
    {φ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : ρ ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (r : ℕ → EuclideanSpace ℝ (Fin q)) (s : ℕ → EuclideanSpace ℝ (Fin p))
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (u : ℕ → EuclideanSpace ℝ (Fin p))
    (y : ℕ → EuclideanSpace ℝ (Fin q)) :
    IsClosedLoopSol P (memorylessOp φ) x₀ r s x u y ↔
      IsClosedLoopSol (P.expScale ρ) (expModifiedMemoryless φ ρ) x₀
        (rhoMinus ρ r) (rhoMinus ρ s) (rhoMinus ρ x) (rhoMinus ρ u) (rhoMinus ρ y) := by
  have hsub : (fun k ↦ rhoMinus ρ s k - rhoMinus ρ u k) = rhoMinus ρ (fun k ↦ s k - u k) := by
    funext k; simp [rhoMinus_apply, smul_sub]
  simp only [IsClosedLoopSol, hsub, P.stateTraj_expScale_rhoMinus, P.outTraj_expScale_rhoMinus]
  refine ⟨fun ⟨hx, hy, hu⟩ ↦ ⟨congrArg (rhoMinus ρ) hx, congrArg (rhoMinus ρ) hy, ?_⟩,
    fun ⟨hx, hy, hu⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · funext k; rw [hu]; simp only [rhoMinus_apply, memorylessOp_apply, expModifiedMemoryless_apply]
    congr 2
    rw [smul_add, smul_smul, smul_smul, ← mul_pow, mul_inv_cancel₀ hρ, one_pow, one_smul, one_smul]
  · rw [← rhoPlus_rhoMinus hρ x, hx, rhoPlus_rhoMinus hρ]
  · rw [← rhoPlus_rhoMinus hρ y, hy, rhoPlus_rhoMinus hρ]
  · funext k
    have hk' := congrArg (fun z ↦ (ρ ^ k) • z) (congrFun hu k)
    simp only [rhoMinus_apply, expModifiedMemoryless_apply, smul_smul, ← mul_pow,
      mul_inv_cancel₀ hρ, one_pow, one_smul] at hk'
    rw [hk', memorylessOp_apply]; congr 2
    rw [smul_add, smul_smul, smul_smul, ← mul_pow, mul_inv_cancel₀ hρ, one_pow, one_smul, one_smul]

private lemma isWellPosed_of_expModified {P : DiscreteLTI d p q}
    {φ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : ρ ≠ 0)
    (hWPm : IsWellPosed (P.expScale ρ) (expModifiedMemoryless φ ρ)) :
    IsWellPosed P (memorylessOp φ) := by
  have hExU : ∀ x₀ r s, ∃! sol : (ℕ → EuclideanSpace ℝ (Fin d)) ×
      (ℕ → EuclideanSpace ℝ (Fin p)) × (ℕ → EuclideanSpace ℝ (Fin q)),
      IsClosedLoopSol P (memorylessOp φ) x₀ r s sol.1 sol.2.1 sol.2.2 := by
    intro x₀ r s
    obtain ⟨solm, hSolm, hUniqm⟩ := hWPm.1 x₀ (rhoMinus ρ r) (rhoMinus ρ s)
    refine ⟨(rhoPlus ρ solm.1, rhoPlus ρ solm.2.1, rhoPlus ρ solm.2.2), ?_, ?_⟩
    · change IsClosedLoopSol P (memorylessOp φ) x₀ r s
        (rhoPlus ρ solm.1) (rhoPlus ρ solm.2.1) (rhoPlus ρ solm.2.2)
      rw [isClosedLoopSol_iff_expModified hρ]; simpa [rhoMinus_rhoPlus hρ] using hSolm
    · intro sol' hSol'
      change IsClosedLoopSol P (memorylessOp φ) x₀ r s sol'.1 sol'.2.1 sol'.2.2 at hSol'
      rw [isClosedLoopSol_iff_expModified hρ] at hSol'
      have heq := hUniqm (rhoMinus ρ sol'.1, rhoMinus ρ sol'.2.1, rhoMinus ρ sol'.2.2) hSol'
      have h1 := congrArg (rhoPlus ρ ∘ Prod.fst) heq
      have h2 := congrArg (rhoPlus ρ ∘ Prod.fst ∘ Prod.snd) heq
      have h3 := congrArg (rhoPlus ρ ∘ Prod.snd ∘ Prod.snd) heq
      simp only [Function.comp_apply, rhoPlus_rhoMinus hρ] at h1 h2 h3
      exact Prod.ext h1 (Prod.ext h2 h3)
  refine ⟨hExU, fun N w w' hw k hk ↦ ?_⟩
  let wm : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) :=
    fun j ↦ WithLp.toLp 2 (rhoMinus ρ (fun l ↦ (w l).fst) j, rhoMinus ρ (fun l ↦ (w l).snd) j)
  let wm' : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) :=
    fun j ↦ WithLp.toLp 2 (rhoMinus ρ (fun l ↦ (w' l).fst) j, rhoMinus ρ (fun l ↦ (w' l).snd) j)
  have hcm := hWPm.2 N wm wm' (fun j hj ↦ by simp only [wm, wm', rhoMinus_apply, hw j hj]) k hk
  have hSol := isClosedLoopSol_of_existsUnique (hExU 0 (fun j ↦ (w j).fst) (fun j ↦ (w j).snd))
  have hSol' := isClosedLoopSol_of_existsUnique (hExU 0 (fun j ↦ (w' j).fst) (fun j ↦ (w' j).snd))
  have hSol_m := ((isClosedLoopSol_iff_expModified hρ 0 _ _ _ _ _).mp hSol).eq_closedLoop hWPm
  have hSol'_m := ((isClosedLoopSol_iff_expModified hρ 0 _ _ _ _ _).mp hSol').eq_closedLoop hWPm
  have hu_eq : closedLoopInput P (memorylessOp φ) 0 (fun j ↦ (w j).fst) (fun j ↦ (w j).snd) k =
      closedLoopInput P (memorylessOp φ) 0 (fun j ↦ (w' j).fst) (fun j ↦ (w' j).snd) k := by
    have h1 := congrArg (rhoPlus ρ) hSol_m.2.1; have h2 := congrArg (rhoPlus ρ) hSol'_m.2.1
    rw [rhoPlus_rhoMinus hρ] at h1 h2; rw [h1, h2]
    exact congrArg (fun z ↦ (ρ ^ k) • z.fst) hcm
  have hy_eq : closedLoopOutput P (memorylessOp φ) 0 (fun j ↦ (w j).fst) (fun j ↦ (w j).snd) k =
      closedLoopOutput P (memorylessOp φ) 0 (fun j ↦ (w' j).fst) (fun j ↦ (w' j).snd) k := by
    have h1 := congrArg (rhoPlus ρ) hSol_m.2.2; have h2 := congrArg (rhoPlus ρ) hSol'_m.2.2
    rw [rhoPlus_rhoMinus hρ] at h1 h2; rw [h1, h2]
    exact congrArg (fun z ↦ (ρ ^ k) • z.snd) hcm
  exact (WithLp.ofLp_injective 2) (Prod.ext hu_eq hy_eq)

private lemma phi_zero_of_expModified_bibo {P : DiscreteLTI d p q}
    {φ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ}
    (hBIBO : IsBIBOStable (P.expScale ρ) (expModifiedMemoryless φ ρ)) :
    φ 0 = 0 := by
  let w0 : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) := 0
  have hw0 : IsL2Seq w0 := isL2Seq_zero
  have hnorm_le :
      ‖closedLoopIOMap (P.expScale ρ) (expModifiedMemoryless φ ρ) w0 0‖ ≤ 0 := by
    calc
      ‖closedLoopIOMap (P.expScale ρ) (expModifiedMemoryless φ ρ) w0 0‖
        ≤ l2Norm (closedLoopIOMap (P.expScale ρ) (expModifiedMemoryless φ ρ) w0) :=
          norm_apply_le_l2Norm (hBIBO.2.2.1 w0 hw0) 0
      _ ≤ operatorGain (closedLoopIOMap (P.expScale ρ) (expModifiedMemoryless φ ρ)) *
            l2Norm w0 :=
          l2Norm_apply_le_operatorGain hBIBO.2 hw0
      _ = 0 := by simp [w0]
  have hz0 : closedLoopIOMap (P.expScale ρ) (expModifiedMemoryless φ ρ) w0 0 = 0 :=
    norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg _))
  have hu0 : closedLoopInput (P.expScale ρ) (expModifiedMemoryless φ ρ) 0 0 0 0 = 0 :=
    congrArg WithLp.fst hz0
  have hy0 : closedLoopOutput (P.expScale ρ) (expModifiedMemoryless φ ρ) 0 0 0 0 = 0 :=
    congrArg WithLp.snd hz0
  have hsol0 := congrFun (isClosedLoopSol_closedLoop hBIBO.1 0 0 0).2.2 0
  rw [hu0, expModifiedMemoryless_apply] at hsol0
  simpa [hy0] using hsol0.symm

/-- Boczar–Lessard–Recht exponential stability conversion theorem: if $P$ is a minimal LTI
realization, $\rho \in (0, 1)$, and the exponentially modified interconnection
`[P.expScale ρ, expModifiedMemoryless φ ρ]` is BIBO stable, then `[P, memorylessOp φ]` is
exponentially stable with rate $\rho$. -/
theorem exp_stable_of_expModified_bibo {d p q : ℕ} {P : DiscreteLTI d p q}
    {φ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ}
    (hMin : P.IsMinimal) (hρ : ρ ∈ Set.Ioo 0 1)
    (hBIBO : IsBIBOStable (P.expScale ρ) (expModifiedMemoryless φ ρ)) :
    IsExpStableWithRate P (memorylessOp φ) ρ := by
  have hφ0 : φ 0 = 0 := phi_zero_of_expModified_bibo hBIBO
  have hρ0 : 0 < ρ := hρ.1; have hρ1 : ρ < 1 := hρ.2; have hρne : ρ ≠ 0 := hρ0.ne'
  have hWP : IsWellPosed P (memorylessOp φ) := isWellPosed_of_expModified hρne hBIBO.1
  have hWc : (Matrix.controllabilityGramian P.A P.B d).PosDef := by
    simpa [Fintype.card_fin] using
      Matrix.isControllable_iff_posDef_controllabilityGramian_card.mp hMin.1
  let Winv : Matrix (Fin d) (Fin d) ℝ := (Matrix.controllabilityGramian P.A P.B d)⁻¹
  let steerLin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin d → EuclideanSpace ℝ (Fin p)) :=
    { toFun := fun x₀ j ↦ (EuclideanSpace.equiv (Fin p) ℝ).symm
        (Matrix.gramianSteeringControl P.A P.B d (Winv *ᵥ EuclideanSpace.equiv (Fin d) ℝ x₀) j)
      map_add' := fun _ _ ↦ by funext j; ext i; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by funext j; ext i; simp [Matrix.mulVec_smul] }
  let wExt (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin p) :=
    fun k ↦ if h : k < d then steerLin x₀ ⟨k, h⟩ else 0
  have hwExt_eq : ∀ x₀ k, EuclideanSpace.equiv (Fin p) ℝ (wExt x₀ k) =
      Matrix.gramianSteeringControl P.A P.B d (Winv *ᵥ EuclideanSpace.equiv (Fin d) ℝ x₀) k := by
    intro x₀ k; by_cases hk : k < d
    · simp only [wExt, hk, ↓reduceDIte, steerLin]; rfl
    · simp [wExt, hk, Matrix.gramianSteeringControl_of_le _ _ _ _ (le_of_not_gt hk)]
  have hwExt_steer : ∀ x₀, P.stateTraj 0 (wExt x₀) d = x₀ := fun x₀ ↦ by
    apply (EuclideanSpace.equiv (Fin d) ℝ).injective
    rw [P.equiv_stateTraj]; simp_rw [hwExt_eq x₀]
    simpa [Winv] using Matrix.controlTrajectory_gramianSteeringControl_inv hWc 0
      (EuclideanSpace.equiv (Fin d) ℝ x₀)
  have hout0_add : ∀ u v k, P.outTraj 0 (u + v) k = P.outTraj 0 u k + P.outTraj 0 v k := by
    intro u v k; apply (EuclideanSpace.equiv (Fin q) ℝ).injective
    have htr := Matrix.controlTrajectory_add P.A P.B 0 0
      (fun l ↦ EuclideanSpace.equiv (Fin p) ℝ (u l))
      (fun l ↦ EuclideanSpace.equiv (Fin p) ℝ (v l)) k
    simp only [add_zero] at htr
    rw [P.equiv_outTraj, map_add, P.equiv_outTraj, P.equiv_outTraj, P.equiv_stateTraj,
      P.equiv_stateTraj, P.equiv_stateTraj, map_zero,
      show (fun j ↦ EuclideanSpace.equiv (Fin p) ℝ ((u + v) j)) =
        (fun l ↦ EuclideanSpace.equiv (Fin p) ℝ (u l)) +
        (fun l ↦ EuclideanSpace.equiv (Fin p) ℝ (v l)) from rfl,
      htr, Matrix.mulVec_add, Pi.add_apply, map_add, Matrix.mulVec_add]; abel
  have hout0_smul : ∀ (a : ℝ) u k, P.outTraj 0 (a • u) k = a • P.outTraj 0 u k := by
    intro a u k; apply (EuclideanSpace.equiv (Fin q) ℝ).injective
    have htr := Matrix.controlTrajectory_smul P.A P.B a 0
      (fun l ↦ EuclideanSpace.equiv (Fin p) ℝ (u l)) k
    simp only [smul_zero] at htr
    rw [P.equiv_outTraj, map_smul, P.equiv_outTraj, P.equiv_stateTraj, P.equiv_stateTraj, map_zero,
      show (fun j ↦ EuclideanSpace.equiv (Fin p) ℝ ((a • u) j)) =
        a • fun l ↦ EuclideanSpace.equiv (Fin p) ℝ (u l) from rfl,
      htr, Matrix.mulVec_smul, Pi.smul_apply, map_smul, Matrix.mulVec_smul, smul_add]
  let inWinLin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      (Fin d → WithLp 2 (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p))) :=
    { toFun := fun x₀ j ↦ WithLp.toLp 2
        (-(((ρ⁻¹) ^ (j : ℕ)) • P.outTraj 0 (wExt x₀) j), ((ρ⁻¹) ^ (j : ℕ)) • steerLin x₀ j)
      map_add' := fun x₁ x₂ ↦ by
        funext j
        have hw : wExt (x₁ + x₂) = wExt x₁ + wExt x₂ := by
          funext k; by_cases hk : k < d <;> simp [wExt, hk]
        refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
        · simp [hw, hout0_add, smul_add]; abel
        · simp [smul_add]
      map_smul' := fun a x₁ ↦ by
        funext j
        have hw : wExt (a • x₁) = a • wExt x₁ := by
          funext k; by_cases hk : k < d <;> simp [wExt, hk]
        refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
        · simp [hw, hout0_smul, smul_comm ((ρ ^ (j : ℕ))⁻¹) a]
        · simp [smul_comm ((ρ ^ (j : ℕ))⁻¹) a] }
  let inWinCLM := inWinLin.toContinuousLinearMap
  set γcl := operatorGain (closedLoopIOMap (P.expScale ρ) (expModifiedMemoryless φ ρ))
  let C_io : ℝ := γcl * Real.sqrt d * ‖inWinCLM‖ * ρ ^ d
  have hC_io_nn : 0 ≤ C_io := mul_nonneg
    (mul_nonneg (mul_nonneg (operatorGain_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _))
    (pow_nonneg hρ0.le d)
  have huy_bound : ∀ x₀ k,
      ‖closedLoopInput P (memorylessOp φ) x₀ 0 0 k‖ ≤ C_io * ρ ^ k * ‖x₀‖ ∧
        ‖closedLoopOutput P (memorylessOp φ) x₀ 0 0 k‖ ≤ C_io * ρ ^ k * ‖x₀‖ := by
    intro x₀ k
    let x := closedLoopState P (memorylessOp φ) x₀ 0 0
    let u := closedLoopInput P (memorylessOp φ) x₀ 0 0
    let y := closedLoopOutput P (memorylessOp φ) x₀ 0 0
    have hSol : IsClosedLoopSol P (memorylessOp φ) x₀ 0 0 x u y :=
      isClosedLoopSol_closedLoop hWP x₀ 0 0
    let sExt := wExt x₀
    let uExt : ℕ → EuclideanSpace ℝ (Fin p) := fun t ↦ if t < d then 0 else u (t - d)
    let zExt := P.stateTraj 0 fun t ↦ sExt t - uExt t
    let yExt := P.outTraj 0 fun t ↦ sExt t - uExt t
    let rExt : ℕ → EuclideanSpace ℝ (Fin q) := fun t ↦ if t < d then -yExt t else 0
    have hz_d : zExt d = x₀ :=
      (P.stateTraj_congr 0 fun t ht ↦ by simp [sExt, uExt, ht]).trans (hwExt_steer x₀)
    have hz_shift : ∀ j, zExt (d + j) = x j := fun j ↦ by
      apply (EuclideanSpace.equiv (Fin d) ℝ).injective
      change EuclideanSpace.equiv (Fin d) ℝ (P.stateTraj 0 (fun t ↦ sExt t - uExt t) (d + j)) = _
      rw [P.equiv_stateTraj, Matrix.controlTrajectory_add_time, ← P.equiv_stateTraj]
      change Matrix.controlTrajectory P.A P.B (EuclideanSpace.equiv (Fin d) ℝ (zExt d)) _ j = _
      rw [hz_d, hSol.1, P.equiv_stateTraj]
      exact Matrix.controlTrajectory_congr fun l _ ↦ by
        simp [sExt, wExt, uExt, show ¬ d + l < d by omega]
    have hy_shift : ∀ j, yExt (d + j) = y j := fun j ↦ by
      change Matrix.toEuclideanLin P.C (zExt (d + j)) +
        Matrix.toEuclideanLin P.D (sExt (d + j) - uExt (d + j)) = y j
      rw [hz_shift j, hSol.2.1, DiscreteLTI.outTraj_def, ← hSol.1]
      simp [sExt, wExt, uExt, show ¬ d + j < d by omega]
    have hSolExt : IsClosedLoopSol P (memorylessOp φ) 0 rExt sExt zExt uExt yExt := by
      refine ⟨rfl, rfl, funext fun t ↦ ?_⟩
      by_cases ht : t < d
      · simp [rExt, uExt, ht, hφ0]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ht)
        have hu_j : u j = φ (y j) := by simpa [memorylessOp_apply] using congrFun hSol.2.2 j
        simp [rExt, uExt, show ¬ d + j < d by omega, hy_shift j, hu_j]
    have hSolMod := ((isClosedLoopSol_iff_expModified hρne 0 rExt sExt zExt uExt yExt).mp
      hSolExt).eq_closedLoop hBIBO.1
    let wm : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) :=
      fun t ↦ WithLp.toLp 2 (rhoMinus ρ rExt t, rhoMinus ρ sExt t)
    have hwm_ge : ∀ t ≥ d, wm t = 0 := fun t ht ↦
      (WithLp.ofLp_injective 2) (Prod.ext (by simp [wm, rExt, not_lt_of_ge ht, rhoMinus_apply])
        (by simp [wm, sExt, wExt, not_lt_of_ge ht, rhoMinus_apply]))
    have hwm_lt : ∀ t : Fin d, wm t = inWinCLM x₀ t := fun t ↦ by
      have hy_t : yExt t = P.outTraj 0 (wExt x₀) t := by
        simp only [yExt, DiscreteLTI.outTraj_def]
        have h1 : sExt t - uExt t = wExt x₀ t := by simp [sExt, uExt, t.isLt]
        have h2 : P.stateTraj 0 (fun l ↦ sExt l - uExt l) t = P.stateTraj 0 (wExt x₀) t :=
          P.stateTraj_congr 0 fun l hl ↦ by simp [sExt, uExt, lt_trans hl t.isLt]
        rw [h1, h2]
      exact (WithLp.ofLp_injective 2) (Prod.ext
        (by simp [wm, rExt, t.isLt, hy_t, rhoMinus_apply, inWinCLM, inWinLin])
        (by simp [wm, sExt, wExt, t.isLt, rhoMinus_apply, inWinCLM, inWinLin]))
    have hwm_l2 : IsL2Seq wm := isL2Seq_of_forall_ge_eq_zero hwm_ge
    have hwm_norm : l2Norm wm ≤ Real.sqrt d * ‖inWinCLM‖ * ‖x₀‖ := by
      rw [l2Norm_eq_truncL2Norm_of_forall_ge_eq_zero hwm_ge, truncL2Norm_def,
        ← Fin.sum_univ_eq_sum_range]
      have hsum : ∑ t : Fin d, ‖wm t‖ ^ 2 ≤ (d : ℝ) * (‖inWinCLM‖ * ‖x₀‖) ^ 2 :=
        (Finset.sum_le_sum (g := fun _ : Fin d ↦ (‖inWinCLM‖ * ‖x₀‖) ^ 2) fun t _ ↦ by
          rw [hwm_lt t]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_le_pi_norm (inWinCLM x₀) t).trans (inWinCLM.le_opNorm x₀)) 2).trans_eq (by simp)
      refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg d),
        Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; ring
    have hout_pt : ‖closedLoopIOMap (P.expScale ρ) (expModifiedMemoryless φ ρ) wm (d + k)‖ ≤
        γcl * (Real.sqrt d * ‖inWinCLM‖ * ‖x₀‖) :=
      (norm_apply_le_l2Norm (hBIBO.2.2.1 wm hwm_l2) (d + k)).trans
        ((l2Norm_apply_le_operatorGain hBIBO.2 hwm_l2).trans
          (mul_le_mul_of_nonneg_left hwm_norm (operatorGain_nonneg _)))
    have hpair_sq := norm_sq_withLp_two
      (closedLoopIOMap (P.expScale ρ) (expModifiedMemoryless φ ρ) wm (d + k))
    have hwm_fst : (fun j ↦ (wm j).fst) = rhoMinus ρ rExt := rfl
    have hwm_snd : (fun j ↦ (wm j).snd) = rhoMinus ρ sExt := rfl
    have hu_dk : (closedLoopIOMap (P.expScale ρ) (expModifiedMemoryless φ ρ) wm (d + k)).fst =
        ((ρ⁻¹) ^ (d + k)) • u k := by
      rw [closedLoopIOMap_fst, hwm_fst, hwm_snd, ← hSolMod.2.1]
      simp [rhoMinus_apply, uExt, show ¬ d + k < d by omega]
    have hy_dk : (closedLoopIOMap (P.expScale ρ) (expModifiedMemoryless φ ρ) wm (d + k)).snd =
        ((ρ⁻¹) ^ (d + k)) • y k := by
      rw [closedLoopIOMap_snd, hwm_fst, hwm_snd, ← hSolMod.2.2]; simp [rhoMinus_apply, hy_shift k]
    have hscale : ∀ {v : ℝ}, 0 ≤ v → ((ρ⁻¹) ^ (d + k) * v) ^ 2 ≤
        ‖closedLoopIOMap (P.expScale ρ) (expModifiedMemoryless φ ρ) wm (d + k)‖ ^ 2 →
        v ≤ C_io * ρ ^ k * ‖x₀‖ := fun {v} hv hsq ↦ by
      have h1 : (ρ⁻¹) ^ (d + k) * v ≤ γcl * (Real.sqrt d * ‖inWinCLM‖ * ‖x₀‖) :=
        ((sq_le_sq₀ (mul_nonneg (pow_nonneg (inv_nonneg.mpr hρ0.le) _) hv)
          (norm_nonneg _)).mp hsq).trans hout_pt
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_pos hρ0 (d + k)).le
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hρne, one_pow, one_mul] at h2
      exact h2.trans_eq (by simp only [C_io, pow_add]; ring)
    refine ⟨hscale (norm_nonneg _) ?_, hscale (norm_nonneg _) ?_⟩
    · have hf : ‖(closedLoopIOMap (P.expScale ρ) (expModifiedMemoryless φ ρ) wm (d + k)).fst‖ =
          (ρ⁻¹) ^ (d + k) * ‖u k‖ := by
        rw [hu_dk, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hρ0.le) _)]
      linarith [hpair_sq,
        sq_nonneg ‖(closedLoopIOMap (P.expScale ρ) (expModifiedMemoryless φ ρ) wm (d + k)).snd‖,
        congrArg (· ^ 2) hf]
    · have hs : ‖(closedLoopIOMap (P.expScale ρ) (expModifiedMemoryless φ ρ) wm (d + k)).snd‖ =
          (ρ⁻¹) ^ (d + k) * ‖y k‖ := by
        rw [hy_dk, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hρ0.le) _)]
      linarith [hpair_sq,
        sq_nonneg ‖(closedLoopIOMap (P.expScale ρ) (expModifiedMemoryless φ ρ) wm (d + k)).fst‖,
        congrArg (· ^ 2) hs]
  let obsLin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin d → EuclideanSpace ℝ (Fin q)) :=
    { toFun := fun z j ↦ Matrix.toEuclideanLin (P.C * P.A ^ (j : ℕ)) z
      map_add' := fun _ _ ↦ by funext j; ext i; simp
      map_smul' := fun _ _ ↦ by funext j; ext i; simp }
  have hobs_ker : LinearMap.ker obsLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro z hz
    have hmem : EuclideanSpace.equiv (Fin d) ℝ z ∈ Matrix.unobservableSubmoduleUpTo P.A P.C d :=
      Matrix.mem_unobservableSubmoduleUpTo_iff.mpr fun j hj ↦
        congrArg WithLp.ofLp (congrFun hz ⟨j, hj⟩)
    have hbot : Matrix.unobservableSubmoduleUpTo P.A P.C d = ⊥ := by
      simpa [Fintype.card_fin] using
        Matrix.isObservable_iff_unobservableSubmoduleUpTo_card.mp hMin.2
    rw [hbot, Submodule.mem_bot] at hmem
    exact (EuclideanSpace.equiv (Fin d) ℝ).injective hmem
  obtain ⟨K_obs, _, hK_obs⟩ := obsLin.exists_antilipschitzWith hobs_ker
  let reconLin :
      ((Fin d → EuclideanSpace ℝ (Fin q)) × (Fin d → EuclideanSpace ℝ (Fin p))) →ₗ[ℝ]
        (Fin d → EuclideanSpace ℝ (Fin q)) :=
    { toFun := fun yu j ↦ yu.1 j + Matrix.toEuclideanLin P.D (yu.2 j) +
        ∑ l ∈ Finset.attach (Finset.range (j : ℕ)),
          Matrix.toEuclideanLin (P.C * (P.A ^ ((j : ℕ) - 1 - l.1) * P.B))
            (yu.2 ⟨l.1, lt_trans (Finset.mem_range.mp l.2) j.isLt⟩)
      map_add' := fun _ _ ↦ by funext j; ext i; simp [Finset.sum_add_distrib]; abel
      map_smul' := fun _ _ ↦ by funext j; ext i; simp [Finset.smul_sum, smul_add] }
  let reconCLM := reconLin.toContinuousLinearMap
  let c : ℝ := (K_obs : ℝ) * ‖reconCLM‖ * C_io + 1
  have hc_pos : 0 < c := by
    linarith [mul_nonneg (mul_nonneg K_obs.coe_nonneg (norm_nonneg reconCLM)) hC_io_nn]
  refine ⟨hWP, hρ, c, hc_pos, fun x₀ k ↦ ?_⟩
  let x := closedLoopState P (memorylessOp φ) x₀ 0 0
  let u := closedLoopInput P (memorylessOp φ) x₀ 0 0
  let y := closedLoopOutput P (memorylessOp φ) x₀ 0 0
  have hSol : IsClosedLoopSol P (memorylessOp φ) x₀ 0 0 x u y :=
    isClosedLoopSol_closedLoop hWP x₀ 0 0
  let yWin : Fin d → EuclideanSpace ℝ (Fin q) := fun j ↦ y (k + j)
  let uWin : Fin d → EuclideanSpace ℝ (Fin p) := fun j ↦ u (k + j)
  have hobs_eq : obsLin (x k) = reconCLM (yWin, uWin) := by
    funext j; apply (EuclideanSpace.equiv (Fin q) ℝ).injective
    have hx_kj : EuclideanSpace.equiv (Fin d) ℝ (x (k + j)) =
        Matrix.controlTrajectory P.A P.B (EuclideanSpace.equiv (Fin d) ℝ (x k))
          (fun l ↦ -EuclideanSpace.equiv (Fin p) ℝ (u (k + l))) j := by
      rw [hSol.1, P.equiv_stateTraj, Matrix.controlTrajectory_add_time, ← P.equiv_stateTraj,
        ← hSol.1]
      exact Matrix.controlTrajectory_congr fun l _ ↦ by simp
    have hshift : EuclideanSpace.equiv (Fin d) ℝ (x (k + j)) =
        (P.A ^ (j : ℕ)) *ᵥ EuclideanSpace.equiv (Fin d) ℝ (x k) -
          ∑ l ∈ Finset.range (j : ℕ),
            (P.A ^ ((j : ℕ) - 1 - l) * P.B) *ᵥ EuclideanSpace.equiv (Fin p) ℝ (u (k + l)) := by
      rw [hx_kj, Matrix.controlTrajectory_eq_pow_add_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ Matrix.mulVec_neg _ _)
    have hy_kj : EuclideanSpace.equiv (Fin q) ℝ (y (k + j)) =
        P.C *ᵥ EuclideanSpace.equiv (Fin d) ℝ (x (k + j)) -
          P.D *ᵥ EuclideanSpace.equiv (Fin p) ℝ (u (k + j)) := by
      rw [hSol.2.1, P.equiv_outTraj, ← hSol.1]; simp [sub_eq_add_neg, Matrix.mulVec_neg]
    have hCsum : P.C *ᵥ ∑ l ∈ Finset.range (j : ℕ),
        (P.A ^ ((j : ℕ) - 1 - l) * P.B) *ᵥ EuclideanSpace.equiv (Fin p) ℝ (u (k + l)) =
        ∑ l ∈ Finset.range (j : ℕ),
          (P.C * (P.A ^ ((j : ℕ) - 1 - l) * P.B)) *ᵥ
            EuclideanSpace.equiv (Fin p) ℝ (u (k + l)) := by
      change P.C.mulVecLin _ = _; rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mulVec_mulVec]
    have hCAx : (P.C * P.A ^ (j : ℕ)) *ᵥ EuclideanSpace.equiv (Fin d) ℝ (x k) =
        EuclideanSpace.equiv (Fin q) ℝ (y (k + j)) +
          P.D *ᵥ EuclideanSpace.equiv (Fin p) ℝ (u (k + j)) +
          ∑ l ∈ Finset.range (j : ℕ),
            (P.C * (P.A ^ ((j : ℕ) - 1 - l) * P.B)) *ᵥ
              EuclideanSpace.equiv (Fin p) ℝ (u (k + l)) := by
      rw [hy_kj, hshift, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hCsum]; abel
    have hRHS : EuclideanSpace.equiv (Fin q) ℝ (reconCLM (yWin, uWin) j) =
        EuclideanSpace.equiv (Fin q) ℝ (y (k + j)) +
          P.D *ᵥ EuclideanSpace.equiv (Fin p) ℝ (u (k + j)) +
          ∑ l ∈ Finset.range (j : ℕ),
            (P.C * (P.A ^ ((j : ℕ) - 1 - l) * P.B)) *ᵥ
              EuclideanSpace.equiv (Fin p) ℝ (u (k + l)) := by
      change EuclideanSpace.equiv (Fin q) ℝ
        (y (k + j) + Matrix.toEuclideanLin P.D (u (k + j)) +
          ∑ l ∈ Finset.attach (Finset.range (j : ℕ)),
            Matrix.toEuclideanLin (P.C * (P.A ^ ((j : ℕ) - 1 - l.1) * P.B)) (u (k + l.1))) = _
      rw [map_add, map_add, map_sum]
      congr 1
      exact Finset.sum_attach (Finset.range (j : ℕ)) fun l ↦
        (P.C * (P.A ^ ((j : ℕ) - 1 - l) * P.B)) *ᵥ EuclideanSpace.equiv (Fin p) ℝ (u (k + l))
    exact hCAx.trans hRHS.symm
  have hpow_win : ∀ j : Fin d, C_io * ρ ^ (k + j) * ‖x₀‖ ≤ C_io * ρ ^ k * ‖x₀‖ := fun j ↦ by
    have h1 : ρ ^ (k + (j : ℕ)) ≤ ρ ^ k := by
      rw [pow_add]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0.le hρ1.le) (pow_nonneg hρ0.le k)).trans_eq
        (mul_one _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC_io_nn) (norm_nonneg x₀)
  have hBnd_nn : 0 ≤ C_io * ρ ^ k * ‖x₀‖ :=
    mul_nonneg (mul_nonneg hC_io_nn (pow_nonneg hρ0.le k)) (norm_nonneg x₀)
  have hpair_norm : ‖(yWin, uWin)‖ ≤ C_io * ρ ^ k * ‖x₀‖ := by
    rw [Prod.norm_def]
    exact max_le ((pi_norm_le_iff_of_nonneg hBnd_nn).mpr fun j ↦
        (huy_bound x₀ (k + j)).2.trans (hpow_win j))
      ((pi_norm_le_iff_of_nonneg hBnd_nn).mpr fun j ↦
        (huy_bound x₀ (k + j)).1.trans (hpow_win j))
  calc
    ‖x k‖ ≤ (K_obs : ℝ) * ‖reconCLM (yWin, uWin)‖ := by
      simpa [hobs_eq] using hK_obs.le_mul_norm (map_zero obsLin) (x k)
    _ ≤ (K_obs : ℝ) * (‖reconCLM‖ * (C_io * ρ ^ k * ‖x₀‖)) :=
      mul_le_mul_of_nonneg_left ((reconCLM.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hpair_norm (norm_nonneg _))) K_obs.coe_nonneg
    _ = ((K_obs : ℝ) * ‖reconCLM‖ * C_io) * ρ ^ k * ‖x₀‖ := by ring
    _ ≤ c * ρ ^ k * ‖x₀‖ := by
      have : 0 ≤ ρ ^ k * ‖x₀‖ := mul_nonneg (pow_nonneg hρ0.le k) (norm_nonneg x₀)
      dsimp [c]; nlinarith

end FeedbackInterconnection

end Papers.arxiv_2412_00659

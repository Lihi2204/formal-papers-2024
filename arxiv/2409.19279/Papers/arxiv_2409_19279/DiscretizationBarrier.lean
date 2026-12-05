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

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Papers.arxiv_2409_19279.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.Deriv

/-!
# Single-Loop Discretization Barrier

Formalization of Section 4 of Kushal Chakrabarti and
Mayank Baranwal, *Distributed Optimization via Energy Conservation Laws in Dilated Coordinates*
(`arXiv:2409.19279`). All theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2409_19279.SingleLoopPrimalDualAlg`: broad class of single-loop finite-memory
  primal--dual discretizations (`\eqref{eq:general-discrete-class}`,
  `\eqref{eq:general-primal-update}`, `\eqref{eq:general-dual-update}`).
- `Papers.arxiv_2409_19279.SingleLoopPrimalDualAlg.IsTrajectory`,
  `Papers.arxiv_2409_19279.SingleLoopPrimalDualAlg.runTrajectory`: trajectory predicate and
  recursive trajectory constructor from finite primal--dual initial histories.
- `Papers.arxiv_2409_19279.shiftedHuber`: horizon-dependent shifted Huber function $g_N$
  (`\eqref{eq:shifted-Huber}`) with convexity, $C^1$ regularity, $L_f$-smoothness, and unique
  global minimizer $x_\star = D$.
- `Papers.arxiv_2409_19279.SingleLoopPrimalDualAlg.consensus_preservation_of_zero_init`,
  `Papers.arxiv_2409_19279.shiftedHuber_deficit_lower_bound`: consensus invariance and scalar
  deficit bound $\mu_k \ge D - k\eta_N > D/2$ for $0 \le k \le N$.
- `Papers.arxiv_2409_19279.discrete_impossibility`: Theorem 2
  (`\label{thm:discrete-impossibility}`, `\eqref{eq:discrete-lower-bound}`), establishing the
  worst-case $\Omega(N^{-1})$ aggregate objective lower bound
  $\left|\sum_{i=1}^m f_i(x_i^N) - f_\star\right| \ge \frac{m L_f D^2}{8(N+1)}$.

## Source correspondence

- Section 4: single-loop finite-memory primal--dual
  discretization class (`\eqref{eq:general-discrete-class}`), shifted Huber objective $g_N$
  (`\eqref{eq:shifted-Huber}`), and Theorem 2 (`\label{thm:discrete-impossibility}`,
  `\eqref{eq:discrete-lower-bound}`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_19279

open Matrix PaperLib
open scoped InnerProductSpace

public section

/-! ### Single-loop finite-memory primal--dual discretization class -/

/-- Broad class of single-loop finite-memory primal--dual discretizations
(`\eqref{eq:general-discrete-class}`, `\eqref{eq:general-primal-update}`,
`\eqref{eq:general-dual-update}`) with primal memory $p \ge 0$, dual memory $q \ge 0$, doubly
stochastic mixing matrix $\mathsf{P} \in \mathbb{R}^{m \times m}$, linear consensus operator
$\mathsf{B}$ annihilating $\mathbf{1}_m \otimes z$, convex-combination extrapolation weights
$(\delta_{r,k}, \gamma_{r,k}, \nu_{r,k})$, and step sizes $0 \le \alpha_k \le 1/L_f$,
$\beta_k \ge 0$. -/
structure SingleLoopPrimalDualAlg (m d : ℕ) [NeZero m] (L_f : ℝ) where
  /-- Primal memory length $p \ge 0$. -/
  p : ℕ
  /-- Dual memory length $q \ge 0$. -/
  q : ℕ
  /-- Doubly stochastic mixing matrix $\mathsf{P} \in \mathbb{R}^{m \times m}$. -/
  Pmix : Matrix (Fin m) (Fin m) ℝ
  /-- Doubly stochastic property of $\mathsf{P}$. -/
  Pmix_doublyStochastic : Pmix ∈ doublyStochastic ℝ (Fin m)
  /-- Linear consensus operator $\mathsf{B} \in \mathbb{R}^{md \times md}$. -/
  B : AgentVec m d →L[ℝ] AgentVec m d
  /-- Consensus annihilation property $\mathsf{B}(\mathbf{1}_m \otimes z) = 0$. -/
  B_constAgent : ∀ z : EuclideanSpace ℝ (Fin d), B (constAgent z) = 0
  /-- Primal gradient extrapolation weights $\delta_{r,k}$ for $r \in \{0, \ldots, p\}$. -/
  delta : ℕ → Fin (p + 1) → ℝ
  /-- Nonnegativity $\delta_{r,k} \ge 0$. -/
  delta_nonneg : ∀ (k : ℕ) (r : Fin (p + 1)), 0 ≤ delta k r
  /-- Normalization $\sum_{r=0}^p \delta_{r,k} = 1$. -/
  delta_sum : ∀ k : ℕ, ∑ r : Fin (p + 1), delta k r = 1
  /-- Primal consensus extrapolation weights $\gamma_{r,k}$ for $r \in \{0, \ldots, p\}$. -/
  gamma : ℕ → Fin (p + 1) → ℝ
  /-- Nonnegativity $\gamma_{r,k} \ge 0$. -/
  gamma_nonneg : ∀ (k : ℕ) (r : Fin (p + 1)), 0 ≤ gamma k r
  /-- Normalization $\sum_{r=0}^p \gamma_{r,k} = 1$. -/
  gamma_sum : ∀ k : ℕ, ∑ r : Fin (p + 1), gamma k r = 1
  /-- Dual extrapolation weights $\nu_{r,k}$ for $r \in \{0, \ldots, q\}$. -/
  nu : ℕ → Fin (q + 1) → ℝ
  /-- Nonnegativity $\nu_{r,k} \ge 0$. -/
  nu_nonneg : ∀ (k : ℕ) (r : Fin (q + 1)), 0 ≤ nu k r
  /-- Normalization $\sum_{r=0}^q \nu_{r,k} = 1$. -/
  nu_sum : ∀ k : ℕ, ∑ r : Fin (q + 1), nu k r = 1
  /-- Primal step sizes $\alpha_k$. -/
  alpha : ℕ → ℝ
  /-- Nonnegativity $\alpha_k \ge 0$. -/
  alpha_nonneg : ∀ k : ℕ, 0 ≤ alpha k
  /-- Smoothness step-size bound $\alpha_k \le 1 / L_f$. -/
  alpha_le_inv : ∀ k : ℕ, alpha k ≤ L_f⁻¹
  /-- Dual step sizes $\beta_k$. -/
  beta : ℕ → ℝ
  /-- Nonnegativity $\beta_k \ge 0$. -/
  beta_nonneg : ∀ k : ℕ, 0 ≤ beta k

namespace SingleLoopPrimalDualAlg

variable {m d : ℕ} [NeZero m] {L_f : ℝ} (alg : SingleLoopPrimalDualAlg m d L_f)

/-- Extrapolated primal gradient point $Y^k = \sum_{r=0}^p \delta_{r,k} X^{k-r}$. -/
noncomputable def primalExtrapY (X : ℤ → AgentVec m d) (k : ℕ) : AgentVec m d :=
  ∑ r : Fin (alg.p + 1), alg.delta k r • X ((k : ℤ) - (r : ℤ))

theorem primalExtrapY_def (X : ℤ → AgentVec m d) (k : ℕ) :
    alg.primalExtrapY X k = ∑ r : Fin (alg.p + 1), alg.delta k r • X ((k : ℤ) - (r : ℤ)) := by
  unfold primalExtrapY; rfl

/-- Extrapolated primal consensus point $\widehat{X}^k = \sum_{r=0}^p \gamma_{r,k} X^{k-r}$. -/
noncomputable def primalExtrapXHat (X : ℤ → AgentVec m d) (k : ℕ) : AgentVec m d :=
  ∑ r : Fin (alg.p + 1), alg.gamma k r • X ((k : ℤ) - (r : ℤ))

theorem primalExtrapXHat_def (X : ℤ → AgentVec m d) (k : ℕ) :
    alg.primalExtrapXHat X k = ∑ r : Fin (alg.p + 1), alg.gamma k r • X ((k : ℤ) - (r : ℤ)) := by
  unfold primalExtrapXHat; rfl

/-- Extrapolated dual variable $\widehat{\Lambda}^k = \sum_{r=0}^q \nu_{r,k} \Lambda^{k-r}$. -/
noncomputable def dualExtrapLambdaHat (Lambda : ℤ → AgentVec m d) (k : ℕ) : AgentVec m d :=
  ∑ r : Fin (alg.q + 1), alg.nu k r • Lambda ((k : ℤ) - (r : ℤ))

theorem dualExtrapLambdaHat_def (Lambda : ℤ → AgentVec m d) (k : ℕ) :
    alg.dualExtrapLambdaHat Lambda k =
      ∑ r : Fin (alg.q + 1), alg.nu k r • Lambda ((k : ℤ) - (r : ℤ)) := by
  unfold dualExtrapLambdaHat; rfl

/-- Trajectory condition for the single-loop primal--dual recursion
(`\eqref{eq:general-primal-update}`, `\eqref{eq:general-dual-update}`) for all $k \ge 0$. -/
def IsTrajectory (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (X Lambda : ℤ → AgentVec m d) : Prop :=
  ∀ k : ℕ,
    X ((k : ℤ) + 1) =
      kronId alg.Pmix (alg.primalExtrapY X k) -
        alg.alpha k •
          (gradient (aggObj f) (alg.primalExtrapY X k) +
            alg.B.adjoint (alg.dualExtrapLambdaHat Lambda k)) ∧
    Lambda ((k : ℤ) + 1) =
      alg.dualExtrapLambdaHat Lambda k + alg.beta k • alg.B (alg.primalExtrapXHat X k)

private noncomputable def historyWindowSeq (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (X0 : Fin (alg.p + 1) → AgentVec m d) (Lambda0 : Fin (alg.q + 1) → AgentVec m d)
    (n : ℕ) : (Fin (alg.p + 1) → AgentVec m d) × (Fin (alg.q + 1) → AgentVec m d) :=
  Nat.rec (motive := fun _ ↦ (Fin (alg.p + 1) → AgentVec m d) × (Fin (alg.q + 1) → AgentVec m d))
    (X0, Lambda0)
    (fun k prev ↦
      let yk : AgentVec m d := ∑ r : Fin (alg.p + 1), alg.delta k r • prev.1 r
      let xhatk : AgentVec m d := ∑ r : Fin (alg.p + 1), alg.gamma k r • prev.1 r
      let lhatk : AgentVec m d := ∑ r : Fin (alg.q + 1), alg.nu k r • prev.2 r
      let xNext : AgentVec m d :=
        kronId alg.Pmix yk - alg.alpha k • (gradient (aggObj f) yk + alg.B.adjoint lhatk)
      let lNext : AgentVec m d := lhatk + alg.beta k • alg.B xhatk
      (Fin.cases xNext (fun j : Fin alg.p ↦ prev.1 j.castSucc),
        Fin.cases lNext (fun j : Fin alg.q ↦ prev.2 j.castSucc)))
    n

/-- Construct the unique primal--dual trajectory $(X^k, \Lambda^k)_{k \in \mathbb{Z}}$ generated by
`\eqref{eq:general-discrete-class}` from initial histories $X^{-r} = X_0(r)$ ($0 \le r \le p$) and
$\Lambda^{-r} = \Lambda_0(r)$ ($0 \le r \le q$). -/
noncomputable def runTrajectory (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (X0 : Fin (alg.p + 1) → AgentVec m d) (Lambda0 : Fin (alg.q + 1) → AgentVec m d) :
    (ℤ → AgentVec m d) × (ℤ → AgentVec m d) :=
  (fun z ↦ match z with
    | Int.ofNat n => (alg.historyWindowSeq f X0 Lambda0 n).1 0
    | Int.negSucc j => if h : j + 1 < alg.p + 1 then X0 ⟨j + 1, h⟩ else 0,
   fun z ↦ match z with
    | Int.ofNat n => (alg.historyWindowSeq f X0 Lambda0 n).2 0
    | Int.negSucc j => if h : j + 1 < alg.q + 1 then Lambda0 ⟨j + 1, h⟩ else 0)

private lemma runTrajectory_window (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (X0 : Fin (alg.p + 1) → AgentVec m d) (Lambda0 : Fin (alg.q + 1) → AgentVec m d) (k : ℕ) :
    (∀ r : Fin (alg.p + 1),
      (alg.runTrajectory f X0 Lambda0).1 ((k : ℤ) - (r : ℤ)) =
        (alg.historyWindowSeq f X0 Lambda0 k).1 r) ∧
    (∀ r : Fin (alg.q + 1),
      (alg.runTrajectory f X0 Lambda0).2 ((k : ℤ) - (r : ℤ)) =
        (alg.historyWindowSeq f X0 Lambda0 k).2 r) := by
  induction k with
  | zero =>
    refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
    · cases r using Fin.cases with
      | zero => rfl
      | succ j =>
        have hz : ((0 : ℕ) : ℤ) - ((j.succ : Fin (alg.p + 1)) : ℤ) = Int.negSucc j := by
          simp only [Nat.cast_zero, zero_sub, Fin.val_succ]
          rfl
        rw [hz]
        simp [runTrajectory, historyWindowSeq]
        congr 1
    · cases r using Fin.cases with
      | zero => rfl
      | succ j =>
        have hz : ((0 : ℕ) : ℤ) - ((j.succ : Fin (alg.q + 1)) : ℤ) = Int.negSucc j := by
          simp only [Nat.cast_zero, zero_sub, Fin.val_succ]
          rfl
        rw [hz]
        simp [runTrajectory, historyWindowSeq]
        congr 1
  | succ k ih =>
    rcases ih with ⟨ihX, ihL⟩
    refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
    · cases r using Fin.cases with
      | zero =>
        have hz : ((k + 1 : ℕ) : ℤ) - ((0 : Fin (alg.p + 1)) : ℤ) = Int.ofNat (k + 1) := by
          simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Int.ofNat_eq_natCast]
        rw [hz]
        rfl
      | succ j =>
        have hz : ((k + 1 : ℕ) : ℤ) - ((j.succ : Fin (alg.p + 1)) : ℤ) =
            (k : ℤ) - ((j.castSucc : Fin (alg.p + 1)) : ℤ) := by
          simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
          ring
        rw [hz, ihX j.castSucc]
        simp [historyWindowSeq]
    · cases r using Fin.cases with
      | zero =>
        have hz : ((k + 1 : ℕ) : ℤ) - ((0 : Fin (alg.q + 1)) : ℤ) = Int.ofNat (k + 1) := by
          simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Int.ofNat_eq_natCast]
        rw [hz]
        rfl
      | succ j =>
        have hz : ((k + 1 : ℕ) : ℤ) - ((j.succ : Fin (alg.q + 1)) : ℤ) =
            (k : ℤ) - ((j.castSucc : Fin (alg.q + 1)) : ℤ) := by
          simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
          ring
        rw [hz, ihL j.castSucc]
        simp [historyWindowSeq]

theorem runTrajectory_init_primal (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (X0 : Fin (alg.p + 1) → AgentVec m d) (Lambda0 : Fin (alg.q + 1) → AgentVec m d)
    (r : Fin (alg.p + 1)) :
    (alg.runTrajectory f X0 Lambda0).1 (-(r : ℤ)) = X0 r := by
  have h0 := (alg.runTrajectory_window f X0 Lambda0 0).1 r
  simpa [historyWindowSeq] using h0

theorem runTrajectory_init_dual (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (X0 : Fin (alg.p + 1) → AgentVec m d) (Lambda0 : Fin (alg.q + 1) → AgentVec m d)
    (r : Fin (alg.q + 1)) :
    (alg.runTrajectory f X0 Lambda0).2 (-(r : ℤ)) = Lambda0 r := by
  have h0 := (alg.runTrajectory_window f X0 Lambda0 0).2 r
  simpa [historyWindowSeq] using h0

theorem runTrajectory_isTrajectory (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (X0 : Fin (alg.p + 1) → AgentVec m d) (Lambda0 : Fin (alg.q + 1) → AgentVec m d) :
    alg.IsTrajectory f (alg.runTrajectory f X0 Lambda0).1 (alg.runTrajectory f X0 Lambda0).2 := by
  intro k
  rcases alg.runTrajectory_window f X0 Lambda0 k with ⟨hX, hL⟩
  have hy : alg.primalExtrapY (alg.runTrajectory f X0 Lambda0).1 k =
      ∑ r : Fin (alg.p + 1), alg.delta k r • (alg.historyWindowSeq f X0 Lambda0 k).1 r := by
    simp only [primalExtrapY, hX]
  have hxhat : alg.primalExtrapXHat (alg.runTrajectory f X0 Lambda0).1 k =
      ∑ r : Fin (alg.p + 1), alg.gamma k r • (alg.historyWindowSeq f X0 Lambda0 k).1 r := by
    simp only [primalExtrapXHat, hX]
  have hlhat : alg.dualExtrapLambdaHat (alg.runTrajectory f X0 Lambda0).2 k =
      ∑ r : Fin (alg.q + 1), alg.nu k r • (alg.historyWindowSeq f X0 Lambda0 k).2 r := by
    simp only [dualExtrapLambdaHat, hL]
  have hk1 : ((k : ℤ) + 1) = Int.ofNat (k + 1) := by
    rw [← Nat.cast_one, ← Nat.cast_add, Int.ofNat_eq_natCast]
  refine ⟨?_, ?_⟩
  · have hstep : (alg.runTrajectory f X0 Lambda0).1 ((k : ℤ) + 1) =
        (alg.historyWindowSeq f X0 Lambda0 (k + 1)).1 0 := by
      rw [hk1]
      rfl
    rw [hstep, hy, hlhat]
    simp [historyWindowSeq]
  · have hstep : (alg.runTrajectory f X0 Lambda0).2 ((k : ℤ) + 1) =
        (alg.historyWindowSeq f X0 Lambda0 (k + 1)).2 0 := by
      rw [hk1]
      rfl
    rw [hstep, hxhat, hlhat]
    simp [historyWindowSeq]

end SingleLoopPrimalDualAlg

/-! ### Shifted Huber objective $g_N$ (`\eqref{eq:shifted-Huber}`) -/

/-- Horizon-dependent shifted Huber objective $g_N : \mathbb{R}^1 \to \mathbb{R}$
(`\eqref{eq:shifted-Huber}`):
$g_N(x) = (L_f \eta_N) h_{\eta_N}(x - D)$ with $\eta_N = \frac{D}{2(N+1)}$, which equals
$L_f \eta_N (D - x) - \frac{L_f}{2}\eta_N^2$ for $x \le D - \eta_N$,
$\frac{L_f}{2}(x - D)^2$ for $|x - D| \le \eta_N$, and
$L_f \eta_N (x - D) - \frac{L_f}{2}\eta_N^2$ for $x \ge D + \eta_N$. -/
noncomputable def shiftedHuber (L_f D : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  let etaN := D / (2 * ((N : ℝ) + 1))
  (L_f * etaN) * VariationalAnalysis.huberLoss etaN (x 0 - D)

theorem shiftedHuber_def (L_f D : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    shiftedHuber L_f D N x =
      (L_f * (D / (2 * ((N : ℝ) + 1)))) *
        VariationalAnalysis.huberLoss (D / (2 * ((N : ℝ) + 1))) (x 0 - D) := by
  unfold shiftedHuber; rfl

private lemma etaN_pos {D : ℝ} (hD : 0 < D) (N : ℕ) :
    0 < D / (2 * ((N : ℝ) + 1)) := by
  have hden : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
  exact div_pos hD hden

private lemma etaN_lt_half_of_one_le {D : ℝ} (hD : 0 < D) {N : ℕ} (hN : 1 ≤ N) :
    D / (2 * ((N : ℝ) + 1)) < D / 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hden : (2 : ℝ) < 2 * ((N : ℝ) + 1) := by linarith
  exact div_lt_div_of_pos_left hD zero_lt_two hden

/-- Left linear regime of `shiftedHuber` (`\eqref{eq:shifted-Huber}`): for $x \le D - \eta_N$,
$g_N(x) = L_f \eta_N (D - x) - \frac{L_f}{2}\eta_N^2$. -/
theorem shiftedHuber_of_le (L_f : ℝ) {D : ℝ} (hD : 0 < D) (N : ℕ)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≤ D - D / (2 * ((N : ℝ) + 1))) :
    shiftedHuber L_f D N x =
      L_f * (D / (2 * ((N : ℝ) + 1))) * (D - x 0) -
        (L_f / 2) * (D / (2 * ((N : ℝ) + 1))) ^ 2 := by
  set etaN : ℝ := D / (2 * ((N : ℝ) + 1))
  have heta : 0 < etaN := etaN_pos hD N
  rw [shiftedHuber_def]
  change (L_f * etaN) * VariationalAnalysis.huberLoss etaN (x 0 - D) =
    L_f * etaN * (D - x 0) - (L_f / 2) * etaN ^ 2
  have hneg : x 0 - D < 0 := by linarith
  have habs : |x 0 - D| = D - x 0 := by
    rw [abs_of_neg hneg]
    ring
  rcases hx.eq_or_lt with heq | hlt
  · have habs_eq : |x 0 - D| = etaN := by linarith
    rw [VariationalAnalysis.huberLoss_of_abs_le habs_eq.le]
    have hxD : x 0 - D = -etaN := by linarith
    have hDx : D - x 0 = etaN := by linarith
    rw [hxD, hDx]
    field_simp [heta.ne']
    ring
  · have hlt_abs : etaN < |x 0 - D| := by linarith
    rw [VariationalAnalysis.huberLoss_of_lt_abs hlt_abs, habs]
    ring

/-- Quadratic regime of `shiftedHuber` (`\eqref{eq:shifted-Huber}`): for $|x - D| \le \eta_N$,
$g_N(x) = \frac{L_f}{2}(x - D)^2$. -/
theorem shiftedHuber_of_abs_le (L_f : ℝ) {D : ℝ} (hD : 0 < D) (N : ℕ)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : |x 0 - D| ≤ D / (2 * ((N : ℝ) + 1))) :
    shiftedHuber L_f D N x = (L_f / 2) * (x 0 - D) ^ 2 := by
  set etaN : ℝ := D / (2 * ((N : ℝ) + 1))
  have heta : 0 < etaN := etaN_pos hD N
  rw [shiftedHuber_def]
  change (L_f * etaN) * VariationalAnalysis.huberLoss etaN (x 0 - D) = (L_f / 2) * (x 0 - D) ^ 2
  rw [VariationalAnalysis.huberLoss_of_abs_le hx]
  field_simp [heta.ne']

/-- Right linear regime of `shiftedHuber` (`\eqref{eq:shifted-Huber}`): for $x \ge D + \eta_N$,
$g_N(x) = L_f \eta_N (x - D) - \frac{L_f}{2}\eta_N^2$. -/
theorem shiftedHuber_of_ge (L_f : ℝ) {D : ℝ} (hD : 0 < D) (N : ℕ)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : D + D / (2 * ((N : ℝ) + 1)) ≤ x 0) :
    shiftedHuber L_f D N x =
      L_f * (D / (2 * ((N : ℝ) + 1))) * (x 0 - D) -
        (L_f / 2) * (D / (2 * ((N : ℝ) + 1))) ^ 2 := by
  set etaN : ℝ := D / (2 * ((N : ℝ) + 1))
  have heta : 0 < etaN := etaN_pos hD N
  rw [shiftedHuber_def]
  change (L_f * etaN) * VariationalAnalysis.huberLoss etaN (x 0 - D) =
    L_f * etaN * (x 0 - D) - (L_f / 2) * etaN ^ 2
  have hpos : 0 < x 0 - D := by linarith
  have habs : |x 0 - D| = x 0 - D := abs_of_pos hpos
  rcases hx.eq_or_lt with heq | hlt
  · have habs_eq : |x 0 - D| = etaN := by linarith
    rw [VariationalAnalysis.huberLoss_of_abs_le habs_eq.le]
    have hxD : x 0 - D = etaN := by linarith
    rw [hxD]
    field_simp [heta.ne']
    ring
  · have hlt_abs : etaN < |x 0 - D| := by linarith
    rw [VariationalAnalysis.huberLoss_of_lt_abs hlt_abs, habs]
    ring

theorem hasGradientAt_shiftedHuber (L_f : ℝ) {D : ℝ} (hD : 0 < D) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (shiftedHuber L_f D N)
      (WithLp.toLp 2 (fun _ : Fin 1 ↦
        (L_f * (D / (2 * ((N : ℝ) + 1)))) *
          Convex.smoothAbsDeriv (D / (2 * ((N : ℝ) + 1))) (x 0 - D))) x := by
  set etaN : ℝ := D / (2 * ((N : ℝ) + 1))
  have heta : 0 < etaN := etaN_pos hD N
  have hfn : shiftedHuber L_f D N =
      fun y : EuclideanSpace ℝ (Fin 1) ↦
        (L_f * etaN) * (Convex.smoothAbs etaN (y 0 - D) - etaN / 2) := by
    ext y
    rw [shiftedHuber_def]
    have hbridge := Convex.smoothAbs_eq_huberLoss_add etaN (y 0 - D)
    have hsub : VariationalAnalysis.huberLoss etaN (y 0 - D) =
        Convex.smoothAbs etaN (y 0 - D) - etaN / 2 := by linarith
    rw [hsub]
  rw [hfn, hasGradientAt_iff_hasFDerivAt]
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
  have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 - D) proj0 x := by
    simpa [proj0] using proj0.hasFDerivAt.sub_const D
  have hsabs : HasDerivAt (fun t : ℝ ↦ (L_f * etaN) * (Convex.smoothAbs etaN t - etaN / 2))
      ((L_f * etaN) * Convex.smoothAbsDeriv etaN (x 0 - D)) (x 0 - D) :=
    ((Convex.hasDerivAt_smoothAbs heta (x 0 - D)).sub_const (etaN / 2)).const_mul (L_f * etaN)
  have hcomp := hsabs.comp_hasFDerivAt x hcoord
  have hder_eq :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
          (WithLp.toLp 2 (fun _ : Fin 1 ↦
            (L_f * etaN) * Convex.smoothAbsDeriv etaN (x 0 - D))) =
        ((L_f * etaN) * Convex.smoothAbsDeriv etaN (x 0 - D)) • proj0 := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, proj0]
    ring
  rw [hder_eq]
  exact hcomp

theorem differentiable_shiftedHuber (L_f : ℝ) {D : ℝ} (hD : 0 < D) (N : ℕ) :
    Differentiable ℝ (shiftedHuber L_f D N) :=
  fun x ↦ (hasGradientAt_shiftedHuber L_f hD N x).differentiableAt

theorem gradient_shiftedHuber (L_f : ℝ) {D : ℝ} (hD : 0 < D) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (shiftedHuber L_f D N) x =
      WithLp.toLp 2 (fun _ : Fin 1 ↦
        (L_f * (D / (2 * ((N : ℝ) + 1)))) *
          Convex.smoothAbsDeriv (D / (2 * ((N : ℝ) + 1))) (x 0 - D)) :=
  (hasGradientAt_shiftedHuber L_f hD N x).gradient

theorem lipschitz_gradient_shiftedHuber {L_f D : ℝ} (hLf : 0 < L_f) (hD : 0 < D) (N : ℕ)
    (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖gradient (shiftedHuber L_f D N) x - gradient (shiftedHuber L_f D N) y‖ ≤ L_f * ‖x - y‖ := by
  set etaN : ℝ := D / (2 * ((N : ℝ) + 1))
  have heta : 0 < etaN := etaN_pos hD N
  rw [gradient_shiftedHuber L_f hD N x, gradient_shiftedHuber L_f hD N y]
  have hnorm_lhs :
      ‖WithLp.toLp 2 (fun _ : Fin 1 ↦
          (L_f * etaN) * Convex.smoothAbsDeriv etaN (x 0 - D)) -
        WithLp.toLp 2 (fun _ : Fin 1 ↦
          (L_f * etaN) * Convex.smoothAbsDeriv etaN (y 0 - D))‖ =
      |(L_f * etaN) * Convex.smoothAbsDeriv etaN (x 0 - D) -
        (L_f * etaN) * Convex.smoothAbsDeriv etaN (y 0 - D)| := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs]
  have hnorm_rhs : ‖x - y‖ = |x 0 - y 0| := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs]
  rw [hnorm_lhs, hnorm_rhs, ← mul_sub, abs_mul, abs_of_pos (mul_pos hLf heta)]
  have hlip : |Convex.smoothAbsDeriv etaN (x 0 - D) - Convex.smoothAbsDeriv etaN (y 0 - D)| ≤
      |x 0 - y 0| / etaN := by
    rw [Convex.smoothAbsDeriv_def, Convex.smoothAbsDeriv_def]
    set a : ℝ := (x 0 - D) / etaN
    set b : ℝ := (y 0 - D) / etaN
    have hmin : |min 1 a - min 1 b| ≤ |a - b| := by
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_right hb]
    have hmax : |max (-1) (min 1 a) - max (-1) (min 1 b)| ≤ |min 1 a - min 1 b| := by
      rcases le_total (-1) (min 1 a) with ha | ha <;> rcases le_total (-1) (min 1 b) with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    have hab : |a - b| = |x 0 - y 0| / etaN := by
      simp only [a, b, ← sub_div, show (x 0 - D) - (y 0 - D) = x 0 - y 0 by ring, abs_div,
        abs_of_pos heta]
    exact (hmax.trans hmin).trans_eq hab
  calc
    L_f * etaN * |Convex.smoothAbsDeriv etaN (x 0 - D) - Convex.smoothAbsDeriv etaN (y 0 - D)|
      ≤ L_f * etaN * (|x 0 - y 0| / etaN) :=
        mul_le_mul_of_nonneg_left hlip (mul_pos hLf heta).le
    _ = L_f * |x 0 - y 0| := by
        field_simp [heta.ne']

theorem contDiff_shiftedHuber {L_f D : ℝ} (hLf : 0 < L_f) (hD : 0 < D) (N : ℕ) :
    ContDiff ℝ 1 (shiftedHuber L_f D N) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_shiftedHuber L_f hD N, ?_⟩
  have hfderiv : fderiv ℝ (shiftedHuber L_f D N) =
      fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
        (gradient (shiftedHuber L_f D N) x) := by
    ext x v
    exact congr_arg (fun L ↦ L v)
      (differentiable_shiftedHuber L_f hD N x).hasGradientAt.hasFDerivAt.fderiv
  rw [hfderiv]
  have hlip : LipschitzWith (Real.toNNReal L_f) (gradient (shiftedHuber L_f D N)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, Real.coe_toNNReal L_f hLf.le]
      exact lipschitz_gradient_shiftedHuber hLf hD N x y
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).continuous.comp hlip.continuous

theorem convexOn_shiftedHuber {L_f D : ℝ} (hLf : 0 < L_f) (hD : 0 < D) (N : ℕ) :
    ConvexOn ℝ Set.univ (shiftedHuber L_f D N) := by
  set etaN : ℝ := D / (2 * ((N : ℝ) + 1))
  have heta : 0 < etaN := etaN_pos hD N
  have hsabs_conv : ConvexOn ℝ Set.univ (Convex.smoothAbs etaN) := by
    refine Monotone.convexOn_univ_of_deriv
      (fun t ↦ (Convex.hasDerivAt_smoothAbs heta t).differentiableAt) ?_
    rw [show deriv (Convex.smoothAbs etaN) = Convex.smoothAbsDeriv etaN from
      funext fun t ↦ (Convex.hasDerivAt_smoothAbs heta t).deriv]
    exact Convex.monotone_smoothAbsDeriv heta
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hfn : ∀ z : EuclideanSpace ℝ (Fin 1),
      shiftedHuber L_f D N z = (L_f * etaN) * (Convex.smoothAbs etaN (z 0 - D) - etaN / 2) := by
    intro z
    rw [shiftedHuber_def]
    have hbridge := Convex.smoothAbs_eq_huberLoss_add etaN (z 0 - D)
    have hsub : VariationalAnalysis.huberLoss etaN (z 0 - D) =
        Convex.smoothAbs etaN (z 0 - D) - etaN / 2 := by linarith
    rw [hsub]
  rw [hfn, hfn x, hfn y]
  have hlin : (a • x + b • y) 0 - D = a * (x 0 - D) + b * (y 0 - D) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      a * x 0 + b * y 0 - D = a * x 0 + b * y 0 - (a + b) * D := by rw [hab, one_mul]
      _ = a * (x 0 - D) + b * (y 0 - D) := by ring
  have hc := hsabs_conv.2 (Set.mem_univ (x 0 - D)) (Set.mem_univ (y 0 - D)) ha hb hab
  simp only [smul_eq_mul] at hc
  rw [hlin]
  have hc_sub : Convex.smoothAbs etaN (a * (x 0 - D) + b * (y 0 - D)) - etaN / 2 ≤
      a * (Convex.smoothAbs etaN (x 0 - D) - etaN / 2) +
        b * (Convex.smoothAbs etaN (y 0 - D) - etaN / 2) := by
    have hconst : (a + b) * (etaN / 2) = etaN / 2 := by rw [hab, one_mul]
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hc_sub (mul_pos hLf heta).le
  simp only [smul_eq_mul]
  linarith

theorem shiftedHuber_xStar (L_f : ℝ) {D : ℝ} (hD : 0 < D) (N : ℕ) :
    shiftedHuber L_f D N (WithLp.toLp 2 (fun _ : Fin 1 ↦ D)) = 0 := by
  have heta : 0 ≤ D / (2 * ((N : ℝ) + 1)) := (etaN_pos hD N).le
  rw [shiftedHuber_of_abs_le L_f hD N (by simpa using heta)]
  simp

theorem shiftedHuber_nonneg {L_f D : ℝ} (hLf : 0 ≤ L_f) (hD : 0 < D) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ shiftedHuber L_f D N x := by
  set etaN : ℝ := D / (2 * ((N : ℝ) + 1))
  have heta : 0 < etaN := etaN_pos hD N
  by_cases hle : |x 0 - D| ≤ etaN
  · rw [shiftedHuber_of_abs_le L_f hD N hle]
    positivity
  · have hlt : etaN < |x 0 - D| := lt_of_not_ge hle
    rcases le_total (x 0) D with hxd | hxd
    · have habs : |x 0 - D| = D - x 0 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hxd)]
        ring
      have hx_le : x 0 ≤ D - etaN := by linarith
      rw [shiftedHuber_of_le L_f hD N hx_le]
      have h1 : etaN ≤ D - x 0 := by linarith
      nlinarith [mul_nonneg hLf heta.le]
    · have habs : |x 0 - D| = x 0 - D := abs_of_nonneg (sub_nonneg.mpr hxd)
      have hx_ge : D + etaN ≤ x 0 := by linarith
      rw [shiftedHuber_of_ge L_f hD N hx_ge]
      have h1 : etaN ≤ x 0 - D := by linarith
      nlinarith [mul_nonneg hLf heta.le]

theorem isMinOn_shiftedHuber {L_f D : ℝ} (hLf : 0 ≤ L_f) (hD : 0 < D) (N : ℕ) :
    IsMinOn (shiftedHuber L_f D N) Set.univ (WithLp.toLp 2 (fun _ : Fin 1 ↦ D)) := by
  intro x _
  rw [shiftedHuber_xStar L_f hD N]
  exact shiftedHuber_nonneg hLf hD N x

theorem eq_xStar_of_shiftedHuber_eq_zero {L_f D : ℝ} (hLf : 0 < L_f) (hD : 0 < D) (N : ℕ)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : shiftedHuber L_f D N x = 0) :
    x = WithLp.toLp 2 (fun _ : Fin 1 ↦ D) := by
  set etaN : ℝ := D / (2 * ((N : ℝ) + 1))
  have heta : 0 < etaN := etaN_pos hD N
  have hx0 : x 0 = D := by
    by_cases hle : |x 0 - D| ≤ etaN
    · rw [shiftedHuber_of_abs_le L_f hD N hle] at hx
      have hsq : (x 0 - D) ^ 2 = 0 := by
        have hpos : (0 : ℝ) < L_f / 2 := half_pos hLf
        nlinarith [sq_nonneg (x 0 - D)]
      linarith [sq_eq_zero_iff.mp hsq]
    · exfalso
      have hlt : etaN < |x 0 - D| := lt_of_not_ge hle
      rcases le_total (x 0) D with hxd | hxd
      · have habs : |x 0 - D| = D - x 0 := by
          rw [abs_of_nonpos (sub_nonpos.mpr hxd)]
          ring
        have hx_le : x 0 ≤ D - etaN := by linarith
        rw [shiftedHuber_of_le L_f hD N hx_le] at hx
        have h1 : etaN < D - x 0 := by linarith
        nlinarith [mul_pos hLf heta]
      · have habs : |x 0 - D| = x 0 - D := abs_of_nonneg (sub_nonneg.mpr hxd)
        have hx_ge : D + etaN ≤ x 0 := by linarith
        rw [shiftedHuber_of_ge L_f hD N hx_ge] at hx
        have h1 : etaN < x 0 - D := by linarith
        nlinarith [mul_pos hLf heta]
  ext i
  fin_cases i
  exact hx0

/-! ### Consensus invariance, scalar deficit bound, and Theorem 2 -/

namespace SingleLoopPrimalDualAlg

/-- **Consensus preservation**: for identical 1D differentiable local objectives
$f_1 = \cdots = f_m = g$ and zero initial histories $X^{-p} = \cdots = X^0 = 0$,
$\Lambda^{-q} = \cdots = \Lambda^0 = 0$, every trajectory of `\eqref{eq:general-discrete-class}`
maintains exact consensus $X^n = \mathbf{1}_m \otimes z_n$ and zero dual variables
$\Lambda^n = 0$, where $z_n = (X^n_0)_0$ satisfies the scalar recursion
$z_{k+1} = \sum_{r=0}^p \delta_{r,k} z_{k-r} -
\alpha_k g'\!\left(\sum_{r=0}^p \delta_{r,k} z_{k-r}\right)$. -/
theorem consensus_preservation_of_zero_init {m : ℕ} [NeZero m] {L_f : ℝ}
    (alg : SingleLoopPrimalDualAlg m 1 L_f) {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : Differentiable ℝ g) {X Lambda : ℤ → AgentVec m 1}
    (htraj : alg.IsTrajectory (fun _ ↦ g) X Lambda)
    (hX0 : ∀ r : Fin (alg.p + 1), X (-(r : ℤ)) = 0)
    (hL0 : ∀ r : Fin (alg.q + 1), Lambda (-(r : ℤ)) = 0) :
    (∀ n : ℤ, -(alg.p : ℤ) ≤ n →
      X n = constAgent (WithLp.toLp 2 (fun _ : Fin 1 ↦ (X n 0) 0))) ∧
    (∀ n : ℤ, -(alg.q : ℤ) ≤ n → Lambda n = 0) ∧
    (∀ k : ℕ,
      let yk : ℝ := ∑ r : Fin (alg.p + 1), alg.delta k r * (X ((k : ℤ) - (r : ℤ)) 0) 0
      (X ((k : ℤ) + 1) 0) 0 =
        yk - alg.alpha k * gradient g (WithLp.toLp 2 (fun _ : Fin 1 ↦ yk)) 0) := by
  have hprefix : ∀ k : ℕ,
      (∀ n : ℤ, -(alg.p : ℤ) ≤ n → n ≤ (k : ℤ) →
        X n = constAgent (WithLp.toLp 2 (fun _ : Fin 1 ↦ (X n 0) 0))) ∧
      (∀ n : ℤ, -(alg.q : ℤ) ≤ n → n ≤ (k : ℤ) → Lambda n = 0) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun n hlo hhi ↦ ?_, fun n hlo hhi ↦ ?_⟩
      · have hr_lt : (-n).toNat < alg.p + 1 := by omega
        let r : Fin (alg.p + 1) := ⟨(-n).toNat, hr_lt⟩
        have hnr : -(r : ℤ) = n := by
          dsimp [r]
          omega
        have hXn0 : X n = 0 := by rw [← hnr, hX0 r]
        rw [hXn0]
        ext i j
        simp
      · have hr_lt : (-n).toNat < alg.q + 1 := by omega
        let r : Fin (alg.q + 1) := ⟨(-n).toNat, hr_lt⟩
        have hnr : -(r : ℤ) = n := by
          dsimp [r]
          omega
        rw [← hnr, hL0 r]
    | succ k ih =>
      rcases ih with ⟨ihX, ihL⟩
      set yk : ℝ := ∑ r : Fin (alg.p + 1), alg.delta k r * (X ((k : ℤ) - (r : ℤ)) 0) 0
      set xhatk : ℝ := ∑ r : Fin (alg.p + 1), alg.gamma k r * (X ((k : ℤ) - (r : ℤ)) 0) 0
      have hYk : alg.primalExtrapY X k = constAgent (WithLp.toLp 2 (fun _ : Fin 1 ↦ yk)) := by
        ext i j
        fin_cases j
        have hterm : ∀ r : Fin (alg.p + 1),
            X ((k : ℤ) - (r : ℤ)) i 0 = X ((k : ℤ) - (r : ℤ)) 0 0 := by
          intro r
          have hcons := ihX ((k : ℤ) - (r : ℤ)) (by omega) (by omega)
          simpa using congr_arg (fun V : AgentVec m 1 ↦ (V i) 0) hcons
        simp only [primalExtrapY, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, constAgent_apply, yk]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        change alg.delta k r * X ((k : ℤ) - (r : ℤ)) i 0 =
          alg.delta k r * X ((k : ℤ) - (r : ℤ)) 0 0
        rw [hterm r]
      have hXhatk :
          alg.primalExtrapXHat X k = constAgent (WithLp.toLp 2 (fun _ : Fin 1 ↦ xhatk)) := by
        ext i j
        fin_cases j
        have hterm : ∀ r : Fin (alg.p + 1),
            X ((k : ℤ) - (r : ℤ)) i 0 = X ((k : ℤ) - (r : ℤ)) 0 0 := by
          intro r
          have hcons := ihX ((k : ℤ) - (r : ℤ)) (by omega) (by omega)
          simpa using congr_arg (fun V : AgentVec m 1 ↦ (V i) 0) hcons
        simp only [primalExtrapXHat, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, constAgent_apply, xhatk]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        change alg.gamma k r * X ((k : ℤ) - (r : ℤ)) i 0 =
          alg.gamma k r * X ((k : ℤ) - (r : ℤ)) 0 0
        rw [hterm r]
      have hLhatk : alg.dualExtrapLambdaHat Lambda k = 0 := by
        rw [dualExtrapLambdaHat]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [ihL ((k : ℤ) - (r : ℤ)) (by omega) (by omega), smul_zero]
      rcases htraj k with ⟨hprimal, hdual⟩
      have hLk1 : Lambda ((k : ℤ) + 1) = 0 := by
        rw [hdual, hLhatk, hXhatk, alg.B_constAgent, smul_zero, add_zero]
      have hPk : kronId alg.Pmix (alg.primalExtrapY X k) =
          constAgent (WithLp.toLp 2 (fun _ : Fin 1 ↦ yk)) := by
        rw [hYk, kronId_constAgent]
        ext i j
        simp [sum_row_of_mem_doublyStochastic alg.Pmix_doublyStochastic i]
      have hgradk : gradient (aggObj (fun _ ↦ g)) (alg.primalExtrapY X k) =
          constAgent (gradient g (WithLp.toLp 2 (fun _ : Fin 1 ↦ yk))) := by
        ext i j
        rw [gradient_aggObj_apply (fun _ ↦ hg), hYk, constAgent_apply, constAgent_apply]
      have hXk1_vec : X ((k : ℤ) + 1) =
          constAgent (WithLp.toLp 2 (fun _ : Fin 1 ↦
            yk - alg.alpha k * gradient g (WithLp.toLp 2 (fun _ : Fin 1 ↦ yk)) 0)) := by
        rw [hprimal, hPk, hgradk, hLhatk, map_zero, add_zero]
        ext i j
        fin_cases j
        simp [sub_eq_add_neg]
      have hXk1 : X ((k : ℤ) + 1) =
          constAgent (WithLp.toLp 2 (fun _ : Fin 1 ↦ (X ((k : ℤ) + 1) 0) 0)) := by
        have h0 : (X ((k : ℤ) + 1) 0) 0 =
            yk - alg.alpha k * gradient g (WithLp.toLp 2 (fun _ : Fin 1 ↦ yk)) 0 := by
          simpa using congr_arg (fun V : AgentVec m 1 ↦ (V 0) 0) hXk1_vec
        rw [h0]
        exact hXk1_vec
      refine ⟨fun n hlo hhi ↦ ?_, fun n hlo hhi ↦ ?_⟩
      · rcases lt_or_eq_of_le hhi with hlt | rfl
        · exact ihX n hlo (by omega)
        · exact hXk1
      · rcases lt_or_eq_of_le hhi with hlt | rfl
        · exact ihL n hlo (by omega)
        · exact hLk1
  refine ⟨fun n hlo ↦ ?_, fun n hlo ↦ ?_, fun k ↦ ?_⟩
  · have hk : -(alg.p : ℤ) ≤ n ∧ n ≤ ((n + alg.p).toNat : ℤ) := by omega
    exact (hprefix (n + alg.p).toNat).1 n hk.1 hk.2
  · have hk : -(alg.q : ℤ) ≤ n ∧ n ≤ ((n + alg.q).toNat : ℤ) := by omega
    exact (hprefix (n + alg.q).toNat).2 n hk.1 hk.2
  · set yk : ℝ := ∑ r : Fin (alg.p + 1), alg.delta k r * (X ((k : ℤ) - (r : ℤ)) 0) 0
    have hYk : alg.primalExtrapY X k = constAgent (WithLp.toLp 2 (fun _ : Fin 1 ↦ yk)) := by
      ext i j
      fin_cases j
      have hterm : ∀ r : Fin (alg.p + 1),
          X ((k : ℤ) - (r : ℤ)) i 0 = X ((k : ℤ) - (r : ℤ)) 0 0 := by
        intro r
        have hcons := (hprefix k).1 ((k : ℤ) - (r : ℤ)) (by omega) (by omega)
        simpa using congr_arg (fun V : AgentVec m 1 ↦ (V i) 0) hcons
      simp only [primalExtrapY, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, constAgent_apply, yk]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change alg.delta k r * X ((k : ℤ) - (r : ℤ)) i 0 =
        alg.delta k r * X ((k : ℤ) - (r : ℤ)) 0 0
      rw [hterm r]
    have hLhatk : alg.dualExtrapLambdaHat Lambda k = 0 := by
      rw [dualExtrapLambdaHat]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [(hprefix k).2 ((k : ℤ) - (r : ℤ)) (by omega) (by omega), smul_zero]
    have hPk : kronId alg.Pmix (alg.primalExtrapY X k) =
        constAgent (WithLp.toLp 2 (fun _ : Fin 1 ↦ yk)) := by
      rw [hYk, kronId_constAgent]
      ext i j
      simp [sum_row_of_mem_doublyStochastic alg.Pmix_doublyStochastic i]
    have hgradk : gradient (aggObj (fun _ ↦ g)) (alg.primalExtrapY X k) =
        constAgent (gradient g (WithLp.toLp 2 (fun _ : Fin 1 ↦ yk))) := by
      ext i j
      rw [gradient_aggObj_apply (fun _ ↦ hg), hYk, constAgent_apply, constAgent_apply]
    rcases htraj k with ⟨hprimal, _⟩
    have hXk1_vec : X ((k : ℤ) + 1) =
        constAgent (WithLp.toLp 2 (fun _ : Fin 1 ↦
          yk - alg.alpha k * gradient g (WithLp.toLp 2 (fun _ : Fin 1 ↦ yk)) 0)) := by
      rw [hprimal, hPk, hgradk, hLhatk, map_zero, add_zero]
      ext i j
      fin_cases j
      simp [sub_eq_add_neg]
    simpa [yk] using congr_arg (fun V : AgentVec m 1 ↦ (V 0) 0) hXk1_vec

end SingleLoopPrimalDualAlg

/-- **Scalar deficit lower bound**: under the shifted Huber objective $g_N$ with $N \ge 1$,
$D > 0$, $L_f > 0$, and zero initial histories, the history-window minimum deficit
$\mu_k := \min_{0 \le r \le p} (D - z_{k-r})$ satisfies $\mu_k \ge D - k\eta_N > D/2$ for every
$0 \le k \le N$. -/
theorem shiftedHuber_deficit_lower_bound {m : ℕ} [NeZero m] {L_f D : ℝ}
    (hLf : 0 < L_f) (hD : 0 < D) {N : ℕ} (hN : 1 ≤ N)
    (alg : SingleLoopPrimalDualAlg m 1 L_f) {X Lambda : ℤ → AgentVec m 1}
    (htraj : alg.IsTrajectory (fun _ ↦ shiftedHuber L_f D N) X Lambda)
    (hX0 : ∀ r : Fin (alg.p + 1), X (-(r : ℤ)) = 0)
    (hL0 : ∀ r : Fin (alg.q + 1), Lambda (-(r : ℤ)) = 0)
    {k : ℕ} (hk : k ≤ N) :
    let etaN : ℝ := D / (2 * ((N : ℝ) + 1))
    let u : ℤ → ℝ := fun n ↦ D - (X n 0) 0
    let mu : ℕ → ℝ := fun j ↦
      Finset.univ.inf' Finset.univ_nonempty (fun r : Fin (alg.p + 1) ↦ u ((j : ℤ) - (r : ℤ)))
    D - (k : ℝ) * etaN ≤ mu k ∧ D / 2 < mu k := by
  set etaN : ℝ := D / (2 * ((N : ℝ) + 1))
  set u : ℤ → ℝ := fun n ↦ D - (X n 0) 0
  set mu : ℕ → ℝ := fun j ↦
    Finset.univ.inf' Finset.univ_nonempty (fun r : Fin (alg.p + 1) ↦ u ((j : ℤ) - (r : ℤ)))
  have heta : 0 < etaN := etaN_pos hD N
  have heta_lt : etaN < D / 2 := etaN_lt_half_of_one_le hD hN
  have hden_ne : (2 * ((N : ℝ) + 1)) ≠ 0 := by positivity
  have hrec := (alg.consensus_preservation_of_zero_init
    (differentiable_shiftedHuber L_f hD N) htraj hX0 hL0).2.2
  have hlower : ∀ j : ℕ, j ≤ N → D - (j : ℝ) * etaN ≤ mu j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_mul, sub_zero, Finset.le_inf'_iff]
      intro r _
      have hzr : X (((0 : ℕ) : ℤ) - (r : ℤ)) = 0 := by simpa using hX0 r
      dsimp only [u]
      rw [hzr]
      simp
    | succ j ih =>
      intro hj1
      have hjN : j ≤ N := Nat.le_of_succ_le hj1
      have hj_lt : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (Nat.lt_of_succ_le hj1)
      have hmuj : D - (j : ℝ) * etaN ≤ mu j := ih hjN
      have hj_lt1 : (j : ℝ) < (N : ℝ) + 1 := by linarith
      have hj_eta : (j : ℝ) * etaN < D / 2 := by
        calc
          (j : ℝ) * etaN < ((N : ℝ) + 1) * etaN := mul_lt_mul_of_pos_right hj_lt1 heta
          _ = D / 2 := by
              dsimp [etaN]
              field_simp [hden_ne]
      have hmuj_half : D / 2 < mu j := by linarith
      set yj : ℝ := ∑ r : Fin (alg.p + 1), alg.delta j r * (X ((j : ℤ) - (r : ℤ)) 0) 0
      have hyj_le : yj ≤ D - etaN := by
        have hterm : ∀ r : Fin (alg.p + 1),
            alg.delta j r * (X ((j : ℤ) - (r : ℤ)) 0) 0 ≤ alg.delta j r * (D - etaN) := by
          intro r
          have hmu_le : mu j ≤ u ((j : ℤ) - (r : ℤ)) :=
            Finset.inf'_le (fun s : Fin (alg.p + 1) ↦ u ((j : ℤ) - (s : ℤ))) (Finset.mem_univ r)
          have hzr_le : (X ((j : ℤ) - (r : ℤ)) 0) 0 ≤ D - etaN := by
            dsimp [u] at hmu_le
            linarith
          exact mul_le_mul_of_nonneg_left hzr_le (alg.delta_nonneg j r)
        calc
          yj ≤ ∑ r : Fin (alg.p + 1), alg.delta j r * (D - etaN) :=
            Finset.sum_le_sum fun r _ ↦ hterm r
          _ = (∑ r : Fin (alg.p + 1), alg.delta j r) * (D - etaN) := by rw [← Finset.sum_mul]
          _ = D - etaN := by rw [alg.delta_sum j, one_mul]
      have hgrad_yj :
          gradient (shiftedHuber L_f D N) (WithLp.toLp 2 (fun _ : Fin 1 ↦ yj)) 0 =
            -(L_f * etaN) := by
        rw [gradient_shiftedHuber L_f hD N]
        have hsderiv : Convex.smoothAbsDeriv etaN (yj - D) = -1 :=
          Convex.smoothAbsDeriv_of_le_neg heta (by linarith)
        simp [etaN, hsderiv]
      have hzj1 : (X ((j : ℤ) + 1) 0) 0 = yj + alg.alpha j * (L_f * etaN) := by
        have hstep := hrec j
        dsimp only at hstep
        rw [hstep, hgrad_yj]
        ring
      have huj1_eq : u ((j : ℤ) + 1) =
          (∑ r : Fin (alg.p + 1), alg.delta j r * u ((j : ℤ) - (r : ℤ))) -
            alg.alpha j * (L_f * etaN) := by
        dsimp [u, yj]
        rw [hzj1]
        have hDsum : D = ∑ r : Fin (alg.p + 1), alg.delta j r * D := by
          rw [← Finset.sum_mul, alg.delta_sum j, one_mul]
        calc
          D - ((∑ r : Fin (alg.p + 1), alg.delta j r * (X ((j : ℤ) - (r : ℤ)) 0) 0) +
              alg.alpha j * (L_f * etaN))
            = (∑ r : Fin (alg.p + 1), alg.delta j r * D) -
                (∑ r : Fin (alg.p + 1), alg.delta j r * (X ((j : ℤ) - (r : ℤ)) 0) 0) -
                alg.alpha j * (L_f * etaN) := by
              rw [← hDsum]
              ring
          _ = (∑ r : Fin (alg.p + 1), alg.delta j r * (D - (X ((j : ℤ) - (r : ℤ)) 0) 0)) -
                alg.alpha j * (L_f * etaN) := by
              rw [← Finset.sum_sub_distrib]
              refine congr_arg (· - alg.alpha j * (L_f * etaN))
                (Finset.sum_congr rfl fun r _ ↦ ?_)
              ring
      have hconv_ge : mu j ≤ ∑ r : Fin (alg.p + 1), alg.delta j r * u ((j : ℤ) - (r : ℤ)) := by
        calc
          mu j = (∑ r : Fin (alg.p + 1), alg.delta j r) * mu j := by rw [alg.delta_sum j, one_mul]
          _ = ∑ r : Fin (alg.p + 1), alg.delta j r * mu j := Finset.sum_mul _ _ _
          _ ≤ ∑ r : Fin (alg.p + 1), alg.delta j r * u ((j : ℤ) - (r : ℤ)) := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              exact mul_le_mul_of_nonneg_left
                (Finset.inf'_le (fun s : Fin (alg.p + 1) ↦ u ((j : ℤ) - (s : ℤ)))
                  (Finset.mem_univ r))
                (alg.delta_nonneg j r)
      have hstep_le : alg.alpha j * (L_f * etaN) ≤ etaN := by
        calc
          alg.alpha j * (L_f * etaN) ≤ L_f⁻¹ * (L_f * etaN) :=
            mul_le_mul_of_nonneg_right (alg.alpha_le_inv j) (mul_pos hLf heta).le
          _ = etaN := inv_mul_cancel_left₀ hLf.ne' etaN
      have huj1_ge : D - ((j + 1 : ℕ) : ℝ) * etaN ≤ u ((j : ℤ) + 1) := by
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      rw [Finset.le_inf'_iff]
      intro r _
      cases hr : (r : ℕ) with
      | zero =>
        have hz : (((j + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = (j : ℤ) + 1 := by omega
        rw [hz]
        exact huj1_ge
      | succ s =>
        have hs_lt : s < alg.p + 1 := by
          have : s + 1 < alg.p + 1 := hr ▸ r.2
          omega
        let r' : Fin (alg.p + 1) := ⟨s, hs_lt⟩
        have hz : (((j + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)) = (j : ℤ) - (r' : ℤ) := by
          dsimp [r']
          omega
        rw [hz]
        have hmu_le : mu j ≤ u ((j : ℤ) - (r' : ℤ)) :=
          Finset.inf'_le (fun t : Fin (alg.p + 1) ↦ u ((j : ℤ) - (t : ℤ))) (Finset.mem_univ r')
        have hstep_eta : D - ((j + 1 : ℕ) : ℝ) * etaN ≤ D - (j : ℝ) * etaN := by
          rw [Nat.cast_add, Nat.cast_one]
          linarith
        linarith
  have hmuk : D - (k : ℝ) * etaN ≤ mu k := hlower k hk
  have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
  have hk_lt1 : (k : ℝ) < (N : ℝ) + 1 := by linarith
  have hk_eta : (k : ℝ) * etaN < D / 2 := by
    calc
      (k : ℝ) * etaN < ((N : ℝ) + 1) * etaN := mul_lt_mul_of_pos_right hk_lt1 heta
      _ = D / 2 := by
          dsimp [etaN]
          field_simp [hden_ne]
  exact ⟨hmuk, by linarith⟩

/-- Construct the homogeneous 1-dimensional `DistributedOptProblem m 1` with identical local
objectives $f_1 = \cdots = f_m = g_N$ and global minimizer $x_\star = D$. -/
noncomputable def shiftedHuberProblem {m : ℕ} [NeZero m]
    (G : SimpleGraph.WeightedGraph (Fin m)) (hG : G.graph.Connected)
    {L_f D : ℝ} (hLf : 0 < L_f) (hD : 0 < D) (N : ℕ) :
    DistributedOptProblem m 1 where
  graph := G
  graph_connected := hG
  f := fun _ ↦ shiftedHuber L_f D N
  f_contDiff := fun _ ↦ contDiff_shiftedHuber hLf hD N
  f_convex := fun _ ↦ convexOn_shiftedHuber hLf hD N
  xStar := WithLp.toLp 2 (fun _ : Fin 1 ↦ D)
  isMinOn_sumObj := by
    intro x _
    change ∑ _ : Fin m, shiftedHuber L_f D N (WithLp.toLp 2 (fun _ : Fin 1 ↦ D)) ≤
      ∑ _ : Fin m, shiftedHuber L_f D N x
    simp only [shiftedHuber_xStar L_f hD N, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ shiftedHuber_nonneg hLf.le hD N x
  L_f := L_f
  L_f_pos := hLf
  aggObj_smooth := fun X Y ↦ by
    have hdiff_f := differentiable_shiftedHuber L_f hD N
    have hsq : ‖gradient (aggObj (fun _ ↦ shiftedHuber L_f D N)) X -
        gradient (aggObj (fun _ ↦ shiftedHuber L_f D N)) Y‖ ^ 2 ≤ (L_f * ‖X - Y‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [PiLp.sub_apply, gradient_aggObj_apply (fun _ ↦ hdiff_f)]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (lipschitz_gradient_shiftedHuber hLf hD N (X i) (Y i)) 2
    nlinarith [norm_nonneg (gradient (aggObj (fun _ ↦ shiftedHuber L_f D N)) X -
      gradient (aggObj (fun _ ↦ shiftedHuber L_f D N)) Y),
      mul_nonneg hLf.le (norm_nonneg (X - Y))]

theorem shiftedHuberProblem_fStar {m : ℕ} [NeZero m]
    (G : SimpleGraph.WeightedGraph (Fin m)) (hG : G.graph.Connected)
    {L_f D : ℝ} (hLf : 0 < L_f) (hD : 0 < D) (N : ℕ) :
    (shiftedHuberProblem G hG hLf hD N).fStar = 0 := by
  change ∑ _ : Fin m, shiftedHuber L_f D N (WithLp.toLp 2 (fun _ : Fin 1 ↦ D)) = 0
  simp [shiftedHuber_xStar L_f hD N]

/-- **Theorem 2 (`\label{thm:discrete-impossibility}`, `\eqref{eq:discrete-lower-bound}`)**:
For any single-loop finite-memory primal--dual algorithm `\eqref{eq:general-discrete-class}`,
any horizon $N \ge 1$, and any $D > 0$, the homogeneous 1-dimensional shifted-Huber instance
$f_1 = \cdots = f_m = g_N$ satisfies Assumptions 1--3 (`DistributedOptProblem`), has initial
distance $|x_i^0 - x_\star| = D$ for every agent $i$, and incurs the aggregate objective error
$$\left|\sum_{i=1}^m f_i(x_i^N) - f_\star\right| \ge \frac{m L_f D^2}{8(N + 1)}.$$ -/
theorem discrete_impossibility {m : ℕ} [NeZero m]
    (G : SimpleGraph.WeightedGraph (Fin m)) (hG : G.graph.Connected)
    {L_f : ℝ} (hLf : 0 < L_f) (alg : SingleLoopPrimalDualAlg m 1 L_f)
    {N : ℕ} (hN : 1 ≤ N) {D : ℝ} (hD : 0 < D) :
    let P := shiftedHuberProblem G hG hLf hD N
    let traj := alg.runTrajectory P.f (fun _ ↦ 0) (fun _ ↦ 0)
    (∀ i : Fin m, ‖traj.1 0 i - P.xStar‖ = D) ∧
    alg.IsTrajectory P.f traj.1 traj.2 ∧
    (m : ℝ) * L_f * D ^ 2 / (8 * ((N : ℝ) + 1)) ≤ |aggObj P.f (traj.1 (N : ℤ)) - P.fStar| := by
  dsimp only
  set P := shiftedHuberProblem G hG hLf hD N
  set traj := alg.runTrajectory P.f (fun _ ↦ 0) (fun _ ↦ 0)
  have hX0 : ∀ r : Fin (alg.p + 1), traj.1 (-(r : ℤ)) = 0 :=
    fun r ↦ alg.runTrajectory_init_primal P.f (fun _ ↦ 0) (fun _ ↦ 0) r
  have hL0 : ∀ r : Fin (alg.q + 1), traj.2 (-(r : ℤ)) = 0 :=
    fun r ↦ alg.runTrajectory_init_dual P.f (fun _ ↦ 0) (fun _ ↦ 0) r
  have htraj : alg.IsTrajectory P.f traj.1 traj.2 :=
    alg.runTrajectory_isTrajectory P.f (fun _ ↦ 0) (fun _ ↦ 0)
  have hinit_dist : ∀ i : Fin m, ‖traj.1 0 i - P.xStar‖ = D := by
    intro i
    have h0 : traj.1 0 = 0 := by
      simpa using hX0 ⟨0, Nat.succ_pos _⟩
    rw [h0, PiLp.zero_apply, zero_sub, norm_neg, ← Real.sqrt_sq (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2]
    simp [P, shiftedHuberProblem, Real.sqrt_sq hD.le]
  have hcons := (alg.consensus_preservation_of_zero_init
    (differentiable_shiftedHuber L_f hD N) htraj hX0 hL0).1 (N : ℤ) (by omega)
  have hdef := shiftedHuber_deficit_lower_bound hLf hD hN alg htraj hX0 hL0 (le_refl N)
  set etaN : ℝ := D / (2 * ((N : ℝ) + 1))
  set uN : ℝ := D - (traj.1 (N : ℤ) 0) 0
  have heta : 0 < etaN := etaN_pos hD N
  have heta_lt : etaN < D / 2 := etaN_lt_half_of_one_le hD hN
  have huN_gt : D / 2 < uN := by
    let histU : Fin (alg.p + 1) → ℝ := fun r ↦ D - (traj.1 ((N : ℤ) - (r : ℤ)) 0) 0
    have hmu_le : Finset.univ.inf' Finset.univ_nonempty histU ≤ histU ⟨0, Nat.succ_pos _⟩ :=
      Finset.inf'_le histU (Finset.mem_univ ⟨0, Nat.succ_pos _⟩)
    have h0_eq : histU ⟨0, Nat.succ_pos _⟩ = uN := by
      simp [histU, uN]
    rw [h0_eq] at hmu_le
    exact lt_of_lt_of_le hdef.2 hmu_le
  have hzN_le : (traj.1 (N : ℤ) 0) 0 ≤ D - etaN := by
    dsimp [uN] at huN_gt
    linarith
  have hgN_ge : L_f * D ^ 2 / (8 * ((N : ℝ) + 1)) ≤
      shiftedHuber L_f D N (WithLp.toLp 2 (fun _ : Fin 1 ↦ (traj.1 (N : ℤ) 0) 0)) := by
    rw [shiftedHuber_of_le L_f hD N (x := WithLp.toLp 2 (fun _ : Fin 1 ↦ (traj.1 (N : ℤ) 0) 0))
      hzN_le]
    have hcalc : L_f * etaN * uN - (L_f / 2) * etaN ^ 2 - L_f * D ^ 2 / (8 * ((N : ℝ) + 1)) =
        L_f * etaN * (uN - D / 2) + (L_f / 2) * etaN * (D / 2 - etaN) := by
      dsimp [etaN]
      have hden : 2 * ((N : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hden]
      ring
    have ht1 : 0 ≤ L_f * etaN * (uN - D / 2) :=
      mul_nonneg (mul_pos hLf heta).le (by linarith)
    have ht2 : 0 ≤ (L_f / 2) * etaN * (D / 2 - etaN) :=
      mul_nonneg (mul_pos (half_pos hLf) heta).le (by linarith)
    linarith
  have hagg_eq : aggObj P.f (traj.1 (N : ℤ)) - P.fStar =
      (m : ℝ) * shiftedHuber L_f D N (WithLp.toLp 2 (fun _ : Fin 1 ↦ (traj.1 (N : ℤ) 0) 0)) := by
    rw [shiftedHuberProblem_fStar G hG hLf hD N, sub_zero]
    change ∑ i : Fin m, shiftedHuber L_f D N (traj.1 (N : ℤ) i) =
      (m : ℝ) * shiftedHuber L_f D N (WithLp.toLp 2 (fun _ : Fin 1 ↦ (traj.1 (N : ℤ) 0) 0))
    have hterm : ∀ i : Fin m,
        shiftedHuber L_f D N (traj.1 (N : ℤ) i) =
          shiftedHuber L_f D N (WithLp.toLp 2 (fun _ : Fin 1 ↦ (traj.1 (N : ℤ) 0) 0)) := by
      intro i
      conv_lhs => rw [hcons]
      rw [constAgent_apply]
    simp [hterm]
  have hnonneg_bound : 0 ≤ (m : ℝ) * L_f * D ^ 2 / (8 * ((N : ℝ) + 1)) := by positivity
  have hmul_ge : (m : ℝ) * L_f * D ^ 2 / (8 * ((N : ℝ) + 1)) ≤
      (m : ℝ) * shiftedHuber L_f D N (WithLp.toLp 2 (fun _ : Fin 1 ↦ (traj.1 (N : ℤ) 0) 0)) := by
    rw [show (m : ℝ) * L_f * D ^ 2 / (8 * ((N : ℝ) + 1)) =
        (m : ℝ) * (L_f * D ^ 2 / (8 * ((N : ℝ) + 1))) by ring]
    exact mul_le_mul_of_nonneg_left hgN_ge (Nat.cast_nonneg m)
  refine ⟨hinit_dist, htraj, ?_⟩
  rw [hagg_eq, abs_of_nonneg (hnonneg_bound.trans hmul_ge)]
  exact hmul_ge

/-- Non-vacuity witness: the single-loop primal--dual algorithm class
`\eqref{eq:general-discrete-class}` is inhabited for every network size $m \ge 1$, dimension
$d$, and smoothness parameter $L_f > 0$. -/
theorem exists_singleLoopPrimalDualAlg_witness (m d : ℕ) [NeZero m] {L_f : ℝ} (hLf : 0 < L_f) :
    Nonempty (SingleLoopPrimalDualAlg m d L_f) :=
  ⟨{
    p := 0
    q := 0
    Pmix := 1
    Pmix_doublyStochastic := Submonoid.one_mem _
    B := 0
    B_constAgent := fun _ ↦ rfl
    delta := fun _ _ ↦ 1
    delta_nonneg := fun _ _ ↦ zero_le_one
    delta_sum := fun _ ↦ by simp
    gamma := fun _ _ ↦ 1
    gamma_nonneg := fun _ _ ↦ zero_le_one
    gamma_sum := fun _ ↦ by simp
    nu := fun _ _ ↦ 1
    nu_nonneg := fun _ _ ↦ zero_le_one
    nu_sum := fun _ ↦ by simp
    alpha := fun _ ↦ 0
    alpha_nonneg := fun _ ↦ le_refl 0
    alpha_le_inv := fun _ ↦ inv_nonneg.mpr hLf.le
    beta := fun _ ↦ 0
    beta_nonneg := fun _ ↦ le_refl 0
  }⟩

end

end Papers.arxiv_2409_19279

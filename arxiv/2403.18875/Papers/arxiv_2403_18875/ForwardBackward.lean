module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ibrahim Bouzalmat, Benoîte de Saporta,
and Solym M. Manou-Abi, "Estimating parameters of continuous-time multi-chain hidden Markov
models for infectious diseases", arXiv:2403.18875 (v1), https://arxiv.org/abs/2403.18875.
Original paper copyright (c) 2024 the author(s), licensed under Creative Commons Attribution
4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2403.18875/README.md.
-/

public import Papers.arxiv_2403_18875.HiddenMultiChain
public import PaperLib.Probability.MarkovChain.HiddenMarkov
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Adapted Forward-Backward Recursions and Canonical HMM Path-Marginal Bridge

Formalizes the Forward-Backward recursions of Section 3.3 (Theorem 2 `\label{th4}`) and the
complete-data trajectory likelihood and posterior path-marginal identities underlying Appendix A.3
(`\label{proof::th3.2}`) of Bouzalmat, de Saporta, and Manou-Abi (`arXiv:2403.18875v1`) using
standard Lean axioms.

## Main declarations

* `hmmForward`, `hmmBackward`, `hmcmmForward`, `hmcmmBackward`: standard HMM and adapted
  HMCMM Forward-Backward recursions (0-indexed time `0 ≤ t ≤ T` matching 1-indexed
  `1 ≤ t ≤ T + 1`), equivalences (`hmcmmForward_eq_hmmForward`, `hmcmmBackward_eq_hmmBackward`),
  and likelihood time-invariance (`sum_hmmForward_mul_hmmBackward_eq`,
  `sum_hmcmmForward_mul_hmcmmBackward_eq`).
* `hmmCompleteLikelihood`, `hmmCompleteLikelihood_eq_hmmPathJointProb`, `hmmPathPosterior`:
  complete-data joint likelihood bridged 1-to-1 to `ProbabilityTheory.hmmPathJointProb`, single-
  and pairwise-time path marginal identities (`sum_hmmCompleteLikelihood_at_eq`,
  `sum_hmmCompleteLikelihood_pair_eq`, `sum_hmmCompleteLikelihood_eq_obsLikelihood`), and
  posterior normalization (`hmmPathPosterior_nonneg`, `sum_hmmPathPosterior_eq_one`).
-/

public section

namespace Papers.arxiv_2403_18875

/-! ### Section 3.3: Standard HMM and Adapted HMCMM Forward-Backward Recursions -/

section ForwardBackward

variable {X S O : Type*}

/-- The general Hidden Markov Model forward recursion $\alpha_x(t)$ at 0-indexed time step
$t \in \mathbb{N}$ for initial distribution $\rho$, transition matrix $Q$, emission kernel $\psi$,
and observation sequence $y$. -/
noncomputable def hmmForward [Fintype X] (rho : X → ℝ) (Q : X → X → ℝ)
    (psi : X → O → ℝ) (y : ℕ → O) : ℕ → X → ℝ
  | 0, x => rho x * psi x (y 0)
  | t + 1, x => psi x (y (t + 1)) * ∑ x' : X, Q x' x * hmmForward rho Q psi y t x'

theorem hmmForward_def [Fintype X] (rho : X → ℝ) (Q : X → X → ℝ)
    (psi : X → O → ℝ) (y : ℕ → O) (t : ℕ) (x : X) :
    hmmForward rho Q psi y t x =
      match t with
      | 0 => rho x * psi x (y 0)
      | t + 1 => psi x (y (t + 1)) * ∑ x' : X, Q x' x * hmmForward rho Q psi y t x' := by
  cases t <;> rfl

@[simp, grind =]
theorem hmmForward_zero [Fintype X] (rho : X → ℝ) (Q : X → X → ℝ)
    (psi : X → O → ℝ) (y : ℕ → O) (x : X) :
    hmmForward rho Q psi y 0 x = rho x * psi x (y 0) := by rfl

@[simp, grind =]
theorem hmmForward_succ [Fintype X] (rho : X → ℝ) (Q : X → X → ℝ)
    (psi : X → O → ℝ) (y : ℕ → O) (t : ℕ) (x : X) :
    hmmForward rho Q psi y (t + 1) x =
      psi x (y (t + 1)) * ∑ x' : X, Q x' x * hmmForward rho Q psi y t x' := by rfl

/-- The general Hidden Markov Model backward recursion $\beta_x(t)$ on time horizon
$T \in \mathbb{N}$ at time step $t \in \mathbb{N}$, equal to $1$ for $t \ge T$ and recursively
summing over the next state $x'$ for $t < T$. -/
noncomputable def hmmBackward [Fintype X] (Q : X → X → ℝ)
    (psi : X → O → ℝ) (y : ℕ → O) (T : ℕ) (t : ℕ) (x : X) : ℝ :=
  if T ≤ t then 1
  else ∑ x' : X, Q x x' * psi x' (y (t + 1)) * hmmBackward Q psi y T (t + 1) x'
termination_by T - t

theorem hmmBackward_def [Fintype X] (Q : X → X → ℝ)
    (psi : X → O → ℝ) (y : ℕ → O) (T t : ℕ) (x : X) :
    hmmBackward Q psi y T t x =
      if T ≤ t then 1
      else ∑ x' : X, Q x x' * psi x' (y (t + 1)) * hmmBackward Q psi y T (t + 1) x' := by
  rw [hmmBackward]

@[simp, grind =]
theorem hmmBackward_of_ge [Fintype X] (Q : X → X → ℝ)
    (psi : X → O → ℝ) (y : ℕ → O) {T t : ℕ} (h : T ≤ t) (x : X) :
    hmmBackward Q psi y T t x = 1 := by
  rw [hmmBackward]; simp [h]

theorem hmmBackward_self [Fintype X] (Q : X → X → ℝ)
    (psi : X → O → ℝ) (y : ℕ → O) (T : ℕ) (x : X) :
    hmmBackward Q psi y T T x = 1 :=
  hmmBackward_of_ge Q psi y le_rfl x

theorem hmmBackward_of_lt [Fintype X] (Q : X → X → ℝ)
    (psi : X → O → ℝ) (y : ℕ → O) {T t : ℕ} (h : t < T) (x : X) :
    hmmBackward Q psi y T t x =
      ∑ x' : X, Q x x' * psi x' (y (t + 1)) * hmmBackward Q psi y T (t + 1) x' := by
  rw [hmmBackward]; simp [not_le.mpr h]

/-- Adapted Forward recursion $\alpha_{(e,i,j)}(t)$ for the coupled 3D HMCMM, summing over
predecessor coordinates $(e', i') \in S \times S$ at each step $t + 1$. -/
noncomputable def hmcmmForward [Fintype S] (p : (S × S) → (S × S) → ℝ)
    (pi : S × S → ℝ) (psi : (S × S × S) → O → ℝ) (y : ℕ → O) :
    ℕ → (S × S × S) → ℝ
  | 0, x => hmcmmSecondMarginal p x.1 x.2.1 x.2.2 * pi (x.1, x.2.1) * psi x (y 0)
  | t + 1, x =>
      psi x (y (t + 1)) *
        ∑ s' : S × S,
          (hmcmmSecondMarginal p x.1 x.2.1 x.2.2 * p s' (x.1, x.2.1) /
            hmcmmSecondMarginal p s'.1 s'.2 x.2.1) *
            hmcmmForward p pi psi y t (s'.1, s'.2, x.2.1)

theorem hmcmmForward_def [Fintype S] (p : (S × S) → (S × S) → ℝ)
    (pi : S × S → ℝ) (psi : (S × S × S) → O → ℝ) (y : ℕ → O) (t : ℕ) (x : S × S × S) :
    hmcmmForward p pi psi y t x =
      match t with
      | 0 => hmcmmSecondMarginal p x.1 x.2.1 x.2.2 * pi (x.1, x.2.1) * psi x (y 0)
      | t + 1 =>
          psi x (y (t + 1)) *
            ∑ s' : S × S,
              (hmcmmSecondMarginal p x.1 x.2.1 x.2.2 * p s' (x.1, x.2.1) /
                hmcmmSecondMarginal p s'.1 s'.2 x.2.1) *
                hmcmmForward p pi psi y t (s'.1, s'.2, x.2.1) := by
  cases t <;> rfl

@[simp, grind =]
theorem hmcmmForward_zero [Fintype S] (p : (S × S) → (S × S) → ℝ)
    (pi : S × S → ℝ) (psi : (S × S × S) → O → ℝ) (y : ℕ → O) (e i j : S) :
    hmcmmForward p pi psi y 0 (e, i, j) =
      hmcmmSecondMarginal p e i j * pi (e, i) * psi (e, i, j) (y 0) := by rfl

@[simp, grind =]
theorem hmcmmForward_succ [Fintype S] (p : (S × S) → (S × S) → ℝ)
    (pi : S × S → ℝ) (psi : (S × S × S) → O → ℝ) (y : ℕ → O) (t : ℕ) (e i j : S) :
    hmcmmForward p pi psi y (t + 1) (e, i, j) =
      psi (e, i, j) (y (t + 1)) *
        ∑ s' : S × S,
          (hmcmmSecondMarginal p e i j * p s' (e, i) /
            hmcmmSecondMarginal p s'.1 s'.2 i) *
            hmcmmForward p pi psi y t (s'.1, s'.2, i) := by rfl

/-- Adapted Backward recursion $\beta_{(e,i,j)}(t)$ on horizon $T \in \mathbb{N}$ for the coupled
3D HMCMM, summing over successor coordinates $(e', j') \in S \times S$ for $t < T$. -/
noncomputable def hmcmmBackward [Fintype S] (p : (S × S) → (S × S) → ℝ)
    (psi : (S × S × S) → O → ℝ) (y : ℕ → O) (T : ℕ) (t : ℕ) (x : S × S × S) : ℝ :=
  if T ≤ t then 1
  else
    ∑ s' : S × S,
      (hmcmmSecondMarginal p s'.1 x.2.2 s'.2 * p (x.1, x.2.1) (s'.1, x.2.2) /
        hmcmmSecondMarginal p x.1 x.2.1 x.2.2) *
        psi (s'.1, x.2.2, s'.2) (y (t + 1)) *
        hmcmmBackward p psi y T (t + 1) (s'.1, x.2.2, s'.2)
termination_by T - t

theorem hmcmmBackward_def [Fintype S] (p : (S × S) → (S × S) → ℝ)
    (psi : (S × S × S) → O → ℝ) (y : ℕ → O) (T t : ℕ) (x : S × S × S) :
    hmcmmBackward p psi y T t x =
      if T ≤ t then 1
      else
        ∑ s' : S × S,
          (hmcmmSecondMarginal p s'.1 x.2.2 s'.2 * p (x.1, x.2.1) (s'.1, x.2.2) /
            hmcmmSecondMarginal p x.1 x.2.1 x.2.2) *
            psi (s'.1, x.2.2, s'.2) (y (t + 1)) *
            hmcmmBackward p psi y T (t + 1) (s'.1, x.2.2, s'.2) := by
  rw [hmcmmBackward]

@[simp, grind =]
theorem hmcmmBackward_of_ge [Fintype S] (p : (S × S) → (S × S) → ℝ)
    (psi : (S × S × S) → O → ℝ) (y : ℕ → O) {T t : ℕ} (h : T ≤ t) (x : S × S × S) :
    hmcmmBackward p psi y T t x = 1 := by
  rw [hmcmmBackward]; simp [h]

theorem hmcmmBackward_self [Fintype S] (p : (S × S) → (S × S) → ℝ)
    (psi : (S × S × S) → O → ℝ) (y : ℕ → O) (T : ℕ) (x : S × S × S) :
    hmcmmBackward p psi y T T x = 1 :=
  hmcmmBackward_of_ge p psi y le_rfl x

theorem hmcmmBackward_of_lt [Fintype S] (p : (S × S) → (S × S) → ℝ)
    (psi : (S × S × S) → O → ℝ) (y : ℕ → O) {T t : ℕ} (h : t < T) (e i j : S) :
    hmcmmBackward p psi y T t (e, i, j) =
      ∑ s' : S × S,
        (hmcmmSecondMarginal p s'.1 j s'.2 * p (e, i) (s'.1, j) /
          hmcmmSecondMarginal p e i j) *
          psi (s'.1, j, s'.2) (y (t + 1)) *
          hmcmmBackward p psi y T (t + 1) (s'.1, j, s'.2) := by
  rw [hmcmmBackward]; simp [not_le.mpr h]

/-- The adapted HMCMM Forward recursion coincides with the general HMM Forward recursion
specialized to `rho = hmcmmInit p pi` and `Q = hmcmmTransition p`. -/
theorem hmcmmForward_eq_hmmForward [Fintype S] [DecidableEq S]
    (p : (S × S) → (S × S) → ℝ) (pi : S × S → ℝ)
    (psi : (S × S × S) → O → ℝ) (y : ℕ → O) (t : ℕ) (x : S × S × S) :
    hmcmmForward p pi psi y t x =
      hmmForward (hmcmmInit p pi) (hmcmmTransition p) psi y t x := by
  induction t generalizing x with
  | zero =>
    rcases x with ⟨e, i, j⟩
    simp [hmcmmForward_zero, hmmForward_zero, hmcmmInit_apply]
  | succ t ih =>
    rcases x with ⟨e, i, j⟩
    rw [hmcmmForward_succ, hmmForward_succ]
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    symm
    rw [Finset.sum_eq_single i]
    · rw [hmcmmTransition_same, ih (e', i', i)]
    · intro j' _ hj'; simp [hmcmmTransition_apply, Ne.symm hj']
    · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- The adapted HMCMM Backward recursion coincides with the general HMM Backward recursion
specialized to `Q = hmcmmTransition p`. -/
theorem hmcmmBackward_eq_hmmBackward [Fintype S] [DecidableEq S]
    (p : (S × S) → (S × S) → ℝ) (psi : (S × S × S) → O → ℝ)
    (y : ℕ → O) (T t : ℕ) (x : S × S × S) :
    hmcmmBackward p psi y T t x =
      hmmBackward (hmcmmTransition p) psi y T t x := by
  rcases le_or_gt T t with h | h
  · rw [hmcmmBackward_of_ge p psi y h, hmmBackward_of_ge (hmcmmTransition p) psi y h]
  · rcases x with ⟨e, i, j⟩
    rw [hmcmmBackward_of_lt p psi y h, hmmBackward_of_lt (hmcmmTransition p) psi y h]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [Fintype.sum_prod_type]
    symm
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [hmcmmTransition_same,
        hmcmmBackward_eq_hmmBackward p psi y T (t + 1) (e', j, j')]
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      simp [hmcmmTransition_apply, hi']
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
termination_by T - t

/-- One-step invariance of $\sum_x \alpha_x(t) \beta_x(t)$ between the general HMM Forward and
Backward variables for $t < T$. -/
theorem sum_hmmForward_mul_hmmBackward_succ [Fintype X]
    (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ) (y : ℕ → O)
    {T t : ℕ} (h : t < T) :
    ∑ x : X, hmmForward rho Q psi y t x * hmmBackward Q psi y T t x =
      ∑ x' : X, hmmForward rho Q psi y (t + 1) x' * hmmBackward Q psi y T (t + 1) x' := by
  simp_rw [hmmBackward_of_lt Q psi y h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [hmmForward_succ]
  have hterm :
      ∀ x : X,
        hmmForward rho Q psi y t x *
          (Q x x' * psi x' (y (t + 1)) * hmmBackward Q psi y T (t + 1) x') =
          psi x' (y (t + 1)) * (Q x x' * hmmForward rho Q psi y t x) *
            hmmBackward Q psi y T (t + 1) x' := fun x ↦ by ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Forward-Backward observation likelihood invariance for a general HMM: for every $t \le T$,
$\sum_x \alpha_x(t) \beta_x(t) = \sum_x \alpha_x(T)$. -/
theorem sum_hmmForward_mul_hmmBackward_eq [Fintype X]
    (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ) (y : ℕ → O)
    {T t : ℕ} (h : t ≤ T) :
    ∑ x : X, hmmForward rho Q psi y t x * hmmBackward Q psi y T t x =
      ∑ x : X, hmmForward rho Q psi y T x := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp
  · rw [sum_hmmForward_mul_hmmBackward_succ rho Q psi y hlt,
      sum_hmmForward_mul_hmmBackward_eq rho Q psi y (Nat.succ_le_of_lt hlt)]
termination_by T - t

/-- Forward-Backward observation likelihood invariance for the adapted 3D coupled HMCMM
recursions: for every $t \le T$, $\sum_x \alpha_x(t) \beta_x(t) = \sum_x \alpha_x(T)$. -/
theorem sum_hmcmmForward_mul_hmcmmBackward_eq [Fintype S]
    (p : (S × S) → (S × S) → ℝ) (pi : S × S → ℝ)
    (psi : (S × S × S) → O → ℝ) (y : ℕ → O) {T t : ℕ} (h : t ≤ T) :
    ∑ x : S × S × S, hmcmmForward p pi psi y t x * hmcmmBackward p psi y T t x =
      ∑ x : S × S × S, hmcmmForward p pi psi y T x := by
  classical
  simp_rw [hmcmmForward_eq_hmmForward, hmcmmBackward_eq_hmmBackward]
  exact sum_hmmForward_mul_hmmBackward_eq (hmcmmInit p pi) (hmcmmTransition p) psi y h

end ForwardBackward

/-! ### Canonical `PaperLib` HMM Bridge & Exact Path-Marginal Posterior Identities -/

section CanonicalBridge

variable {X S O : Type*}

/-- Complete-data joint likelihood
$\mathbb{P}(Y_{0:T} = y, X_{0:T} = x \mid M) =
\rho_{x_0} (\prod_{t=0}^{T-1} Q_{x_t, x_{t+1}}) (\prod_{t=0}^T \psi_{x_t}(y_t))$
on a trajectory of length $T + 1$ (Appendix A.3, line 648). -/
def hmmCompleteLikelihood (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ)
    {T : ℕ} (y : Fin (T + 1) → O) (x : Fin (T + 1) → X) : ℝ :=
  rho (x 0) * (∏ t : Fin T, Q (x t.castSucc) (x t.succ)) *
    (∏ t : Fin (T + 1), psi (x t) (y t))

theorem hmmCompleteLikelihood_def (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ)
    {T : ℕ} (y : Fin (T + 1) → O) (x : Fin (T + 1) → X) :
    hmmCompleteLikelihood rho Q psi y x =
      rho (x 0) * (∏ t : Fin T, Q (x t.castSucc) (x t.succ)) *
        (∏ t : Fin (T + 1), psi (x t) (y t)) := by rfl

/-- Exact 1-to-1 bridge between `hmmCompleteLikelihood` and canonical
`ProbabilityTheory.hmmPathJointProb` from
`PaperLib/Probability/MarkovChain/HiddenMarkov.lean`. -/
theorem hmmCompleteLikelihood_eq_hmmPathJointProb (rho : X → ℝ) (Q : X → X → ℝ)
    (psi : X → O → ℝ) {T : ℕ} (y : Fin (T + 1) → O) (x : Fin (T + 1) → X) :
    hmmCompleteLikelihood rho Q psi y x =
      ProbabilityTheory.hmmPathJointProb rho (Matrix.of Q) (Matrix.of psi) T x y := by
  rw [hmmCompleteLikelihood_def, ProbabilityTheory.hmmPathJointProb_def]
  simp only [Matrix.of_apply, Fin.prod_univ_succ]
  rw [Finset.prod_mul_distrib]
  have hcongr :
      (∏ t : Fin T, psi (x t.succ) (y t.succ)) =
        ∏ t : Fin T, psi (x ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)
          (y ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) :=
    Finset.prod_congr rfl fun t _ ↦ rfl
  rw [hcongr]
  ring

private lemma finSnocEquiv_apply {α : Type*} {n : ℕ} (x : Fin (n + 1) → α) :
    Fin.snoc (Fin.init x) (x (Fin.last n)) = x := Fin.snoc_init_self x

/-- Forward path-marginal factorization: summing complete-data likelihoods up to step `t`
over prefixes `x : Fin (t + 1) → X` with terminal state `x (Fin.last t) = a` equals
`hmmForward rho Q psi y t a`. -/
private theorem sum_hmmCompleteLikelihood_prefix_eq [Fintype X] [DecidableEq X]
    (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ) (y : ℕ → O) :
    ∀ (t : ℕ) (a : X),
      (∑ x : Fin (t + 1) → X,
        if x (Fin.last t) = a then
          hmmCompleteLikelihood rho Q psi (fun k : Fin (t + 1) ↦ y k.1) x
        else 0) =
        hmmForward rho Q psi y t a
  | 0, a => by
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ a)]
    · simp [hmmCompleteLikelihood_def, hmmForward_zero]
    · intro x _ hx
      have h0 : x 0 ≠ a := fun h ↦ hx (funext fun k ↦ by rw [Fin.eq_zero k]; exact h)
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  | t + 1, a => by
    let e : (Fin (t + 2) → X) ≃ (Fin (t + 1) → X) × X :=
      { toFun := fun x ↦ (Fin.init x, x (Fin.last (t + 1)))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun x ↦ Fin.snoc_init_self x
        right_inv := fun p ↦ Prod.ext (by simp) (by simp) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hinner :
        ∀ x' : Fin (t + 1) → X,
          (∑ u : X,
            if (e.symm (x', u)) (Fin.last (t + 1)) = a then
              hmmCompleteLikelihood rho Q psi (fun k : Fin (t + 2) ↦ y k.1) (e.symm (x', u))
            else 0) =
            hmmCompleteLikelihood rho Q psi (fun k : Fin (t + 1) ↦ y k.1) x' *
              Q (x' (Fin.last t)) a * psi a (y (t + 1)) := fun x' ↦ by
      simp only [e, Equiv.coe_fn_symm_mk, Fin.snoc_last, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hmmCompleteLikelihood_def]
      have h0 : (Fin.snoc (α := fun _ ↦ X) x' a) 0 = x' 0 := by simp
      have hQ :
          (∏ k : Fin (t + 1),
            Q (Fin.snoc (α := fun _ ↦ X) x' a k.castSucc)
              (Fin.snoc (α := fun _ ↦ X) x' a k.succ)) =
            (∏ k : Fin t, Q (x' k.castSucc) (x' k.succ)) * Q (x' (Fin.last t)) a := by
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun k _ ↦ ?_
          have hk1 : Fin.snoc (α := fun _ ↦ X) x' a k.castSucc.castSucc = x' k.castSucc :=
            Fin.snoc_castSucc (α := fun _ ↦ X) a x' k.castSucc
          have hk2 : Fin.snoc (α := fun _ ↦ X) x' a k.castSucc.succ = x' k.succ := by
            rw [← Fin.castSucc_succ]
            exact Fin.snoc_castSucc (α := fun _ ↦ X) a x' k.succ
          rw [hk1, hk2]
        · have hlast : Fin.snoc (α := fun _ ↦ X) x' a (Fin.last t).castSucc = x' (Fin.last t) :=
            Fin.snoc_castSucc (α := fun _ ↦ X) a x' (Fin.last t)
          have hsucc : Fin.snoc (α := fun _ ↦ X) x' a (Fin.last t).succ = a := by
            simp [Fin.succ_last]
          rw [hlast, hsucc]
      have hpsi :
          (∏ k : Fin (t + 2), psi (Fin.snoc (α := fun _ ↦ X) x' a k) (y k.1)) =
            (∏ k : Fin (t + 1), psi (x' k) (y k.1)) * psi a (y (t + 1)) := by
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [Fin.snoc_castSucc (α := fun _ ↦ X) a x' k]; rfl
        · simp [Fin.snoc_last]
      rw [h0, hQ, hpsi]; ring
    simp_rw [hinner]
    have hsum :
        (∑ x' : Fin (t + 1) → X,
          hmmCompleteLikelihood rho Q psi (fun k : Fin (t + 1) ↦ y k.1) x' *
            Q (x' (Fin.last t)) a * psi a (y (t + 1))) =
          psi a (y (t + 1)) * ∑ b : X, Q b a *
            ∑ x' : Fin (t + 1) → X,
              if x' (Fin.last t) = b then
                hmmCompleteLikelihood rho Q psi (fun k : Fin (t + 1) ↦ y k.1) x'
              else 0 := by
      have hr :
          ∀ b : X,
            Q b a * (∑ x' : Fin (t + 1) → X,
              if x' (Fin.last t) = b then
                hmmCompleteLikelihood rho Q psi (fun k : Fin (t + 1) ↦ y k.1) x'
              else 0) =
              ∑ x' : Fin (t + 1) → X,
                if x' (Fin.last t) = b then
                  Q (x' (Fin.last t)) a *
                    hmmCompleteLikelihood rho Q psi (fun k : Fin (t + 1) ↦ y k.1) x'
                else 0 := fun b ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        split_ifs with h
        · rw [h]
        · simp
      simp_rw [hr]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ ↦ by ring
    rw [hsum, hmmForward_succ]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [sum_hmmCompleteLikelihood_prefix_eq rho Q psi y t b]

/-- Product of transitions and emissions from step `t` to `T` along a trajectory `x`. -/
private def hmmSuffixWeight (Q : X → X → ℝ) (psi : X → O → ℝ)
    {T : ℕ} (y : ℕ → O) (t : ℕ) (x : Fin (T + 1) → X) : ℝ :=
  (∏ k : Fin (T - t), Q (x ⟨t + k.1, by omega⟩) (x ⟨t + k.1 + 1, by omega⟩)) *
    (∏ k : Fin (T - t), psi (x ⟨t + k.1 + 1, by omega⟩) (y (t + k.1 + 1)))

private lemma hmmSuffixWeight_ge (Q : X → X → ℝ) (psi : X → O → ℝ)
    {T : ℕ} (y : ℕ → O) {t : ℕ} (ht : T ≤ t) (x : Fin (T + 1) → X) :
    hmmSuffixWeight Q psi y t x = 1 := by
  have hsub : T - t = 0 := Nat.sub_eq_zero_of_le ht
  have : IsEmpty (Fin (T - t)) := by rw [hsub]; infer_instance
  unfold hmmSuffixWeight
  simp

private lemma hmmSuffixWeight_step (Q : X → X → ℝ) (psi : X → O → ℝ)
    {T t : ℕ} (ht : t < T) (y : ℕ → O) (x : Fin (T + 1) → X) :
    hmmSuffixWeight Q psi y t x =
      Q (x ⟨t, by omega⟩) (x ⟨t + 1, by omega⟩) *
        psi (x ⟨t + 1, by omega⟩) (y (t + 1)) *
        hmmSuffixWeight Q psi y (t + 1) x := by
  unfold hmmSuffixWeight
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  let e : Fin (T - t) ≃ Fin ((T - (t + 1)) + 1) := finCongr hsub
  have hprodQ :
      (∏ k : Fin (T - t), Q (x ⟨t + k.1, by omega⟩) (x ⟨t + k.1 + 1, by omega⟩)) =
        Q (x ⟨t, by omega⟩) (x ⟨t + 1, by omega⟩) *
          (∏ k : Fin (T - (t + 1)),
            Q (x ⟨t + 1 + k.1, by omega⟩) (x ⟨t + 1 + k.1 + 1, by omega⟩)) := by
    rw [← Equiv.prod_comp e.symm, Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) (by simp [e]) (Finset.prod_congr rfl fun k _ ↦ ?_)
    have hidx1 : (⟨t + (e.symm k.succ).1, by omega⟩ : Fin (T + 1)) =
        ⟨t + 1 + k.1, by omega⟩ := by
      ext; change t + (k.1 + 1) = t + 1 + k.1; omega
    have hidx2 : (⟨t + (e.symm k.succ).1 + 1, by omega⟩ : Fin (T + 1)) =
        ⟨t + 1 + k.1 + 1, by omega⟩ := by
      ext; change t + (k.1 + 1) + 1 = t + 1 + k.1 + 1; omega
    rw [hidx1, hidx2]
  have hprodPsi :
      (∏ k : Fin (T - t), psi (x ⟨t + k.1 + 1, by omega⟩) (y (t + k.1 + 1))) =
        psi (x ⟨t + 1, by omega⟩) (y (t + 1)) *
          (∏ k : Fin (T - (t + 1)),
            psi (x ⟨t + 1 + k.1 + 1, by omega⟩) (y (t + 1 + k.1 + 1))) := by
    rw [← Equiv.prod_comp e.symm, Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) (by simp [e]) (Finset.prod_congr rfl fun k _ ↦ ?_)
    have hidx : (⟨t + (e.symm k.succ).1 + 1, by omega⟩ : Fin (T + 1)) =
        ⟨t + 1 + k.1 + 1, by omega⟩ := by
      ext; change t + (k.1 + 1) + 1 = t + 1 + k.1 + 1; omega
    have hy : t + (e.symm k.succ).1 + 1 = t + 1 + k.1 + 1 := by
      change t + (k.1 + 1) + 1 = t + 1 + k.1 + 1; omega
    rw [hidx, hy]
  rw [hprodQ, hprodPsi]; ring

/-- Splitting `hmmCompleteLikelihood` at any time `t ≤ T` into prefix likelihood times
`hmmSuffixWeight`. -/
private lemma hmmCompleteLikelihood_split (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ)
    {T : ℕ} (y : ℕ → O) (t : ℕ) (ht : t ≤ T) (x : Fin (T + 1) → X) :
    hmmCompleteLikelihood rho Q psi (fun k : Fin (T + 1) ↦ y k.1) x =
      hmmCompleteLikelihood rho Q psi (fun k : Fin (t + 1) ↦ y k.1)
          (fun k : Fin (t + 1) ↦ x ⟨k.1, by omega⟩) *
        hmmSuffixWeight Q psi y t x := by
  induction t with
  | zero =>
    unfold hmmCompleteLikelihood hmmSuffixWeight
    simp only [Nat.sub_zero, Fin.prod_univ_zero, Fin.val_zero, mul_one, zero_add]
    have hpsi0 : (∏ k : Fin (0 + 1), psi (x ⟨k.1, by omega⟩) (y k.1)) =
        psi (x ⟨0, by omega⟩) (y 0) := by
      rw [Fin.prod_univ_one]; rfl
    have hQ : (∏ k : Fin T, Q (x k.castSucc) (x k.succ)) =
        ∏ k : Fin T, Q (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩) :=
      Finset.prod_congr rfl fun k _ ↦ rfl
    have hpsi : (∏ k : Fin (T + 1), psi (x k) (y k.1)) =
        psi (x ⟨0, by omega⟩) (y 0) *
          ∏ k : Fin T, psi (x ⟨k.1 + 1, by omega⟩) (y (k.1 + 1)) := by
      rw [Fin.prod_univ_succ]
      exact congrArg (psi (x 0) (y 0) * ·) (Finset.prod_congr rfl fun k _ ↦ rfl)
    have hx0 : x 0 = x ⟨0, by omega⟩ := rfl
    rw [hpsi0, hQ, hpsi, hx0]; ring
  | succ t ih =>
    have ht0 : t ≤ T := Nat.le_of_succ_le ht
    have hlt : t < T := ht
    rw [ih ht0, hmmSuffixWeight_step Q psi hlt y x]
    have hpre :
        hmmCompleteLikelihood rho Q psi (fun k : Fin (t + 2) ↦ y k.1)
            (fun k : Fin (t + 2) ↦ x ⟨k.1, by omega⟩) =
          hmmCompleteLikelihood rho Q psi (fun k : Fin (t + 1) ↦ y k.1)
              (fun k : Fin (t + 1) ↦ x ⟨k.1, by omega⟩) *
            Q (x ⟨t, by omega⟩) (x ⟨t + 1, by omega⟩) *
            psi (x ⟨t + 1, by omega⟩) (y (t + 1)) := by
      unfold hmmCompleteLikelihood
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero]
      have hQcongr :
          (∏ k : Fin t, Q (x ⟨k.1, by omega⟩) (x ⟨k.castSucc.succ.1, by omega⟩)) =
            ∏ k : Fin t, Q (x ⟨k.1, by omega⟩) (x ⟨k.succ.1, by omega⟩) :=
        Finset.prod_congr rfl fun k _ ↦ rfl
      have hlastQ :
          Q (x ⟨t, by omega⟩) (x ⟨(Fin.last t).succ.1, by omega⟩) =
            Q (x ⟨t, by omega⟩) (x ⟨t + 1, by omega⟩) := rfl
      rw [hQcongr, hlastQ]; ring
    rw [hpre]; ring

/-- Splitting a trajectory `Fin (T + 1) → X` at index `t ≤ T` into its prefix `Fin (t + 1) → X`
and strict suffix `Fin (T - t) → X`. -/
private def pathSplitEquiv (X : Type*) (T t : ℕ) (ht : t ≤ T) :
    (Fin (T + 1) → X) ≃ (Fin (t + 1) → X) × (Fin (T - t) → X) where
  toFun x := (fun k ↦ x ⟨k.1, by omega⟩, fun k ↦ x ⟨t + k.1 + 1, by omega⟩)
  invFun p i :=
    if h : i.1 ≤ t then p.1 ⟨i.1, Nat.lt_succ_of_le h⟩
    else p.2 ⟨i.1 - (t + 1), by omega⟩
  left_inv x := by
    ext i
    dsimp
    split_ifs with h
    · simp
    · simp only [show t + (i.1 - (t + 1)) + 1 = i.1 by omega]
  right_inv p := by
    ext k
    · simp [show k.1 ≤ t from Nat.lt_succ_iff.mp k.2]
    · simp [show ¬(t + k.1 + 1 ≤ t) by omega, show t + k.1 + 1 - (t + 1) = k.1 by omega]

private lemma pathSplitEquiv_symm_prefix (X : Type*) (T t : ℕ) (ht : t ≤ T)
    (u : Fin (t + 1) → X) (v : Fin (T - t) → X) (k : Fin (t + 1)) :
    (pathSplitEquiv X T t ht).symm (u, v) ⟨k.1, by omega⟩ = u k := by
  simp [pathSplitEquiv, Nat.lt_succ_iff.mp k.2]

private lemma pathSplitEquiv_symm_suffix (X : Type*) (T t : ℕ) (ht : t ≤ T)
    (u : Fin (t + 1) → X) (v : Fin (T - t) → X) (k : Fin (T - t)) :
    (pathSplitEquiv X T t ht).symm (u, v) ⟨t + k.1 + 1, by omega⟩ = v k := by
  simp [pathSplitEquiv, show ¬(t + k.1 + 1 ≤ t) by omega,
    show t + k.1 + 1 - (t + 1) = k.1 by omega]

private lemma hmmSuffixWeight_symm {T t : ℕ} (ht : t ≤ T) (Q : X → X → ℝ) (psi : X → O → ℝ)
    (y : ℕ → O) (u : Fin (t + 1) → X) (v : Fin (T - t) → X) :
    hmmSuffixWeight Q psi y t ((pathSplitEquiv X T t ht).symm (u, v)) =
      (if h0 : 0 < T - t then
        Q (u (Fin.last t)) (v ⟨0, h0⟩) * psi (v ⟨0, h0⟩) (y (t + 1)) *
          (∏ k : Fin (T - t - 1),
            Q (v ⟨k.1, by omega⟩) (v ⟨k.1 + 1, by omega⟩) *
              psi (v ⟨k.1 + 1, by omega⟩) (y (t + 1 + k.1 + 1)))
      else 1) := by
  by_cases h0 : 0 < T - t
  · simp only [h0, ↓reduceDIte, hmmSuffixWeight]
    have hsub : T - t = (T - t - 1) + 1 := by omega
    let e : Fin (T - t) ≃ Fin ((T - t - 1) + 1) := finCongr hsub
    have hQ :
        (∏ k : Fin (T - t),
          Q ((pathSplitEquiv X T t ht).symm (u, v) ⟨t + k.1, by omega⟩)
            ((pathSplitEquiv X T t ht).symm (u, v) ⟨t + k.1 + 1, by omega⟩)) =
          Q (u (Fin.last t)) (v ⟨0, h0⟩) *
            ∏ k : Fin (T - t - 1), Q (v ⟨k.1, by omega⟩) (v ⟨k.1 + 1, by omega⟩) := by
      rw [← Equiv.prod_comp e.symm, Fin.prod_univ_succ]
      congr 1
      · have h1 : (pathSplitEquiv X T t ht).symm (u, v) ⟨t + (e.symm 0).1, by omega⟩ =
            u (Fin.last t) := by
          simpa [e] using pathSplitEquiv_symm_prefix X T t ht u v (Fin.last t)
        have h2 : (pathSplitEquiv X T t ht).symm (u, v) ⟨t + (e.symm 0).1 + 1, by omega⟩ =
            v ⟨0, h0⟩ :=
          pathSplitEquiv_symm_suffix X T t ht u v ⟨0, h0⟩
        rw [h1, h2]
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        have h1 :
            (pathSplitEquiv X T t ht).symm (u, v) ⟨t + (e.symm k.succ).1, by omega⟩ =
              v ⟨k.1, by omega⟩ := by
          have hk : t + (e.symm k.succ).1 = t + k.1 + 1 := by
            change t + (k.1 + 1) = t + k.1 + 1; omega
          simpa [hk] using pathSplitEquiv_symm_suffix X T t ht u v ⟨k.1, by omega⟩
        have h2 :
            (pathSplitEquiv X T t ht).symm (u, v) ⟨t + (e.symm k.succ).1 + 1, by omega⟩ =
              v ⟨k.1 + 1, by omega⟩ := by
          have hk : t + (e.symm k.succ).1 + 1 = t + (k.1 + 1) + 1 := by
            change t + (k.1 + 1) + 1 = t + (k.1 + 1) + 1; rfl
          simpa [hk] using pathSplitEquiv_symm_suffix X T t ht u v ⟨k.1 + 1, by omega⟩
        rw [h1, h2]
    have hpsi :
        (∏ k : Fin (T - t),
          psi ((pathSplitEquiv X T t ht).symm (u, v) ⟨t + k.1 + 1, by omega⟩) (y (t + k.1 + 1))) =
          psi (v ⟨0, h0⟩) (y (t + 1)) *
            ∏ k : Fin (T - t - 1), psi (v ⟨k.1 + 1, by omega⟩) (y (t + 1 + k.1 + 1)) := by
      rw [← Equiv.prod_comp e.symm, Fin.prod_univ_succ]
      congr 1
      · have h1 : (pathSplitEquiv X T t ht).symm (u, v) ⟨t + (e.symm 0).1 + 1, by omega⟩ =
            v ⟨0, h0⟩ :=
          pathSplitEquiv_symm_suffix X T t ht u v ⟨0, h0⟩
        rw [h1]; rfl
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk : t + (e.symm k.succ).1 + 1 = t + (k.1 + 1) + 1 := by
          change t + (k.1 + 1) + 1 = t + (k.1 + 1) + 1; rfl
        have h1 :
            (pathSplitEquiv X T t ht).symm (u, v) ⟨t + (e.symm k.succ).1 + 1, by omega⟩ =
              v ⟨k.1 + 1, by omega⟩ := by
          simpa [hk] using pathSplitEquiv_symm_suffix X T t ht u v ⟨k.1 + 1, by omega⟩
        have hy : t + (e.symm k.succ).1 + 1 = t + 1 + k.1 + 1 := by
          change t + (k.1 + 1) + 1 = t + 1 + k.1 + 1; omega
        rw [h1, hy]
    rw [hQ, hpsi, Finset.prod_mul_distrib]; ring
  · have hle : T ≤ t := by omega
    simp only [h0, ↓reduceDIte]
    exact hmmSuffixWeight_ge Q psi y hle _

/-- Backward path-marginal factorization: summing suffix weights over `v : Fin (T - t) → X`
with initial point `a : X` equals `hmmBackward Q psi y T t a`. -/
private theorem sum_hmmSuffixWeight_eq [Fintype X] {T : ℕ}
    (Q : X → X → ℝ) (psi : X → O → ℝ) (y : ℕ → O)
    (t : ℕ) (ht : t ≤ T) (a : X) :
    (∑ v : Fin (T - t) → X,
      if h0 : 0 < T - t then
        Q a (v ⟨0, h0⟩) * psi (v ⟨0, h0⟩) (y (t + 1)) *
          (∏ k : Fin (T - t - 1),
            Q (v ⟨k.1, by omega⟩) (v ⟨k.1 + 1, by omega⟩) *
              psi (v ⟨k.1 + 1, by omega⟩) (y (t + 1 + k.1 + 1)))
      else 1) =
      hmmBackward Q psi y T t a := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [hmmBackward_self]
    have hsub : t - t = 0 := Nat.sub_self t
    have : Unique (Fin (t - t) → X) := by rw [hsub]; infer_instance
    simp
  · have h0 : 0 < T - t := Nat.sub_pos_of_lt hlt
    have hsub : T - t = (T - (t + 1)) + 1 := by omega
    let e0 : Fin (T - t) ≃ Fin ((T - (t + 1)) + 1) := finCongr hsub
    let e : (Fin (T - t) → X) ≃ X × (Fin (T - (t + 1)) → X) :=
      { toFun := fun v ↦ (v ⟨0, h0⟩, fun k ↦ v ⟨k.1 + 1, by omega⟩)
        invFun := fun p k ↦ Fin.cons (α := fun _ ↦ X) p.1 p.2 (e0 k)
        left_inv := fun v ↦ by
          ext k
          dsimp
          rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
          · have hk : e0 k = 0 := Fin.ext hk0
            rw [hk, Fin.cons_zero]
            exact congrArg v (Fin.ext hk0.symm)
          · have hk : e0 k = Fin.succ ⟨k.1 - 1, by omega⟩ := Fin.ext (by
              change k.1 = (k.1 - 1) + 1; omega)
            rw [hk, Fin.cons_succ]
            exact congrArg v (Fin.ext (by change (k.1 - 1) + 1 = k.1; omega))
        right_inv := fun p ↦ Prod.ext (by
          change Fin.cons (α := fun _ ↦ X) p.1 p.2 (e0 ⟨0, h0⟩) = p.1
          have hk : e0 ⟨0, h0⟩ = 0 := rfl
          rw [hk, Fin.cons_zero]) (by
          ext k
          change Fin.cons (α := fun _ ↦ X) p.1 p.2 (e0 ⟨k.1 + 1, by omega⟩) = p.2 k
          have hk : e0 ⟨k.1 + 1, by omega⟩ = Fin.succ k := rfl
          rw [hk, Fin.cons_succ]) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    rw [hmmBackward_of_lt Q psi y hlt a]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hrec := sum_hmmSuffixWeight_eq Q psi y (t + 1) hlt b
    rw [← hrec]
    simp only [h0, ↓reduceDIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hv0 : e.symm (b, w) ⟨0, h0⟩ = b := by
      change Fin.cons (α := fun _ ↦ X) b w (e0 ⟨0, h0⟩) = b
      have hk : e0 ⟨0, h0⟩ = 0 := rfl
      rw [hk, Fin.cons_zero]
    rw [hv0]
    by_cases h0' : 0 < T - (t + 1)
    · simp only [h0', ↓reduceDIte]
      have hsub1 : T - t - 1 = (T - (t + 1) - 1) + 1 := by omega
      let e1 : Fin (T - t - 1) ≃ Fin ((T - (t + 1) - 1) + 1) := finCongr hsub1
      have hprod :
          (∏ k : Fin (T - t - 1),
            Q (e.symm (b, w) ⟨k.1, by omega⟩) (e.symm (b, w) ⟨k.1 + 1, by omega⟩) *
              psi (e.symm (b, w) ⟨k.1 + 1, by omega⟩) (y (t + 1 + k.1 + 1))) =
            Q b (w ⟨0, h0'⟩) * psi (w ⟨0, h0'⟩) (y (t + 1 + 1)) *
              (∏ k : Fin (T - (t + 1) - 1),
                Q (w ⟨k.1, by omega⟩) (w ⟨k.1 + 1, by omega⟩) *
                  psi (w ⟨k.1 + 1, by omega⟩) (y (t + 1 + 1 + k.1 + 1))) := by
        rw [← Equiv.prod_comp e1.symm, Fin.prod_univ_succ]
        refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun k _ ↦ ?_)
        · have hA : e.symm (b, w) ⟨(e1.symm 0).1, by omega⟩ = b := by
            simpa [e1] using hv0
          have hB : e.symm (b, w) ⟨(e1.symm 0).1 + 1, by omega⟩ = w ⟨0, h0'⟩ := by
            change Fin.cons (α := fun _ ↦ X) b w (e0 ⟨(e1.symm 0).1 + 1, by omega⟩) = w ⟨0, h0'⟩
            have hk : e0 ⟨(e1.symm 0).1 + 1, by omega⟩ = Fin.succ ⟨0, h0'⟩ :=
              Fin.ext (by change (0 + 1 : ℕ) = 0 + 1; rfl)
            rw [hk, Fin.cons_succ]
          rw [hA, hB]; rfl
        · have hA : e.symm (b, w) ⟨(e1.symm k.succ).1, by omega⟩ = w ⟨k.1, by omega⟩ := by
            change Fin.cons (α := fun _ ↦ X) b w (e0 ⟨(e1.symm k.succ).1, by omega⟩) =
              w ⟨k.1, by omega⟩
            have hk : e0 ⟨(e1.symm k.succ).1, by omega⟩ = Fin.succ ⟨k.1, by omega⟩ :=
              Fin.ext (by change k.1 + 1 = k.1 + 1; rfl)
            rw [hk, Fin.cons_succ]
          have hB : e.symm (b, w) ⟨(e1.symm k.succ).1 + 1, by omega⟩ =
              w ⟨k.1 + 1, by omega⟩ := by
            change Fin.cons (α := fun _ ↦ X) b w (e0 ⟨(e1.symm k.succ).1 + 1, by omega⟩) =
              w ⟨k.1 + 1, by omega⟩
            have hk : e0 ⟨(e1.symm k.succ).1 + 1, by omega⟩ = Fin.succ ⟨k.1 + 1, by omega⟩ :=
              Fin.ext (by change (k.1 + 1) + 1 = (k.1 + 1) + 1; rfl)
            rw [hk, Fin.cons_succ]
          have hy : t + 1 + (e1.symm k.succ).1 + 1 = t + 1 + 1 + k.1 + 1 := by
            change t + 1 + (k.1 + 1) + 1 = t + 1 + 1 + k.1 + 1; omega
          rw [hA, hB, hy]
      rw [hprod]
    · have hT1 : T - t - 1 = 0 := by omega
      have : IsEmpty (Fin (T - t - 1)) := by rw [hT1]; infer_instance
      simp [h0']
termination_by T - t

/-- **Single-time path-marginal identity**: summing the complete-data likelihood over all
paths with $x_t = a$ equals $\alpha_a(t) \beta_a(t)$. -/
theorem sum_hmmCompleteLikelihood_at_eq [Fintype X] [DecidableEq X]
    (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ) (y : ℕ → O)
    {T t : ℕ} (ht : t ≤ T) (a : X) :
    (∑ x : Fin (T + 1) → X,
      if x ⟨t, Nat.lt_succ_of_le ht⟩ = a then
        hmmCompleteLikelihood rho Q psi (fun k : Fin (T + 1) ↦ y k.1) x
      else 0) =
      hmmForward rho Q psi y t a * hmmBackward Q psi y T t a := by
  let e := pathSplitEquiv X T t ht
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hterm :
      ∀ u : Fin (t + 1) → X, ∀ v : Fin (T - t) → X,
        (if (e.symm (u, v)) ⟨t, Nat.lt_succ_of_le ht⟩ = a then
          hmmCompleteLikelihood rho Q psi (fun k : Fin (T + 1) ↦ y k.1) (e.symm (u, v))
        else 0) =
          (if u (Fin.last t) = a then
            hmmCompleteLikelihood rho Q psi (fun k : Fin (t + 1) ↦ y k.1) u
          else 0) *
            (if h0 : 0 < T - t then
              Q a (v ⟨0, h0⟩) * psi (v ⟨0, h0⟩) (y (t + 1)) *
                (∏ k : Fin (T - t - 1),
                  Q (v ⟨k.1, by omega⟩) (v ⟨k.1 + 1, by omega⟩) *
                    psi (v ⟨k.1 + 1, by omega⟩) (y (t + 1 + k.1 + 1)))
            else 1) := fun u v ↦ by
    have hu : (e.symm (u, v)) ⟨t, Nat.lt_succ_of_le ht⟩ = u (Fin.last t) :=
      pathSplitEquiv_symm_prefix X T t ht u v (Fin.last t)
    rw [hu]
    by_cases h : u (Fin.last t) = a
    · simp only [h, ↓reduceIte]
      rw [hmmCompleteLikelihood_split rho Q psi y t ht (e.symm (u, v))]
      have hpre :
          (fun k : Fin (t + 1) ↦ (e.symm (u, v)) ⟨k.1, by omega⟩) = u := by
        ext k; exact pathSplitEquiv_symm_prefix X T t ht u v k
      rw [hpre, hmmSuffixWeight_symm ht Q psi y u v, h]
    · simp [h]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_hmmCompleteLikelihood_prefix_eq rho Q psi y t a,
    sum_hmmSuffixWeight_eq Q psi y t ht a]

/-- **Pairwise path-marginal identity**: summing the complete-data likelihood over all
paths with $x_t = a$ and $x_{t+1} = b$ (for $t < T$) equals
$\alpha_a(t)\,Q_{a,b}\,\psi_b(y_{t+1})\,\beta_b(t+1)$. -/
theorem sum_hmmCompleteLikelihood_pair_eq [Fintype X] [DecidableEq X]
    (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ) (y : ℕ → O)
    {T t : ℕ} (ht : t < T) (a b : X) :
    (∑ x : Fin (T + 1) → X,
      if x ⟨t, Nat.lt_succ_of_lt ht⟩ = a ∧ x ⟨t + 1, Nat.succ_lt_succ ht⟩ = b then
        hmmCompleteLikelihood rho Q psi (fun k : Fin (T + 1) ↦ y k.1) x
      else 0) =
      hmmForward rho Q psi y t a * Q a b * psi b (y (t + 1)) * hmmBackward Q psi y T (t + 1) b := by
  let e := pathSplitEquiv X T t ht.le
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have h0 : 0 < T - t := Nat.sub_pos_of_lt ht
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  let e0 : Fin (T - t) ≃ Fin ((T - (t + 1)) + 1) := finCongr hsub
  let ev : (Fin (T - t) → X) ≃ X × (Fin (T - (t + 1)) → X) :=
    { toFun := fun v ↦ (v ⟨0, h0⟩, fun k ↦ v ⟨k.1 + 1, by omega⟩)
      invFun := fun p k ↦ Fin.cons (α := fun _ ↦ X) p.1 p.2 (e0 k)
      left_inv := fun v ↦ by
        ext k
        dsimp
        rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
        · have hk : e0 k = 0 := Fin.ext hk0
          rw [hk, Fin.cons_zero]
          exact congrArg v (Fin.ext hk0.symm)
        · have hk : e0 k = Fin.succ ⟨k.1 - 1, by omega⟩ := Fin.ext (by
            change k.1 = (k.1 - 1) + 1; omega)
          rw [hk, Fin.cons_succ]
          exact congrArg v (Fin.ext (by change (k.1 - 1) + 1 = k.1; omega))
      right_inv := fun p ↦ Prod.ext (by
        change Fin.cons (α := fun _ ↦ X) p.1 p.2 (e0 ⟨0, h0⟩) = p.1
        have hk : e0 ⟨0, h0⟩ = 0 := rfl
        rw [hk, Fin.cons_zero]) (by
        ext k
        change Fin.cons (α := fun _ ↦ X) p.1 p.2 (e0 ⟨k.1 + 1, by omega⟩) = p.2 k
        have hk : e0 ⟨k.1 + 1, by omega⟩ = Fin.succ k := rfl
        rw [hk, Fin.cons_succ]) }
  have hinner :
      ∀ u : Fin (t + 1) → X,
        (∑ v : Fin (T - t) → X,
          if (e.symm (u, v)) ⟨t, Nat.lt_succ_of_lt ht⟩ = a ∧
              (e.symm (u, v)) ⟨t + 1, Nat.succ_lt_succ ht⟩ = b then
            hmmCompleteLikelihood rho Q psi (fun k : Fin (T + 1) ↦ y k.1) (e.symm (u, v))
          else 0) =
          (if u (Fin.last t) = a then
            hmmCompleteLikelihood rho Q psi (fun k : Fin (t + 1) ↦ y k.1) u
          else 0) * (Q a b * psi b (y (t + 1)) * hmmBackward Q psi y T (t + 1) b) := by
    intro u
    rw [← Equiv.sum_comp ev.symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · have hrec := sum_hmmSuffixWeight_eq Q psi y (t + 1) ht b
      have hterm :
          ∀ w : Fin (T - (t + 1)) → X,
            (if (e.symm (u, ev.symm (b, w))) ⟨t, Nat.lt_succ_of_lt ht⟩ = a ∧
                (e.symm (u, ev.symm (b, w))) ⟨t + 1, Nat.succ_lt_succ ht⟩ = b then
              hmmCompleteLikelihood rho Q psi (fun k : Fin (T + 1) ↦ y k.1)
                (e.symm (u, ev.symm (b, w)))
            else 0) =
              (if u (Fin.last t) = a then
                hmmCompleteLikelihood rho Q psi (fun k : Fin (t + 1) ↦ y k.1) u
              else 0) *
                (Q a b * psi b (y (t + 1)) *
                  (if h0' : 0 < T - (t + 1) then
                    Q b (w ⟨0, h0'⟩) * psi (w ⟨0, h0'⟩) (y (t + 1 + 1)) *
                      (∏ k : Fin (T - (t + 1) - 1),
                        Q (w ⟨k.1, by omega⟩) (w ⟨k.1 + 1, by omega⟩) *
                          psi (w ⟨k.1 + 1, by omega⟩) (y (t + 1 + 1 + k.1 + 1)))
                  else 1)) := fun w ↦ by
        have hu : (e.symm (u, ev.symm (b, w))) ⟨t, Nat.lt_succ_of_lt ht⟩ = u (Fin.last t) :=
          pathSplitEquiv_symm_prefix X T t ht.le u (ev.symm (b, w)) (Fin.last t)
        have hv0 : ev.symm (b, w) ⟨0, h0⟩ = b := by
          change Fin.cons (α := fun _ ↦ X) b w (e0 ⟨0, h0⟩) = b
          have hk : e0 ⟨0, h0⟩ = 0 := rfl
          rw [hk, Fin.cons_zero]
        have hv : (e.symm (u, ev.symm (b, w))) ⟨t + 1, Nat.succ_lt_succ ht⟩ = b := by
          have h1 := pathSplitEquiv_symm_suffix X T t ht.le u (ev.symm (b, w)) ⟨0, h0⟩
          simpa [hv0] using h1
        rw [hu, hv]
        by_cases hua : u (Fin.last t) = a
        · simp only [hua, and_self, ↓reduceIte]
          rw [hmmCompleteLikelihood_split rho Q psi y t ht.le (e.symm (u, ev.symm (b, w)))]
          have hpre :
              (fun k : Fin (t + 1) ↦ (e.symm (u, ev.symm (b, w))) ⟨k.1, by omega⟩) = u := by
            ext k; exact pathSplitEquiv_symm_prefix X T t ht.le u (ev.symm (b, w)) k
          rw [hpre, hmmSuffixWeight_symm ht.le Q psi y u (ev.symm (b, w)), hua]
          simp only [h0, ↓reduceDIte, hv0]
          by_cases h0' : 0 < T - (t + 1)
          · simp only [h0', ↓reduceDIte]
            have hsub1 : T - t - 1 = (T - (t + 1) - 1) + 1 := by omega
            let e1 : Fin (T - t - 1) ≃ Fin ((T - (t + 1) - 1) + 1) := finCongr hsub1
            have hprod :
                (∏ k : Fin (T - t - 1),
                  Q (ev.symm (b, w) ⟨k.1, by omega⟩) (ev.symm (b, w) ⟨k.1 + 1, by omega⟩) *
                    psi (ev.symm (b, w) ⟨k.1 + 1, by omega⟩) (y (t + 1 + k.1 + 1))) =
                  Q b (w ⟨0, h0'⟩) * psi (w ⟨0, h0'⟩) (y (t + 1 + 1)) *
                    (∏ k : Fin (T - (t + 1) - 1),
                      Q (w ⟨k.1, by omega⟩) (w ⟨k.1 + 1, by omega⟩) *
                        psi (w ⟨k.1 + 1, by omega⟩) (y (t + 1 + 1 + k.1 + 1))) := by
              rw [← Equiv.prod_comp e1.symm, Fin.prod_univ_succ]
              refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun k _ ↦ ?_)
              · have hA : ev.symm (b, w) ⟨(e1.symm 0).1, by omega⟩ = b := by
                  simpa [e1] using hv0
                have hB : ev.symm (b, w) ⟨(e1.symm 0).1 + 1, by omega⟩ = w ⟨0, h0'⟩ := by
                  change Fin.cons (α := fun _ ↦ X) b w (e0 ⟨(e1.symm 0).1 + 1, by omega⟩) =
                    w ⟨0, h0'⟩
                  have hk : e0 ⟨(e1.symm 0).1 + 1, by omega⟩ = Fin.succ ⟨0, h0'⟩ :=
                    Fin.ext (by change (0 + 1 : ℕ) = 0 + 1; rfl)
                  rw [hk, Fin.cons_succ]
                rw [hA, hB]; rfl
              · have hA : ev.symm (b, w) ⟨(e1.symm k.succ).1, by omega⟩ = w ⟨k.1, by omega⟩ := by
                  change Fin.cons (α := fun _ ↦ X) b w (e0 ⟨(e1.symm k.succ).1, by omega⟩) =
                    w ⟨k.1, by omega⟩
                  have hk : e0 ⟨(e1.symm k.succ).1, by omega⟩ = Fin.succ ⟨k.1, by omega⟩ :=
                    Fin.ext (by change k.1 + 1 = k.1 + 1; rfl)
                  rw [hk, Fin.cons_succ]
                have hB : ev.symm (b, w) ⟨(e1.symm k.succ).1 + 1, by omega⟩ =
                    w ⟨k.1 + 1, by omega⟩ := by
                  change Fin.cons (α := fun _ ↦ X) b w (e0 ⟨(e1.symm k.succ).1 + 1, by omega⟩) =
                    w ⟨k.1 + 1, by omega⟩
                  have hk : e0 ⟨(e1.symm k.succ).1 + 1, by omega⟩ =
                      Fin.succ ⟨k.1 + 1, by omega⟩ :=
                    Fin.ext (by change (k.1 + 1) + 1 = (k.1 + 1) + 1; rfl)
                  rw [hk, Fin.cons_succ]
                have hy : t + 1 + (e1.symm k.succ).1 + 1 = t + 1 + 1 + k.1 + 1 := by
                  change t + 1 + (k.1 + 1) + 1 = t + 1 + 1 + k.1 + 1; omega
                rw [hA, hB, hy]
            rw [hprod]
          · have hT1 : T - t - 1 = 0 := by omega
            have : IsEmpty (Fin (T - t - 1)) := by rw [hT1]; infer_instance
            simp [h0']
        · simp [hua]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [hrec]
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hv : (e.symm (u, ev.symm (b', w))) ⟨t + 1, Nat.succ_lt_succ ht⟩ = b' := by
        have h1 := pathSplitEquiv_symm_suffix X T t ht.le u (ev.symm (b', w)) ⟨0, h0⟩
        have h2 : ev.symm (b', w) ⟨0, h0⟩ = b' := by
          change Fin.cons (α := fun _ ↦ X) b' w (e0 ⟨0, h0⟩) = b'
          have hk : e0 ⟨0, h0⟩ = 0 := rfl
          rw [hk, Fin.cons_zero]
        simpa [h2] using h1
      simp [hv, hb']
    · intro hb; exact absurd (Finset.mem_univ b) hb
  simp_rw [hinner, ← Finset.sum_mul, sum_hmmCompleteLikelihood_prefix_eq rho Q psi y t a]
  ring

/-- **Observation likelihood bridge**: summing `hmmCompleteLikelihood` over all state
trajectories `x : Fin (T + 1) → X` equals the forward-backward observation likelihood
$\sum_a \alpha_a(T)$ (and hence $\sum_a \alpha_a(t) \beta_a(t)$ for any $t \le T$). -/
theorem sum_hmmCompleteLikelihood_eq_obsLikelihood [Fintype X]
    (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ) (y : ℕ → O) (T : ℕ) :
    (∑ x : Fin (T + 1) → X,
      hmmCompleteLikelihood rho Q psi (fun k : Fin (T + 1) ↦ y k.1) x) =
      ∑ a : X, hmmForward rho Q psi y T a := by
  classical
  have h1 :
      (∑ x : Fin (T + 1) → X,
        hmmCompleteLikelihood rho Q psi (fun k : Fin (T + 1) ↦ y k.1) x) =
        ∑ a : X, ∑ x : Fin (T + 1) → X,
          if x (Fin.last T) = a then
            hmmCompleteLikelihood rho Q psi (fun k : Fin (T + 1) ↦ y k.1) x
          else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp
  rw [h1]
  refine Finset.sum_congr rfl fun a _ ↦ sum_hmmCompleteLikelihood_prefix_eq rho Q psi y T a

/-- The exact HMM posterior path probability
$\mathbb{P}(X_{0:T} = x \mid Y_{0:T} = y, M)$ induced by normalizing `hmmCompleteLikelihood`. -/
noncomputable def hmmPathPosterior [Fintype X] (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ)
    {T : ℕ} (y : Fin (T + 1) → O) (x : Fin (T + 1) → X) : ℝ :=
  hmmCompleteLikelihood rho Q psi y x / ∑ x' : Fin (T + 1) → X, hmmCompleteLikelihood rho Q psi y x'

theorem hmmPathPosterior_def [Fintype X] (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ)
    {T : ℕ} (y : Fin (T + 1) → O) (x : Fin (T + 1) → X) :
    hmmPathPosterior rho Q psi y x =
      hmmCompleteLikelihood rho Q psi y x /
        ∑ x' : Fin (T + 1) → X, hmmCompleteLikelihood rho Q psi y x' := by rfl

theorem hmmPathPosterior_nonneg [Fintype X] (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ)
    {T : ℕ} (y : Fin (T + 1) → O)
    (hrho : ∀ a, 0 ≤ rho a) (hQ : ∀ a b, 0 ≤ Q a b) (hpsi : ∀ a o, 0 ≤ psi a o)
    (x : Fin (T + 1) → X) :
    0 ≤ hmmPathPosterior rho Q psi y x := by
  have hcl : ∀ x', 0 ≤ hmmCompleteLikelihood rho Q psi y x' := fun x' ↦
    mul_nonneg (mul_nonneg (hrho _) (Finset.prod_nonneg fun _ _ ↦ hQ _ _))
      (Finset.prod_nonneg fun _ _ ↦ hpsi _ _)
  exact div_nonneg (hcl x) (Finset.sum_nonneg fun x' _ ↦ hcl x')

theorem sum_hmmPathPosterior_eq_one [Fintype X] (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ)
    {T : ℕ} (y : Fin (T + 1) → O)
    (hobs : ∑ x : Fin (T + 1) → X, hmmCompleteLikelihood rho Q psi y x ≠ 0) :
    ∑ x : Fin (T + 1) → X, hmmPathPosterior rho Q psi y x = 1 := by
  simp_rw [hmmPathPosterior_def, ← Finset.sum_div, div_self hobs]

end CanonicalBridge

end Papers.arxiv_2403_18875

end

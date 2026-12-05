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

public import PaperLib.Probability.MarkovProcess.CountableQMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Compartment Exposed-Infected Model and Joint Observation Process

This module formalizes the transition rate matrices and Kolmogorov differential operators of
Section 2 and Appendix A.1–A.2 of Bouzalmat, de Saporta, and Manou-Abi (`arXiv:2403.18875v1`),
covering the continuous-time bivariate exposed-infected Markov process $(E_t, I_t)_{t \ge 0}$ on
$\mathbb{N} \times \mathbb{N}$ and the three-dimensional joint exposed-infected-isolated process
$(E_t, I_t, Y_{(0,t]})_{t \ge 0}$ on $\mathbb{N} \times \mathbb{N} \times \mathbb{N}$.

## Main declarations

* `Papers.«arxiv-2403.18875».eiRateMatrix`, `Papers.«arxiv-2403.18875».eiRateSupport`,
  `Papers.«arxiv-2403.18875».eiQMatrix`, and
  `Papers.«arxiv-2403.18875».eiQMatrix_cemeteryRate`: the transition rate matrix
  $Q_{(e,i),(e',i')}$ of $(E_t, I_t)_{t \ge 0}$, its finite out-support, row-sum cancellation
  `tsum_eiRateMatrix_row`, and packaging as a canonical conservative `ProbabilityTheory.QMatrix`.
* `Papers.«arxiv-2403.18875».eiForwardKolmogorovRHS` and
  `Papers.«arxiv-2403.18875».IsEIForwardKolmogorovSolution`: the forward Kolmogorov operator of
  Eq. (2.1) and its generator expansion `eiForwardKolmogorovRHS_eq_tsum_mul_eiRateMatrix`.
* `Papers.«arxiv-2403.18875».eiyRateMatrix`, `Papers.«arxiv-2403.18875».eiyExitRate`,
  `Papers.«arxiv-2403.18875».eiyOffRate`, `Papers.«arxiv-2403.18875».eiyRateSupport`,
  `Papers.«arxiv-2403.18875».eiyInSupport`, `Papers.«arxiv-2403.18875».eiyQMatrix`, and
  `Papers.«arxiv-2403.18875».eiyQMatrix_cemeteryRate`: the transition rate matrix
  $\tilde{Q}$ of $(E_t, I_t, Y_{(0,t]})_{t \ge 0}$, its packaging as a canonical conservative
  `ProbabilityTheory.QMatrix`, shift invariance `eiyRateMatrix_add_isolated`, marginalization
  `tsum_eiyRateMatrix_isolated`, and monotonicity invariants
  `add_isolated_le_of_eiyRateMatrix_ne_zero` ($i + y \le i' + y'$) and
  `total_le_of_eiyRateMatrix_ne_zero` ($e + i + y \le e' + i' + y'$).
* `Papers.«arxiv-2403.18875».eiyBackwardKolmogorovRHS` and
  `Papers.«arxiv-2403.18875».IsEIYBackwardKolmogorovSolution`: the backward Kolmogorov operator of
  Lemma 1 (Eq. (2.2)) and its support invariance `eiyBackwardKolmogorovRHS_eq_zero_of_gt`.
* `Papers.«arxiv-2403.18875».eiyInitialCondition` and
  `Papers.«arxiv-2403.18875».eiyInitialConditionPaper`: the Dirac initial condition
  $\mathbf{1}_{e=e'} \mathbf{1}_{i=i'} \mathbf{1}_{y=0}$ versus the literal printed expression
  $\mathbf{1}_{i=i'} \mathbf{1}_{y=0}$, with counterexample
  `not_hasSum_one_eiyInitialConditionPaper`.

## Source correspondence

* `\label{sec:model}`, `\label{eq4.1}` (Section 2.1, rate matrix $Q$): `eiRateMatrix`,
  `eiRateMatrix_expose`, `eiRateMatrix_incubate`, `eiRateMatrix_isolate`, `eiRateMatrix_diag`,
  `tsum_eiRateMatrix_row`.
* `\label{eq2.1}` (Section 2.1, forward Kolmogorov equation): `eiForwardKolmogorovRHS`,
  `eiForwardKolmogorovRHS_eq_tsum_mul_eiRateMatrix`, `IsEIForwardKolmogorovSolution`.
* `\label{sec:obs}`, `\label{lemma2.1}`, `\label{eq2.2}` (Section 2.2, Lemma 1):
  `eiyBackwardKolmogorovRHS`, `eiyBackwardKolmogorovRHS_eq_unconditional`,
  `eiyBackwardKolmogorovRHS_eq_sum_eiyRateMatrix`, `eiyInitialCondition`,
  `IsEIYBackwardKolmogorovSolution`.
* `\label{proof::Th3.1}` (Appendix A.2, lines 575–582, joint rate matrix $\tilde{Q}$):
  `eiyRateMatrix`, `tsum_eiyRateMatrix_row`, `tsum_eiyRateMatrix_isolated`,
  `add_isolated_le_of_eiyRateMatrix_ne_zero`, `total_le_of_eiyRateMatrix_ne_zero`.
* `\label{table7}` (Section 4 benchmark parameters): `eiRateMatrix_benchmark_table7`.
-/

public section

namespace Papers.arxiv_2403_18875

/-! ### Section 2.1: Two-Compartment Exposed-Infected Rate Matrix -/

/-- Transition rate matrix $Q_{(e,i),(e',i')}$ of the continuous-time bivariate Markov
exposed-infected process $(E_t, I_t)_{t \ge 0}$ on $\mathbb{N} \times \mathbb{N}$ with contact
transmission rate `lam`, isolation rate `mu`, incubation rate `alpha`, and exogenous exposure
rate `nu`. -/
def eiRateMatrix (lam mu alpha nu : ℝ) (s s' : ℕ × ℕ) : ℝ :=
  if s' = (s.1 + 1, s.2) then lam * (s.2 : ℝ) + nu
  else if 0 < s.1 ∧ s' = (s.1 - 1, s.2 + 1) then alpha * (s.1 : ℝ)
  else if 0 < s.2 ∧ s' = (s.1, s.2 - 1) then mu * (s.2 : ℝ)
  else if s' = s then -((lam + mu) * (s.2 : ℝ) + alpha * (s.1 : ℝ) + nu)
  else 0

theorem eiRateMatrix_def (lam mu alpha nu : ℝ) (s s' : ℕ × ℕ) :
    eiRateMatrix lam mu alpha nu s s' =
      if s' = (s.1 + 1, s.2) then lam * (s.2 : ℝ) + nu
      else if 0 < s.1 ∧ s' = (s.1 - 1, s.2 + 1) then alpha * (s.1 : ℝ)
      else if 0 < s.2 ∧ s' = (s.1, s.2 - 1) then mu * (s.2 : ℝ)
      else if s' = s then -((lam + mu) * (s.2 : ℝ) + alpha * (s.1 : ℝ) + nu)
      else 0 := by rfl

/-- Exposure transition rate $Q_{(e,i),(e+1,i)} = \lambda i + \nu$. -/
@[simp, grind =]
theorem eiRateMatrix_expose (lam mu alpha nu : ℝ) (e i : ℕ) :
    eiRateMatrix lam mu alpha nu (e, i) (e + 1, i) = lam * (i : ℝ) + nu := by
  simp [eiRateMatrix]

/-- Incubation transition rate $Q_{(e,i),(e-1,i+1)} = \alpha e$ for $e > 0$. -/
@[simp, grind =]
theorem eiRateMatrix_incubate (lam mu alpha nu : ℝ) {e : ℕ} (he : 0 < e) (i : ℕ) :
    eiRateMatrix lam mu alpha nu (e, i) (e - 1, i + 1) = alpha * (e : ℝ) := by
  rw [eiRateMatrix_def]; dsimp only
  have h1 : (e - 1, i + 1) ≠ (e + 1, i) := by simp
  simp only [h1, he, true_and, ↓reduceIte]

@[simp, grind =]
theorem eiRateMatrix_incubate_succ (lam mu alpha nu : ℝ) (e i : ℕ) :
    eiRateMatrix lam mu alpha nu (e + 1, i) (e, i + 1) = alpha * ((e + 1 : ℕ) : ℝ) :=
  eiRateMatrix_incubate lam mu alpha nu (Nat.succ_pos e) i

/-- Isolation transition rate $Q_{(e,i),(e,i-1)} = \mu i$ for $i > 0$. -/
@[simp, grind =]
theorem eiRateMatrix_isolate (lam mu alpha nu : ℝ) (e : ℕ) {i : ℕ} (hi : 0 < i) :
    eiRateMatrix lam mu alpha nu (e, i) (e, i - 1) = mu * (i : ℝ) := by
  rw [eiRateMatrix_def]; dsimp only
  have h1 : (e, i - 1) ≠ (e + 1, i) := by simp
  have h2 : ¬(0 < e ∧ (e, i - 1) = (e - 1, i + 1)) := by simp
  simp only [h1, h2, hi, true_and, ↓reduceIte]

@[simp, grind =]
theorem eiRateMatrix_isolate_succ (lam mu alpha nu : ℝ) (e i : ℕ) :
    eiRateMatrix lam mu alpha nu (e, i + 1) (e, i) = mu * ((i + 1 : ℕ) : ℝ) :=
  eiRateMatrix_isolate lam mu alpha nu e (Nat.succ_pos i)

/-- Diagonal holding rate $Q_{(e,i),(e,i)} = -((\lambda + \mu) i + \alpha e + \nu)$. -/
@[simp, grind =]
theorem eiRateMatrix_diag (lam mu alpha nu : ℝ) (e i : ℕ) :
    eiRateMatrix lam mu alpha nu (e, i) (e, i) =
      -((lam + mu) * (i : ℝ) + alpha * (e : ℝ) + nu) := by
  rw [eiRateMatrix_def]; dsimp only
  have h1 : (e, i) ≠ (e + 1, i) := by simp
  have h2 : ¬(0 < e ∧ (e, i) = (e - 1, i + 1)) := by simp
  have h3 : ¬(0 < i ∧ (e, i) = (e, i - 1)) := by simp; omega
  simp only [h1, h2, h3, ↓reduceIte]

theorem eiRateMatrix_self (lam mu alpha nu : ℝ) (s : ℕ × ℕ) :
    eiRateMatrix lam mu alpha nu s s =
      -((lam + mu) * (s.2 : ℝ) + alpha * (s.1 : ℝ) + nu) :=
  eiRateMatrix_diag lam mu alpha nu s.1 s.2

/-- The transition rate $Q_{(e,i),s'}$ vanishes outside the diagonal and three admissible jumps. -/
theorem eiRateMatrix_eq_zero_of_other (lam mu alpha nu : ℝ) (e i : ℕ) (s' : ℕ × ℕ)
    (hexp : s' ≠ (e + 1, i)) (hinc : ¬(0 < e ∧ s' = (e - 1, i + 1)))
    (hiso : ¬(0 < i ∧ s' = (e, i - 1))) (hdiag : s' ≠ (e, i)) :
    eiRateMatrix lam mu alpha nu (e, i) s' = 0 := by
  rw [eiRateMatrix_def]; dsimp only
  simp only [hexp, hinc, hiso, hdiag, ↓reduceIte]

/-- Off-diagonal entries of `eiRateMatrix` are non-negative for non-negative rate parameters. -/
theorem eiRateMatrix_offDiag_nonneg {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {s s' : ℕ × ℕ} (hne : s ≠ s') :
    0 ≤ eiRateMatrix lam mu alpha nu s s' := by
  rw [eiRateMatrix_def]
  split_ifs with h1 h2 h3 h4
  · positivity
  · positivity
  · positivity
  · exact (hne h4.symm).elim
  · exact le_rfl

/-- Diagonal entries of `eiRateMatrix` are non-positive for non-negative rate parameters. -/
theorem eiRateMatrix_diag_nonpos {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) (s : ℕ × ℕ) :
    eiRateMatrix lam mu alpha nu s s ≤ 0 := by
  rw [eiRateMatrix_self]
  linarith [mul_nonneg (add_nonneg hlam hmu) (Nat.cast_nonneg (α := ℝ) s.2),
    mul_nonneg halpha (Nat.cast_nonneg (α := ℝ) s.1)]

/-- Finite set of candidate states in $\mathbb{N} \times \mathbb{N}$ reachable from $s = (e, i)$
in at most one transition of the exposed-infected Markov process. -/
def eiRateSupport (s : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {(s.1, s.2), (s.1 + 1, s.2), (s.1 - 1, s.2 + 1), (s.1, s.2 - 1)}

theorem eiRateSupport_def (s : ℕ × ℕ) :
    eiRateSupport s =
      {(s.1, s.2), (s.1 + 1, s.2), (s.1 - 1, s.2 + 1), (s.1, s.2 - 1)} := by rfl

@[simp, grind =]
theorem mem_eiRateSupport {s s' : ℕ × ℕ} :
    s' ∈ eiRateSupport s ↔
      s' = (s.1, s.2) ∨ s' = (s.1 + 1, s.2) ∨
        s' = (s.1 - 1, s.2 + 1) ∨ s' = (s.1, s.2 - 1) := by
  simp [eiRateSupport]

/-- The transition rate matrix `eiRateMatrix` vanishes outside `eiRateSupport s`. -/
theorem eiRateMatrix_eq_zero_of_notMem_eiRateSupport (lam mu alpha nu : ℝ)
    {s s' : ℕ × ℕ} (hs' : s' ∉ eiRateSupport s) :
    eiRateMatrix lam mu alpha nu s s' = 0 := by
  rw [mem_eiRateSupport] at hs'
  push Not at hs'
  rcases hs' with ⟨h1, h2, h3, h4⟩
  exact eiRateMatrix_eq_zero_of_other lam mu alpha nu s.1 s.2 s'
    h2 (fun h ↦ h3 h.2) (fun h ↦ h4 h.2) h1

/-- Each row of `eiRateMatrix` sums to zero over its finite support `eiRateSupport s`. -/
@[simp, grind =]
theorem sum_eiRateMatrix_eiRateSupport (lam mu alpha nu : ℝ) (s : ℕ × ℕ) :
    ∑ s' ∈ eiRateSupport s, eiRateMatrix lam mu alpha nu s s' = 0 := by
  rcases s with ⟨_ | e, _ | i⟩
  · change ∑ s' ∈ ({(0, 0), (1, 0), (0, 1), (0, 0)} : Finset (ℕ × ℕ)),
      eiRateMatrix lam mu alpha nu (0, 0) s' = 0
    have h01 : eiRateMatrix lam mu alpha nu (0, 0) (0, 1) = 0 := by
      rw [eiRateMatrix_def]; simp
    simp [h01]
  · change ∑ s' ∈ ({(0, i + 1), (1, i + 1), (0, i + 2), (0, i)} : Finset (ℕ × ℕ)),
      eiRateMatrix lam mu alpha nu (0, i + 1) s' = 0
    have h02 : eiRateMatrix lam mu alpha nu (0, i + 1) (0, i + 2) = 0 := by
      rw [eiRateMatrix_def]; simp
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton,
      eiRateMatrix_diag, eiRateMatrix_expose, h02, eiRateMatrix_isolate_succ]
    push_cast; ring
  · change ∑ s' ∈ ({(e + 1, 0), (e + 2, 0), (e, 1), (e + 1, 0)} : Finset (ℕ × ℕ)),
      eiRateMatrix lam mu alpha nu (e + 1, 0) s' = 0
    have hdup : ({(e + 1, 0), (e + 2, 0), (e, 1), (e + 1, 0)} : Finset (ℕ × ℕ)) =
        {(e + 1, 0), (e + 2, 0), (e, 1)} := by ext x; simp; tauto
    rw [hdup, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton, eiRateMatrix_diag, eiRateMatrix_expose, eiRateMatrix_incubate_succ]
    push_cast; ring
  · change ∑ s' ∈ ({(e + 1, i + 1), (e + 2, i + 1), (e, i + 2), (e + 1, i)} : Finset (ℕ × ℕ)),
      eiRateMatrix lam mu alpha nu (e + 1, i + 1) s' = 0
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton,
      eiRateMatrix_diag, eiRateMatrix_expose, eiRateMatrix_incubate_succ,
      eiRateMatrix_isolate_succ]
    push_cast; ring

theorem hasSum_eiRateMatrix_row (lam mu alpha nu : ℝ) (s : ℕ × ℕ) :
    HasSum (eiRateMatrix lam mu alpha nu s) 0 := by
  rw [← sum_eiRateMatrix_eiRateSupport lam mu alpha nu s]
  exact hasSum_sum_of_ne_finset_zero
    (fun s' hs' ↦ eiRateMatrix_eq_zero_of_notMem_eiRateSupport lam mu alpha nu hs')

/-- The infinite row sum $\sum_{s' \in \mathbb{N}^2} Q_{s, s'}$ vanishes for every $s$. -/
@[simp, grind =]
theorem tsum_eiRateMatrix_row (lam mu alpha nu : ℝ) (s : ℕ × ℕ) :
    (∑' s' : ℕ × ℕ, eiRateMatrix lam mu alpha nu s s') = 0 :=
  (hasSum_eiRateMatrix_row lam mu alpha nu s).tsum_eq

/-- Packaging `eiRateMatrix` as a canonical countable-state `ProbabilityTheory.QMatrix` on
$\mathbb{N} \times \mathbb{N}$ for non-negative rate parameters. -/
def eiQMatrix (lam mu alpha nu : ℝ)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) :
    ProbabilityTheory.QMatrix (ℕ × ℕ) where
  rate := eiRateMatrix lam mu alpha nu
  nonneg_offDiag _ _ hne := eiRateMatrix_offDiag_nonneg hlam hmu halpha hnu hne
  diag_nonpos s := eiRateMatrix_diag_nonpos hlam hmu halpha hnu s
  summable_offDiag s := by
    refine summable_of_ne_finset_zero (s := eiRateSupport s) fun s' hs' ↦ ?_
    exact Set.indicator_apply_eq_zero.mpr fun _ ↦
      eiRateMatrix_eq_zero_of_notMem_eiRateSupport lam mu alpha nu hs'
  subconservative s := by
    have hsum : (∑' s' : ℕ × ℕ, Set.indicator {s}ᶜ (eiRateMatrix lam mu alpha nu s) s') =
        -eiRateMatrix lam mu alpha nu s s := by
      rw [tsum_eq_sum (s := (eiRateSupport s).erase s)]
      · have hcongr : ∑ s' ∈ (eiRateSupport s).erase s,
            Set.indicator {s}ᶜ (eiRateMatrix lam mu alpha nu s) s' =
            ∑ s' ∈ (eiRateSupport s).erase s, eiRateMatrix lam mu alpha nu s s' :=
          Finset.sum_congr rfl fun s' hs' ↦
            Set.indicator_of_mem (by simp [Finset.ne_of_mem_erase hs']) _
        rw [hcongr]
        have hrow := sum_eiRateMatrix_eiRateSupport lam mu alpha nu s
        have hs : s ∈ eiRateSupport s := by rw [mem_eiRateSupport]; left; rfl
        rw [← Finset.add_sum_erase _ _ hs] at hrow
        linarith
      · intro s' hs'
        rw [Finset.mem_erase, not_and_or] at hs'
        rcases hs' with hne | hnot
        · rcases not_not.mp hne with rfl
          simp
        · exact Set.indicator_apply_eq_zero.mpr fun _ ↦
            eiRateMatrix_eq_zero_of_notMem_eiRateSupport lam mu alpha nu hnot
    exact hsum.le

/-- Evaluation of `eiQMatrix` recovers `eiRateMatrix`. -/
@[simp, grind =]
theorem eiQMatrix_apply (lam mu alpha nu : ℝ)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) (s s' : ℕ × ℕ) :
    eiQMatrix lam mu alpha nu hlam hmu halpha hnu s s' =
      eiRateMatrix lam mu alpha nu s s' := by
  rfl

/-- `eiQMatrix` has zero cemetery rate everywhere (conservativity). -/
theorem eiQMatrix_cemeteryRate (lam mu alpha nu : ℝ)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) (s : ℕ × ℕ) :
    (eiQMatrix lam mu alpha nu hlam hmu halpha hnu).cemeteryRate s = 0 := by
  rw [ProbabilityTheory.QMatrix.cemeteryRate_eq_neg_tsum_row]
  simp only [eiQMatrix_apply, tsum_eiRateMatrix_row, neg_zero]

/-! ### Section 2.1: Forward Kolmogorov Differential Equation (Eq. (2.1)) -/

/-- Right-hand side of the forward Kolmogorov differential equation (Eq. (2.1)) for the transition
probabilities $p_{(e,i),(e',i')}(t)$ of $(E_t, I_t)_{t \ge 0}$. -/
def eiForwardKolmogorovRHS (lam mu alpha nu : ℝ) (p : (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
    (s s' : ℕ × ℕ) : ℝ :=
  (if 0 < s'.1 then (lam * (s'.2 : ℝ) + nu) * p s (s'.1 - 1, s'.2) else 0) +
    (if 0 < s'.2 then alpha * ((s'.1 + 1 : ℕ) : ℝ) * p s (s'.1 + 1, s'.2 - 1) else 0) +
    mu * ((s'.2 + 1 : ℕ) : ℝ) * p s (s'.1, s'.2 + 1) -
    ((lam + mu) * (s'.2 : ℝ) + alpha * (s'.1 : ℝ) + nu) * p s (s'.1, s'.2)

theorem eiForwardKolmogorovRHS_def (lam mu alpha nu : ℝ) (p : (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
    (s s' : ℕ × ℕ) :
    eiForwardKolmogorovRHS lam mu alpha nu p s s' =
      (if 0 < s'.1 then (lam * (s'.2 : ℝ) + nu) * p s (s'.1 - 1, s'.2) else 0) +
        (if 0 < s'.2 then alpha * ((s'.1 + 1 : ℕ) : ℝ) * p s (s'.1 + 1, s'.2 - 1) else 0) +
        mu * ((s'.2 + 1 : ℕ) : ℝ) * p s (s'.1, s'.2 + 1) -
        ((lam + mu) * (s'.2 : ℝ) + alpha * (s'.1 : ℝ) + nu) * p s (s'.1, s'.2) := by rfl

@[simp, grind =]
theorem eiForwardKolmogorovRHS_pos (lam mu alpha nu : ℝ) (p : (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
    (s : ℕ × ℕ) {e' i' : ℕ} (he' : 0 < e') (hi' : 0 < i') :
    eiForwardKolmogorovRHS lam mu alpha nu p s (e', i') =
      (lam * (i' : ℝ) + nu) * p s (e' - 1, i') +
        alpha * ((e' + 1 : ℕ) : ℝ) * p s (e' + 1, i' - 1) +
        mu * ((i' + 1 : ℕ) : ℝ) * p s (e', i' + 1) -
        ((lam + mu) * (i' : ℝ) + alpha * (e' : ℝ) + nu) * p s (e', i') := by
  simp [eiForwardKolmogorovRHS, he', hi']

/-- Finite set of states in $\mathbb{N} \times \mathbb{N}$ from which the exposed-infected Markov
process can transition into $s' = (e', i')$ in at most one step. -/
def eiInSupport (s' : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {(s'.1, s'.2), (s'.1 - 1, s'.2), (s'.1 + 1, s'.2 - 1), (s'.1, s'.2 + 1)}

theorem eiInSupport_def (s' : ℕ × ℕ) :
    eiInSupport s' =
      {(s'.1, s'.2), (s'.1 - 1, s'.2), (s'.1 + 1, s'.2 - 1), (s'.1, s'.2 + 1)} := by rfl

@[simp, grind =]
theorem mem_eiInSupport {s'' s' : ℕ × ℕ} :
    s'' ∈ eiInSupport s' ↔
      s'' = (s'.1, s'.2) ∨ s'' = (s'.1 - 1, s'.2) ∨
        s'' = (s'.1 + 1, s'.2 - 1) ∨ s'' = (s'.1, s'.2 + 1) := by
  simp [eiInSupport]

/-- The column entry $Q_{s'', s'}$ vanishes whenever $s'' \notin \mathrm{eiInSupport}(s')$. -/
theorem eiRateMatrix_eq_zero_of_notMem_eiInSupport (lam mu alpha nu : ℝ)
    {s'' s' : ℕ × ℕ} (hs'' : s'' ∉ eiInSupport s') :
    eiRateMatrix lam mu alpha nu s'' s' = 0 := by
  rw [mem_eiInSupport] at hs''
  push Not at hs''
  rcases hs'' with ⟨h1, h2, h3, h4⟩
  rcases s'' with ⟨e, i⟩; rcases s' with ⟨e', i'⟩
  apply eiRateMatrix_eq_zero_of_other
  · intro h; apply h2; ext <;> simp at h ⊢ <;> omega
  · rintro ⟨he, h⟩; apply h3; ext <;> simp at h ⊢ <;> omega
  · rintro ⟨hi, h⟩; apply h4; ext <;> simp at h ⊢ <;> omega
  · intro h; apply h1; ext <;> simp at h ⊢ <;> omega

/-- The forward Kolmogorov right-hand side coincides with
$\sum_{s'' \in \mathrm{eiInSupport}(s')} p_{s, s''} Q_{s'', s'}$. -/
theorem eiForwardKolmogorovRHS_eq_sum_mul_eiRateMatrix (lam mu alpha nu : ℝ)
    (p : (ℕ × ℕ) → (ℕ × ℕ) → ℝ) (s s' : ℕ × ℕ) :
    eiForwardKolmogorovRHS lam mu alpha nu p s s' =
      ∑ s'' ∈ eiInSupport s', p s s'' * eiRateMatrix lam mu alpha nu s'' s' := by
  rcases s' with ⟨_ | e', _ | i'⟩
  · change eiForwardKolmogorovRHS lam mu alpha nu p s (0, 0) =
      ∑ s'' ∈ ({(0, 0), (0, 0), (1, 0), (0, 1)} : Finset (ℕ × ℕ)),
        p s s'' * eiRateMatrix lam mu alpha nu s'' (0, 0)
    have hdup : ({(0, 0), (0, 0), (1, 0), (0, 1)} : Finset (ℕ × ℕ)) =
        {(0, 0), (1, 0), (0, 1)} := by ext x; simp
    have h10 : eiRateMatrix lam mu alpha nu (1, 0) (0, 0) = 0 := by
      rw [eiRateMatrix_def]; simp
    rw [hdup, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton, eiRateMatrix_diag, h10, eiRateMatrix_isolate_succ,
      eiForwardKolmogorovRHS_def]
    simp; ring
  · change eiForwardKolmogorovRHS lam mu alpha nu p s (0, i' + 1) =
      ∑ s'' ∈ ({(0, i' + 1), (0, i' + 1), (1, i'), (0, i' + 2)} : Finset (ℕ × ℕ)),
        p s s'' * eiRateMatrix lam mu alpha nu s'' (0, i' + 1)
    have hdup : ({(0, i' + 1), (0, i' + 1), (1, i'), (0, i' + 2)} : Finset (ℕ × ℕ)) =
        {(0, i' + 1), (1, i'), (0, i' + 2)} := by ext x; simp
    rw [hdup, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton, eiRateMatrix_diag, eiRateMatrix_incubate_succ,
      eiRateMatrix_isolate_succ, eiForwardKolmogorovRHS_def]
    simp; ring
  · change eiForwardKolmogorovRHS lam mu alpha nu p s (e' + 1, 0) =
      ∑ s'' ∈ ({(e' + 1, 0), (e', 0), (e' + 2, 0), (e' + 1, 1)} : Finset (ℕ × ℕ)),
        p s s'' * eiRateMatrix lam mu alpha nu s'' (e' + 1, 0)
    have h20 : eiRateMatrix lam mu alpha nu (e' + 2, 0) (e' + 1, 0) = 0 :=
      eiRateMatrix_eq_zero_of_other lam mu alpha nu (e' + 2) 0 (e' + 1, 0)
        (by simp) (by simp) (by simp) (by simp)
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton,
      eiRateMatrix_diag, eiRateMatrix_expose, h20, eiRateMatrix_isolate_succ,
      eiForwardKolmogorovRHS_def]
    simp; ring
  · change eiForwardKolmogorovRHS lam mu alpha nu p s (e' + 1, i' + 1) =
      ∑ s'' ∈ ({(e' + 1, i' + 1), (e', i' + 1), (e' + 2, i'), (e' + 1, i' + 2)} :
        Finset (ℕ × ℕ)),
        p s s'' * eiRateMatrix lam mu alpha nu s'' (e' + 1, i' + 1)
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton,
      eiRateMatrix_diag, eiRateMatrix_expose, eiRateMatrix_incubate_succ,
      eiRateMatrix_isolate_succ, eiForwardKolmogorovRHS_def]
    simp; ring

/-- The forward Kolmogorov right-hand side equals
$\sum_{s'' \in \mathbb{N}^2} p_{s, s''} Q_{s'', s'}$. -/
theorem eiForwardKolmogorovRHS_eq_tsum_mul_eiRateMatrix (lam mu alpha nu : ℝ)
    (p : (ℕ × ℕ) → (ℕ × ℕ) → ℝ) (s s' : ℕ × ℕ) :
    eiForwardKolmogorovRHS lam mu alpha nu p s s' =
      ∑' s'' : ℕ × ℕ, p s s'' * eiRateMatrix lam mu alpha nu s'' s' := by
  rw [tsum_eq_sum (s := eiInSupport s'), eiForwardKolmogorovRHS_eq_sum_mul_eiRateMatrix]
  intro s'' hs''
  rw [eiRateMatrix_eq_zero_of_notMem_eiInSupport lam mu alpha nu hs'', mul_zero]

/-- Predicate stating that a time-indexed family of transition kernels $p_t((e,i), (e',i'))$
satisfies the forward Kolmogorov differential equation (Eq. (2.1)) on $(0, \infty)$ with Dirac
initial condition at $t = 0$. -/
def IsEIForwardKolmogorovSolution (lam mu alpha nu : ℝ)
    (p : ℝ → (ℕ × ℕ) → (ℕ × ℕ) → ℝ) : Prop :=
  (∀ s s' : ℕ × ℕ, p 0 s s' = if s' = s then 1 else 0) ∧
    ∀ t : ℝ, 0 < t → ∀ s s' : ℕ × ℕ,
      HasDerivAt (fun u ↦ p u s s') (eiForwardKolmogorovRHS lam mu alpha nu (p t) s s') t

theorem IsEIForwardKolmogorovSolution_def (lam mu alpha nu : ℝ)
    (p : ℝ → (ℕ × ℕ) → (ℕ × ℕ) → ℝ) :
    IsEIForwardKolmogorovSolution lam mu alpha nu p =
      ((∀ s s' : ℕ × ℕ, p 0 s s' = if s' = s then 1 else 0) ∧
        ∀ t : ℝ, 0 < t → ∀ s s' : ℕ × ℕ,
          HasDerivAt (fun u ↦ p u s s')
            (eiForwardKolmogorovRHS lam mu alpha nu (p t) s s') t) := by rfl

@[simp, grind =]
theorem isEIForwardKolmogorovSolution_iff (lam mu alpha nu : ℝ)
    (p : ℝ → (ℕ × ℕ) → (ℕ × ℕ) → ℝ) :
    IsEIForwardKolmogorovSolution lam mu alpha nu p ↔
      (∀ s s' : ℕ × ℕ, p 0 s s' = if s' = s then 1 else 0) ∧
        ∀ t : ℝ, 0 < t → ∀ s s' : ℕ × ℕ,
          HasDerivAt (fun u ↦ p u s s')
            (eiForwardKolmogorovRHS lam mu alpha nu (p t) s s') t := by rfl

/-! ### Section 2.2 & Appendix A.2: Joint Exposed-Infected-Isolated Process -/

/-- Transition rate matrix $\tilde{Q}_{(e,i,y),(e',i',y')}$ of the three-dimensional joint
exposed-infected-isolated Markov process $(E_t, I_t, Y_{(0,t]})_{t \ge 0}$ on $\mathbb{N}^3$. -/
def eiyRateMatrix (lam mu alpha nu : ℝ) (s s' : ℕ × ℕ × ℕ) : ℝ :=
  if s' = (s.1 + 1, s.2.1, s.2.2) then lam * (s.2.1 : ℝ) + nu
  else if 0 < s.1 ∧ s' = (s.1 - 1, s.2.1 + 1, s.2.2) then alpha * (s.1 : ℝ)
  else if 0 < s.2.1 ∧ s' = (s.1, s.2.1 - 1, s.2.2 + 1) then mu * (s.2.1 : ℝ)
  else if s' = s then -((lam + mu) * (s.2.1 : ℝ) + alpha * (s.1 : ℝ) + nu)
  else 0

theorem eiyRateMatrix_def (lam mu alpha nu : ℝ) (s s' : ℕ × ℕ × ℕ) :
    eiyRateMatrix lam mu alpha nu s s' =
      if s' = (s.1 + 1, s.2.1, s.2.2) then lam * (s.2.1 : ℝ) + nu
      else if 0 < s.1 ∧ s' = (s.1 - 1, s.2.1 + 1, s.2.2) then alpha * (s.1 : ℝ)
      else if 0 < s.2.1 ∧ s' = (s.1, s.2.1 - 1, s.2.2 + 1) then mu * (s.2.1 : ℝ)
      else if s' = s then -((lam + mu) * (s.2.1 : ℝ) + alpha * (s.1 : ℝ) + nu)
      else 0 := by rfl

/-- Total exit (holding) rate $q(e, i, y) = (\lambda + \mu) i + \alpha e + \nu$ from state
$s = (e, i, y)$. -/
def eiyExitRate (lam mu alpha nu : ℝ) (s : ℕ × ℕ × ℕ) : ℝ :=
  (lam + mu) * (s.2.1 : ℝ) + alpha * (s.1 : ℝ) + nu

theorem eiyExitRate_def (lam mu alpha nu : ℝ) (s : ℕ × ℕ × ℕ) :
    eiyExitRate lam mu alpha nu s =
      (lam + mu) * (s.2.1 : ℝ) + alpha * (s.1 : ℝ) + nu := by rfl

@[simp, grind =]
theorem eiyExitRate_apply (lam mu alpha nu : ℝ) (e i y : ℕ) :
    eiyExitRate lam mu alpha nu (e, i, y) =
      (lam + mu) * (i : ℝ) + alpha * (e : ℝ) + nu := by rfl

theorem eiyExitRate_nonneg {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) (s : ℕ × ℕ × ℕ) :
    0 ≤ eiyExitRate lam mu alpha nu s := by
  rw [eiyExitRate_def]; positivity

/-- Off-diagonal transition rate matrix $\tilde{Q}^+_{s, s'}$ equal to $\tilde{Q}_{s, s'}$ for
$s' \ne s$ and $0$ on the diagonal. -/
def eiyOffRate (lam mu alpha nu : ℝ) (s s' : ℕ × ℕ × ℕ) : ℝ :=
  if s' = s then 0 else eiyRateMatrix lam mu alpha nu s s'

theorem eiyOffRate_def (lam mu alpha nu : ℝ) (s s' : ℕ × ℕ × ℕ) :
    eiyOffRate lam mu alpha nu s s' =
      if s' = s then 0 else eiyRateMatrix lam mu alpha nu s s' := by rfl

@[simp, grind =]
theorem eiyOffRate_self (lam mu alpha nu : ℝ) (s : ℕ × ℕ × ℕ) :
    eiyOffRate lam mu alpha nu s s = 0 := by
  simp [eiyOffRate]

@[simp, grind =]
theorem eiyRateMatrix_expose (lam mu alpha nu : ℝ) (e i y : ℕ) :
    eiyRateMatrix lam mu alpha nu (e, i, y) (e + 1, i, y) = lam * (i : ℝ) + nu := by
  simp [eiyRateMatrix]

@[simp, grind =]
theorem eiyRateMatrix_incubate (lam mu alpha nu : ℝ) {e : ℕ} (he : 0 < e) (i y : ℕ) :
    eiyRateMatrix lam mu alpha nu (e, i, y) (e - 1, i + 1, y) = alpha * (e : ℝ) := by
  rw [eiyRateMatrix_def]; dsimp only
  have h1 : (e - 1, i + 1, y) ≠ (e + 1, i, y) := by simp
  simp only [h1, he, true_and, ↓reduceIte]

@[simp, grind =]
theorem eiyRateMatrix_incubate_succ (lam mu alpha nu : ℝ) (e i y : ℕ) :
    eiyRateMatrix lam mu alpha nu (e + 1, i, y) (e, i + 1, y) =
      alpha * ((e + 1 : ℕ) : ℝ) :=
  eiyRateMatrix_incubate lam mu alpha nu (Nat.succ_pos e) i y

@[simp, grind =]
theorem eiyRateMatrix_isolate (lam mu alpha nu : ℝ) (e : ℕ) {i : ℕ} (hi : 0 < i) (y : ℕ) :
    eiyRateMatrix lam mu alpha nu (e, i, y) (e, i - 1, y + 1) = mu * (i : ℝ) := by
  rw [eiyRateMatrix_def]; dsimp only
  have h1 : (e, i - 1, y + 1) ≠ (e + 1, i, y) := by simp
  have h2 : ¬(0 < e ∧ (e, i - 1, y + 1) = (e - 1, i + 1, y)) := by simp
  simp only [h1, h2, hi, true_and, ↓reduceIte]

@[simp, grind =]
theorem eiyRateMatrix_isolate_succ (lam mu alpha nu : ℝ) (e i y : ℕ) :
    eiyRateMatrix lam mu alpha nu (e, i + 1, y) (e, i, y + 1) =
      mu * ((i + 1 : ℕ) : ℝ) :=
  eiyRateMatrix_isolate lam mu alpha nu e (Nat.succ_pos i) y

@[simp, grind =]
theorem eiyRateMatrix_diag (lam mu alpha nu : ℝ) (e i y : ℕ) :
    eiyRateMatrix lam mu alpha nu (e, i, y) (e, i, y) =
      -((lam + mu) * (i : ℝ) + alpha * (e : ℝ) + nu) := by
  rw [eiyRateMatrix_def]; dsimp only
  have h1 : (e, i, y) ≠ (e + 1, i, y) := by simp
  have h2 : ¬(0 < e ∧ (e, i, y) = (e - 1, i + 1, y)) := by simp
  have h3 : ¬(0 < i ∧ (e, i, y) = (e, i - 1, y + 1)) := by simp
  simp only [h1, h2, h3, ↓reduceIte]

theorem eiyRateMatrix_self (lam mu alpha nu : ℝ) (s : ℕ × ℕ × ℕ) :
    eiyRateMatrix lam mu alpha nu s s = -eiyExitRate lam mu alpha nu s :=
  eiyRateMatrix_diag lam mu alpha nu s.1 s.2.1 s.2.2

theorem eiyRateMatrix_eq_zero_of_other (lam mu alpha nu : ℝ) (e i y : ℕ) (s' : ℕ × ℕ × ℕ)
    (hexp : s' ≠ (e + 1, i, y)) (hinc : ¬(0 < e ∧ s' = (e - 1, i + 1, y)))
    (hiso : ¬(0 < i ∧ s' = (e, i - 1, y + 1))) (hdiag : s' ≠ (e, i, y)) :
    eiyRateMatrix lam mu alpha nu (e, i, y) s' = 0 := by
  rw [eiyRateMatrix_def]; dsimp only
  simp only [hexp, hinc, hiso, hdiag, ↓reduceIte]

theorem eiyRateMatrix_offDiag_nonneg {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {s s' : ℕ × ℕ × ℕ} (hne : s ≠ s') :
    0 ≤ eiyRateMatrix lam mu alpha nu s s' := by
  rw [eiyRateMatrix_def]
  split_ifs with h1 h2 h3 h4
  · positivity
  · positivity
  · positivity
  · exact (hne h4.symm).elim
  · exact le_rfl

theorem eiyOffRate_nonneg {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (s s' : ℕ × ℕ × ℕ) :
    0 ≤ eiyOffRate lam mu alpha nu s s' := by
  rw [eiyOffRate_def]
  split_ifs with h
  · exact le_rfl
  · exact eiyRateMatrix_offDiag_nonneg hlam hmu halpha hnu (Ne.symm h)

theorem eiyRateMatrix_diag_nonpos {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) (s : ℕ × ℕ × ℕ) :
    eiyRateMatrix lam mu alpha nu s s ≤ 0 := by
  rw [eiyRateMatrix_self]
  linarith [eiyExitRate_nonneg hlam hmu halpha hnu s]

/-- Translation invariance of `eiyRateMatrix` along the cumulative isolated count coordinate $y$. -/
@[simp, grind =]
theorem eiyRateMatrix_add_isolated (lam mu alpha nu : ℝ) (e i y e' i' y' k : ℕ) :
    eiyRateMatrix lam mu alpha nu (e, i, y + k) (e', i', y' + k) =
      eiyRateMatrix lam mu alpha nu (e, i, y) (e', i', y') := by
  have h1 : ((e', i', y' + k) = (e + 1, i, y + k)) ↔ ((e', i', y') = (e + 1, i, y)) := by simp
  have h2 : ((e', i', y' + k) = (e - 1, i + 1, y + k)) ↔
      ((e', i', y') = (e - 1, i + 1, y)) := by simp
  have h3 : ((e', i', y' + k) = (e, i - 1, y + k + 1)) ↔
      ((e', i', y') = (e, i - 1, y + 1)) := by simp [Nat.add_right_comm y k 1]
  have h4 : ((e', i', y' + k) = (e, i, y + k)) ↔ ((e', i', y') = (e, i, y)) := by simp
  simp only [eiyRateMatrix_def, h1, h2, h3, h4]

/-- Finite set of candidate states in $\mathbb{N}^3$ reachable from $s = (e, i, y)$ in at most
one transition of the joint exposed-infected-isolated process. -/
def eiyRateSupport (s : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {(s.1, s.2.1, s.2.2), (s.1 + 1, s.2.1, s.2.2),
    (s.1 - 1, s.2.1 + 1, s.2.2), (s.1, s.2.1 - 1, s.2.2 + 1)}

theorem eiyRateSupport_def (s : ℕ × ℕ × ℕ) :
    eiyRateSupport s =
      {(s.1, s.2.1, s.2.2), (s.1 + 1, s.2.1, s.2.2),
        (s.1 - 1, s.2.1 + 1, s.2.2), (s.1, s.2.1 - 1, s.2.2 + 1)} := by rfl

@[simp, grind =]
theorem mem_eiyRateSupport {s s' : ℕ × ℕ × ℕ} :
    s' ∈ eiyRateSupport s ↔
      s' = (s.1, s.2.1, s.2.2) ∨ s' = (s.1 + 1, s.2.1, s.2.2) ∨
        s' = (s.1 - 1, s.2.1 + 1, s.2.2) ∨ s' = (s.1, s.2.1 - 1, s.2.2 + 1) := by
  simp [eiyRateSupport]

theorem eiyRateMatrix_eq_zero_of_notMem_eiyRateSupport (lam mu alpha nu : ℝ)
    {s s' : ℕ × ℕ × ℕ} (hs' : s' ∉ eiyRateSupport s) :
    eiyRateMatrix lam mu alpha nu s s' = 0 := by
  rw [mem_eiyRateSupport] at hs'
  push Not at hs'
  rcases hs' with ⟨h1, h2, h3, h4⟩
  exact eiyRateMatrix_eq_zero_of_other lam mu alpha nu s.1 s.2.1 s.2.2 s'
    h2 (fun h ↦ h3 h.2) (fun h ↦ h4 h.2) h1

theorem eiyOffRate_eq_zero_of_notMem_eiyRateSupport (lam mu alpha nu : ℝ)
    {s s' : ℕ × ℕ × ℕ} (hs' : s' ∉ eiyRateSupport s) :
    eiyOffRate lam mu alpha nu s s' = 0 := by
  rw [eiyOffRate_def]
  split_ifs
  · rfl
  · exact eiyRateMatrix_eq_zero_of_notMem_eiyRateSupport lam mu alpha nu hs'

/-- Finite set of states in $\mathbb{N}^3$ from which the joint process can transition into
$s' = (e', i', y')$ in at most one step. -/
def eiyInSupport (s' : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {(s'.1, s'.2.1, s'.2.2), (s'.1 - 1, s'.2.1, s'.2.2),
    (s'.1 + 1, s'.2.1 - 1, s'.2.2), (s'.1, s'.2.1 + 1, s'.2.2 - 1)}

theorem eiyInSupport_def (s' : ℕ × ℕ × ℕ) :
    eiyInSupport s' =
      {(s'.1, s'.2.1, s'.2.2), (s'.1 - 1, s'.2.1, s'.2.2),
        (s'.1 + 1, s'.2.1 - 1, s'.2.2), (s'.1, s'.2.1 + 1, s'.2.2 - 1)} := by rfl

@[simp, grind =]
theorem mem_eiyInSupport {s s' : ℕ × ℕ × ℕ} :
    s ∈ eiyInSupport s' ↔
      s = (s'.1, s'.2.1, s'.2.2) ∨ s = (s'.1 - 1, s'.2.1, s'.2.2) ∨
        s = (s'.1 + 1, s'.2.1 - 1, s'.2.2) ∨ s = (s'.1, s'.2.1 + 1, s'.2.2 - 1) := by
  simp [eiyInSupport]

theorem eiyRateMatrix_eq_zero_of_notMem_eiyInSupport (lam mu alpha nu : ℝ)
    {s s' : ℕ × ℕ × ℕ} (hs : s ∉ eiyInSupport s') :
    eiyRateMatrix lam mu alpha nu s s' = 0 := by
  rw [mem_eiyInSupport] at hs
  push Not at hs
  rcases hs with ⟨h1, h2, h3, h4⟩
  rcases s with ⟨e, i, y⟩; rcases s' with ⟨e', i', y'⟩
  apply eiyRateMatrix_eq_zero_of_other
  · intro h; apply h2; simp only [Prod.mk.injEq] at h ⊢; omega
  · rintro ⟨he, h⟩; apply h3; simp only [Prod.mk.injEq] at h ⊢; omega
  · rintro ⟨hi, h⟩; apply h4; simp only [Prod.mk.injEq] at h ⊢; omega
  · intro h; apply h1; simp only [Prod.mk.injEq] at h ⊢; omega

theorem eiyOffRate_eq_zero_of_notMem_eiyInSupport (lam mu alpha nu : ℝ)
    {s s' : ℕ × ℕ × ℕ} (hs : s ∉ eiyInSupport s') :
    eiyOffRate lam mu alpha nu s s' = 0 := by
  rw [eiyOffRate_def]
  split_ifs
  · rfl
  · exact eiyRateMatrix_eq_zero_of_notMem_eiyInSupport lam mu alpha nu hs

/-- The four elements of `eiyRateSupport (e, i, y)` are pairwise distinct for all $(e, i, y)$. -/
theorem sum_eiyRateSupport (f : ℕ × ℕ × ℕ → ℝ) (e i y : ℕ) :
    ∑ s' ∈ eiyRateSupport (e, i, y), f s' =
      f (e, i, y) + f (e + 1, i, y) + f (e - 1, i + 1, y) + f (e, i - 1, y + 1) := by
  change ∑ s' ∈ ({(e, i, y), (e + 1, i, y), (e - 1, i + 1, y), (e, i - 1, y + 1)} :
    Finset (ℕ × ℕ × ℕ)), f s' = _
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

@[simp, grind =]
theorem sum_eiyRateMatrix_eiyRateSupport (lam mu alpha nu : ℝ) (s : ℕ × ℕ × ℕ) :
    ∑ s' ∈ eiyRateSupport s, eiyRateMatrix lam mu alpha nu s s' = 0 := by
  rcases s with ⟨_ | e, _ | i, y⟩
  · rw [sum_eiyRateSupport, eiyRateMatrix_diag, eiyRateMatrix_expose]
    have h1 : eiyRateMatrix lam mu alpha nu (0, 0, y) (0, 1, y) = 0 := by
      rw [eiyRateMatrix_def]; simp
    have h2 : eiyRateMatrix lam mu alpha nu (0, 0, y) (0, 0, y + 1) = 0 := by
      rw [eiyRateMatrix_def]; simp
    change -((lam + mu) * ((0 : ℕ) : ℝ) + alpha * ((0 : ℕ) : ℝ) + nu) +
      (lam * ((0 : ℕ) : ℝ) + nu) + eiyRateMatrix lam mu alpha nu (0, 0, y) (0, 1, y) +
      eiyRateMatrix lam mu alpha nu (0, 0, y) (0, 0, y + 1) = 0
    rw [h1, h2]; push_cast; ring
  · rw [sum_eiyRateSupport, eiyRateMatrix_diag, eiyRateMatrix_expose]
    have h1 : eiyRateMatrix lam mu alpha nu (0, i + 1, y) (0, i + 2, y) = 0 := by
      rw [eiyRateMatrix_def]; simp
    change -((lam + mu) * ((i + 1 : ℕ) : ℝ) + alpha * ((0 : ℕ) : ℝ) + nu) +
      (lam * ((i + 1 : ℕ) : ℝ) + nu) + eiyRateMatrix lam mu alpha nu (0, i + 1, y) (0, i + 2, y) +
      eiyRateMatrix lam mu alpha nu (0, i + 1, y) (0, i, y + 1) = 0
    rw [h1, eiyRateMatrix_isolate_succ]; push_cast; ring
  · rw [sum_eiyRateSupport, eiyRateMatrix_diag, eiyRateMatrix_expose]
    have h2 : eiyRateMatrix lam mu alpha nu (e + 1, 0, y) (e + 1, 0, y + 1) = 0 := by
      rw [eiyRateMatrix_def]; simp
    change -((lam + mu) * ((0 : ℕ) : ℝ) + alpha * ((e + 1 : ℕ) : ℝ) + nu) +
      (lam * ((0 : ℕ) : ℝ) + nu) + eiyRateMatrix lam mu alpha nu (e + 1, 0, y) (e, 1, y) +
      eiyRateMatrix lam mu alpha nu (e + 1, 0, y) (e + 1, 0, y + 1) = 0
    rw [eiyRateMatrix_incubate_succ, h2]; push_cast; ring
  · rw [sum_eiyRateSupport, eiyRateMatrix_diag, eiyRateMatrix_expose]
    change -((lam + mu) * ((i + 1 : ℕ) : ℝ) + alpha * ((e + 1 : ℕ) : ℝ) + nu) +
      (lam * ((i + 1 : ℕ) : ℝ) + nu) +
      eiyRateMatrix lam mu alpha nu (e + 1, i + 1, y) (e, i + 2, y) +
      eiyRateMatrix lam mu alpha nu (e + 1, i + 1, y) (e + 1, i, y + 1) = 0
    rw [eiyRateMatrix_incubate_succ, eiyRateMatrix_isolate_succ]; push_cast; ring

/-- The off-diagonal rates out of state $s$ sum to the total exit rate `eiyExitRate`. -/
@[simp, grind =]
theorem sum_eiyOffRate_eiyRateSupport (lam mu alpha nu : ℝ) (s : ℕ × ℕ × ℕ) :
    ∑ s' ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s s' = eiyExitRate lam mu alpha nu s := by
  have hs : s ∈ eiyRateSupport s := by rw [mem_eiyRateSupport]; left; rfl
  have h1 := sum_eiyRateMatrix_eiyRateSupport lam mu alpha nu s
  rw [← Finset.add_sum_erase _ _ hs] at h1
  rw [← Finset.add_sum_erase _ _ hs, eiyOffRate_self, zero_add]
  have hcongr : ∑ s' ∈ (eiyRateSupport s).erase s, eiyOffRate lam mu alpha nu s s' =
      ∑ s' ∈ (eiyRateSupport s).erase s, eiyRateMatrix lam mu alpha nu s s' :=
    Finset.sum_congr rfl fun s' hs' ↦ by
      simp [eiyOffRate_def, Finset.ne_of_mem_erase hs']
  rw [hcongr]
  have hdiag := eiyRateMatrix_self lam mu alpha nu s
  linarith

theorem hasSum_eiyRateMatrix_row (lam mu alpha nu : ℝ) (s : ℕ × ℕ × ℕ) :
    HasSum (eiyRateMatrix lam mu alpha nu s) 0 := by
  rw [← sum_eiyRateMatrix_eiyRateSupport lam mu alpha nu s]
  exact hasSum_sum_of_ne_finset_zero
    (fun s' hs' ↦ eiyRateMatrix_eq_zero_of_notMem_eiyRateSupport lam mu alpha nu hs')

@[simp, grind =]
theorem tsum_eiyRateMatrix_row (lam mu alpha nu : ℝ) (s : ℕ × ℕ × ℕ) :
    (∑' s' : ℕ × ℕ × ℕ, eiyRateMatrix lam mu alpha nu s s') = 0 :=
  (hasSum_eiyRateMatrix_row lam mu alpha nu s).tsum_eq

/-- Packaging `eiyRateMatrix` as a canonical countable-state `ProbabilityTheory.QMatrix` on
$\mathbb{N} \times \mathbb{N} \times \mathbb{N}$ for non-negative rate parameters. -/
def eiyQMatrix (lam mu alpha nu : ℝ)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) :
    ProbabilityTheory.QMatrix (ℕ × ℕ × ℕ) where
  rate := eiyRateMatrix lam mu alpha nu
  nonneg_offDiag _ _ hne := eiyRateMatrix_offDiag_nonneg hlam hmu halpha hnu hne
  diag_nonpos s := eiyRateMatrix_diag_nonpos hlam hmu halpha hnu s
  summable_offDiag s := by
    refine summable_of_ne_finset_zero (s := eiyRateSupport s) fun s' hs' ↦ ?_
    exact Set.indicator_apply_eq_zero.mpr fun _ ↦
      eiyRateMatrix_eq_zero_of_notMem_eiyRateSupport lam mu alpha nu hs'
  subconservative s := by
    have hsum : (∑' s' : ℕ × ℕ × ℕ, Set.indicator {s}ᶜ (eiyRateMatrix lam mu alpha nu s) s') =
        -eiyRateMatrix lam mu alpha nu s s := by
      rw [tsum_eq_sum (s := (eiyRateSupport s).erase s)]
      · have hcongr : ∑ s' ∈ (eiyRateSupport s).erase s,
            Set.indicator {s}ᶜ (eiyRateMatrix lam mu alpha nu s) s' =
            ∑ s' ∈ (eiyRateSupport s).erase s, eiyRateMatrix lam mu alpha nu s s' :=
          Finset.sum_congr rfl fun s' hs' ↦
            Set.indicator_of_mem (by simp [Finset.ne_of_mem_erase hs']) _
        rw [hcongr]
        have hrow := sum_eiyRateMatrix_eiyRateSupport lam mu alpha nu s
        have hs : s ∈ eiyRateSupport s := by rw [mem_eiyRateSupport]; left; rfl
        rw [← Finset.add_sum_erase _ _ hs] at hrow
        linarith
      · intro s' hs'
        rw [Finset.mem_erase, not_and_or] at hs'
        rcases hs' with hne | hnot
        · rcases not_not.mp hne with rfl
          simp
        · exact Set.indicator_apply_eq_zero.mpr fun _ ↦
            eiyRateMatrix_eq_zero_of_notMem_eiyRateSupport lam mu alpha nu hnot
    exact hsum.le

/-- Evaluation of `eiyQMatrix` recovers `eiyRateMatrix`. -/
@[simp, grind =]
theorem eiyQMatrix_apply (lam mu alpha nu : ℝ)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) (s s' : ℕ × ℕ × ℕ) :
    eiyQMatrix lam mu alpha nu hlam hmu halpha hnu s s' =
      eiyRateMatrix lam mu alpha nu s s' := by
  rfl

/-- `eiyQMatrix` has zero cemetery rate everywhere (conservativity). -/
theorem eiyQMatrix_cemeteryRate (lam mu alpha nu : ℝ)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) (s : ℕ × ℕ × ℕ) :
    (eiyQMatrix lam mu alpha nu hlam hmu halpha hnu).cemeteryRate s = 0 := by
  rw [ProbabilityTheory.QMatrix.cemeteryRate_eq_neg_tsum_row]
  simp only [eiyQMatrix_apply, tsum_eiyRateMatrix_row, neg_zero]

/-- Marginalizing $\tilde{Q}_{(e,i,y),(e',i',y')}$ over $y' \in \mathbb{N}$ recovers
$Q_{(e,i),(e',i')}$. -/
@[simp]
theorem tsum_eiyRateMatrix_isolated (lam mu alpha nu : ℝ) (e i y e' i' : ℕ) :
    (∑' y' : ℕ, eiyRateMatrix lam mu alpha nu (e, i, y) (e', i', y')) =
      eiRateMatrix lam mu alpha nu (e, i) (e', i') := by
  rw [tsum_eq_sum (s := ({y, y + 1} : Finset ℕ))]
  · rw [Finset.sum_pair (by omega)]
    by_cases hc3 : 0 < i ∧ (e', i') = (e, i - 1)
    · rcases hc3 with ⟨hi, hpair⟩
      rcases Prod.mk.injEq _ _ _ _ |>.mp hpair.symm with ⟨rfl, rfl⟩
      have h0 : eiyRateMatrix lam mu alpha nu (e, i, y) (e, i - 1, y) = 0 :=
        eiyRateMatrix_eq_zero_of_other lam mu alpha nu e i y (e, i - 1, y)
          (by simp) (by simp) (by simp) (by simp; omega)
      rw [h0, eiyRateMatrix_isolate lam mu alpha nu e hi y,
        eiRateMatrix_isolate lam mu alpha nu e hi, zero_add]
    · have hy1 : eiyRateMatrix lam mu alpha nu (e, i, y) (e', i', y + 1) = 0 :=
        eiyRateMatrix_eq_zero_of_other lam mu alpha nu e i y (e', i', y + 1)
          (by simp) (by simp) (by simpa [Prod.ext_iff] using hc3) (by simp)
      have hy0 : eiyRateMatrix lam mu alpha nu (e, i, y) (e', i', y) =
          eiRateMatrix lam mu alpha nu (e, i) (e', i') := by
        rw [eiyRateMatrix_def, eiRateMatrix_def]; dsimp only
        have h1 : ((e', i', y) = (e + 1, i, y)) ↔ ((e', i') = (e + 1, i)) := by simp [Prod.ext_iff]
        have h2 : (0 < e ∧ (e', i', y) = (e - 1, i + 1, y)) ↔
            (0 < e ∧ (e', i') = (e - 1, i + 1)) := by simp [Prod.ext_iff]
        have h3 : ¬(0 < i ∧ (e', i', y) = (e, i - 1, y + 1)) := by simp
        have h4 : ((e', i', y) = (e, i, y)) ↔ ((e', i') = (e, i)) := by simp [Prod.ext_iff]
        simp only [h1, h2, h3, h4, hc3, ↓reduceIte]
      rw [hy0, hy1, add_zero]
  · intro y' hy'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
    rw [eiyRateMatrix_def]
    split_ifs with h1 h2 h3 h4
    · exfalso; simp only [Prod.mk.injEq] at h1; exact hy'.1 h1.2.2
    · exfalso; rcases h2 with ⟨_, h2⟩; simp only [Prod.mk.injEq] at h2; exact hy'.1 h2.2.2
    · exfalso; rcases h3 with ⟨_, h3⟩; simp only [Prod.mk.injEq] at h3; exact hy'.2 h3.2.2
    · exfalso; simp only [Prod.mk.injEq] at h4; exact hy'.1 h4.2.2
    · rfl

/-- Monotonicity invariant of $i + y$ along every transition: whenever
$\tilde{Q}_{(e,i,y),(e',i',y')} \ne 0$, one has $i + y \le i' + y'$. -/
theorem add_isolated_le_of_eiyRateMatrix_ne_zero {lam mu alpha nu : ℝ}
    {e i y e' i' y' : ℕ}
    (h : eiyRateMatrix lam mu alpha nu (e, i, y) (e', i', y') ≠ 0) :
    i + y ≤ i' + y' := by
  rw [eiyRateMatrix_def] at h
  split_ifs at h with h1 h2 h3 h4
  · simp only [Prod.mk.injEq] at h1; omega
  · rcases h2 with ⟨_, h2⟩; simp only [Prod.mk.injEq] at h2; omega
  · rcases h3 with ⟨_, h3⟩; simp only [Prod.mk.injEq] at h3; omega
  · simp only [Prod.mk.injEq] at h4; omega
  · exact (h rfl).elim

/-- Monotonicity invariant of the total count $e + i + y$ along every transition: whenever
$\tilde{Q}_{(e,i,y),(e',i',y')} \ne 0$, one has $e + i + y \le e' + i' + y' \le e + i + y + 1$. -/
theorem total_le_of_eiyRateMatrix_ne_zero {lam mu alpha nu : ℝ}
    {e i y e' i' y' : ℕ}
    (h : eiyRateMatrix lam mu alpha nu (e, i, y) (e', i', y') ≠ 0) :
    e + i + y ≤ e' + i' + y' ∧ e' + i' + y' ≤ e + i + y + 1 := by
  rw [eiyRateMatrix_def] at h
  split_ifs at h with h1 h2 h3 h4
  · simp only [Prod.mk.injEq] at h1; omega
  · rcases h2 with ⟨_, h2⟩; simp only [Prod.mk.injEq] at h2; omega
  · rcases h3 with ⟨_, h3⟩; simp only [Prod.mk.injEq] at h3; omega
  · simp only [Prod.mk.injEq] at h4; omega
  · exact (h rfl).elim

theorem le_add_isolated_of_eiyRateMatrix_ne_zero {lam mu alpha nu : ℝ}
    {e i e' i' y : ℕ}
    (h : eiyRateMatrix lam mu alpha nu (e, i, 0) (e', i', y) ≠ 0) :
    i ≤ i' + y := by
  simpa using add_isolated_le_of_eiyRateMatrix_ne_zero h

/-! ### Section 2.2: Backward Kolmogorov Operator and Initial Condition (Lemma 1) -/

/-- Right-hand side of the backward Kolmogorov differential equation (Lemma 1, Eq. (2.2)) for the
joint transition probabilities $p_{(e,i),(e',i',y)}(t)$. -/
def eiyBackwardKolmogorovRHS (lam mu alpha nu : ℝ)
    (p : (ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℝ) (s : ℕ × ℕ) (s' : ℕ × ℕ × ℕ) : ℝ :=
  (lam * (s.2 : ℝ) + nu) * p (s.1 + 1, s.2) s' +
    (if 0 < s.1 then alpha * (s.1 : ℝ) * p (s.1 - 1, s.2 + 1) s' else 0) +
    (if 0 < s.2 ∧ 0 < s'.2.2 then
      mu * (s.2 : ℝ) * p (s.1, s.2 - 1) (s'.1, s'.2.1, s'.2.2 - 1)
    else 0) -
    ((lam + mu) * (s.2 : ℝ) + alpha * (s.1 : ℝ) + nu) * p s s'

theorem eiyBackwardKolmogorovRHS_def (lam mu alpha nu : ℝ)
    (p : (ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℝ) (s : ℕ × ℕ) (s' : ℕ × ℕ × ℕ) :
    eiyBackwardKolmogorovRHS lam mu alpha nu p s s' =
      (lam * (s.2 : ℝ) + nu) * p (s.1 + 1, s.2) s' +
        (if 0 < s.1 then alpha * (s.1 : ℝ) * p (s.1 - 1, s.2 + 1) s' else 0) +
        (if 0 < s.2 ∧ 0 < s'.2.2 then
          mu * (s.2 : ℝ) * p (s.1, s.2 - 1) (s'.1, s'.2.1, s'.2.2 - 1)
        else 0) -
        ((lam + mu) * (s.2 : ℝ) + alpha * (s.1 : ℝ) + nu) * p s s' := by rfl

/-- For positive isolated count $y > 0$, `eiyBackwardKolmogorovRHS` matches the unguarded four-term
expression of Lemma 1 (Eq. (2.2)). -/
theorem eiyBackwardKolmogorovRHS_eq_unconditional (lam mu alpha nu : ℝ)
    (p : (ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℝ) (e i e' i' : ℕ) {y : ℕ} (hy : 0 < y) :
    eiyBackwardKolmogorovRHS lam mu alpha nu p (e, i) (e', i', y) =
      (lam * (i : ℝ) + nu) * p (e + 1, i) (e', i', y) +
        alpha * (e : ℝ) * p (e - 1, i + 1) (e', i', y) +
        mu * (i : ℝ) * p (e, i - 1) (e', i', y - 1) -
        ((lam + mu) * (i : ℝ) + alpha * (e : ℝ) + nu) * p (e, i) (e', i', y) := by
  rw [eiyBackwardKolmogorovRHS_def]
  rcases e with _ | e <;> rcases i with _ | i <;> simp [hy]

/-- Generator expansion of `eiyBackwardKolmogorovRHS` over `eiyRateSupport (e, i, 0)`. -/
theorem eiyBackwardKolmogorovRHS_eq_sum_eiyRateMatrix (lam mu alpha nu : ℝ)
    (p : (ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℝ) (e i e' i' y : ℕ) :
    eiyBackwardKolmogorovRHS lam mu alpha nu p (e, i) (e', i', y) =
      ∑ s'' ∈ eiyRateSupport (e, i, 0),
        if s''.2.2 ≤ y then
          eiyRateMatrix lam mu alpha nu (e, i, 0) s'' *
            p (s''.1, s''.2.1) (e', i', y - s''.2.2)
        else 0 := by
  rw [sum_eiyRateSupport, eiyRateMatrix_diag, eiyRateMatrix_expose,
    eiyBackwardKolmogorovRHS_def]
  have hinc : eiyRateMatrix lam mu alpha nu (e, i, 0) (e - 1, i + 1, 0) *
      p (e - 1, i + 1) (e', i', y) =
      if 0 < e then alpha * (e : ℝ) * p (e - 1, i + 1) (e', i', y) else 0 := by
    rcases e with _ | e
    · have : eiyRateMatrix lam mu alpha nu (0, i, 0) (0, i + 1, 0) = 0 := by
        rw [eiyRateMatrix_def]; simp
      simp [this]
    · simp [eiyRateMatrix_incubate_succ]
  have hiso : (if 1 ≤ y then
      eiyRateMatrix lam mu alpha nu (e, i, 0) (e, i - 1, 1) *
        p (e, i - 1) (e', i', y - 1) else 0) =
      if 0 < i ∧ 0 < y then mu * (i : ℝ) * p (e, i - 1) (e', i', y - 1) else 0 := by
    rcases i with _ | i
    · have : eiyRateMatrix lam mu alpha nu (e, 0, 0) (e, 0, 1) = 0 := by
        rw [eiyRateMatrix_def]; simp
      simp [this]
    · have hy : (1 ≤ y) ↔ (0 < y) := Nat.succ_le_iff
      simp [eiyRateMatrix_isolate_succ, hy]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, hinc, hiso]
  ring

/-- Support invariance: if $p$ vanishes for $i > i' + y$, then `eiyBackwardKolmogorovRHS` also
vanishes for $i > i' + y$. -/
theorem eiyBackwardKolmogorovRHS_eq_zero_of_gt (lam mu alpha nu : ℝ)
    {p : (ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℝ}
    (hp : ∀ e i e' i' y : ℕ, i' + y < i → p (e, i) (e', i', y) = 0)
    {e i e' i' y : ℕ} (hgt : i' + y < i) :
    eiyBackwardKolmogorovRHS lam mu alpha nu p (e, i) (e', i', y) = 0 := by
  rw [eiyBackwardKolmogorovRHS_def]
  have h1 : p (e + 1, i) (e', i', y) = 0 := hp (e + 1) i e' i' y hgt
  have h2 : p (e - 1, i + 1) (e', i', y) = 0 :=
    hp (e - 1) (i + 1) e' i' y (Nat.lt_succ_of_lt hgt)
  have h3 : (if 0 < i ∧ 0 < y then
      mu * (i : ℝ) * p (e, i - 1) (e', i', y - 1) else 0) = 0 := by
    split_ifs with hiy
    · rw [hp e (i - 1) e' i' (y - 1) (by omega), mul_zero]
    · rfl
  have h4 : p (e, i) (e', i', y) = 0 := hp e i e' i' y hgt
  simp [h1, h2, h3, h4]

/-- Repaired Dirac initial condition
$p_{(e,i),(e',i',y)}(0) = \mathbf{1}_{e=e'} \mathbf{1}_{i=i'} \mathbf{1}_{y=0}$ at $t = 0$. -/
def eiyInitialCondition (s : ℕ × ℕ) (s' : ℕ × ℕ × ℕ) : ℝ :=
  if s.1 = s'.1 ∧ s.2 = s'.2.1 ∧ s'.2.2 = 0 then 1 else 0

theorem eiyInitialCondition_def (s : ℕ × ℕ) (s' : ℕ × ℕ × ℕ) :
    eiyInitialCondition s s' =
      if s.1 = s'.1 ∧ s.2 = s'.2.1 ∧ s'.2.2 = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem eiyInitialCondition_self (e i : ℕ) :
    eiyInitialCondition (e, i) (e, i, 0) = 1 := by
  simp [eiyInitialCondition]

theorem eiyInitialCondition_eq_ite (s : ℕ × ℕ) (s' : ℕ × ℕ × ℕ) :
    eiyInitialCondition s s' = if s' = (s.1, s.2, 0) then 1 else 0 := by
  rw [eiyInitialCondition_def]
  have h : (s.1 = s'.1 ∧ s.2 = s'.2.1 ∧ s'.2.2 = 0) ↔ s' = (s.1, s.2, 0) := by
    rcases s' with ⟨e', i', y⟩
    simp [eq_comm]
  simp [h]

theorem eiyInitialCondition_eq_zero_of_gt {e i e' i' y : ℕ} (h : i' + y < i) :
    eiyInitialCondition (e, i) (e', i', y) = 0 := by
  rw [eiyInitialCondition_def]
  have hne : ¬(e = e' ∧ i = i' ∧ y = 0) := by omega
  simp [hne]

theorem hasSum_eiyInitialCondition (s : ℕ × ℕ) :
    HasSum (eiyInitialCondition s) 1 := by
  have h : eiyInitialCondition s = fun s' : ℕ × ℕ × ℕ ↦
      if s' = (s.1, s.2, 0) then (1 : ℝ) else 0 := by
    ext s'; exact eiyInitialCondition_eq_ite s s'
  rw [h]
  exact hasSum_ite_eq (s.1, s.2, 0) (1 : ℝ)

@[simp, grind =]
theorem tsum_eiyInitialCondition (s : ℕ × ℕ) :
    (∑' s' : ℕ × ℕ × ℕ, eiyInitialCondition s s') = 1 :=
  (hasSum_eiyInitialCondition s).tsum_eq

/-- Predicate stating that a family $p_t((e,i),(e',i',y))$ satisfies the backward Kolmogorov
differential equation (Lemma 1, Eq. (2.2)) for $t > 0$, vanishes when $i > i' + y$, and satisfies
the Dirac initial condition `eiyInitialCondition` at $t = 0$. -/
def IsEIYBackwardKolmogorovSolution (lam mu alpha nu : ℝ)
    (p : ℝ → (ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℝ) : Prop :=
  (∀ s : ℕ × ℕ, ∀ s' : ℕ × ℕ × ℕ, p 0 s s' = eiyInitialCondition s s') ∧
    (∀ t : ℝ, 0 ≤ t → ∀ e i e' i' y : ℕ, i' + y < i → p t (e, i) (e', i', y) = 0) ∧
    ∀ t : ℝ, 0 < t → ∀ e i e' i' y : ℕ, i ≤ i' + y →
      HasDerivAt (fun u ↦ p u (e, i) (e', i', y))
        (eiyBackwardKolmogorovRHS lam mu alpha nu (p t) (e, i) (e', i', y)) t

theorem IsEIYBackwardKolmogorovSolution_def (lam mu alpha nu : ℝ)
    (p : ℝ → (ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℝ) :
    IsEIYBackwardKolmogorovSolution lam mu alpha nu p =
      ((∀ s : ℕ × ℕ, ∀ s' : ℕ × ℕ × ℕ, p 0 s s' = eiyInitialCondition s s') ∧
        (∀ t : ℝ, 0 ≤ t → ∀ e i e' i' y : ℕ, i' + y < i → p t (e, i) (e', i', y) = 0) ∧
        ∀ t : ℝ, 0 < t → ∀ e i e' i' y : ℕ, i ≤ i' + y →
          HasDerivAt (fun u ↦ p u (e, i) (e', i', y))
            (eiyBackwardKolmogorovRHS lam mu alpha nu (p t) (e, i) (e', i', y)) t) := by rfl

@[simp, grind =]
theorem isEIYBackwardKolmogorovSolution_iff (lam mu alpha nu : ℝ)
    (p : ℝ → (ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℝ) :
    IsEIYBackwardKolmogorovSolution lam mu alpha nu p ↔
      (∀ s : ℕ × ℕ, ∀ s' : ℕ × ℕ × ℕ, p 0 s s' = eiyInitialCondition s s') ∧
        (∀ t : ℝ, 0 ≤ t → ∀ e i e' i' y : ℕ, i' + y < i → p t (e, i) (e', i', y) = 0) ∧
        ∀ t : ℝ, 0 < t → ∀ e i e' i' y : ℕ, i ≤ i' + y →
          HasDerivAt (fun u ↦ p u (e, i) (e', i', y))
            (eiyBackwardKolmogorovRHS lam mu alpha nu (p t) (e, i) (e', i', y)) t := by rfl

/-- Unnormalized indicator $\mathbf{1}_{i=i'} \mathbf{1}_{y=0}$ printed in Lemma 1
(`ei-arxiv-V2.tex` line 153), omitting $\mathbf{1}_{e=e'}$. -/
def eiyInitialConditionPaper (s : ℕ × ℕ) (s' : ℕ × ℕ × ℕ) : ℝ :=
  if s.2 = s'.2.1 ∧ s'.2.2 = 0 then 1 else 0

theorem eiyInitialConditionPaper_def (s : ℕ × ℕ) (s' : ℕ × ℕ × ℕ) :
    eiyInitialConditionPaper s s' =
      if s.2 = s'.2.1 ∧ s'.2.2 = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem eiyInitialConditionPaper_same_infected (e i e' : ℕ) :
    eiyInitialConditionPaper (e, i) (e', i, 0) = 1 := by
  simp [eiyInitialConditionPaper]

theorem eiyInitialConditionPaper_nonneg (s : ℕ × ℕ) (s' : ℕ × ℕ × ℕ) :
    0 ≤ eiyInitialConditionPaper s s' := by
  rw [eiyInitialConditionPaper_def]
  split_ifs <;> norm_num

/-- Formalization note (Lemma 1 initial condition, `ei-arxiv-V2.tex:153`):
`eiyInitialConditionPaper` assigns mass $1$ to both $(e, i, 0)$ and $(e + 1, i, 0)$, so their
sum already equals $2 > 1$. -/
theorem sum_two_eiyInitialConditionPaper_eq_two (e i : ℕ) :
    eiyInitialConditionPaper (e, i) (e, i, 0) +
      eiyInitialConditionPaper (e, i) (e + 1, i, 0) = 2 := by
  norm_num [eiyInitialConditionPaper_same_infected]

/-- Formalization note (Lemma 1 initial condition, `ei-arxiv-V2.tex:153`):
the literal initial condition $\mathbf{1}_{i=i'}\mathbf{1}_{y=0}$ cannot form a probability
distribution on $\mathbb{N}^3$. -/
theorem not_hasSum_one_eiyInitialConditionPaper (s : ℕ × ℕ) :
    ¬ HasSum (eiyInitialConditionPaper s) 1 := by
  intro h
  have hle : ∑ s' ∈ ({(s.1, s.2, 0), (s.1 + 1, s.2, 0)} : Finset (ℕ × ℕ × ℕ)),
      eiyInitialConditionPaper s s' ≤ 1 :=
    sum_le_hasSum _ (fun s' _ ↦ eiyInitialConditionPaper_nonneg s s') h
  rw [Finset.sum_pair (by simp), show s = (s.1, s.2) from rfl,
    sum_two_eiyInitialConditionPaper_eq_two] at hle
  linarith

/-! ### Section 4 Benchmark Sanity Check -/

/-- Concrete evaluation of `eiRateMatrix` on the benchmark parameters
$(\lambda, \mu, \alpha, \nu) = (0.05, 0.2, 0.1, 0.015)$ at state $(e, i) = (2, 1)$. -/
theorem eiRateMatrix_benchmark_table7 :
    eiRateMatrix (1 / 20) (1 / 5) (1 / 10) (3 / 200) (2, 1) (3, 1) = 13 / 200 ∧
      eiRateMatrix (1 / 20) (1 / 5) (1 / 10) (3 / 200) (2, 1) (1, 2) = 1 / 5 ∧
      eiRateMatrix (1 / 20) (1 / 5) (1 / 10) (3 / 200) (2, 1) (2, 0) = 1 / 5 ∧
      eiRateMatrix (1 / 20) (1 / 5) (1 / 10) (3 / 200) (2, 1) (2, 1) = -93 / 200 ∧
      ∑ s' ∈ eiRateSupport (2, 1),
        eiRateMatrix (1 / 20) (1 / 5) (1 / 10) (3 / 200) (2, 1) s' = 0 := by
  refine ⟨?_, ?_, ?_, ?_, sum_eiRateMatrix_eiRateSupport _ _ _ _ (2, 1)⟩
  · rw [eiRateMatrix_expose]; norm_num
  · rw [eiRateMatrix_incubate _ _ _ _ (by decide)]; norm_num
  · rw [eiRateMatrix_isolate _ _ _ _ _ (by decide)]; norm_num
  · rw [eiRateMatrix_diag]; norm_num

end Papers.arxiv_2403_18875

end

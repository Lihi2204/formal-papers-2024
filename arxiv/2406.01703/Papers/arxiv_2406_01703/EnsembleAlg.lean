module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Carty, Young-Pil Choi, Chiara
   Cicolani, Cristina Pignotti, "Asymptotic synchronization of Kuramoto oscillators with time
   delay and non-universal interaction", arXiv:2406.01703v1, https://arxiv.org/abs/2406.01703.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Ha-Li-Zhang Convex-Combination Ensembles and Phase-Diameter Equivalence

This module formalizes the convex-combination ensemble construction of Ha, Li, and Zhang
(Algorithm $\mathcal{A}$ in Section 2 of Carty, Choi, Cicolani, and Pignotti,
`arXiv:2406.01703v1`), the descending-factorial permutation representations of the inductive
weights, the Hardy-Littlewood-Pólya rearrangement characterization of the Lyapunov-type
quantity $q_\theta$, and the phase-diameter equivalence estimate
$(1 - 2/\eta)\, d_\theta \le q_\theta \le d_\theta$.

## Main declarations

- `ensemble`, `vecDiam`: contiguous weighted oscillator ensembles $\mathcal{L}_l^k(C_{l,k})$
  and phase diameter $d_\theta = \max_{i,j} |\theta_i - \theta_j|$.
- `upperCoeff`, `lowerCoeff`: inductive coefficients $\bar{a}_k$ and $\underline{a}_k$, together
  with their descending-factorial polynomial expansions (`upperCoeff_eq_sum_descFactorial`,
  `lowerCoeff_eq_sum_descFactorial`) and reversal symmetry (`lowerCoeff_eq_upperCoeff_rev`).
- `upperEnsemble`, `lowerEnsemble`, `upperWeight`, `lowerWeight`: top-down and bottom-up
  inductive ensembles $\overline{\mathcal{L}}_k^N$ and $\underline{\mathcal{L}}_1^l$, explicit
  normalized convex-combination weights, monotonicity/positivity/tail-weight bounds.
- `permQ`, `qFunc`: permuted ensemble difference and canonical sorted quantity $q_\theta$,
  rearrangement maximality (`permQ_le_of_monotone`, `qFunc_eq_permQ_of_monotone`), and the
  two-sided phase-diameter equivalence (`mul_vecDiam_le_qFunc`, `qFunc_le_vecDiam`).

## Source correspondence

- Section 2 (Algorithm $\mathcal{A}$): `ensemble`, `upperCoeff`, `lowerCoeff`,
  `upperEnsemble`, `lowerEnsemble`, `qFunc`.
- Section 2, Remark 2.1: `upperCoeff_eq_sum_descFactorial`, `lowerCoeff_eq_sum_descFactorial`,
  `lowerCoeff_succ_eq_sum_descFactorial`.
- Section 2, Lemma 2.2 (`\label{Q_dynamic_strongly_connected}`): `mul_vecDiam_le_qFunc`,
  `qFunc_le_vecDiam`.
-/

@[expose] public section

namespace Papers.arxiv_2406_01703

section EnsemblesAndDiameter

/-- Contiguous weighted oscillator ensemble $\mathcal{L}_l^k(C_{l,k}) = \sum_{i=l}^k c_i x_i$. -/
def ensemble {N : ℕ} (l k : Fin N) (c x : Fin N → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc l k, c i * x i

/-- Definitional unfolding lemma for `ensemble`. -/
theorem ensemble_def {N : ℕ} (l k : Fin N) (c x : Fin N → ℝ) :
    ensemble l k c x = ∑ i ∈ Finset.Icc l k, c i * x i :=
  rfl

/-- Phase diameter $d_x = \max_{i, j} |x_i - x_j|$ of an $N$-tuple of real phases (and $0$ when
$N = 0$). -/
def vecDiam {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  if h : 0 < N then
    (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, h⟩, ⟨0, h⟩), Finset.mem_univ _⟩
      fun p => |x p.1 - x p.2|
  else 0

/-- Supremum characterization of `vecDiam` when `Fin N` is nonempty. -/
theorem vecDiam_def {N : ℕ} [Nonempty (Fin N)] (x : Fin N → ℝ) :
    vecDiam x = (Finset.univ : Finset (Fin N × Fin N)).sup' Finset.univ_nonempty
      fun p => |x p.1 - x p.2| := by
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr ‹_›
  rw [vecDiam, dite_eq_left hN]

/-- Every pairwise phase difference $|x_i - x_j|$ is bounded above by `vecDiam x`. -/
theorem abs_sub_le_vecDiam {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) :
    |x i - x j| ≤ vecDiam x := by
  let _ : Nonempty (Fin N) := ⟨i⟩
  rw [vecDiam_def]
  exact Finset.le_sup' (fun p : Fin N × Fin N => |x p.1 - x p.2|) (Finset.mem_univ (i, j))

/-- The phase diameter `vecDiam x` is always nonnegative. -/
theorem vecDiam_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ vecDiam x := by
  by_cases hN : 0 < N
  · let i : Fin N := ⟨0, hN⟩
    calc
      (0 : ℝ) = |x i - x i| := by simp
      _ ≤ vecDiam x := abs_sub_le_vecDiam x i i
  · rw [vecDiam, dite_eq_right hN]

/-- For a monotone $N$-tuple on nonempty `Fin N`, `vecDiam x` equals `x (N - 1) - x 0`. -/
theorem vecDiam_eq_last_sub_first {N : ℕ} [Nonempty (Fin N)] (x : Fin N → ℝ)
    (hx : Monotone x) :
    vecDiam x =
      x ⟨N - 1, Nat.sub_lt (Fin.pos_iff_nonempty.mpr ‹_›) zero_lt_one⟩ -
        x ⟨0, Fin.pos_iff_nonempty.mpr ‹_›⟩ := by
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr ‹_›
  let i₀ : Fin N := ⟨0, hN⟩
  let i₁ : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  apply le_antisymm
  · rw [vecDiam_def]
    refine Finset.sup'_le _ _ fun p _ => ?_
    have hp1_lo : x i₀ ≤ x p.1 := hx (Fin.mk_le_mk.mpr (Nat.zero_le p.1.val))
    have hp1_hi : x p.1 ≤ x i₁ := hx (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt p.1.isLt))
    have hp2_lo : x i₀ ≤ x p.2 := hx (Fin.mk_le_mk.mpr (Nat.zero_le p.2.val))
    have hp2_hi : x p.2 ≤ x i₁ := hx (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt p.2.isLt))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · calc
      x i₁ - x i₀ ≤ |x i₁ - x i₀| := le_abs_self _
      _ ≤ vecDiam x := abs_sub_le_vecDiam x i₁ i₀

/-- Permuting oscillator indices preserves `vecDiam`. -/
theorem vecDiam_comp_perm {N : ℕ} (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    vecDiam (x ∘ σ) = vecDiam x := by
  by_cases hN : 0 < N
  · let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    rw [vecDiam_def, vecDiam_def]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun p _ => ?_
      have hle := abs_sub_le_vecDiam x (σ p.1) (σ p.2)
      rwa [vecDiam_def] at hle
    · refine Finset.sup'_le _ _ fun p _ => ?_
      have hle := abs_sub_le_vecDiam (x ∘ σ) (σ.symm p.1) (σ.symm p.2)
      rw [vecDiam_def] at hle
      simpa [Function.comp] using hle
  · rw [vecDiam, vecDiam, dite_eq_right hN, dite_eq_right hN]

end EnsemblesAndDiameter

section InductiveCoefficients

/-- Top-down inductive coefficient $\bar{a}_{k+1}$ (in 0-based index `k`) for Algorithm
$\mathcal{A}_1$: $\bar{a}_N = 0$ (i.e. `upperCoeff N η (N - 1) = 0`) and
$\bar{a}_{k+1} = \eta (2N - k)(\bar{a}_{k+2} + 1)$ for `k + 1 < N`. -/
def upperCoeff (N : ℕ) (η : ℝ) (k : ℕ) : ℝ :=
  if h : k + 1 < N then
    η * (2 * N - k : ℕ) * (upperCoeff N η (k + 1) + 1)
  else 0
termination_by N - k
decreasing_by omega

/-- Recurrence equation for `upperCoeff` when `k + 1 < N`. -/
theorem upperCoeff_of_lt {N : ℕ} {η : ℝ} {k : ℕ} (hk : k + 1 < N) :
    upperCoeff N η k = η * (2 * N - k : ℕ) * (upperCoeff N η (k + 1) + 1) := by
  rw [upperCoeff, dite_eq_left hk]

/-- Boundary vanishing of `upperCoeff` when `N ≤ k + 1`. -/
theorem upperCoeff_of_le {N : ℕ} {η : ℝ} {k : ℕ} (hk : N ≤ k + 1) :
    upperCoeff N η k = 0 := by
  rw [upperCoeff, dite_eq_right (Nat.not_lt.mpr hk)]

/-- Nonnegativity of `upperCoeff` when `0 ≤ η`. -/
theorem upperCoeff_nonneg (N : ℕ) {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    0 ≤ upperCoeff N η k := by
  induction hd : N - k generalizing k with
  | zero =>
    rw [upperCoeff_of_le (by omega)]
  | succ d ih =>
    by_cases hk : k + 1 < N
    · rw [upperCoeff_of_lt hk]
      have ih' : 0 ≤ upperCoeff N η (k + 1) := ih (k + 1) (by omega)
      positivity
    · rw [upperCoeff_of_le (by omega)]

/-- Descending-factorial expansion for $\bar{a}$: for every $k$,
`upperCoeff N η k` equals $\sum_{j=1}^{N-1-k} \eta^j P(2N - k, j)$. -/
theorem upperCoeff_eq_sum_descFactorial (N : ℕ) (η : ℝ) (k : ℕ) :
    upperCoeff N η k =
      ∑ j ∈ Finset.Icc 1 (N - 1 - k), η ^ j * (Nat.descFactorial (2 * N - k) j : ℝ) := by
  induction hd : N - k generalizing k with
  | zero =>
    have hle : N ≤ k + 1 := by omega
    have hsub : N - 1 - k = 0 := by omega
    rw [upperCoeff_of_le hle, hsub]
    simp
  | succ d ih =>
    by_cases hk : k + 1 < N
    · rw [upperCoeff_of_lt hk, ih (k + 1) (by omega)]
      have hm1 : N - 1 - (k + 1) = d - 1 := by omega
      have hm0 : N - 1 - k = d := by omega
      have hdpos : 1 ≤ d := by omega
      rw [hm1, hm0]
      have h2Nk : 2 * N - k = (2 * N - (k + 1)) + 1 := by omega
      have hIcc : Finset.Icc 0 (d - 1) = insert 0 (Finset.Icc 1 (d - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hsum0 :
          (∑ j ∈ Finset.Icc 1 (d - 1),
              η ^ j * (Nat.descFactorial (2 * N - (k + 1)) j : ℝ)) + 1 =
            ∑ j ∈ Finset.Icc 0 (d - 1),
              η ^ j * (Nat.descFactorial (2 * N - (k + 1)) j : ℝ) := by
        rw [hIcc, Finset.sum_insert (by simp), add_comm]
        simp
      rw [hsum0, Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j₁ _ j₂ _ h
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        refine ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _
        rw [h2Nk, Nat.succ_descFactorial_succ]
        push_cast
        ring
    · have hsub : N - 1 - k = 0 := by omega
      rw [upperCoeff_of_le (by omega), hsub]
      simp

/-- Bottom-up inductive coefficient $\underline{a}_{k+1}$ (in 0-based index `k`) for Algorithm
$\mathcal{A}_2$: $\underline{a}_1 = 0$ and
$\underline{a}_{k+2} = \eta (k + 2 + N)(\underline{a}_{k+1} + 1)$. -/
def lowerCoeff (N : ℕ) (η : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => η * (k + 2 + N : ℕ) * (lowerCoeff N η k + 1)

/-- Base value `lowerCoeff N η 0 = 0`. -/
@[simp]
theorem lowerCoeff_zero (N : ℕ) (η : ℝ) : lowerCoeff N η 0 = 0 :=
  rfl

/-- Recurrence step for `lowerCoeff N η (k + 1)`. -/
theorem lowerCoeff_succ (N : ℕ) (η : ℝ) (k : ℕ) :
    lowerCoeff N η (k + 1) = η * (k + 2 + N : ℕ) * (lowerCoeff N η k + 1) :=
  rfl

/-- Nonnegativity of `lowerCoeff` when `0 ≤ η`. -/
theorem lowerCoeff_nonneg (N : ℕ) {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    0 ≤ lowerCoeff N η k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lowerCoeff_succ]
    positivity

/-- Index-reversal duality between `lowerCoeff` and `upperCoeff` for `k < N`. -/
theorem lowerCoeff_eq_upperCoeff_rev {N : ℕ} (η : ℝ) {k : ℕ} (hk : k < N) :
    lowerCoeff N η k = upperCoeff N η (N - 1 - k) := by
  induction k with
  | zero =>
    rw [lowerCoeff_zero, Nat.sub_zero, upperCoeff_of_le (by omega)]
  | succ k ih =>
    have hk' : k < N := by omega
    rw [lowerCoeff_succ, ih hk']
    have hlt : N - 1 - (k + 1) + 1 < N := by omega
    rw [upperCoeff_of_lt hlt]
    have hidx1 : 2 * N - (N - 1 - (k + 1)) = k + 2 + N := by omega
    have hidx2 : N - 1 - (k + 1) + 1 = N - 1 - k := by omega
    rw [hidx1, hidx2]

/-- Descending-factorial expansion for $\underline{a}$ in 0-based index `k`:
`lowerCoeff N η k` equals $\sum_{j=1}^k \eta^j P(k + 1 + N, j)$. -/
theorem lowerCoeff_eq_sum_descFactorial (N : ℕ) (η : ℝ) (k : ℕ) :
    lowerCoeff N η k =
      ∑ j ∈ Finset.Icc 1 k, η ^ j * (Nat.descFactorial (k + 1 + N) j : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lowerCoeff_succ, ih]
    have hIcc : Finset.Icc 0 k = insert 0 (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hsum0 :
        (∑ j ∈ Finset.Icc 1 k, η ^ j * (Nat.descFactorial (k + 1 + N) j : ℝ)) + 1 =
          ∑ j ∈ Finset.Icc 0 k, η ^ j * (Nat.descFactorial (k + 1 + N) j : ℝ) := by
      rw [hIcc, Finset.sum_insert (by simp), add_comm]
      simp
    rw [hsum0, Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ _ j₂ _ h
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _
      have hsucc : k + 1 + 1 + N = (k + 1 + N) + 1 := by omega
      have hk2 : k + 2 + N = (k + 1 + N) + 1 := by omega
      conv_lhs => rw [hk2]
      conv_rhs => rw [hsucc]
      rw [Nat.succ_descFactorial_succ]
      push_cast
      ring

/-- Descending-factorial expansion for `lowerCoeff N η (k + 1)`:
$\underline{a}_{k+2} = \sum_{j=1}^{k+1} \eta^j P(k + 2 + N, j)$. -/
theorem lowerCoeff_succ_eq_sum_descFactorial (N : ℕ) (η : ℝ) (k : ℕ) :
    lowerCoeff N η (k + 1) =
      ∑ j ∈ Finset.Icc 1 (k + 1), η ^ j * (Nat.descFactorial (k + 2 + N) j : ℝ) := by
  simpa [Nat.add_assoc] using lowerCoeff_eq_sum_descFactorial N η (k + 1)

end InductiveCoefficients

section EnsemblesAndWeights

/-- Top-down inductive ensemble $\overline{\mathcal{L}}_{k+1}^N$ (in 0-based index `k`). -/
noncomputable def upperEnsemble (N : ℕ) (η : ℝ) (x : Fin N → ℝ) (k : ℕ) : ℝ :=
  if hN : 0 < N then
    if hk : k + 1 < N then
      (upperCoeff N η k * upperEnsemble N η x (k + 1) + x ⟨k, Nat.lt_of_succ_lt hk⟩) /
        (upperCoeff N η k + 1)
    else x ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  else 0
termination_by N - k
decreasing_by omega

/-- Recurrence relation for `upperEnsemble` when `k + 1 < N`. -/
theorem upperEnsemble_of_lt {N : ℕ} {η : ℝ} {x : Fin N → ℝ} {k : ℕ} (hk : k + 1 < N) :
    upperEnsemble N η x k =
      (upperCoeff N η k * upperEnsemble N η x (k + 1) + x ⟨k, Nat.lt_of_succ_lt hk⟩) /
        (upperCoeff N η k + 1) := by
  have hN : 0 < N := by omega
  rw [upperEnsemble, dite_eq_left hN, dite_eq_left hk]

/-- Base value `upperEnsemble N η x (N - 1) = x ⟨N - 1, _⟩` when `0 < N`. -/
theorem upperEnsemble_last {N : ℕ} (hN : 0 < N) (η : ℝ) (x : Fin N → ℝ) :
    upperEnsemble N η x (N - 1) = x ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
  rw [upperEnsemble, dite_eq_left hN, dite_eq_right (by omega)]

@[simp]
theorem upperEnsemble_zero_dim (η : ℝ) (x : Fin 0 → ℝ) (k : ℕ) :
    upperEnsemble 0 η x k = 0 := by
  rw [upperEnsemble, dite_eq_right (Nat.lt_irrefl 0)]

/-- Bottom-up inductive ensemble $\underline{\mathcal{L}}_1^{k+1}$ (in 0-based index `k`). -/
noncomputable def lowerEnsemble (N : ℕ) (η : ℝ) (x : Fin N → ℝ) (k : ℕ) : ℝ :=
  if hN : 0 < N then
    match k with
    | 0 => x ⟨0, hN⟩
    | k + 1 =>
      if hk : k + 1 < N then
        (lowerCoeff N η (k + 1) * lowerEnsemble N η x k + x ⟨k + 1, hk⟩) /
          (lowerCoeff N η (k + 1) + 1)
      else x ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  else 0

@[simp]
theorem lowerEnsemble_zero_dim (η : ℝ) (x : Fin 0 → ℝ) (k : ℕ) :
    lowerEnsemble 0 η x k = 0 := by
  rw [lowerEnsemble, dite_eq_right (Nat.lt_irrefl 0)]

/-- Base value `lowerEnsemble N η x 0 = x ⟨0, hN⟩` when `0 < N`. -/
theorem lowerEnsemble_zero {N : ℕ} (hN : 0 < N) (η : ℝ) (x : Fin N → ℝ) :
    lowerEnsemble N η x 0 = x ⟨0, hN⟩ := by
  rw [lowerEnsemble, dite_eq_left hN]

/-- Recurrence relation for `lowerEnsemble N η x (k + 1)` when `k + 1 < N`. -/
theorem lowerEnsemble_succ {N : ℕ} {η : ℝ} {x : Fin N → ℝ} {k : ℕ} (hk : k + 1 < N) :
    lowerEnsemble N η x (k + 1) =
      (lowerCoeff N η (k + 1) * lowerEnsemble N η x k + x ⟨k + 1, hk⟩) /
        (lowerCoeff N η (k + 1) + 1) := by
  have hN : 0 < N := by omega
  rw [lowerEnsemble, dite_eq_left hN]
  dsimp only
  rw [dite_eq_left hk]

/-- Index-reversal duality between `lowerEnsemble` and `upperEnsemble`. -/
theorem lowerEnsemble_eq_upperEnsemble_rev {N : ℕ} (η : ℝ) (x : Fin N → ℝ)
    {k : ℕ} (hk : k < N) :
    lowerEnsemble N η x k = upperEnsemble N η (x ∘ Fin.rev) (N - 1 - k) := by
  have hN : 0 < N := by omega
  induction k with
  | zero =>
    rw [lowerEnsemble_zero hN, Nat.sub_zero, upperEnsemble_last hN]
    simp only [Function.comp_apply]
    congr 1
    ext
    simp [Fin.rev]
    omega
  | succ k ih =>
    have hk' : k < N := by omega
    rw [lowerEnsemble_succ hk, ih hk']
    have hlt : N - 1 - (k + 1) + 1 < N := by omega
    rw [upperEnsemble_of_lt hlt]
    have hidx : N - 1 - (k + 1) + 1 = N - 1 - k := by omega
    rw [hidx, lowerCoeff_eq_upperCoeff_rev η hk]
    congr 2
    simp only [Function.comp_apply]
    congr 1
    ext
    simp [Fin.rev]
    omega

/-- Explicit weight $\bar{w}_k$ of oscillator $k$ in $\overline{\mathcal{L}}_1^N$. -/
noncomputable def upperWeight (N : ℕ) (η : ℝ) (k : Fin N) : ℝ :=
  η ^ k.val * (Nat.descFactorial (2 * N) k.val : ℝ) / (upperCoeff N η 0 + 1)

/-- Explicit weight $\underline{w}_k$ of oscillator $k$ in $\underline{\mathcal{L}}_1^N$. -/
noncomputable def lowerWeight (N : ℕ) (η : ℝ) (k : Fin N) : ℝ :=
  upperWeight N η (Fin.rev k)

/-- Index-reversal relation between `lowerWeight` and `upperWeight`. -/
theorem lowerWeight_eq_upperWeight_rev {N : ℕ} (η : ℝ) (k : Fin N) :
    lowerWeight N η k = upperWeight N η ⟨N - 1 - k.val, by omega⟩ := by
  rw [lowerWeight]
  congr 1
  ext
  simp [Fin.rev]
  omega

private lemma upperEnsemble_eq_sum_range {N : ℕ} {η : ℝ} (hη : 0 ≤ η) (x : Fin N → ℝ) :
    ∀ d : ℕ, ∀ m : ℕ, N - m = d → m < N →
      upperEnsemble N η x m =
        (∑ j ∈ Finset.range (N - m),
          if hj : m + j < N then
            η ^ j * (Nat.descFactorial (2 * N - m) j : ℝ) * x ⟨m + j, hj⟩
          else 0) / (upperCoeff N η m + 1)
  | 0, m, hd, _ => by omega
  | d + 1, m, hd, hm => by
    by_cases hlt : m + 1 < N
    · have ih := upperEnsemble_eq_sum_range hη x d (m + 1) (by omega) hlt
      rw [upperEnsemble_of_lt hlt, ih, upperCoeff_of_lt hlt]
      have hden1 : upperCoeff N η (m + 1) + 1 ≠ 0 := by
        linarith [upperCoeff_nonneg N hη (m + 1)]
      have hsub_eq : N - m = (N - (m + 1)) + 1 := by omega
      have h2Nm : 2 * N - m = (2 * N - (m + 1)) + 1 := by omega
      have hmul_cancel :
          η * (2 * N - m : ℕ) * (upperCoeff N η (m + 1) + 1) *
              ((∑ j ∈ Finset.range (N - (m + 1)),
                  if hj : m + 1 + j < N then
                    η ^ j * (Nat.descFactorial (2 * N - (m + 1)) j : ℝ) * x ⟨m + 1 + j, hj⟩
                  else 0) / (upperCoeff N η (m + 1) + 1)) =
            ∑ j ∈ Finset.range (N - (m + 1)),
              if hj : m + (j + 1) < N then
                η ^ (j + 1) * (Nat.descFactorial (2 * N - m) (j + 1) : ℝ) *
                  x ⟨m + (j + 1), hj⟩
              else 0 := by
        rw [mul_assoc, mul_div_cancel₀ _ hden1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hj1 : m + 1 + j < N := by omega
        have hj2 : m + (j + 1) < N := by omega
        rw [dite_eq_left hj1, dite_eq_left hj2]
        have hidx : (⟨m + 1 + j, hj1⟩ : Fin N) = ⟨m + (j + 1), hj2⟩ := by
          ext; simp; omega
        rw [hidx, h2Nm, Nat.succ_descFactorial_succ]
        push_cast
        ring
      rw [hmul_cancel, hsub_eq, Finset.sum_range_succ']
      simp only [Nat.add_zero, hm, ↓reduceDIte, pow_zero, Nat.descFactorial_zero,
        Nat.cast_one, one_mul, mul_one]
    · have hm_eq : m = N - 1 := by omega
      subst hm_eq
      rw [upperEnsemble_last (by omega), upperCoeff_of_le (by omega)]
      have hsub1 : N - (N - 1) = 1 := by omega
      rw [hsub1, Finset.sum_range_one]
      simp [hm]

/-- Expansion of `upperEnsemble N η x 0` as a weighted sum over `Fin N`. -/
theorem upperEnsemble_zero_eq_sum {N : ℕ} {η : ℝ} (hη : 0 ≤ η) (x : Fin N → ℝ) :
    upperEnsemble N η x 0 = ∑ k : Fin N, upperWeight N η k * x k := by
  by_cases hN : 0 < N
  · have hsum := upperEnsemble_eq_sum_range hη x N 0 (Nat.sub_zero N) hN
    rw [hsum, Nat.sub_zero, Nat.sub_zero, Finset.sum_div]
    let f : ℕ → ℝ := fun j =>
      if hj : j < N then upperWeight N η ⟨j, hj⟩ * x ⟨j, hj⟩ else 0
    have hfin : (∑ k : Fin N, upperWeight N η k * x k) = ∑ j ∈ Finset.range N, f j := by
      have h1 : (∑ k : Fin N, upperWeight N η k * x k) = ∑ k : Fin N, f k.val :=
        Finset.sum_congr rfl fun k _ => by simp [f]
      rw [h1, Fin.sum_univ_eq_sum_range f N]
    rw [hfin]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hj' : 0 + j < N := by omega
    rw [dite_eq_left hj']
    simp only [Nat.zero_add, f, dite_eq_left hj, upperWeight]
    ring
  · have hN0 : N = 0 := by omega
    subst hN0
    simp

/-- Expansion of `lowerEnsemble N η x (N - 1)` as a weighted sum over `Fin N`. -/
theorem lowerEnsemble_last_eq_sum {N : ℕ} {η : ℝ} (hη : 0 ≤ η) (x : Fin N → ℝ) :
    lowerEnsemble N η x (N - 1) = ∑ k : Fin N, lowerWeight N η k * x k := by
  by_cases hN : 0 < N
  · have hlt : N - 1 < N := Nat.sub_lt hN zero_lt_one
    rw [lowerEnsemble_eq_upperEnsemble_rev η x hlt]
    have hsub : N - 1 - (N - 1) = 0 := Nat.sub_self _
    rw [hsub, upperEnsemble_zero_eq_sum hη (x ∘ Fin.rev)]
    have hrev :
        (∑ k : Fin N, upperWeight N η k * (x ∘ Fin.rev) k) =
          ∑ k : Fin N, upperWeight N η (Fin.rev k) * x (Fin.rev (Fin.rev k)) :=
      (Equiv.sum_comp Fin.revPerm fun k => upperWeight N η k * (x ∘ Fin.rev) k).symm
    rw [hrev]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [lowerWeight]
  · have hN0 : N = 0 := by omega
    subst hN0
    simp

/-- Positivity of `upperWeight` when `0 < η`. -/
theorem upperWeight_pos {N : ℕ} {η : ℝ} (hη : 0 < η) (k : Fin N) :
    0 < upperWeight N η k := by
  rw [upperWeight]
  have h1 : 0 < η ^ k.val := pow_pos hη k.val
  have h2 : (0 : ℝ) < Nat.descFactorial (2 * N) k.val := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have h3 : 0 < upperCoeff N η 0 + 1 := by
    linarith [upperCoeff_nonneg N hη.le 0]
  exact div_pos (mul_pos h1 h2) h3

/-- Positivity of `lowerWeight` when `0 < η`. -/
theorem lowerWeight_pos {N : ℕ} {η : ℝ} (hη : 0 < η) (k : Fin N) :
    0 < lowerWeight N η k :=
  upperWeight_pos hη (Fin.rev k)

/-- Normalization of `upperWeight`: the weights sum to `1` when `Fin N` is nonempty and
`0 ≤ η`. -/
theorem sum_upperWeight_eq_one {N : ℕ} [Nonempty (Fin N)] {η : ℝ} (hη : 0 ≤ η) :
    ∑ k : Fin N, upperWeight N η k = 1 := by
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr ‹_›
  have hcoeff := upperCoeff_eq_sum_descFactorial N η 0
  rw [Nat.sub_zero, Nat.sub_zero] at hcoeff
  let f : ℕ → ℝ := fun j => η ^ j * (Nat.descFactorial (2 * N) j : ℝ)
  have hden_eq : upperCoeff N η 0 + 1 = ∑ k : Fin N, f k.val := by
    rw [hcoeff, Fin.sum_univ_eq_sum_range f N]
    have hrange : N = (N - 1) + 1 := by omega
    conv_rhs => rw [hrange, Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have hj1 : j - 1 + 1 = j := by omega
        simp [f, hj1]
    · simp [f]
  have hden_ne : upperCoeff N η 0 + 1 ≠ 0 := by
    linarith [upperCoeff_nonneg N hη 0]
  simp_rw [upperWeight, ← Finset.sum_div]
  change (∑ k : Fin N, f k.val) / (upperCoeff N η 0 + 1) = 1
  rw [← hden_eq]
  exact div_self hden_ne

/-- Normalization of `lowerWeight`: the weights sum to `1` when `Fin N` is nonempty and
`0 ≤ η`. -/
theorem sum_lowerWeight_eq_one {N : ℕ} [Nonempty (Fin N)] {η : ℝ} (hη : 0 ≤ η) :
    ∑ k : Fin N, lowerWeight N η k = 1 := by
  have hrev :
      (∑ k : Fin N, lowerWeight N η k) = ∑ k : Fin N, upperWeight N η k :=
    Equiv.sum_comp Fin.revPerm (upperWeight N η)
  rw [hrev]
  exact sum_upperWeight_eq_one hη

private lemma upperWeight_lt_succ {N : ℕ} {η : ℝ} (hη : 1 < η) {k : ℕ} (hk : k + 1 < N) :
    upperWeight N η ⟨k, by omega⟩ < upperWeight N η ⟨k + 1, hk⟩ := by
  have hη_pos : 0 < η := lt_trans zero_lt_one hη
  have hden : 0 < upperCoeff N η 0 + 1 := by
    linarith [upperCoeff_nonneg N hη_pos.le 0]
  rw [upperWeight, upperWeight]
  refine div_lt_div_of_pos_right ?_ hden
  rw [pow_succ, Nat.descFactorial_succ]
  have hpos1 : 0 < η ^ k := pow_pos hη_pos k
  have hpos2 : (0 : ℝ) < Nat.descFactorial (2 * N) k := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hfactor : (1 : ℝ) < η * ((2 * N - k : ℕ) : ℝ) := by
    have h2Nk : (1 : ℝ) ≤ ((2 * N - k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * N - k)
    nlinarith
  calc
    η ^ k * (Nat.descFactorial (2 * N) k : ℝ)
        = (η ^ k * (Nat.descFactorial (2 * N) k : ℝ)) * 1 := (mul_one _).symm
    _ < (η ^ k * (Nat.descFactorial (2 * N) k : ℝ)) * (η * ((2 * N - k : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_left hfactor (mul_pos hpos1 hpos2)
    _ = η ^ k * η * (((2 * N - k) * Nat.descFactorial (2 * N) k : ℕ) : ℝ) := by
        push_cast
        ring

/-- Strict monotonicity of `upperWeight N η` when `1 < η`. -/
theorem strictMono_upperWeight {N : ℕ} {η : ℝ} (hη : 1 < η) :
    StrictMono (upperWeight N η) := by
  intro a b hab
  have hdiff : ∀ d : ℕ, ∀ x y : Fin N, y.val - x.val = d → x < y →
      upperWeight N η x < upperWeight N η y := by
    intro d
    induction d with
    | zero =>
      intro x y hd hxy
      exfalso
      have : x.val < y.val := hxy
      omega
    | succ d ih =>
      intro x y hd hxy
      by_cases hstep : x.val + 1 = y.val
      · have hy : y = ⟨x.val + 1, by omega⟩ := Fin.ext hstep.symm
        have hx : x = ⟨x.val, x.isLt⟩ := Fin.ext rfl
        rw [hx, hy]
        exact upperWeight_lt_succ hη (by omega)
      · let z : Fin N := ⟨x.val + 1, by omega⟩
        have hxz : upperWeight N η x < upperWeight N η z := by
          have hx : x = ⟨x.val, x.isLt⟩ := Fin.ext rfl
          rw [hx]
          exact upperWeight_lt_succ hη (by omega)
        have hzy : upperWeight N η z < upperWeight N η y :=
          ih z y (by simp [z]; omega) (by simp [Fin.lt_def, z]; omega)
        exact lt_trans hxz hzy
  exact hdiff (b.val - a.val) a b rfl hab

/-- Strict antitonicity of `lowerWeight N η` when `1 < η`. -/
theorem strictAnti_lowerWeight {N : ℕ} {η : ℝ} (hη : 1 < η) :
    StrictAnti (lowerWeight N η) :=
  (strictMono_upperWeight hη).comp_strictAnti Fin.rev_strictAnti

/-- Tail weight estimate for `upperWeight`: for `2 ≤ N` and `1 < η`,
`1 - upperWeight N η ⟨N - 1, _⟩ ≤ 1 / η`. -/
theorem one_sub_upperWeight_last_le {N : ℕ} {η : ℝ} (hN : 2 ≤ N) (hη : 1 < η) :
    1 - upperWeight N η ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ≤ 1 / η := by
  have hpos : 0 < N := by omega
  have hη_pos : 0 < η := lt_trans zero_lt_one hη
  let _ : Nonempty (Fin N) := ⟨⟨0, hpos⟩⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hsum1 : ∑ k : Fin (M + 1), upperWeight (M + 1) η k = 1 :=
    sum_upperWeight_eq_one hη_pos.le
  rw [Fin.sum_univ_castSucc] at hsum1
  have hlast_eq :
      (⟨M + 1 - 1, Nat.sub_lt hpos zero_lt_one⟩ : Fin (M + 1)) = Fin.last M := by
    ext; simp
  rw [hlast_eq]
  have hrem :
      1 - upperWeight (M + 1) η (Fin.last M) =
        ∑ k : Fin M, upperWeight (M + 1) η (Fin.castSucc k) := by
    linarith
  rw [hrem, le_div_iff₀' hη_pos, Finset.mul_sum]
  have hterm :
      ∀ k : Fin M,
        η * upperWeight (M + 1) η (Fin.castSucc k) ≤
          upperWeight (M + 1) η (Fin.succ k) := by
    intro k
    have hden : 0 < upperCoeff (M + 1) η 0 + 1 := by
      linarith [upperCoeff_nonneg (M + 1) hη_pos.le 0]
    rw [upperWeight, upperWeight]
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hden]
    simp only [Fin.val_castSucc, Fin.val_succ, pow_succ, Nat.descFactorial_succ]
    have hnonneg : 0 ≤ η ^ k.val * (Nat.descFactorial (2 * (M + 1)) k.val : ℝ) := by
      positivity
    have hfactor : (1 : ℝ) ≤ ((2 * (M + 1) - k.val : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * (M + 1) - k.val)
    calc
      η * (η ^ k.val * (Nat.descFactorial (2 * (M + 1)) k.val : ℝ))
          = (η ^ k.val * (Nat.descFactorial (2 * (M + 1)) k.val : ℝ)) * η * 1 := by ring
      _ ≤ (η ^ k.val * (Nat.descFactorial (2 * (M + 1)) k.val : ℝ)) * η *
            ((2 * (M + 1) - k.val : ℕ) : ℝ) := by
          gcongr
      _ = η ^ k.val * η *
            (((2 * (M + 1) - k.val) * Nat.descFactorial (2 * (M + 1)) k.val : ℕ) : ℝ) := by
          push_cast
          ring
  calc
    ∑ k : Fin M, η * upperWeight (M + 1) η (Fin.castSucc k)
        ≤ ∑ k : Fin M, upperWeight (M + 1) η (Fin.succ k) :=
          Finset.sum_le_sum fun k _ => hterm k
    _ ≤ upperWeight (M + 1) η 0 + ∑ k : Fin M, upperWeight (M + 1) η (Fin.succ k) :=
          le_add_of_nonneg_left (upperWeight_pos hη_pos 0).le
    _ = ∑ k : Fin (M + 1), upperWeight (M + 1) η k :=
          (Fin.sum_univ_succ (upperWeight (M + 1) η)).symm
    _ = 1 := sum_upperWeight_eq_one hη_pos.le

/-- Tail weight estimate for `lowerWeight`: for `2 ≤ N` and `1 < η`,
`1 - lowerWeight N η ⟨0, _⟩ ≤ 1 / η`. -/
theorem one_sub_lowerWeight_zero_le {N : ℕ} {η : ℝ} (hN : 2 ≤ N) (hη : 1 < η) :
    1 - lowerWeight N η ⟨0, by omega⟩ ≤ 1 / η := by
  have hrev :
      lowerWeight N η ⟨0, by omega⟩ =
        upperWeight N η ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
    rw [lowerWeight_eq_upperWeight_rev]
    simp
  rw [hrev]
  exact one_sub_upperWeight_last_le hN hη

end EnsemblesAndWeights

section RearrangementAndLemma22

/-- Permuted ensemble difference $\overline{\mathcal{L}}_1^N(x \circ \sigma) -
\underline{\mathcal{L}}_1^N(x \circ \sigma)$. -/
noncomputable def permQ {N : ℕ} (η : ℝ) (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : ℝ :=
  upperEnsemble N η (x ∘ σ) 0 - lowerEnsemble N η (x ∘ σ) (N - 1)

/-- Definitional unfolding lemma for `permQ`. -/
theorem permQ_def {N : ℕ} (η : ℝ) (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    permQ η σ x = upperEnsemble N η (x ∘ σ) 0 - lowerEnsemble N η (x ∘ σ) (N - 1) :=
  rfl

@[simp]
theorem permQ_zero_dim (η : ℝ) (σ : Equiv.Perm (Fin 0)) (x : Fin 0 → ℝ) :
    permQ η σ x = 0 := by
  rw [permQ_def, upperEnsemble_zero_dim, lowerEnsemble_zero_dim, sub_zero]

/-- Canonical phase-spread functional $q_\theta$ defined as the maximum of `permQ η σ x` over all
permutations $\sigma$ of `Fin N`. -/
noncomputable def qFunc {N : ℕ} (η : ℝ) (x : Fin N → ℝ) : ℝ :=
  (Finset.univ : Finset (Equiv.Perm (Fin N))).sup' Finset.univ_nonempty fun σ => permQ η σ x

/-- Definitional unfolding lemma for `qFunc`. -/
theorem qFunc_def {N : ℕ} (η : ℝ) (x : Fin N → ℝ) :
    qFunc η x =
      (Finset.univ : Finset (Equiv.Perm (Fin N))).sup' Finset.univ_nonempty
        fun σ => permQ η σ x :=
  rfl

/-- Hardy-Littlewood-Pólya rearrangement inequality for `permQ`: if `1 < η` and `x ∘ σ` is
monotone, then `permQ η π x ≤ permQ η σ x` for every permutation `π`. -/
theorem permQ_le_of_monotone {N : ℕ} {η : ℝ} (hη : 1 < η) (x : Fin N → ℝ)
    {σ : Equiv.Perm (Fin N)} (hσ : Monotone (x ∘ σ)) (π : Equiv.Perm (Fin N)) :
    permQ η π x ≤ permQ η σ x := by
  have hη_nonneg : 0 ≤ η := (lt_trans zero_lt_one hη).le
  rw [permQ_def, permQ_def,
    upperEnsemble_zero_eq_sum hη_nonneg (x ∘ π),
    lowerEnsemble_last_eq_sum hη_nonneg (x ∘ π),
    upperEnsemble_zero_eq_sum hη_nonneg (x ∘ σ),
    lowerEnsemble_last_eq_sum hη_nonneg (x ∘ σ)]
  let τ : Equiv.Perm (Fin N) := σ.symm * π
  have hcomp : ∀ k : Fin N, (x ∘ π) k = (x ∘ σ) (τ k) := by
    intro k
    simp [τ, Equiv.Perm.mul_apply]
  simp_rw [hcomp]
  have hmono : Monovary (upperWeight N η) (x ∘ σ) :=
    (strictMono_upperWeight hη).monotone.monovary hσ
  have hanti : Antivary (lowerWeight N η) (x ∘ σ) :=
    (strictAnti_lowerWeight hη).antitone.antivary hσ
  have h1 :
      ∑ k : Fin N, upperWeight N η k * (x ∘ σ) (τ k) ≤
        ∑ k : Fin N, upperWeight N η k * (x ∘ σ) k :=
    hmono.sum_mul_comp_perm_le_sum_mul
  have h2 :
      ∑ k : Fin N, lowerWeight N η k * (x ∘ σ) k ≤
        ∑ k : Fin N, lowerWeight N η k * (x ∘ σ) (τ k) :=
    hanti.sum_mul_le_sum_mul_comp_perm
  linarith

/-- Whenever `1 < η` and `σ` sorts `x` monotonically, `qFunc η x` equals `permQ η σ x`. -/
theorem qFunc_eq_permQ_of_monotone {N : ℕ} {η : ℝ} (hη : 1 < η) (x : Fin N → ℝ)
    {σ : Equiv.Perm (Fin N)} (hσ : Monotone (x ∘ σ)) :
    qFunc η x = permQ η σ x := by
  rw [qFunc_def]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun π _ => permQ_le_of_monotone hη x hσ π
  · exact Finset.le_sup' (fun π => permQ η π x) (Finset.mem_univ σ)

/-- Existence of a sorting permutation `σ : Equiv.Perm (Fin N)` making `x ∘ σ` monotone. -/
theorem exists_perm_monotone {N : ℕ} (x : Fin N → ℝ) :
    ∃ σ : Equiv.Perm (Fin N), Monotone (x ∘ σ) :=
  ⟨Tuple.sort x, Tuple.monotone_sort x⟩

/-- Nonnegativity of `qFunc η x` for any `1 < η` and `x : Fin N → ℝ`. -/
theorem qFunc_nonneg {N : ℕ} {η : ℝ} (hη : 1 < η) (x : Fin N → ℝ) :
    0 ≤ qFunc η x := by
  have hη_pos : 0 < η := lt_trans zero_lt_one hη
  obtain ⟨σ, hσ⟩ := exists_perm_monotone x
  let y : Fin N → ℝ := x ∘ σ
  rw [qFunc_eq_permQ_of_monotone hη x hσ, permQ_def,
    upperEnsemble_zero_eq_sum hη_pos.le y,
    lowerEnsemble_last_eq_sum hη_pos.le y,
    ← Finset.sum_sub_distrib]
  have hrev :
      (∑ k : Fin N, (upperWeight N η k * y k - lowerWeight N η k * y k)) =
        ∑ k : Fin N,
          (upperWeight N η (Fin.rev k) * y (Fin.rev k) -
            lowerWeight N η (Fin.rev k) * y (Fin.rev k)) :=
    (Equiv.sum_comp Fin.revPerm _).symm
  suffices h2 :
      0 ≤ 2 * ∑ k : Fin N, (upperWeight N η k * y k - lowerWeight N η k * y k) by
    linarith
  rw [two_mul]
  conv_rhs => rhs; rw [hrev]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun k _ => ?_
  have hterm :
      (upperWeight N η k * y k - lowerWeight N η k * y k) +
        (upperWeight N η (Fin.rev k) * y (Fin.rev k) -
          lowerWeight N η (Fin.rev k) * y (Fin.rev k)) =
        (upperWeight N η k - upperWeight N η (Fin.rev k)) * (y k - y (Fin.rev k)) := by
    simp only [lowerWeight, Fin.rev_rev]
    ring
  rw [hterm]
  rcases le_total k (Fin.rev k) with hk | hk
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr ((strictMono_upperWeight hη).monotone hk))
      (sub_nonpos.mpr (hσ hk))
  · exact mul_nonneg
      (sub_nonneg.mpr ((strictMono_upperWeight hη).monotone hk))
      (sub_nonneg.mpr (hσ hk))

/-- Lower phase-diameter equivalence bound: for `2 ≤ N` and `1 < η`,
`(1 - 2 / η) * vecDiam x ≤ qFunc η x`. -/
theorem mul_vecDiam_le_qFunc {N : ℕ} {η : ℝ} (hN : 2 ≤ N) (hη : 1 < η) (x : Fin N → ℝ) :
    (1 - 2 / η) * vecDiam x ≤ qFunc η x := by
  have hpos : 0 < N := lt_of_lt_of_le (by decide) hN
  have hη_pos : 0 < η := lt_trans zero_lt_one hη
  let _ : Nonempty (Fin N) := ⟨⟨0, hpos⟩⟩
  obtain ⟨σ, hσ⟩ := exists_perm_monotone x
  let y : Fin N → ℝ := x ∘ σ
  have hy : Monotone y := hσ
  rw [qFunc_eq_permQ_of_monotone hη x hσ, permQ_def,
    upperEnsemble_zero_eq_sum hη_pos.le y,
    lowerEnsemble_last_eq_sum hη_pos.le y,
    ← vecDiam_comp_perm x σ, vecDiam_eq_last_sub_first y hy]
  let i₀ : Fin N := ⟨0, hpos⟩
  let i₁ : Fin N := ⟨N - 1, Nat.sub_lt hpos zero_lt_one⟩
  have hsum_u : ∑ k : Fin N, upperWeight N η k = 1 := sum_upperWeight_eq_one hη_pos.le
  have hsum_l : ∑ k : Fin N, lowerWeight N η k = 1 := sum_lowerWeight_eq_one hη_pos.le
  have hdiam_nonneg : 0 ≤ y i₁ - y i₀ :=
    sub_nonneg.mpr (hy (Fin.mk_le_mk.mpr (by omega)))
  have h_upper_gap :
      y i₁ - ∑ k : Fin N, upperWeight N η k * y k ≤ (1 / η) * (y i₁ - y i₀) := by
    have hrewrite :
        y i₁ - ∑ k : Fin N, upperWeight N η k * y k =
          ∑ k : Fin N, upperWeight N η k * (y i₁ - y k) := by
      calc
        y i₁ - ∑ k : Fin N, upperWeight N η k * y k
            = (∑ k : Fin N, upperWeight N η k) * y i₁ -
                ∑ k : Fin N, upperWeight N η k * y k := by rw [hsum_u, one_mul]
        _ = ∑ k : Fin N, (upperWeight N η k * y i₁ - upperWeight N η k * y k) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        _ = ∑ k : Fin N, upperWeight N η k * (y i₁ - y k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
    have hsplit_u :
        ∑ k : Fin N, upperWeight N η k * (y i₁ - y k) ≤
          (1 - upperWeight N η i₁) * (y i₁ - y i₀) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), sub_self, mul_zero, zero_add]
      have hsub_sum :
          ∑ k ∈ Finset.univ.erase i₁, upperWeight N η k = 1 - upperWeight N η i₁ := by
        linarith [Finset.add_sum_erase Finset.univ (upperWeight N η) (Finset.mem_univ i₁)]
      rw [← hsub_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      have hk_lo : y i₀ ≤ y k := hy (Fin.mk_le_mk.mpr (Nat.zero_le k.val))
      exact mul_le_mul_of_nonneg_left (by linarith) (upperWeight_pos hη_pos k).le
    calc
      y i₁ - ∑ k : Fin N, upperWeight N η k * y k
          = ∑ k : Fin N, upperWeight N η k * (y i₁ - y k) := hrewrite
      _ ≤ (1 - upperWeight N η i₁) * (y i₁ - y i₀) := hsplit_u
      _ ≤ (1 / η) * (y i₁ - y i₀) :=
          mul_le_mul_of_nonneg_right (one_sub_upperWeight_last_le hN hη) hdiam_nonneg
  have h_lower_gap :
      (∑ k : Fin N, lowerWeight N η k * y k) - y i₀ ≤ (1 / η) * (y i₁ - y i₀) := by
    have hrewrite :
        (∑ k : Fin N, lowerWeight N η k * y k) - y i₀ =
          ∑ k : Fin N, lowerWeight N η k * (y k - y i₀) := by
      calc
        (∑ k : Fin N, lowerWeight N η k * y k) - y i₀
            = (∑ k : Fin N, lowerWeight N η k * y k) -
                (∑ k : Fin N, lowerWeight N η k) * y i₀ := by rw [hsum_l, one_mul]
        _ = ∑ k : Fin N, (lowerWeight N η k * y k - lowerWeight N η k * y i₀) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        _ = ∑ k : Fin N, lowerWeight N η k * (y k - y i₀) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
    have hsplit_l :
        ∑ k : Fin N, lowerWeight N η k * (y k - y i₀) ≤
          (1 - lowerWeight N η i₀) * (y i₁ - y i₀) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), sub_self, mul_zero, zero_add]
      have hsub_sum :
          ∑ k ∈ Finset.univ.erase i₀, lowerWeight N η k = 1 - lowerWeight N η i₀ := by
        linarith [Finset.add_sum_erase Finset.univ (lowerWeight N η) (Finset.mem_univ i₀)]
      rw [← hsub_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      have hk_hi : y k ≤ y i₁ := hy (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt k.isLt))
      exact mul_le_mul_of_nonneg_left (by linarith) (lowerWeight_pos hη_pos k).le
    calc
      (∑ k : Fin N, lowerWeight N η k * y k) - y i₀
          = ∑ k : Fin N, lowerWeight N η k * (y k - y i₀) := hrewrite
      _ ≤ (1 - lowerWeight N η i₀) * (y i₁ - y i₀) := hsplit_l
      _ ≤ (1 / η) * (y i₁ - y i₀) :=
          mul_le_mul_of_nonneg_right (one_sub_lowerWeight_zero_le hN hη) hdiam_nonneg
  have hcomb :
      (1 - 2 / η) * (y i₁ - y i₀) =
        (y i₁ - y i₀) - ((1 / η) * (y i₁ - y i₀) + (1 / η) * (y i₁ - y i₀)) := by
    ring
  linarith

/-- Upper phase-diameter equivalence bound: for `2 ≤ N` and `1 < η`, `qFunc η x ≤ vecDiam x`. -/
theorem qFunc_le_vecDiam {N : ℕ} {η : ℝ} (hN : 2 ≤ N) (hη : 1 < η) (x : Fin N → ℝ) :
    qFunc η x ≤ vecDiam x := by
  have hpos : 0 < N := lt_of_lt_of_le (by decide) hN
  have hη_pos : 0 < η := lt_trans zero_lt_one hη
  let _ : Nonempty (Fin N) := ⟨⟨0, hpos⟩⟩
  obtain ⟨σ, hσ⟩ := exists_perm_monotone x
  let y : Fin N → ℝ := x ∘ σ
  have hy : Monotone y := hσ
  rw [qFunc_eq_permQ_of_monotone hη x hσ, permQ_def,
    upperEnsemble_zero_eq_sum hη_pos.le y,
    lowerEnsemble_last_eq_sum hη_pos.le y,
    ← vecDiam_comp_perm x σ, vecDiam_eq_last_sub_first y hy]
  let i₀ : Fin N := ⟨0, hpos⟩
  let i₁ : Fin N := ⟨N - 1, Nat.sub_lt hpos zero_lt_one⟩
  have h_upper : ∑ k : Fin N, upperWeight N η k * y k ≤ y i₁ := by
    calc
      ∑ k : Fin N, upperWeight N η k * y k
          ≤ ∑ k : Fin N, upperWeight N η k * y i₁ := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hk_hi : y k ≤ y i₁ := hy (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt k.isLt))
            exact mul_le_mul_of_nonneg_left hk_hi (upperWeight_pos hη_pos k).le
      _ = (∑ k : Fin N, upperWeight N η k) * y i₁ := (Finset.sum_mul _ _ _).symm
      _ = y i₁ := by rw [sum_upperWeight_eq_one hη_pos.le, one_mul]
  have h_lower : y i₀ ≤ ∑ k : Fin N, lowerWeight N η k * y k := by
    calc
      y i₀ = (∑ k : Fin N, lowerWeight N η k) * y i₀ := by
          rw [sum_lowerWeight_eq_one hη_pos.le, one_mul]
      _ = ∑ k : Fin N, lowerWeight N η k * y i₀ := Finset.sum_mul _ _ _
      _ ≤ ∑ k : Fin N, lowerWeight N η k * y k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hk_lo : y i₀ ≤ y k := hy (Fin.mk_le_mk.mpr (Nat.zero_le k.val))
          exact mul_le_mul_of_nonneg_left hk_lo (lowerWeight_pos hη_pos k).le
  linarith

end RearrangementAndLemma22

end Papers.arxiv_2406_01703

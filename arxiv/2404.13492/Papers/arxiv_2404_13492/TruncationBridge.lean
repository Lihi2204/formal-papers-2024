module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Wang, Shi-Hao Li, Kang-Ya Lu,
   Jian-Qing Sun, "Discrete non-commutative hungry Toda lattice and its application in matrix
   computation", arXiv:2404.13492, https://arxiv.org/abs/2404.13492. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.13492/README.md.
-/

public import Papers.arxiv_2404_13492.FiniteToda
public import Papers.arxiv_2404_13492.HungryToda

/-!
# Polynomial-Vector Truncation Bridge for Hungry Toda-II

This module formalizes the polynomial-vector truncation bridge between the semi-infinite
`θ`-deformed matrix biorthogonal polynomial hierarchy and the finite-dimensional block Hessenberg
spectral operators of `arXiv:2404.13492v1` (Section 4.1):

* action `matMulPolyVec` of finite `n × n` block matrices on truncated polynomial vectors
  `Ψ_n^(α) = (Q_0^(α), …, Q_{n-1}^(α))ᵀ` and boundary-remainder vectors `lastRowPolyVec`;
* invariance of `Q_n^(α)` under `α ↦ α + 1` when the right boundary condition `e_n^(α) = 0` holds;
* exact truncated Geronimus, Christoffel, and recurrence vector equations, together with zero-free
  spectral-root specializations when `Q_n^(α)(x) v = 0`;
* identification `truncatedRecurrenceMatrixQ = finiteTodaJ θ q e α` via `ℒ_n`-invariance of
  `lastRowPolyVec (Q_n^(α))` and monic linear independence of `Q_0^(α), …, Q_{n-1}^(α)`.

## Main declarations

* `matMulPolyVec`, `lastRowPolyVec`, `finiteTodaL_mul_lastRowPolyVec`,
  `finiteTodaLProd_mul_lastRowPolyVec`: action of finite block matrices on polynomial vectors and
  fixed-point property of the last-row remainder under lower-bidiagonal factors.
* `finiteTodaPolyQ`, `monic_finiteTodaPolyQ`, `natDegree_finiteTodaPolyQ`,
  `finiteTodaPolyQ_christoffel`, `IsFiniteHungryTodaII.finiteTodaPolyQ_geronimus`,
  `IsFiniteHungryTodaII.finiteTodaPolyQ_top_succ`,
  `IsFiniteHungryTodaII.finiteTodaPolyQ_top_eq_zero`,
  `IsFiniteHungryTodaII.finiteTodaPolyQ_vec_L`, `IsFiniteHungryTodaII.finiteTodaPolyQ_vec_R`,
  `IsFiniteHungryTodaII.finiteTodaPolyQ_vec_J`: monic polynomial hierarchy of any finite Toda-II
  system over `[Ring R]`, constancy `Q_n^(α) = Q_n^(0)` from `e_n^(α) = 0`, and truncated operator
  vector equations.
* `truncatedRecurrenceMatrixQ`, `truncated_geronimus_Q_vec`, `truncated_geronimus_Q_vec_LProd`,
  `truncated_christoffel_Q_vec`, `truncated_recurrence_Q_vec`,
  `truncated_christoffel_Q_eval_of_root`, `truncated_recurrence_Q_eval_of_root`,
  `truncated_J_eq_finiteTodaJ`: truncated vector equations on semi-infinite biorthogonal polynomial
  families, spectral-zero evaluations, and matrix identification with `finiteTodaJ`.

## Source correspondence

* Section 4.1, eqs. `\eqref{toda2}`, `\eqref{pt}`, `\eqref{dpt}`, and proof of `\eqref{sub2}`:
  `matMulPolyVec`, `lastRowPolyVec`, `finiteTodaPolyQ`,
  `IsFiniteHungryTodaII.finiteTodaPolyQ_top_eq_zero`,
  `IsFiniteHungryTodaII.finiteTodaPolyQ_vec_L`, `IsFiniteHungryTodaII.finiteTodaPolyQ_vec_R`,
  `IsFiniteHungryTodaII.finiteTodaPolyQ_vec_J`, `truncatedRecurrenceMatrixQ`,
  `truncated_geronimus_Q_vec`, `truncated_christoffel_Q_vec`, `truncated_recurrence_Q_vec`,
  `truncated_christoffel_Q_eval_of_root`, `truncated_recurrence_Q_eval_of_root`,
  `truncated_J_eq_finiteTodaJ`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_13492

open Matrix Polynomial MeasureTheory
open scoped Matrix


section TruncationBridge

variable {R : Type*} [Ring R]

/-- Left action of an `n × n` matrix over `R` on a vector of polynomials `Fin n → R[X]`. -/
noncomputable def matMulPolyVec {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (Ψ : Fin n → R[X])
    (i : Fin n) : R[X] :=
  ∑ j : Fin n, C (M i j) * Ψ j

/-- Definitional expansion of `matMulPolyVec`. -/
theorem matMulPolyVec_def {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (Ψ : Fin n → R[X]) (i : Fin n) :
    matMulPolyVec M Ψ i = ∑ j : Fin n, C (M i j) * Ψ j := by rfl

/-- Associativity `matMulPolyVec (M * N) Ψ = matMulPolyVec M (matMulPolyVec N Ψ)`. -/
theorem matMulPolyVec_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) R) (Ψ : Fin n → R[X]) :
    matMulPolyVec (M * N) Ψ = matMulPolyVec M (matMulPolyVec N Ψ) := by
  ext i : 1
  simp only [matMulPolyVec_def, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Linearity of `matMulPolyVec M` over vector addition. -/
theorem matMulPolyVec_add {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (Ψ₁ Ψ₂ : Fin n → R[X]) :
    matMulPolyVec M (Ψ₁ + Ψ₂) = matMulPolyVec M Ψ₁ + matMulPolyVec M Ψ₂ := by
  ext i : 1
  simp [matMulPolyVec_def, mul_add, Finset.sum_add_distrib]

/-- Scalar-polynomial `X` commutes with `matMulPolyVec M`. -/
theorem matMulPolyVec_X_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (Ψ : Fin n → R[X])
    (i : Fin n) :
    matMulPolyVec M (fun j ↦ X * Ψ j) i = X * matMulPolyVec M Ψ i := by
  simp only [matMulPolyVec_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, ← X_mul_C, mul_assoc]

/-- Polynomial vector supported in the last coordinate `i.val + 1 = n`. -/
noncomputable def lastRowPolyVec {n : ℕ} (f : R[X]) (i : Fin n) : R[X] :=
  if i.val + 1 = n then f else 0

/-- Definitional expansion of `lastRowPolyVec`. -/
theorem lastRowPolyVec_def {n : ℕ} (f : R[X]) (i : Fin n) :
    lastRowPolyVec f i = if i.val + 1 = n then f else 0 := by rfl

/-- Entrywise evaluation of `lastRowPolyVec`. -/
@[simp, grind =]
theorem lastRowPolyVec_apply {n : ℕ} (f : R[X]) (i : Fin n) :
    lastRowPolyVec f i = if i.val + 1 = n then f else 0 := by rfl

/-- Every unit lower-bidiagonal factor `finiteTodaL e` fixes `lastRowPolyVec f`. -/
theorem finiteTodaL_mul_lastRowPolyVec {n : ℕ} (e : Fin (n + 1) → R) (f : R[X]) :
    matMulPolyVec (finiteTodaL e) (lastRowPolyVec f) = lastRowPolyVec f := by
  ext i : 1
  rw [matMulPolyVec_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hj_not_last : ¬ (j.val + 1 = n ∧ i.val = j.val + 1) := by
      rintro ⟨hj1, hij⟩
      exact absurd i.isLt (by omega)
    by_cases hij : i = j
    · exact (hji hij.symm).elim
    · rw [finiteTodaL_apply, ite_eq_right hij]
      by_cases hsub : i.val = j.val + 1
      · have hjl : j.val + 1 ≠ n := fun h ↦ hj_not_last ⟨h, hsub⟩
        simp [hsub, hjl]
      · simp [hsub]
  · simp

/-- Any multi-step lower-bidiagonal product `finiteTodaLProd θ e α` fixes `lastRowPolyVec f`. -/
theorem finiteTodaLProd_mul_lastRowPolyVec {n : ℕ} (θ : ℕ) (e : ℕ → Fin (n + 1) → R) (α : ℕ)
    (f : R[X]) :
    matMulPolyVec (finiteTodaLProd θ e α) (lastRowPolyVec f) = lastRowPolyVec f := by
  induction θ with
  | zero =>
      ext i : 1
      rw [finiteTodaLProd_zero, matMulPolyVec_def, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · simp
  | succ k ih =>
      rw [finiteTodaLProd_succ, matMulPolyVec_mul, finiteTodaL_mul_lastRowPolyVec, ih]

private noncomputable def finiteTodaPolyQAux (θ n : ℕ) (q : ℕ → Fin n → R) : ℕ → ℕ → R[X]
  | 0, _ => 1
  | k + 1, α =>
      if hk : k < n then
        X * finiteTodaPolyQAux θ n q k (α + θ) - C (q α ⟨k, hk⟩) * finiteTodaPolyQAux θ n q k α
      else 0

/-- Polynomial sequence `{Q_k^(α)}_{0 ≤ k ≤ n}` over `R[X]` recursively generated from the
diagonal blocks `q : ℕ → Fin n → R` by `Q_0^(α) = 1` and
`Q_{k+1}^(α) = X * Q_k^(α+θ) - C (q_k^(α)) * Q_k^(α)` for `k < n`. -/
noncomputable def finiteTodaPolyQ (θ n : ℕ) (q : ℕ → Fin n → R) (α k : ℕ) : R[X] :=
  finiteTodaPolyQAux θ n q k α

/-- At degree `0`, `finiteTodaPolyQ θ n q α 0 = 1`. -/
@[simp, grind =]
theorem finiteTodaPolyQ_zero (θ n : ℕ) (q : ℕ → Fin n → R) (α : ℕ) :
    finiteTodaPolyQ θ n q α 0 = 1 := by rfl

/-- Recursive step of `finiteTodaPolyQ` for `k < n`. -/
theorem finiteTodaPolyQ_succ_of_lt (θ n : ℕ) (q : ℕ → Fin n → R) (α : ℕ) {k : ℕ} (hk : k < n) :
    finiteTodaPolyQ θ n q α (k + 1) =
      X * finiteTodaPolyQ θ n q (α + θ) k - C (q α ⟨k, hk⟩) * finiteTodaPolyQ θ n q α k := by
  simp [finiteTodaPolyQ, finiteTodaPolyQAux, hk]

/-- Christoffel relation `X * Q_k^(α+θ) = Q_{k+1}^(α) + C (q_k^(α)) * Q_k^(α)` for
`finiteTodaPolyQ`. -/
theorem finiteTodaPolyQ_christoffel (θ n : ℕ) (q : ℕ → Fin n → R) (α : ℕ) (k : Fin n) :
    X * finiteTodaPolyQ θ n q (α + θ) k.val =
      finiteTodaPolyQ θ n q α (k.val + 1) + C (q α k) * finiteTodaPolyQ θ n q α k.val := by
  rw [finiteTodaPolyQ_succ_of_lt θ n q α k.isLt, sub_add_cancel]

/-- For every `k ≤ n` over a nontrivial ring `R`, `finiteTodaPolyQ θ n q α k` is monic of
`natDegree = k`. -/
theorem monic_and_natDegree_finiteTodaPolyQ [Nontrivial R] (θ n : ℕ) (q : ℕ → Fin n → R) :
    ∀ {k : ℕ}, k ≤ n → ∀ α : ℕ,
      (finiteTodaPolyQ θ n q α k).Monic ∧ (finiteTodaPolyQ θ n q α k).natDegree = k
  | 0, _, α => ⟨monic_one, natDegree_one⟩
  | k + 1, hk, α => by
      have hklt : k < n := Nat.lt_of_succ_le hk
      obtain ⟨hm1, hd1⟩ := monic_and_natDegree_finiteTodaPolyQ θ n q (Nat.le_of_lt hklt) (α + θ)
      obtain ⟨_, hd2⟩ := monic_and_natDegree_finiteTodaPolyQ θ n q (Nat.le_of_lt hklt) α
      rw [finiteTodaPolyQ_succ_of_lt θ n q α hklt]
      let D :=
        X * finiteTodaPolyQ θ n q (α + θ) k - C (q α ⟨k, hklt⟩) * finiteTodaPolyQ θ n q α k
      change D.Monic ∧ D.natDegree = k + 1
      have htop : D.coeff (k + 1) = 1 := by
        have h1 : (finiteTodaPolyQ θ n q (α + θ) k).coeff k = 1 := by
          have hlc := hm1.leadingCoeff
          rwa [leadingCoeff, hd1] at hlc
        have h2 : (finiteTodaPolyQ θ n q α k).coeff (k + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [hd2]; omega)
        simp [D, coeff_X_mul, h1, h2]
      have hdeg : D.natDegree = k + 1 := by
        refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
          (le_natDegree_of_ne_zero (htop ▸ one_ne_zero))
        cases m with
        | zero => omega
        | succ m' =>
            have h1 : (finiteTodaPolyQ θ n q (α + θ) k).coeff m' = 0 :=
              coeff_eq_zero_of_natDegree_lt (by rw [hd1]; omega)
            have h2 : (finiteTodaPolyQ θ n q α k).coeff (m' + 1) = 0 :=
              coeff_eq_zero_of_natDegree_lt (by rw [hd2]; omega)
            simp [D, coeff_X_mul, h1, h2]
      refine ⟨?_, hdeg⟩
      rw [Monic, leadingCoeff, hdeg, htop]

/-- Monicity of `finiteTodaPolyQ θ n q α k` for `k ≤ n`. -/
theorem monic_finiteTodaPolyQ [Nontrivial R] (θ n : ℕ) (q : ℕ → Fin n → R) {k : ℕ} (hk : k ≤ n)
    (α : ℕ) : (finiteTodaPolyQ θ n q α k).Monic :=
  (monic_and_natDegree_finiteTodaPolyQ θ n q hk α).1

/-- Exact `natDegree` of `finiteTodaPolyQ θ n q α k` for `k ≤ n`. -/
theorem natDegree_finiteTodaPolyQ [Nontrivial R] (θ n : ℕ) (q : ℕ → Fin n → R) {k : ℕ}
    (hk : k ≤ n) (α : ℕ) : (finiteTodaPolyQ θ n q α k).natDegree = k :=
  (monic_and_natDegree_finiteTodaPolyQ θ n q hk α).2

/-- Along any finite hungry Toda-II trajectory `IsFiniteHungryTodaII θ n q e`, `finiteTodaPolyQ`
satisfies the Geronimus relation `Q_{k+1}^(α) = Q_{k+1}^(α+1) + C (e_{k+1}^(α)) * Q_k^(α+1)` for
all `k : Fin n`. -/
theorem IsFiniteHungryTodaII.finiteTodaPolyQ_geronimus {θ n : ℕ} {q : ℕ → Fin n → R}
    {e : ℕ → Fin (n + 1) → R} (hToda : IsFiniteHungryTodaII θ n q e) (α : ℕ) (k : Fin n) :
    finiteTodaPolyQ θ n q α (k.val + 1) =
      finiteTodaPolyQ θ n q (α + 1) (k.val + 1) +
        C (e α k.succ) * finiteTodaPolyQ θ n q (α + 1) k.val := by
  suffices h : ∀ (m : ℕ) (hm : m < n) (β : ℕ),
      finiteTodaPolyQ θ n q β (m + 1) =
        finiteTodaPolyQ θ n q (β + 1) (m + 1) +
          C (e β (⟨m, hm⟩ : Fin n).succ) * finiteTodaPolyQ θ n q (β + 1) m from h k.val k.isLt α
  intro m
  induction m with
  | zero =>
      intro hm β
      let i0 : Fin n := ⟨0, hm⟩
      have hadd := hToda.q_succ_add_e_shift β i0
      have he0 : e (β + θ) i0.castSucc = 0 := hToda.e_zero (β + θ)
      rw [he0, add_zero] at hadd
      rw [finiteTodaPolyQ_succ_of_lt θ n q β hm, finiteTodaPolyQ_succ_of_lt θ n q (β + 1) hm]
      simp only [finiteTodaPolyQ_zero, mul_one]
      change X - C (q β i0) = X - C (q (β + 1) i0) + C (e β i0.succ)
      rw [hadd, map_add]
      abel
  | succ j ih =>
      intro hm β
      have hj : j < n := Nat.lt_of_succ_lt hm
      let i0 : Fin n := ⟨j, hj⟩
      let i1 : Fin n := ⟨j + 1, hm⟩
      have hcast : i0.succ = i1.castSucc := rfl
      have ih_shift : finiteTodaPolyQ θ n q (β + θ) (j + 1) =
          finiteTodaPolyQ θ n q (β + 1 + θ) (j + 1) +
            C (e (β + θ) i0.succ) * finiteTodaPolyQ θ n q (β + 1 + θ) j := by
        rw [show β + 1 + θ = β + θ + 1 by omega]
        exact ih hj (β + θ)
      have ih_base : finiteTodaPolyQ θ n q β (j + 1) =
          finiteTodaPolyQ θ n q (β + 1) (j + 1) +
            C (e β i0.succ) * finiteTodaPolyQ θ n q (β + 1) j := ih hj β
      have hchr := finiteTodaPolyQ_christoffel θ n q (β + 1) i0
      have hmul_raw := hToda.e_shift_mul_q_succ β i0 hm
      have hi0s : (⟨i0.val + 1, Nat.lt_succ_of_lt hm⟩ : Fin (n + 1)) = i0.succ := rfl
      have hi1eq : (⟨i0.val + 1, hm⟩ : Fin n) = i1 := rfl
      rw [hi0s, hi1eq] at hmul_raw
      have hmul := congrArg (C : R →+* R[X]) hmul_raw
      have hadd := congrArg (C : R →+* R[X]) (hToda.q_succ_add_e_shift β i1)
      rw [map_mul, map_mul] at hmul
      rw [map_add, map_add, ← hcast] at hadd
      rw [finiteTodaPolyQ_succ_of_lt θ n q β hm, finiteTodaPolyQ_succ_of_lt θ n q (β + 1) hm]
      change X * finiteTodaPolyQ θ n q (β + θ) (j + 1) -
          C (q β i1) * finiteTodaPolyQ θ n q β (j + 1) =
        (X * finiteTodaPolyQ θ n q (β + 1 + θ) (j + 1) -
          C (q (β + 1) i1) * finiteTodaPolyQ θ n q (β + 1) (j + 1)) +
          C (e β i1.succ) * finiteTodaPolyQ θ n q (β + 1) (j + 1)
      rw [ih_shift, ih_base, mul_add, ← mul_assoc X, X_mul_C, mul_assoc (C (e (β + θ) i0.succ)),
        show finiteTodaPolyQ θ n q (β + 1 + θ) j = finiteTodaPolyQ θ n q (β + 1 + θ) i0.val from
          rfl,
        hchr, mul_add, mul_add, ← mul_assoc (C _), ← mul_assoc (C _)]
      change (X * finiteTodaPolyQ θ n q (β + 1 + θ) (j + 1) +
          (C (e (β + θ) i0.succ) * finiteTodaPolyQ θ n q (β + 1) (j + 1) +
            (C (e (β + θ) i0.succ) * C (q (β + 1) i0)) * finiteTodaPolyQ θ n q (β + 1) j)) -
          (C (q β i1) * finiteTodaPolyQ θ n q (β + 1) (j + 1) +
            (C (q β i1) * C (e β i0.succ)) * finiteTodaPolyQ θ n q (β + 1) j) = _
      rw [hmul]
      have hcoeff : C (e (β + θ) i0.succ) - C (q β i1) =
          C (e β i1.succ) - C (q (β + 1) i1) := by
        calc
          C (e (β + θ) i0.succ) - C (q β i1)
              = (C (q (β + 1) i1) + C (e (β + θ) i0.succ)) - C (q (β + 1) i1) - C (q β i1) := by
                abel
          _ = (C (q β i1) + C (e β i1.succ)) - C (q (β + 1) i1) - C (q β i1) := by rw [hadd]
          _ = C (e β i1.succ) - C (q (β + 1) i1) := by abel
      have hlin : ∀ (A Q1 B P1 P2 : R[X]),
          (A + (P1 * Q1 + B)) - (P2 * Q1 + B) = A + (P1 - P2) * Q1 := by
        intro A Q1 B P1 P2
        rw [sub_mul]
        abel
      rw [hlin, hcoeff, sub_mul]
      abel

/-- Under the right zero boundary condition `e α (Fin.last n) = 0` of `IsFiniteHungryTodaII`, the
top polynomial `finiteTodaPolyQ θ n q α n` is invariant under `α ↦ α + 1`. -/
theorem IsFiniteHungryTodaII.finiteTodaPolyQ_top_succ {θ n : ℕ} {q : ℕ → Fin n → R}
    {e : ℕ → Fin (n + 1) → R} (hToda : IsFiniteHungryTodaII θ n q e) (α : ℕ) :
    finiteTodaPolyQ θ n q α n = finiteTodaPolyQ θ n q (α + 1) n := by
  cases n with
  | zero => rfl
  | succ m =>
      have hger := hToda.finiteTodaPolyQ_geronimus α (Fin.last m)
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [Fin.val_last, hlast, hToda.e_last α, map_zero, zero_mul, add_zero] at hger
      exact hger

/-- Along any `IsFiniteHungryTodaII θ n q e` trajectory, the boundary polynomial
`finiteTodaPolyQ θ n q α n` is independent of `α : ℕ`. -/
theorem IsFiniteHungryTodaII.finiteTodaPolyQ_top_eq_zero {θ n : ℕ} {q : ℕ → Fin n → R}
    {e : ℕ → Fin (n + 1) → R} (hToda : IsFiniteHungryTodaII θ n q e) (α : ℕ) :
    finiteTodaPolyQ θ n q α n = finiteTodaPolyQ θ n q 0 n := by
  induction α with
  | zero => rfl
  | succ k ih => exact (hToda.finiteTodaPolyQ_top_succ k).symm.trans ih

/-- Truncated Geronimus vector equation `Ψ_n^(α) = ℒ_n^(α) Ψ_n^(α+1)` for `finiteTodaPolyQ`. -/
theorem IsFiniteHungryTodaII.finiteTodaPolyQ_vec_L {θ n : ℕ} {q : ℕ → Fin n → R}
    {e : ℕ → Fin (n + 1) → R} (hToda : IsFiniteHungryTodaII θ n q e) (α : ℕ) :
    (fun i : Fin n ↦ finiteTodaPolyQ θ n q α i.val) =
      matMulPolyVec (finiteTodaL (e α))
        (fun i : Fin n ↦ finiteTodaPolyQ θ n q (α + 1) i.val) := by
  ext ⟨i, hi⟩ : 1
  cases i with
  | zero =>
      rw [finiteTodaPolyQ_zero, matMulPolyVec_def, Finset.sum_eq_single (⟨0, hi⟩ : Fin n)]
      · simp
      · intro j _ hj0
        have hjv : 0 ≠ j.val + 1 := by omega
        rw [finiteTodaL_apply, ite_eq_right (Ne.symm hj0), ite_eq_right hjv, map_zero, zero_mul]
      · simp
  | succ m =>
      let i1 : Fin n := ⟨m + 1, hi⟩
      let i0 : Fin n := ⟨m, Nat.lt_of_succ_lt hi⟩
      have hne : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i0] at this; omega
      have hger := hToda.finiteTodaPolyQ_geronimus α i0
      rw [show i0.val + 1 = i1.val from rfl] at hger
      rw [hger, matMulPolyVec_def]
      have hsub :
          ∑ j : Fin n, C (finiteTodaL (e α) i1 j) * finiteTodaPolyQ θ n q (α + 1) j.val =
            ∑ j ∈ ({i1, i0} : Finset (Fin n)),
              C (finiteTodaL (e α) i1 j) * finiteTodaPolyQ θ n q (α + 1) j.val := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
        have h1 : i1 ≠ j := Ne.symm hjnot.1
        have h2 : i1.val ≠ j.val + 1 := fun h ↦ hjnot.2 (Fin.ext (by dsimp [i1, i0] at *; omega))
        rw [finiteTodaL_apply, ite_eq_right h1, ite_eq_right h2, map_zero, zero_mul]
      rw [hsub, Finset.sum_pair hne, finiteTodaL_apply, ite_eq_left rfl, finiteTodaL_apply,
        ite_eq_right hne]
      have h2 : i1.val = i0.val + 1 := rfl
      rw [ite_eq_left h2, map_one, one_mul]

/-- Truncated Christoffel vector equation
`X * Ψ_n^(α+θ) i = (ℛ_n^(α) Ψ_n^(α)) i + lastRowPolyVec (Q_n^(0)) i` for `finiteTodaPolyQ`. -/
theorem IsFiniteHungryTodaII.finiteTodaPolyQ_vec_R {θ n : ℕ} {q : ℕ → Fin n → R}
    {e : ℕ → Fin (n + 1) → R} (hToda : IsFiniteHungryTodaII θ n q e) (α : ℕ) (i : Fin n) :
    X * finiteTodaPolyQ θ n q (α + θ) i.val =
      matMulPolyVec (finiteTodaR (q α)) (fun j : Fin n ↦ finiteTodaPolyQ θ n q α j.val) i +
        lastRowPolyVec (finiteTodaPolyQ θ n q 0 n) i := by
  rw [← hToda.finiteTodaPolyQ_top_eq_zero α, finiteTodaPolyQ_christoffel θ n q α i,
    matMulPolyVec_def]
  by_cases hlast : i.val + 1 = n
  · rw [Finset.sum_eq_single i]
    · simp [lastRowPolyVec_apply, hlast, add_comm]
    · intro j _ hji
      have hne : j.val ≠ i.val + 1 := by omega
      rw [finiteTodaR_apply, ite_eq_right (Ne.symm hji), ite_eq_right hne, map_zero, zero_mul]
    · simp
  · have hlt : i.val + 1 < n := Nat.lt_of_le_of_ne i.isLt hlast
    let i1 : Fin n := ⟨i.val + 1, hlt⟩
    have hne : i ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega
    have hsum :
        ∑ j : Fin n, C (finiteTodaR (q α) i j) * finiteTodaPolyQ θ n q α j.val =
          ∑ j ∈ ({i, i1} : Finset (Fin n)),
            C (finiteTodaR (q α) i j) * finiteTodaPolyQ θ n q α j.val := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
      have h1 : i ≠ j := Ne.symm hjnot.1
      have h2 : j.val ≠ i.val + 1 := fun h ↦ hjnot.2 (Fin.ext (by dsimp [i1] at *; omega))
      rw [finiteTodaR_apply, ite_eq_right h1, ite_eq_right h2, map_zero, zero_mul]
    rw [hsum, Finset.sum_pair hne, lastRowPolyVec_apply, ite_eq_right hlast, add_zero,
      finiteTodaR_apply, ite_eq_left rfl, finiteTodaR_apply, ite_eq_right hne]
    simp [i1, add_comm]

/-- Truncated spectral vector equation
`X * Ψ_n^(α) i = (𝒥_n^(α) Ψ_n^(α)) i + lastRowPolyVec (Q_n^(0)) i` for `finiteTodaPolyQ`. -/
theorem IsFiniteHungryTodaII.finiteTodaPolyQ_vec_J {θ n : ℕ} {q : ℕ → Fin n → R}
    {e : ℕ → Fin (n + 1) → R} (hToda : IsFiniteHungryTodaII θ n q e) (α : ℕ) (i : Fin n) :
    X * finiteTodaPolyQ θ n q α i.val =
      matMulPolyVec (finiteTodaJ θ q e α) (fun j : Fin n ↦ finiteTodaPolyQ θ n q α j.val) i +
        lastRowPolyVec (finiteTodaPolyQ θ n q 0 n) i := by
  have hLProd : ∀ m β : ℕ,
      (fun j : Fin n ↦ finiteTodaPolyQ θ n q β j.val) =
        matMulPolyVec (finiteTodaLProd m e β)
          (fun j : Fin n ↦ finiteTodaPolyQ θ n q (β + m) j.val) := by
    intro m
    induction m with
    | zero =>
        intro β
        ext j : 1
        rw [finiteTodaLProd_zero, matMulPolyVec_def, Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · simp
    | succ k ih =>
        intro β
        rw [finiteTodaLProd_succ, matMulPolyVec_mul, ih β]
        congr 1
        simpa only [Nat.add_assoc] using hToda.finiteTodaPolyQ_vec_L (β + k)
  have hGer := congrFun (hLProd θ α) i
  have hXGer := congrArg (X * ·) hGer
  rw [← matMulPolyVec_X_smul] at hXGer
  have hR : (fun j : Fin n ↦ X * finiteTodaPolyQ θ n q (α + θ) j.val) =
      matMulPolyVec (finiteTodaR (q α)) (fun j : Fin n ↦ finiteTodaPolyQ θ n q α j.val) +
        lastRowPolyVec (finiteTodaPolyQ θ n q 0 n) :=
    funext (hToda.finiteTodaPolyQ_vec_R α)
  rw [hR, matMulPolyVec_add, finiteTodaLProd_mul_lastRowPolyVec, ← matMulPolyVec_mul,
    ← finiteTodaJ_def] at hXGer
  exact hXGer

/-- Finite `n × n` banded block lower Hessenberg recurrence matrix built directly from the
biorthogonal recurrence coefficients `recurrenceEll` of `{Q_k^(α)}`. -/
noncomputable def truncatedRecurrenceMatrixQ {p : ℕ} (W : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (θ n : ℕ) (P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X])
    (H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ) (α : ℤ) :
    Matrix (Fin n) (Fin n) (Matrix (Fin p) (Fin p) ℝ) :=
  Matrix.of fun i j ↦
    (if j.val = i.val + 1 then 1 else 0) +
      if i.val - θ ≤ j.val ∧ j.val ≤ i.val then recurrenceEll W θ P Q H α i.val j.val else 0

/-- Definitional expansion of `truncatedRecurrenceMatrixQ`. -/
theorem truncatedRecurrenceMatrixQ_def {p : ℕ} (W : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (θ n : ℕ) (P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X])
    (H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ) (α : ℤ) :
    truncatedRecurrenceMatrixQ W θ n P Q H α =
      Matrix.of fun i j ↦
        (if j.val = i.val + 1 then 1 else 0) +
          if i.val - θ ≤ j.val ∧ j.val ≤ i.val then recurrenceEll W θ P Q H α i.val j.val
          else 0 := by rfl

section BiorthogonalTruncation

variable {p : ℕ}

/-- Truncated Geronimus vector identity `Ψ_n^(α) = ℒ_n^(α) Ψ_n^(α+1)` holds identically on `Fin n`
without boundary remainder. -/
theorem truncated_geronimus_Q_vec [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ α k, (P α k).Monic) (hQmon : ∀ α k, (Q α k).Monic) (n : ℕ) (α : ℤ) :
    (fun i : Fin n ↦ Q α i.val) =
      matMulPolyVec
        (finiteTodaL (fun k : Fin (n + 1) ↦
          if k.val = 0 then 0 else geronimusE H α (k.val - 1)))
        (fun i : Fin n ↦ Q (α + 1) i.val) := by
  ext ⟨i, hi⟩ : 1
  cases i with
  | zero =>
      rw [geronimus_Q_zero θ hPQ hQmon α, matMulPolyVec_def,
        Finset.sum_eq_single (⟨0, hi⟩ : Fin n)]
      · simp
      · intro j _ hj0
        have hjv : 0 ≠ j.val + 1 := by omega
        rw [finiteTodaL_apply, ite_eq_right (Ne.symm hj0), ite_eq_right hjv, map_zero, zero_mul]
      · simp
  | succ m =>
      rw [geronimus_Q_succ hW θ hPQ hPmon hQmon α m, matMulPolyVec_def]
      let i1 : Fin n := ⟨m + 1, hi⟩
      let i0 : Fin n := ⟨m, by omega⟩
      have hne : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i0] at this; omega
      have hsub : matMulPolyVec
          (finiteTodaL (fun k : Fin (n + 1) ↦
            if k.val = 0 then 0 else geronimusE H α (k.val - 1)))
          (fun j : Fin n ↦ Q (α + 1) j.val) i1 =
          ∑ j ∈ ({i1, i0} : Finset (Fin n)),
            C (finiteTodaL (fun k : Fin (n + 1) ↦
              if k.val = 0 then 0 else geronimusE H α (k.val - 1)) i1 j) *
              Q (α + 1) j.val := by
        rw [matMulPolyVec_def]
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
        have h1 : i1 ≠ j := Ne.symm hjnot.1
        have h2 : i1.val ≠ j.val + 1 := fun h ↦ hjnot.2 (Fin.ext (by dsimp [i1, i0] at *; omega))
        rw [finiteTodaL_apply, ite_eq_right h1, ite_eq_right h2, map_zero, zero_mul]
      rw [← matMulPolyVec_def, hsub, Finset.sum_pair hne]
      simp [i1, i0]

/-- Iterated `θ`-step Geronimus vector identity
`Ψ_n^(α) = finiteTodaLProd θ e α · Ψ_n^(α + θ)`. -/
theorem truncated_geronimus_Q_vec_LProd [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ α k, (P α k).Monic) (hQmon : ∀ α k, (Q α k).Monic) (n : ℕ) (m α : ℕ) :
    (fun i : Fin n ↦ Q (α : ℤ) i.val) =
      matMulPolyVec
        (finiteTodaLProd m
          (fun β (k : Fin (n + 1)) ↦
            if k.val = 0 then 0 else geronimusE H (β : ℤ) (k.val - 1))
          α)
        (fun i : Fin n ↦ Q ((α + m : ℕ) : ℤ) i.val) := by
  let eF : ℕ → Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ :=
    fun β k ↦ if k.val = 0 then 0 else geronimusE H (β : ℤ) (k.val - 1)
  change (fun i : Fin n ↦ Q (α : ℤ) i.val) =
    matMulPolyVec (finiteTodaLProd m eF α) (fun i : Fin n ↦ Q ((α + m : ℕ) : ℤ) i.val)
  induction m with
  | zero =>
      ext i : 1
      rw [finiteTodaLProd_zero, matMulPolyVec_def, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · simp
  | succ k ih =>
      rw [finiteTodaLProd_succ, matMulPolyVec_mul, ih]
      congr 1
      have hstep := truncated_geronimus_Q_vec hW θ hPQ hPmon hQmon n ((α + k : ℕ) : ℤ)
      have hcast : (((α + (k + 1) : ℕ) : ℤ)) = ((α + k : ℕ) : ℤ) + 1 := by push_cast; ring
      simpa only [eF, hcast] using hstep

/-- Truncated Christoffel vector identity
`X • Ψ_n^(α+θ) = ℛ_n^(α) Ψ_n^(α) + lastRowPolyVec (Q_n^(α))`. -/
theorem truncated_christoffel_Q_vec [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ α k, (P α k).Monic) (hQmon : ∀ α k, (Q α k).Monic) (n : ℕ) (α : ℤ)
    (i : Fin n) :
    X * Q (α + (θ : ℤ)) i.val =
      matMulPolyVec (finiteTodaR (fun j : Fin n ↦ christoffelQ (θ : ℤ) H α j.val))
        (fun j : Fin n ↦ Q α j.val) i + lastRowPolyVec (Q α n) i := by
  rw [christoffel_Q hW θ hPQ hPmon hQmon α i.val]
  by_cases hlast : i.val + 1 = n
  · have hsum : matMulPolyVec (finiteTodaR (fun j : Fin n ↦ christoffelQ (θ : ℤ) H α j.val))
        (fun j : Fin n ↦ Q α j.val) i = C (christoffelQ (θ : ℤ) H α i.val) * Q α i.val := by
      rw [matMulPolyVec_def, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hsup : j.val ≠ i.val + 1 := by omega
        rw [finiteTodaR_apply, ite_eq_right (Ne.symm hji), ite_eq_right hsup, map_zero, zero_mul]
      · simp
    have hQi : Q α (i.val + 1) = Q α n := congrArg (Q α) hlast
    rw [hsum, lastRowPolyVec_apply, ite_eq_left hlast, hQi, add_comm]
  · have hlt : i.val + 1 < n := Nat.lt_of_le_of_ne i.isLt hlast
    let i1 : Fin n := ⟨i.val + 1, hlt⟩
    have hne : i ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega
    have hsum : matMulPolyVec (finiteTodaR (fun j : Fin n ↦ christoffelQ (θ : ℤ) H α j.val))
        (fun j : Fin n ↦ Q α j.val) i =
        ∑ j ∈ ({i, i1} : Finset (Fin n)),
          C (finiteTodaR (fun k : Fin n ↦ christoffelQ (θ : ℤ) H α k.val) i j) * Q α j.val := by
      rw [matMulPolyVec_def]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
      have h1 : i ≠ j := Ne.symm hjnot.1
      have h2 : j.val ≠ i.val + 1 := fun h ↦ hjnot.2 (Fin.ext h)
      rw [finiteTodaR_apply, ite_eq_right h1, ite_eq_right h2, map_zero, zero_mul]
    rw [hsum, Finset.sum_pair hne, lastRowPolyVec_apply, ite_eq_right hlast, add_zero,
      finiteTodaR_apply, ite_eq_left rfl, finiteTodaR_apply, ite_eq_right hne]
    simp [i1, add_comm]

/-- Truncated recurrence vector identity
`X • Ψ_n^(α) = truncatedRecurrenceMatrixQ W θ n P Q H α · Ψ_n^(α) + lastRowPolyVec (Q_n^(α))`. -/
theorem truncated_recurrence_Q_vec [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {α : ℤ} (hW : HasIntegrableMoments (adjacentWeight W α)) (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ k, (P α k).Monic) (hQmon : ∀ k, (Q α k).Monic) (n : ℕ) (i : Fin n) :
    X * Q α i.val =
      matMulPolyVec (truncatedRecurrenceMatrixQ W θ n P Q H α) (fun j : Fin n ↦ Q α j.val) i +
        lastRowPolyVec (Q α n) i := by
  rw [recurrence_Q hW θ hPQ hPmon hQmon i.val, matMulPolyVec_def,
    truncatedRecurrenceMatrixQ_def]
  simp only [of_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hBand :
      ∑ x : Fin n,
          C (if i.val - θ ≤ x.val ∧ x.val ≤ i.val then recurrenceEll W θ P Q H α i.val x.val
            else 0) * Q α x.val =
        ∑ j ∈ Finset.Icc (i.val - θ) i.val,
          C (recurrenceEll W θ P Q H α i.val j) * Q α j := by
    let g : ℕ → (Matrix (Fin p) (Fin p) ℝ)[X] := fun k ↦
      C (if i.val - θ ≤ k ∧ k ≤ i.val then recurrenceEll W θ P Q H α i.val k else 0) * Q α k
    have hmap : ∑ x : Fin n, g x.val = ∑ k ∈ Finset.range n, g k := Fin.sum_univ_eq_sum_range g n
    rw [hmap]
    have hsub : Finset.Icc (i.val - θ) i.val ⊆ Finset.range n := fun k hk ↦
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 i.isLt)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkI := Finset.mem_Icc.mp hk
      dsimp only [g]
      rw [ite_eq_left hkI]
    · intro k _ hnot
      rw [Finset.mem_Icc] at hnot
      dsimp only [g]
      rw [ite_eq_right hnot, map_zero, zero_mul]
  have hShift :
      (∑ x : Fin n, C (if x.val = i.val + 1 then (1 : Matrix (Fin p) (Fin p) ℝ) else 0) *
          Q α x.val) + lastRowPolyVec (Q α n) i = Q α (i.val + 1) := by
    by_cases hlast : i.val + 1 = n
    · have h0 : ∑ x : Fin n,
          C (if x.val = i.val + 1 then (1 : Matrix (Fin p) (Fin p) ℝ) else 0) * Q α x.val = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hne : x.val ≠ i.val + 1 := by omega
        simp [hne]
      rw [h0, zero_add, lastRowPolyVec_apply, ite_eq_left hlast, hlast]
    · have hlt : i.val + 1 < n := Nat.lt_of_le_of_ne i.isLt hlast
      let i1 : Fin n := ⟨i.val + 1, hlt⟩
      rw [Finset.sum_eq_single i1]
      · simp [i1, lastRowPolyVec_apply, hlast]
      · intro x _ hx
        have hne : x.val ≠ i.val + 1 := fun h ↦ hx (Fin.ext h)
        simp [hne]
      · simp
  rw [hBand, add_right_comm, hShift]

/-- Identification of the truncated recurrence matrix `truncatedRecurrenceMatrixQ` with the
factored Toda-II spectral matrix `finiteTodaJ θ q e α`: since `finiteTodaLProd θ e α` fixes
`lastRowPolyVec (Q_n^(α))`, both matrices have identical action on the monic polynomial basis
`Q_0^(α), …, Q_{n-1}^(α)` and are therefore equal entrywise. -/
theorem truncated_J_eq_finiteTodaJ [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ n : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ α k, (P α k).Monic) (hQmon : ∀ α k, (Q α k).Monic) (α : ℕ) :
    truncatedRecurrenceMatrixQ W θ n P Q H (α : ℤ) =
      finiteTodaJ θ
        (fun β (j : Fin n) ↦ christoffelQ (θ : ℤ) H (β : ℤ) j.val)
        (fun β (k : Fin (n + 1)) ↦
          if k.val = 0 then 0 else geronimusE H (β : ℤ) (k.val - 1))
        α := by
  let qF : ℕ → Fin n → Matrix (Fin p) (Fin p) ℝ :=
    fun β j ↦ christoffelQ (θ : ℤ) H (β : ℤ) j.val
  let eF : ℕ → Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ :=
    fun β k ↦ if k.val = 0 then 0 else geronimusE H (β : ℤ) (k.val - 1)
  let Jrec := truncatedRecurrenceMatrixQ W θ n P Q H (α : ℤ)
  let Jtoda := finiteTodaJ θ qF eF α
  have hQdeg : ∀ k, (Q (α : ℤ) k).natDegree = k := fun k ↦
    Polynomial.natDegree_eq_of_degree_eq_some ((hPQ (α : ℤ)).1 k).2
  have hAct : ∀ i : Fin n,
      matMulPolyVec Jrec (fun j : Fin n ↦ Q (α : ℤ) j.val) i =
        matMulPolyVec Jtoda (fun j : Fin n ↦ Q (α : ℤ) j.val) i := by
    intro i
    have hL := truncated_recurrence_Q_vec (hW.hasIntegrableMoments_adjacentWeight (α : ℤ)) θ
      (hPQ (α : ℤ)) (hPmon (α : ℤ)) (hQmon (α : ℤ)) n i
    have hGer := congrFun (truncated_geronimus_Q_vec_LProd hW θ hPQ hPmon hQmon n θ α) i
    have hXGer := congrArg (X * ·) hGer
    rw [← matMulPolyVec_X_smul] at hXGer
    have hChrFun : (fun j : Fin n ↦ X * Q ((α + θ : ℕ) : ℤ) j.val) =
        matMulPolyVec (finiteTodaR (qF α)) (fun j : Fin n ↦ Q (α : ℤ) j.val) +
          lastRowPolyVec (Q (α : ℤ) n) := by
      ext j : 1
      have hc := truncated_christoffel_Q_vec hW θ hPQ hPmon hQmon n (α : ℤ) j
      simpa [qF, Pi.add_apply] using hc
    rw [hChrFun, matMulPolyVec_add, finiteTodaLProd_mul_lastRowPolyVec, ← matMulPolyVec_mul,
      ← finiteTodaJ_def] at hXGer
    exact add_right_cancel (hL.symm.trans hXGer)
  cases n with
  | zero => ext i j; exact Fin.elim0 i
  | succ m =>
      ext i j : 1
      have hi := hAct i
      rw [matMulPolyVec_def, matMulPolyVec_def] at hi
      have hdiff : ∑ k ∈ Finset.range (m + 1),
          C (if h : k < m + 1 then Jrec i ⟨k, h⟩ - Jtoda i ⟨k, h⟩ else 0) * Q (α : ℤ) k = 0 := by
        rw [← Fin.sum_univ_eq_sum_range
          (fun k ↦ C (if h : k < m + 1 then Jrec i ⟨k, h⟩ - Jtoda i ⟨k, h⟩ else 0) *
            Q (α : ℤ) k) (m + 1)]
        simp only [Fin.is_lt, ↓reduceDIte, map_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
        exact hi
      have hj := eq_zero_of_sum_monic_seq_eq_zero (hQmon (α : ℤ)) hQdeg m
        (fun k ↦ if h : k < m + 1 then Jrec i ⟨k, h⟩ - Jtoda i ⟨k, h⟩ else 0) hdiff j.val
        (Nat.le_of_lt_succ j.isLt)
      simp only [j.isLt, ↓reduceDIte] at hj
      exact sub_eq_zero.mp hj

/-- At any spectral point `x : ℝ` and vector `v : Fin p → ℝ` satisfying `Q_n^(α)(x) v = 0`, the
truncated Christoffel relation holds without boundary remainder:
`x • (Q_i^(α+θ)(x) v) = ∑ j, (ℛ_n^(α))_{i,j} (Q_j^(α)(x) v)`. -/
theorem truncated_christoffel_Q_eval_of_root [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ α k, (P α k).Monic) (hQmon : ∀ α k, (Q α k).Monic) (n : ℕ) (α : ℤ)
    {x : ℝ} {v : Fin p → ℝ} (hroot : evalMatPoly (Q α n) x *ᵥ v = 0) (i : Fin n) :
    x • (evalMatPoly (Q (α + (θ : ℤ)) i.val) x *ᵥ v) =
      ∑ j : Fin n,
        finiteTodaR (fun k : Fin n ↦ christoffelQ (θ : ℤ) H α k.val) i j *ᵥ
          (evalMatPoly (Q α j.val) x *ᵥ v) := by
  have hpoly := congrArg (fun f ↦ evalMatPoly f x *ᵥ v)
    (truncated_christoffel_Q_vec hW θ hPQ hPmon hQmon n α i)
  have hlast : evalMatPoly (lastRowPolyVec (Q α n) i) x *ᵥ v = 0 := by
    rw [lastRowPolyVec_apply]
    split_ifs <;> simp [hroot]
  have hL : evalMatPoly (X * Q (α + (θ : ℤ)) i.val) x *ᵥ v =
      x • (evalMatPoly (Q (α + (θ : ℤ)) i.val) x *ᵥ v) := by
    rw [evalMatPoly_mul, evalMatPoly_X, smul_mul_assoc, one_mul, smul_mulVec]
  rw [hL, evalMatPoly_add, add_mulVec, hlast, add_zero, matMulPolyVec_def] at hpoly
  rw [hpoly]
  have hsum_eval : ∀ s : Finset (Fin n),
      evalMatPoly (∑ j ∈ s, C (finiteTodaR (fun k : Fin n ↦ christoffelQ (θ : ℤ) H α k.val) i j) *
        Q α j.val) x *ᵥ v =
      ∑ j ∈ s, finiteTodaR (fun k : Fin n ↦ christoffelQ (θ : ℤ) H α k.val) i j *ᵥ
        (evalMatPoly (Q α j.val) x *ᵥ v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, evalMatPoly_add, add_mulVec, ih, evalMatPoly_mul,
          evalMatPoly_C, ← mulVec_mulVec, Finset.sum_insert ha]
  exact hsum_eval Finset.univ

/-- At any spectral point `x : ℝ` and vector `v : Fin p → ℝ` satisfying `Q_n^(α)(x) v = 0`, the
truncated recurrence relation holds without boundary remainder:
`x • (Q_i^(α)(x) v) = ∑ j, (𝒥_n^(α))_{i,j} (Q_j^(α)(x) v)`. -/
theorem truncated_recurrence_Q_eval_of_root [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {α : ℤ} (hW : HasIntegrableMoments (adjacentWeight W α)) (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ k, (P α k).Monic) (hQmon : ∀ k, (Q α k).Monic) (n : ℕ)
    {x : ℝ} {v : Fin p → ℝ} (hroot : evalMatPoly (Q α n) x *ᵥ v = 0) (i : Fin n) :
    x • (evalMatPoly (Q α i.val) x *ᵥ v) =
      ∑ j : Fin n,
        truncatedRecurrenceMatrixQ W θ n P Q H α i j *ᵥ
          (evalMatPoly (Q α j.val) x *ᵥ v) := by
  have hpoly := congrArg (fun f ↦ evalMatPoly f x *ᵥ v)
    (truncated_recurrence_Q_vec hW θ hPQ hPmon hQmon n i)
  have hlast : evalMatPoly (lastRowPolyVec (Q α n) i) x *ᵥ v = 0 := by
    rw [lastRowPolyVec_apply]
    split_ifs <;> simp [hroot]
  have hL : evalMatPoly (X * Q α i.val) x *ᵥ v = x • (evalMatPoly (Q α i.val) x *ᵥ v) := by
    rw [evalMatPoly_mul, evalMatPoly_X, smul_mul_assoc, one_mul, smul_mulVec]
  rw [hL, evalMatPoly_add, add_mulVec, hlast, add_zero, matMulPolyVec_def] at hpoly
  rw [hpoly]
  have hsum_eval : ∀ s : Finset (Fin n),
      evalMatPoly (∑ j ∈ s, C (truncatedRecurrenceMatrixQ W θ n P Q H α i j) *
        Q α j.val) x *ᵥ v =
      ∑ j ∈ s, truncatedRecurrenceMatrixQ W θ n P Q H α i j *ᵥ
        (evalMatPoly (Q α j.val) x *ᵥ v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, evalMatPoly_add, add_mulVec, ih, evalMatPoly_mul,
          evalMatPoly_C, ← mulVec_mulVec, Finset.sum_insert ha]
  exact hsum_eval Finset.univ

end BiorthogonalTruncation

end TruncationBridge

end Papers.arxiv_2404_13492

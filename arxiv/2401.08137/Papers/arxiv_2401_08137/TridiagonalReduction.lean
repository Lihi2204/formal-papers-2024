module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.CyclicVectorFields
public import Papers.arxiv_2401_08137.TwoPositiveMatrices

/-!
# Tridiagonal 2-Cooperative Reduction (Section 5.3)

This module formalizes Section 5.3 of Gao–Zhou (`main.tex` L1450–1480) on converting $2$-cooperative
cyclic matrices with a severed cycle edge into tridiagonal Metzler ($1$-cooperative) matrices:

1. **$2$-cooperative and tridiagonal Metzler matrices**:
   `IsTwoCooperativeMatrix` and `IsTridiagonalMetzlerMatrix`, together with the equivalence
   `isTwoCooperativeMatrix_iff_isTwoPositiveMatrix`.
2. **Signed cyclic cut-edge reduction**:
   `cutEdgePerm`, `cutEdgeSign`, and `tridiagonal_metzler_of_cut_cycle_edge`: cutting both
   directions of a single cycle edge `{k, cyclicNext k}` conjugates any $2$-cooperative matrix
   into a tridiagonal Metzler matrix.
3. **Nontriviality witnesses**:
   explicit $n = 4$ cut-edge reduction witness and non-Metzler $n = 4$ negative witness.

## Main declarations

- `Papers.«arxiv-2401.08137».IsTwoCooperativeMatrix`,
  `Papers.«arxiv-2401.08137».IsTridiagonalMetzlerMatrix`,
  `Papers.«arxiv-2401.08137».cutEdgePerm`, `Papers.«arxiv-2401.08137».cutEdgeSign`,
  `Papers.«arxiv-2401.08137».tridiagonal_metzler_of_cut_cycle_edge`.

## Source correspondence

Corresponds to `main.tex` (Section `\label{1-2 cooperative}`,
L1450–1480).

## Formalization notes

- Section `\label{1-2 cooperative}` (`main.tex` L1457): states that if arbitrary indices
  $i, j \in \{1, \dots, n\}$ satisfy $a_{i-1, i}(t) \equiv a_{j, j+1}(t) \equiv 0$, then permuting
  coordinates and flipping signs yields a tridiagonal Metzler matrix. When those two zero entries
  belong to distinct cycle edges (e.g., $n = 4$, $a_{1,2} = a_{3,4} = 0$), all $n$ undirected cycle
  edges remain intact and no permutation gives a tridiagonal matrix (see `Counterexamples.lean`).
  Cutting both directions of a single cycle edge `{k, cyclicNext k}` is the exact sufficient
  condition proved in `tridiagonal_metzler_of_cut_cycle_edge`.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Matrix Set Topology

section TridiagonalReduction

/-- A real `n × n` matrix `A` is $2$-cooperative (Section 5.3) if all non-adjacent off-diagonal
entries vanish, all interior `|i - j| = 1` entries are nonnegative, and the corner wrap entries
`A 0 (n - 1)` and `A (n - 1) 0` are nonpositive (for `n ≥ 2`). -/
def IsTwoCooperativeMatrix {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, j ≠ i → j ≠ ODE.cyclicPrev i → j ≠ ODE.cyclicNext i → A i j = 0) ∧
  (∀ i : Fin n, 0 ≤ simpleSign (-1) i * A i (ODE.cyclicPrev i)) ∧
  (∀ i : Fin n, 0 ≤ simpleSign (-1) (ODE.cyclicNext i) * A i (ODE.cyclicNext i))

/-- Defining equality for `IsTwoCooperativeMatrix`. -/
theorem isTwoCooperativeMatrix_def {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    IsTwoCooperativeMatrix A =
      ((∀ i j : Fin n, j ≠ i → j ≠ ODE.cyclicPrev i → j ≠ ODE.cyclicNext i → A i j = 0) ∧
      (∀ i : Fin n, 0 ≤ simpleSign (-1) i * A i (ODE.cyclicPrev i)) ∧
      (∀ i : Fin n, 0 ≤ simpleSign (-1) (ODE.cyclicNext i) * A i (ODE.cyclicNext i))) := (rfl)

@[simp, grind =]
theorem isTwoCooperativeMatrix_iff {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} :
    IsTwoCooperativeMatrix A ↔
      (∀ i j : Fin n, j ≠ i → j ≠ ODE.cyclicPrev i → j ≠ ODE.cyclicNext i → A i j = 0) ∧
      (∀ i : Fin n, 0 ≤ simpleSign (-1) i * A i (ODE.cyclicPrev i)) ∧
      (∀ i : Fin n, 0 ≤ simpleSign (-1) (ODE.cyclicNext i) * A i (ODE.cyclicNext i)) := Iff.rfl

/-- Exact equivalence between `IsTwoCooperativeMatrix` and `IsTwoPositiveMatrix`. -/
theorem isTwoCooperativeMatrix_iff_isTwoPositiveMatrix {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsTwoCooperativeMatrix A ↔ IsTwoPositiveMatrix A := by
  simp only [isTwoCooperativeMatrix_iff, isTwoPositiveMatrix_iff,
    simpleSign_neg_one_eq_feedbackSign]

/-- A real `n × n` matrix `B` is tridiagonal Metzler ($1$-cooperative tridiagonal) if every entry
with `|i - j| > 1` (in integer index distance) vanishes and every off-diagonal entry with
`|i - j| = 1` is nonnegative. -/
def IsTridiagonalMetzlerMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, i ≠ j → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val → B i j = 0) ∧
  (∀ i j : Fin n, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → 0 ≤ B i j)

/-- Defining equality for `IsTridiagonalMetzlerMatrix`. -/
theorem isTridiagonalMetzlerMatrix_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    IsTridiagonalMetzlerMatrix B =
      ((∀ i j : Fin n, i ≠ j → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val → B i j = 0) ∧
      (∀ i j : Fin n, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → 0 ≤ B i j)) := (rfl)

@[simp, grind =]
theorem isTridiagonalMetzlerMatrix_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} :
    IsTridiagonalMetzlerMatrix B ↔
      (∀ i j : Fin n, i ≠ j → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val → B i j = 0) ∧
      (∀ i j : Fin n, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → 0 ≤ B i j) := Iff.rfl

/-- Cyclic shift permutation `r ↦ (r + k + 1) mod n` placing `cyclicNext k` at index `0` and
`k` at index `n - 1`. -/
def cutEdgePerm {n : ℕ} [NeZero n] (k : Fin n) : Equiv.Perm (Fin n) where
  toFun r := ⟨(r.val + k.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  invFun i := ⟨(i.val + n - (k.val + 1) % n) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  left_inv r := by
    ext
    dsimp only
    have hlt : r.val < n := r.isLt
    have hpos : 0 < n := NeZero.pos n
    have hmod_le : (k.val + 1) % n < n := Nat.mod_lt _ hpos
    have h1 : (r.val + k.val + 1) % n + n - (k.val + 1) % n =
        (r.val + k.val + 1) % n + (n - (k.val + 1) % n) := by omega
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hmul : ((k.val + 1) / n + 1) * n = n * ((k.val + 1) / n) + n := by ring
    have h2 : r.val + k.val + 1 + (n - (k.val + 1) % n) =
        r.val + ((k.val + 1) / n + 1) * n := by
      have hdiv := Nat.div_add_mod (k.val + 1) n
      omega
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  right_inv i := by
    ext
    dsimp only
    have hlt : i.val < n := i.isLt
    have hpos : 0 < n := NeZero.pos n
    have hmod_le : (k.val + 1) % n < n := Nat.mod_lt _ hpos
    have h1 : (i.val + n - (k.val + 1) % n) % n + k.val + 1 =
        (i.val + n - (k.val + 1) % n) % n + (k.val + 1) := by omega
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hmul : ((k.val + 1) / n + 1) * n = n * ((k.val + 1) / n) + n := by ring
    have h2 : i.val + n - (k.val + 1) % n + (k.val + 1) =
        i.val + ((k.val + 1) / n + 1) * n := by
      have hdiv := Nat.div_add_mod (k.val + 1) n
      omega
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

@[simp, grind =]
theorem cutEdgePerm_val {n : ℕ} [NeZero n] (k r : Fin n) :
    (cutEdgePerm k r).val = (r.val + k.val + 1) % n := (rfl)

/-- Sign vector `s r = -1` when `r + k + 1 ≥ n` (indices wrapped past `0`), and `+1` otherwise. -/
def cutEdgeSign {n : ℕ} (k r : Fin n) : ℝ :=
  if r.val + k.val + 1 < n then 1 else -1

/-- Defining equality for `cutEdgeSign`. -/
theorem cutEdgeSign_def {n : ℕ} (k r : Fin n) :
    cutEdgeSign k r = if r.val + k.val + 1 < n then 1 else -1 := (rfl)

theorem cutEdgeSign_mul_self {n : ℕ} (k r : Fin n) :
    cutEdgeSign k r * cutEdgeSign k r = 1 := by
  by_cases h : r.val + k.val + 1 < n <;> simp [cutEdgeSign_def, h]

private lemma cutEdgePerm_cyclicNext {n : ℕ} [NeZero n] (k r : Fin n) :
    cutEdgePerm k (ODE.cyclicNext r) = ODE.cyclicNext (cutEdgePerm k r) := by
  ext
  simp only [cutEdgePerm_val, ODE.cyclicNext_val]
  have h1 : (r.val + 1) % n + k.val + 1 = (r.val + 1) % n + (k.val + 1) := by omega
  have h2 : (r.val + k.val + 1) % n + 1 = 1 + (r.val + k.val + 1) % n := by omega
  rw [h1, h2, Nat.add_mod _ (k.val + 1), Nat.mod_mod, ← Nat.add_mod,
    Nat.add_mod 1 _, Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

private lemma cutEdgePerm_cyclicPrev {n : ℕ} [NeZero n] (k r : Fin n) :
    cutEdgePerm k (ODE.cyclicPrev r) = ODE.cyclicPrev (cutEdgePerm k r) := by
  have h := cutEdgePerm_cyclicNext k (ODE.cyclicPrev r)
  rw [ODE.cyclicNext_cyclicPrev] at h
  have h2 := congrArg ODE.cyclicPrev h
  simpa using h2.symm

private lemma cutEdgePerm_zero {n : ℕ} [NeZero n] (k : Fin n) :
    cutEdgePerm k (0 : Fin n) = ODE.cyclicNext k := by
  ext; simp [cutEdgePerm_val, ODE.cyclicNext_val]

private lemma cutEdgePerm_last {n : ℕ} [NeZero n] (k : Fin n) :
    cutEdgePerm k (finLast (n := n)) = k := by
  ext
  simp only [cutEdgePerm_val, finLast_val]
  have hpos : 0 < n := NeZero.pos n
  have hlt : k.val < n := k.isLt
  have hsum : n - 1 + k.val + 1 = k.val + n := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

private lemma cutEdgeSign_adj_product {n : ℕ} [NeZero n] (k r₁ r₂ : Fin n)
    (hstep : r₁.val + 1 = r₂.val) :
    cutEdgeSign k r₁ * cutEdgeSign k r₂ = simpleSign (-1) (cutEdgePerm k r₂) := by
  have hr₁ : r₁.val < n := r₁.isLt
  have hr₂ : r₂.val < n := r₂.isLt
  have hk : k.val < n := k.isLt
  by_cases hwrap : r₂.val + k.val + 1 = n
  · have h1 : r₁.val + k.val + 1 < n := by omega
    have h2 : ¬ (r₂.val + k.val + 1 < n) := by omega
    have hp0 : (cutEdgePerm k r₂).val = 0 := by simp [cutEdgePerm_val, hwrap]
    simp [cutEdgeSign_def, simpleSign_def, h1, h2, hp0]
  · have hne0 : (cutEdgePerm k r₂).val ≠ 0 := by
      rw [cutEdgePerm_val]
      intro h0
      have hdvd : n ∣ (r₂.val + k.val + 1) := Nat.dvd_of_mod_eq_zero h0
      rcases hdvd with ⟨q, hq⟩
      have hpos : 0 < r₂.val + k.val + 1 := by omega
      have hlt2n : r₂.val + k.val + 1 < 2 * n := by omega
      have hq1 : q = 1 := by nlinarith
      subst hq1; rw [mul_one] at hq; omega
    have hsame : (r₁.val + k.val + 1 < n) ↔ (r₂.val + k.val + 1 < n) := by omega
    by_cases h1 : r₁.val + k.val + 1 < n
    · have h2 : r₂.val + k.val + 1 < n := hsame.mp h1
      simp [cutEdgeSign_def, simpleSign_of_ne_zero _ hne0, h1, h2]
    · have h2 : ¬ (r₂.val + k.val + 1 < n) := fun h2 ↦ h1 (hsame.mpr h2)
      simp [cutEdgeSign_def, simpleSign_of_ne_zero _ hne0, h1, h2]

/-- **Section 5.3 Cut-Edge Reduction Theorem**: if a $2$-cooperative matrix `A` on `Fin n`
(`1 ≤ n`) vanishes in both directions of a cycle edge `{k, cyclicNext k}` (`A k (cyclicNext k) = 0`
and `A (cyclicNext k) k = 0`), then conjugating `A` by the signed cyclic permutation
`P = diagonal (cutEdgeSign k) * reindex (cutEdgePerm k)` produces a tridiagonal Metzler
($1$-cooperative) matrix
`B r₁ r₂ = cutEdgeSign k r₁ * cutEdgeSign k r₂ * A (cutEdgePerm k r₁) (cutEdgePerm k r₂)`. -/
theorem tridiagonal_metzler_of_cut_cycle_edge {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsTwoCooperativeMatrix A) (k : Fin n)
    (hcut_fwd : A k (ODE.cyclicNext k) = 0) (hcut_bwd : A (ODE.cyclicNext k) k = 0) :
    IsTridiagonalMetzlerMatrix
      (Matrix.of fun r₁ r₂ : Fin n ↦
        cutEdgeSign k r₁ * cutEdgeSign k r₂ * A (cutEdgePerm k r₁) (cutEdgePerm k r₂)) := by
  rcases hA with ⟨hA_zero, hA_prev, hA_next⟩
  constructor
  · intro r₁ r₂ hne hup hdn
    simp only [Matrix.of_apply]
    have hne_p : cutEdgePerm k r₂ ≠ cutEdgePerm k r₁ :=
      fun h ↦ hne ((cutEdgePerm k).injective h).symm
    by_cases hprev : cutEdgePerm k r₂ = ODE.cyclicPrev (cutEdgePerm k r₁)
    · rw [← cutEdgePerm_cyclicPrev] at hprev
      have hr : r₂ = ODE.cyclicPrev r₁ := (cutEdgePerm k).injective hprev
      have hr₁0 : r₁.val = 0 := by
        by_contra hnz
        have hval : r₂.val = r₁.val - 1 := by
          rw [hr, ODE.cyclicPrev_val]
          have hsub : r₁.val + n - 1 = (r₁.val - 1) + n := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact hdn (by omega)
      have hr₁_eq : r₁ = 0 := Fin.ext hr₁0
      have hr₂_eq : r₂ = finLast := by
        rw [hr, hr₁_eq, cyclicPrev_zero]
      rw [hr₁_eq, hr₂_eq, cutEdgePerm_zero, cutEdgePerm_last, hcut_bwd, mul_zero]
    · by_cases hnext : cutEdgePerm k r₂ = ODE.cyclicNext (cutEdgePerm k r₁)
      · rw [← cutEdgePerm_cyclicNext] at hnext
        have hr : r₂ = ODE.cyclicNext r₁ := (cutEdgePerm k).injective hnext
        have hr₁_last : r₁.val + 1 = n := by
          by_contra hnl
          have hlt : r₁.val + 1 < n := by omega
          have hval : r₂.val = r₁.val + 1 := by rw [hr, ODE.cyclicNext_of_lt hlt]
          exact hup hval.symm
        have hr₁_eq : r₁ = finLast := by
          rw [Fin.ext_iff, finLast_val]; omega
        have hr₂_eq : r₂ = 0 := by rw [hr, ODE.cyclicNext_of_eq hr₁_last]; rfl
        rw [hr₁_eq, hr₂_eq, cutEdgePerm_last, cutEdgePerm_zero, hcut_fwd, mul_zero]
      · rw [hA_zero _ _ hne_p hprev hnext, mul_zero]
  · intro r₁ r₂ hadj
    simp only [Matrix.of_apply]
    rcases hadj with hup | hdn
    · have hnext_r : ODE.cyclicNext r₁ = r₂ := by
        ext
        have hlt : r₁.val + 1 < n := by omega
        rw [ODE.cyclicNext_of_lt hlt]
        exact hup
      have hnext_p : ODE.cyclicNext (cutEdgePerm k r₁) = cutEdgePerm k r₂ := by
        rw [← cutEdgePerm_cyclicNext, hnext_r]
      rw [cutEdgeSign_adj_product k r₁ r₂ hup, ← hnext_p]
      exact hA_next (cutEdgePerm k r₁)
    · have hprev_r : ODE.cyclicPrev r₁ = r₂ := by
        have hnext_r : ODE.cyclicNext r₂ = r₁ := by
          ext
          have hlt : r₂.val + 1 < n := by omega
          rw [ODE.cyclicNext_of_lt hlt]
          exact hdn
        rw [← hnext_r, ODE.cyclicPrev_cyclicNext]
      have hprev_p : ODE.cyclicPrev (cutEdgePerm k r₁) = cutEdgePerm k r₂ := by
        rw [← cutEdgePerm_cyclicPrev, hprev_r]
      rw [mul_comm (cutEdgeSign k r₁) (cutEdgeSign k r₂),
        cutEdgeSign_adj_product k r₂ r₁ hdn, ← hprev_p]
      exact hA_prev (cutEdgePerm k r₁)

end TridiagonalReduction

section Witnesses

/-- Positive witness for `IsTwoCooperativeMatrix` and `tridiagonal_metzler_of_cut_cycle_edge`
on `Fin 4`: cutting the edge `{1, 2}` yields a tridiagonal Metzler matrix. -/
theorem exists_tridiagonal_metzler_reduction_finFour :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
      IsTwoCooperativeMatrix A ∧
      A 1 2 = 0 ∧ A 2 1 = 0 ∧
      IsTridiagonalMetzlerMatrix
        (Matrix.of fun r₁ r₂ : Fin 4 ↦
          cutEdgeSign 1 r₁ * cutEdgeSign 1 r₂ * A (cutEdgePerm 1 r₁) (cutEdgePerm 1 r₂)) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![0, 1, 0, -1],
      ![1, 0, 0, 0],
      ![0, 0, 0, 1],
      ![-1, 0, 1, 0]]
  have hA : IsTwoCooperativeMatrix A := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hprev hnext
      fin_cases i <;> fin_cases j <;> simp_all [A, ODE.cyclicPrev_def, ODE.cyclicNext_def]
    · intro i
      fin_cases i <;> simp [A, simpleSign_def, show ODE.cyclicPrev (0 : Fin 4) = 3 by decide,
        show ODE.cyclicPrev (1 : Fin 4) = 0 by decide,
        show ODE.cyclicPrev (2 : Fin 4) = 1 by decide,
        show ODE.cyclicPrev (3 : Fin 4) = 2 by decide]
    · intro i
      fin_cases i <;> simp [A, simpleSign_def, show ODE.cyclicNext (0 : Fin 4) = 1 by decide,
        show ODE.cyclicNext (1 : Fin 4) = 2 by decide,
        show ODE.cyclicNext (2 : Fin 4) = 3 by decide,
        show ODE.cyclicNext (3 : Fin 4) = 0 by decide]
  exact ⟨A, hA, rfl, rfl,
    tridiagonal_metzler_of_cut_cycle_edge hA 1 rfl rfl⟩

/-- Negative witness for `IsTridiagonalMetzlerMatrix` on `Fin 4`: a matrix with negative
superdiagonal entry fails `IsTridiagonalMetzlerMatrix`. -/
theorem exists_not_isTridiagonalMetzlerMatrix_finFour :
    ∃ B : Matrix (Fin 4) (Fin 4) ℝ, ¬ IsTridiagonalMetzlerMatrix B := by
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j : Fin 4 ↦ if i = 0 ∧ j = 1 then -1 else 0
  refine ⟨B, fun h ↦ ?_⟩
  have h01 := (isTridiagonalMetzlerMatrix_iff.mp h).2 0 1 (Or.inl (by decide))
  simp [B] at h01
  norm_num at h01

end Witnesses

end Papers.arxiv_2401_08137

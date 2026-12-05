module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Nakano, Shigeyasu Uno, "Quadratic
   Formulation of Mutual Information for Sensor Placement Optimization using Ising and Quantum
   Annealing Machines", arXiv:2407.14747, https://arxiv.org/abs/2407.14747. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14747.GaussianEntropy
public import Papers.arxiv_2407_14747.MaskingIsing
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Sensor QUBO Reduction, Toy Models A & B, and Four-Sensor HOBO Obstruction

Formalizes Sections 4 and 5 (Equations (15)–(19) and Tables 1–4) of Yuta Nakano and
Shigeyasu Uno, *Quadratic Formulation of Mutual Information for Sensor Placement Optimization
using Ising and Quantum Annealing Machines* (`arXiv:2407.14747`).

## Main definitions

- `Papers.arxiv_2407_14747.IsingQuadraticForm`: general quadratic Ising objective
  `c + ∑ i, h_i s_i + ∑ i, ∑ j, J_{ij} s_i s_j`.
- `Papers.arxiv_2407_14747.IsQuadraticIsing`: predicate asserting that a real function on spin
  vectors agrees with some `IsingQuadraticForm` on `{+1, -1}^ι`.
- `Papers.arxiv_2407_14747.IsBinaryVec` and `Papers.arxiv_2407_14747.spinOfBinary`:
  binary `{0, 1}` variables and standard Ising-to-QUBO map `s_i = 2 q_i - 1`.
- `Papers.arxiv_2407_14747.threeSensorIsingForm` and
  `Papers.arxiv_2407_14747.threeSensorQuboMatrix`: exact quadratic Ising and QUBO matrices for
  `n = 3`.
- `Papers.arxiv_2407_14747.paperEq17Formula`: the literal printed right-hand side of
  Equation (17) (`paper.md:155–156`).
- `Papers.arxiv_2407_14747.toyModelA` and `Papers.arxiv_2407_14747.toyModelB`: the `3 × 3`
  covariance matrices of Equations (18) and (19).

## Main results

- `Papers.arxiv_2407_14747.fin3_sixth_order_eq_one` and
  `Papers.arxiv_2407_14747.paperEq16_fourth_order`: 6th-order and 4th-order term reductions for
  `n = 3` (Section 4, Equation (16)).
- `Papers.arxiv_2407_14747.isingObjective_fin3_eq_of_isSymm`: exact repaired Equation (17)
  quadratic formula for symmetric `3 × 3` covariance matrices, together with
  `Papers.arxiv_2407_14747.isingObjective_fin3_isQuadraticIsing` and
  `Papers.arxiv_2407_14747.neg_isingObjective_fin3_eq_qubo`.
- `Papers.arxiv_2407_14747.paperEq17_ne_isingObjective_on_toyModelA` and
  `Papers.arxiv_2407_14747.paperEq17_wrong_argmax_posDef`: counterexamples showing that the
  literal Equation (17) expression disagrees with Equation (15) in value on Toy Model A (`-7.60`
  vs. `-7.98`, explaining Tables 1–4) and can change the global maximizer on positive definite
  covariance matrices.
- `Papers.arxiv_2407_14747.toyModelA_posDef`,
  `Papers.arxiv_2407_14747.toyModelA_min_neg_isingObjective`,
  `Papers.arxiv_2407_14747.toyModelB_posDef`,
  `Papers.arxiv_2407_14747.toyModelB_min_neg_isingObjective`: exact optimality theorems for Toy
  Models A and B (both in `-f(s)` and in Gaussian mutual information `I(S, Sᶜ)`).
- `Papers.arxiv_2407_14747.exists_posDef_fin4_not_isQuadraticIsing`: proof of Section 5's
  observation that for `n = 4`, the objective is genuinely higher-order (HOBO) and cannot be
  represented by any quadratic Ising function without auxiliary variables.
-/

public section

namespace Papers.arxiv_2407_14747

open Matrix
open scoped BigOperators

section QuadraticAndQuboDefs

variable {ι R : Type*}

/-- A quadratic Ising objective `const + ∑ i, linear i * s i + ∑ i, ∑ j, coupling i j * s i * s j`.
-/
@[ext]
structure IsingQuadraticForm (ι R : Type*) where
  /-- Constant energy offset. -/
  const : R
  /-- Linear (local-field) coefficients. -/
  linear : ι → R
  /-- Pairwise quadratic coupling matrix. -/
  coupling : Matrix ι ι R

/-- Evaluation of a quadratic Ising form on a spin vector `s : ι → R`. -/
def IsingQuadraticForm.eval [Fintype ι] [Semiring R]
    (H : IsingQuadraticForm ι R) (s : ι → R) : R :=
  H.const + ∑ i : ι, H.linear i * s i + ∑ i : ι, ∑ j : ι, H.coupling i j * s i * s j

/-- Predicate stating that a function `f : (ι → R) → R` agrees with a quadratic Ising form on all
Ising spin vectors `s ∈ {+1, -1}^ι`. -/
def IsQuadraticIsing [Fintype ι] [Ring R] (f : (ι → R) → R) : Prop :=
  ∃ H : IsingQuadraticForm ι R, ∀ s : ι → R, IsIsingSpin s → f s = H.eval s

/-- Predicate stating that `q : ι → R` is a binary vector with entries in `{0, 1}`. -/
def IsBinaryVec [Zero R] [One R] (q : ι → R) : Prop :=
  ∀ i, q i = 0 ∨ q i = 1

/-- Standard transformation `s_i = 2 q_i - 1` mapping binary `{0, 1}` variables to Ising
`{-1, +1}` variables. -/
def spinOfBinary [Ring R] (q : ι → R) : ι → R :=
  fun i ↦ 2 * q i - 1

/-- `spinOfBinary q` is an Ising spin vector whenever `q` is a binary `{0, 1}` vector. -/
theorem IsBinaryVec.spinOfBinary_isIsingSpin [Ring R] {q : ι → R} (hq : IsBinaryVec q) :
    IsIsingSpin (spinOfBinary q) := by
  rw [isIsingSpin_iff]
  intro i
  rcases hq i with h | h
  · exact Or.inr (by simp [spinOfBinary, h])
  · exact Or.inl (by simp [spinOfBinary, h, ← one_add_one_eq_two])

/-- Every binary variable satisfies `q_i ^ 2 = q_i`. -/
theorem IsBinaryVec.sq_eq_self [Ring R] {q : ι → R} (hq : IsBinaryVec q) (i : ι) :
    q i ^ 2 = q i := by
  rcases hq i with h | h <;> simp [h]

/-- Quadratic Unconstrained Binary Optimization (QUBO) objective `offset + qᵀ Q q`. -/
def quboEval [Fintype ι] [CommSemiring R] (Q : Matrix ι ι R) (offset : R) (q : ι → R) : R :=
  offset + q ⬝ᵥ (Q *ᵥ q)

end QuadraticAndQuboDefs

section ThreeSensorReduction

variable {R : Type*}

/-- Enumeration of all 6 permutations in `Equiv.Perm (Fin 3)`. -/
private theorem finset_univ_perm_fin3 :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2,
       Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
  decide

/-- Expanding a sum over `Equiv.Perm (Fin 3)` into the 6 permutations. -/
private theorem sum_perm_fin3 [AddCommMonoid R] (g : Equiv.Perm (Fin 3) → R) :
    ∑ σ : Equiv.Perm (Fin 3), g σ =
      g 1 + g (Equiv.swap 0 1) + g (Equiv.swap 1 2) + g (Equiv.swap 0 2) +
        g (Equiv.swap 0 1 * Equiv.swap 1 2) + g (Equiv.swap 1 2 * Equiv.swap 0 1) := by
  rw [finset_univ_perm_fin3]
  have h1 : (1 : Equiv.Perm (Fin 3)) ∉
      ({Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} :
        Finset (Equiv.Perm (Fin 3))) := by decide
  have h2 : Equiv.swap (0 : Fin 3) 1 ∉
      ({Equiv.swap 1 2, Equiv.swap 0 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} :
        Finset (Equiv.Perm (Fin 3))) := by decide
  have h3 : Equiv.swap (1 : Fin 3) 2 ∉
      ({Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 1 2 * Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h4 : Equiv.swap (0 : Fin 3) 2 ∉
      ({Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} :
        Finset (Equiv.Perm (Fin 3))) := by decide
  have h5 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_pair h5]
  abel

/-- Section 4 (`paper.md:146`): for `n = 3` and any permutation `σ ∈ S_3`, the 6th-order Ising
spin term equals `1`. -/
theorem fin3_sixth_order_eq_one [CommRing R] {s : Fin 3 → R} (hs : IsIsingSpin s)
    (σ : Equiv.Perm (Fin 3)) :
    s 0 * s (σ 0) * (s 1 * s (σ 1)) * (s 2 * s (σ 2)) = 1 := by
  simpa [Fin.prod_univ_three, mul_assoc] using prod_spin_mul_perm_eq_one hs σ

/-- Equation (16) (`paper.md:149`): for `(i_1, i_2, i_3) = (2, 1, 3)` (0-based `Equiv.swap 0 1`),
the 4th-order Ising spin sum reduces to `1 + 2 s_1 s_2`. -/
theorem paperEq16_fourth_order [CommRing R] {s : Fin 3 → R} (hs : IsIsingSpin s) :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    s 0 * s (σ 0) * (s 1 * s (σ 1)) + s 1 * s (σ 1) * (s 2 * s (σ 2)) +
      s 2 * s (σ 2) * (s 0 * s (σ 0)) = 1 + 2 * (s 0 * s 1) := by
  have h0 : s 0 ^ 2 = 1 := hs.sq_eq_one 0
  have h1 : s 1 ^ 2 = 1 := hs.sq_eq_one 1
  have h2 : s 2 ^ 2 = 1 := hs.sq_eq_one 2
  have hσ0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have hσ1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have hσ2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  simp only [hσ0, hσ1, hσ2]
  linear_combination (s 1 ^ 2) * h0 + h1 + 2 * (s 0 * s 1) * h2

/-- Section 4 (`paper.md:146`): for EVERY permutation `σ ∈ S_3`, the 4th-order spin sum
`s_0 s_{σ 0} s_1 s_{σ 1} + s_1 s_{σ 1} s_2 s_{σ 2} + s_2 s_{σ 2} s_0 s_{σ 0}` reduces to a
quadratic Ising expression. -/
theorem fin3_fourth_order_isQuadraticIsing [CommRing R] (σ : Equiv.Perm (Fin 3)) :
    IsQuadraticIsing fun s : Fin 3 → R ↦
      s 0 * s (σ 0) * (s 1 * s (σ 1)) + s 1 * s (σ 1) * (s 2 * s (σ 2)) +
        s 2 * s (σ 2) * (s 0 * s (σ 0)) := by
  have hmem : σ ∈ ({1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} :
      Finset (Equiv.Perm (Fin 3))) := by
    rw [← finset_univ_perm_fin3]
    exact Finset.mem_univ σ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨3, 0, 0⟩, fun s hs ↦ ?_⟩
    have h0 := hs.sq_eq_one 0; have h1 := hs.sq_eq_one 1; have h2 := hs.sq_eq_one 2
    simp only [IsingQuadraticForm.eval, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, Equiv.Perm.one_apply, Matrix.zero_apply]
    linear_combination (s 1 ^ 2 + s 2 ^ 2) * h0 + (1 + s 2 ^ 2) * h1 + 2 * h2
  · refine ⟨⟨1, 0, Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 0⟩, fun s hs ↦ ?_⟩
    simpa [IsingQuadraticForm.eval, Fin.sum_univ_three, mul_assoc] using paperEq16_fourth_order hs
  · refine ⟨⟨1, 0, Matrix.of fun i j ↦ if i = 1 ∧ j = 2 then 2 else 0⟩, fun s hs ↦ ?_⟩
    have h0 := hs.sq_eq_one 0; have h1 := hs.sq_eq_one 1; have h2 := hs.sq_eq_one 2
    have a0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have a1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    have a2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
    simp only [a0, a1, a2, IsingQuadraticForm.eval, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, Fin.sum_univ_three, Matrix.of_apply]
    norm_num
    linear_combination 2 * (s 1 * s 2) * h0 + (s 2 ^ 2) * h1 + h2
  · refine ⟨⟨1, 0, Matrix.of fun i j ↦ if i = 2 ∧ j = 0 then 2 else 0⟩, fun s hs ↦ ?_⟩
    have h0 := hs.sq_eq_one 0; have h1 := hs.sq_eq_one 1; have h2 := hs.sq_eq_one 2
    have a0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
    have a1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    have a2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
    simp only [a0, a1, a2, IsingQuadraticForm.eval, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, Fin.sum_univ_three, Matrix.of_apply]
    norm_num
    linear_combination (s 2 ^ 2) * h0 + 2 * (s 2 * s 0) * h1 + h2
  · refine ⟨⟨0, 0, Matrix.of fun i j ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0⟩, fun s hs ↦ ?_⟩
    have h0 := hs.sq_eq_one 0; have h1 := hs.sq_eq_one 1; have h2 := hs.sq_eq_one 2
    have a0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 1 := by decide
    have a1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 := by decide
    have a2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 = 0 := by decide
    simp only [a0, a1, a2, IsingQuadraticForm.eval, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, Fin.sum_univ_three, Matrix.of_apply]
    norm_num
    linear_combination (s 1 * s 2) * h0 + (s 0 * s 2) * h1 + (s 0 * s 1) * h2
  · refine ⟨⟨0, 0, Matrix.of fun i j ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0⟩, fun s hs ↦ ?_⟩
    have h0 := hs.sq_eq_one 0; have h1 := hs.sq_eq_one 1; have h2 := hs.sq_eq_one 2
    have a0 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = 2 := by decide
    have a1 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = 0 := by decide
    have a2 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = 1 := by decide
    simp only [a0, a1, a2, IsingQuadraticForm.eval, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, Fin.sum_univ_three, Matrix.of_apply]
    norm_num
    linear_combination (s 1 * s 2) * h0 + (s 0 * s 2) * h1 + (s 0 * s 1) * h2

/-- Exact expansion of Equation (15) (`paper.md:142`) for an arbitrary `3 × 3` matrix `M` and
any Ising spin vector `s ∈ {+1, -1}^3`. -/
theorem isingObjective_fin3_eq_general [Field R] (h2 : (2 : R) ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) R) {s : Fin 3 → R} (hs : IsIsingSpin s) :
    isingObjective M s =
      M 0 0 * M 1 1 * M 2 2
        + (M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 2 1 * M 1 0) / 4 *
            (1 + s 0 * s 1 + s 1 * s 2 + s 2 * s 0)
        - (M 0 1 * M 1 0 * M 2 2 / 2) * (1 + s 0 * s 1)
        - (M 1 2 * M 2 1 * M 0 0 / 2) * (1 + s 1 * s 2)
        - (M 2 0 * M 0 2 * M 1 1 / 2) * (1 + s 2 * s 0) := by
  rw [isingObjective_eq_sum, sum_perm_fin3]
  have hs0 : s 0 = 1 ∨ s 0 = -1 := isIsingSpin_iff.mp hs 0
  have hs1 : s 1 = 1 ∨ s 1 = -1 := isIsingSpin_iff.mp hs 1
  have hs2 : s 2 = 1 ∨ s 2 = -1 := isIsingSpin_iff.mp hs 2
  have hsign1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 := by decide
  have hsign01 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
  have hsign12 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
  have hsign02 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
  have hsignc1 :
      Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 := by decide
  have hsignc2 :
      Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) = 1 := by decide
  have p01_0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have p01_1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have p01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have p12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have p12_1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have p12_2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have p02_0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have p02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have p02_2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  have pc1_0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 1 := by decide
  have pc1_1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 := by decide
  have pc1_2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 = 0 := by decide
  have pc2_0 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = 2 := by decide
  have pc2_1 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = 0 := by decide
  have pc2_2 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = 1 := by decide
  simp only [Fin.prod_univ_three, Fintype.card_fin, Equiv.Perm.one_apply,
    hsign1, hsign01, hsign12, hsign02, hsignc1, hsignc2,
    Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
    p01_0, p01_1, p01_2, p12_0, p12_1, p12_2, p02_0, p02_1, p02_2,
    pc1_0, pc1_1, pc1_2, pc2_0, pc2_1, pc2_2]
  have h4 : (4 : R) ≠ 0 := by
    have : (4 : R) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  rcases hs0 with h0 | h0 <;> rcases hs1 with h1 | h1 <;> rcases hs2 with h2' | h2' <;>
    simp only [h0, h1, h2'] <;> field_simp [h2, h4] <;> ring

/-- Exact repaired Equation (17) (`paper.md:155–156`) for any symmetric `3 × 3` covariance matrix
`M`: every transposition term carries `- (1/2) M_{ij}^2 M_{kk} (1 + s_i s_j)`. -/
theorem isingObjective_fin3_eq_of_isSymm [Field R] (h2 : (2 : R) ≠ 0)
    {M : Matrix (Fin 3) (Fin 3) R} (hM : M.IsSymm) {s : Fin 3 → R} (hs : IsIsingSpin s) :
    isingObjective M s =
      M 0 0 * M 1 1 * M 2 2
        + (M 0 1 * M 1 2 * M 2 0 / 2) * (1 + s 0 * s 1 + s 1 * s 2 + s 2 * s 0)
        - (M 0 1 ^ 2 * M 2 2 / 2) * (1 + s 0 * s 1)
        - (M 1 2 ^ 2 * M 0 0 / 2) * (1 + s 1 * s 2)
        - (M 2 0 ^ 2 * M 1 1 / 2) * (1 + s 2 * s 0) := by
  have h10 : M 1 0 = M 0 1 := congr_fun (congr_fun hM 0) 1
  have h21 : M 2 1 = M 1 2 := congr_fun (congr_fun hM 1) 2
  have h02 : M 0 2 = M 2 0 := congr_fun (congr_fun hM 2) 0
  rw [isingObjective_fin3_eq_general h2 M hs, h10, h21, h02]
  have h4 : (4 : R) ≠ 0 := by
    have : (4 : R) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  field_simp [h2, h4]
  ring

/-- Explicit quadratic Ising form representing `isingObjective M` on `{+1, -1}^3` with zero
linear terms (`h_i = 0`). -/
def threeSensorIsingForm [Field R] (M : Matrix (Fin 3) (Fin 3) R) :
    IsingQuadraticForm (Fin 3) R where
  const :=
    M 0 0 * M 1 1 * M 2 2
      + (M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 2 1 * M 1 0) / 4
      - M 0 1 * M 1 0 * M 2 2 / 2
      - M 1 2 * M 2 1 * M 0 0 / 2
      - M 2 0 * M 0 2 * M 1 1 / 2
  linear := 0
  coupling := Matrix.of fun i j ↦
    let c3 := (M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 2 1 * M 1 0) / 4
    if i = 0 ∧ j = 1 then c3 - M 0 1 * M 1 0 * M 2 2 / 2
    else if i = 1 ∧ j = 2 then c3 - M 1 2 * M 2 1 * M 0 0 / 2
    else if i = 2 ∧ j = 0 then c3 - M 2 0 * M 0 2 * M 1 1 / 2
    else 0

/-- Every `3 × 3` matrix `M` has its Ising objective represented exactly on `{+1, -1}^3` by
`threeSensorIsingForm M`. -/
theorem isingObjective_fin3_eq_threeSensorIsingForm [Field R] (h2 : (2 : R) ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) R) {s : Fin 3 → R} (hs : IsIsingSpin s) :
    isingObjective M s = (threeSensorIsingForm M).eval s := by
  rw [isingObjective_fin3_eq_general h2 M hs]
  simp only [threeSensorIsingForm, IsingQuadraticForm.eval, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.sum_univ_three, Matrix.of_apply]
  norm_num
  ring

/-- Section 4 (`paper.md:159`): for `n = 3`, `isingObjective M` is always a quadratic Ising
function on `{+1, -1}^3`. -/
theorem isingObjective_fin3_isQuadraticIsing [Field R] (h2 : (2 : R) ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) R) :
    IsQuadraticIsing (isingObjective M) :=
  ⟨threeSensorIsingForm M, fun _ hs ↦ isingObjective_fin3_eq_threeSensorIsingForm h2 M hs⟩

/-- Explicit QUBO matrix `Q` for minimizing `-f(s_1, s_2, s_3)` in binary variables
`q ∈ {0, 1}^3` via `s_i = 2 q_i - 1`. -/
def threeSensorQuboMatrix [Field R] (M : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  let c3 := (M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 2 1 * M 1 0) / 4
  let j01 := M 0 1 * M 1 0 * M 2 2 / 2 - c3
  let j12 := M 1 2 * M 2 1 * M 0 0 / 2 - c3
  let j20 := M 2 0 * M 0 2 * M 1 1 / 2 - c3
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -2 * (j01 + j20)
    else if i = 1 ∧ j = 1 then -2 * (j01 + j12)
    else if i = 2 ∧ j = 2 then -2 * (j12 + j20)
    else if i = 0 ∧ j = 1 then 4 * j01
    else if i = 1 ∧ j = 2 then 4 * j12
    else if i = 2 ∧ j = 0 then 4 * j20
    else 0

/-- Constant offset accompanying `threeSensorQuboMatrix M`. -/
def threeSensorQuboOffset [Field R] (M : Matrix (Fin 3) (Fin 3) R) : R :=
  let c3 := (M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 2 1 * M 1 0) / 4
  let j01 := M 0 1 * M 1 0 * M 2 2 / 2 - c3
  let j12 := M 1 2 * M 2 1 * M 0 0 / 2 - c3
  let j20 := M 2 0 * M 0 2 * M 1 1 / 2 - c3
  j01 + j12 + j20 -
    (M 0 0 * M 1 1 * M 2 2 + c3 - M 0 1 * M 1 0 * M 2 2 / 2 -
      M 1 2 * M 2 1 * M 0 0 / 2 - M 2 0 * M 0 2 * M 1 1 / 2)

/-- Section 4 (`paper.md:159–161`): under `s_i = 2 q_i - 1`, the Ising minimization objective
`-f(s_1, s_2, s_3)` equals the explicit QUBO form `offset + qᵀ Q q` on every binary vector
`q ∈ {0, 1}^3`. -/
theorem neg_isingObjective_fin3_eq_qubo [Field R] (h2 : (2 : R) ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) R) {q : Fin 3 → R} (hq : IsBinaryVec q) :
    -isingObjective M (spinOfBinary q) =
      quboEval (threeSensorQuboMatrix M) (threeSensorQuboOffset M) q := by
  rw [isingObjective_fin3_eq_general h2 M hq.spinOfBinary_isIsingSpin]
  have h4 : (4 : R) ≠ 0 := by
    have : (4 : R) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  simp only [quboEval, threeSensorQuboMatrix, threeSensorQuboOffset, spinOfBinary,
    dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply]
  rcases hq 0 with h0 | h0 <;> rcases hq 1 with h1 | h1 <;> rcases hq 2 with h2' | h2' <;>
    simp only [h0, h1, h2'] <;> norm_num <;> field_simp [h2, h4] <;> ring

end ThreeSensorReduction

section ToyModelsAndEq17

/-- The literal printed right-hand side of Equation (17) (`paper.md:155–156`), which omits the
factor `1/2` and squares on `Σ_{12}`, `Σ_{23}`, `Σ_{31}` in the three transposition terms. -/
noncomputable def paperEq17Formula (M : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → ℝ) : ℝ :=
  M 0 0 * M 1 1 * M 2 2
    + (M 0 1 * M 1 2 * M 2 0 / 2) * (1 + s 0 * s 1 + s 1 * s 2 + s 2 * s 0)
    - M 0 1 * M 2 2 * (1 + s 0 * s 1)
    - M 1 2 * M 0 0 * (1 + s 1 * s 2)
    - M 2 0 * M 1 1 * (1 + s 2 * s 0)

/-- Covariance matrix of Toy Model A (Equation (18), `paper.md:167–171`):
strong correlation between `S_1` and `S_3` (`1`), weak correlation with `S_2` (`0.1`). -/
noncomputable def toyModelA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
    else (1 : ℝ) / 10

/-- Covariance matrix of Toy Model B (Equation (19), `paper.md:213–217`):
correlations ordered `Σ_{13} = 1 > Σ_{12} = 0.5 > Σ_{23} = 0.1`. -/
noncomputable def toyModelB : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 : ℝ) / 2
    else (1 : ℝ) / 10

/-- Toy Model A's covariance matrix is symmetric. -/
theorem toyModelA_isSymm : toyModelA.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toyModelA]

/-- Toy Model B's covariance matrix is symmetric. -/
theorem toyModelB_isSymm : toyModelB.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toyModelB]

/-- Toy Model A's covariance matrix is strictly positive definite. -/
theorem toyModelA_posDef : toyModelA.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             exact toyModelA_isSymm, fun x hx ↦ ?_⟩
  have hquad : (star x) ⬝ᵥ (toyModelA *ᵥ x) =
      (x 0 + x 2) ^ 2 + (x 0 + x 1 / 10) ^ 2 + (x 2 + x 1 / 10) ^ 2 + (99 / 50 : ℝ) * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_three, toyModelA,
      Matrix.of_apply]
    norm_num
    ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have hx1 : x 1 = 0 := by
    nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 0 + x 1 / 10),
      sq_nonneg (x 2 + x 1 / 10), sq_nonneg (x 1)]
  have hx0 : x 0 = 0 := by
    nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 0 + x 1 / 10),
      sq_nonneg (x 2 + x 1 / 10)]
  have hx2 : x 2 = 0 := by
    nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 0 + x 1 / 10),
      sq_nonneg (x 2 + x 1 / 10)]
  apply hx
  ext i
  fin_cases i <;> assumption

/-- Toy Model B's covariance matrix is strictly positive definite. -/
theorem toyModelB_posDef : toyModelB.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             exact toyModelB_isSymm, fun x hx ↦ ?_⟩
  have hquad : (star x) ⬝ᵥ (toyModelB *ᵥ x) =
      (x 0 + x 2) ^ 2 + (x 0 + x 1 / 2) ^ 2 + (x 2 + x 1 / 10) ^ 2 + (87 / 50 : ℝ) * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_three, toyModelB,
      Matrix.of_apply]
    norm_num
    ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have hx1 : x 1 = 0 := by
    nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 0 + x 1 / 2),
      sq_nonneg (x 2 + x 1 / 10), sq_nonneg (x 1)]
  have hx0 : x 0 = 0 := by
    nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 0 + x 1 / 2),
      sq_nonneg (x 2 + x 1 / 10)]
  have hx2 : x 2 = 0 := by
    nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 0 + x 1 / 2),
      sq_nonneg (x 2 + x 1 / 10)]
  apply hx
  ext i
  fin_cases i <;> assumption

/-- Helper: exhaustive case characterization of any `Fin 3` Ising spin vector. -/
private theorem fin3_isIsingSpin_cases {s : Fin 3 → ℝ} (hs : IsIsingSpin s) :
    s = ![1, 1, 1] ∨ s = ![-1, -1, -1] ∨ s = ![1, 1, -1] ∨ s = ![-1, -1, 1] ∨
      s = ![-1, 1, 1] ∨ s = ![1, -1, -1] ∨ s = ![1, -1, 1] ∨ s = ![-1, 1, -1] := by
  rcases isIsingSpin_iff.mp hs 0 with h0 | h0 <;>
    rcases isIsingSpin_iff.mp hs 1 with h1 | h1 <;>
    rcases isIsingSpin_iff.mp hs 2 with h2 | h2
  · left; ext i; fin_cases i <;> assumption
  · right; right; left; ext i; fin_cases i <;> assumption
  · right; right; right; right; right; right; left; ext i; fin_cases i <;> assumption
  · right; right; right; right; right; left; ext i; fin_cases i <;> assumption
  · right; right; right; right; left; ext i; fin_cases i <;> assumption
  · right; right; right; right; right; right; right; ext i; fin_cases i <;> assumption
  · right; right; right; left; ext i; fin_cases i <;> assumption
  · right; left; ext i; fin_cases i <;> assumption

/-- Helper: concrete `Fin 3` spin vector satisfies `IsIsingSpin`. -/
private theorem isIsingSpin_vec3 {a b c : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) : IsIsingSpin (![a, b, c] : Fin 3 → ℝ) := by
  rw [isIsingSpin_iff]
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

/-- Helper: evaluate `isingObjective toyModelA` on any `Fin 3` spin vector without unfolding
`toyModelA` on the left-hand side. -/
private theorem isingObjective_toyModelA_eval {s : Fin 3 → ℝ} (hs : IsIsingSpin s) :
    isingObjective toyModelA s =
      8 + (1 / 200 : ℝ) * (1 + s 0 * s 1 + s 1 * s 2 + s 2 * s 0) -
        (1 / 100 : ℝ) * (1 + s 0 * s 1) - (1 / 100 : ℝ) * (1 + s 1 * s 2) -
        (1 + s 2 * s 0) := by
  rw [isingObjective_fin3_eq_of_isSymm (by norm_num) toyModelA_isSymm hs]
  have h00 : toyModelA 0 0 = 2 := by simp [toyModelA]
  have h11 : toyModelA 1 1 = 2 := by simp [toyModelA]
  have h22 : toyModelA 2 2 = 2 := by simp [toyModelA]
  have h01 : toyModelA 0 1 = 1 / 10 := by simp [toyModelA]
  have h12 : toyModelA 1 2 = 1 / 10 := by simp [toyModelA]
  have h20 : toyModelA 2 0 = 1 := by simp [toyModelA]
  rw [h00, h11, h22, h01, h12, h20]
  ring

/-- Helper: evaluate `isingObjective toyModelB` on any `Fin 3` spin vector without unfolding
`toyModelB` on the left-hand side. -/
private theorem isingObjective_toyModelB_eval {s : Fin 3 → ℝ} (hs : IsIsingSpin s) :
    isingObjective toyModelB s =
      8 + (1 / 40 : ℝ) * (1 + s 0 * s 1 + s 1 * s 2 + s 2 * s 0) -
        (1 / 4 : ℝ) * (1 + s 0 * s 1) - (1 / 100 : ℝ) * (1 + s 1 * s 2) -
        (1 + s 2 * s 0) := by
  rw [isingObjective_fin3_eq_of_isSymm (by norm_num) toyModelB_isSymm hs]
  have h00 : toyModelB 0 0 = 2 := by simp [toyModelB]
  have h11 : toyModelB 1 1 = 2 := by simp [toyModelB]
  have h22 : toyModelB 2 2 = 2 := by simp [toyModelB]
  have h01 : toyModelB 0 1 = 1 / 2 := by simp [toyModelB]
  have h12 : toyModelB 1 2 = 1 / 10 := by simp [toyModelB]
  have h20 : toyModelB 2 0 = 1 := by simp [toyModelB]
  rw [h00, h11, h22, h01, h12, h20]
  ring

/-- Exact evaluation of `-f(s)` on Toy Model A for all four equivalence classes of spin vectors.
-/
theorem toyModelA_neg_isingObjective_values :
    -isingObjective toyModelA ![1, 1, -1] = -(399 / 50 : ℝ) ∧
      -isingObjective toyModelA ![-1, 1, 1] = -(399 / 50 : ℝ) ∧
      -isingObjective toyModelA ![1, -1, 1] = -(6 : ℝ) ∧
      -isingObjective toyModelA ![1, 1, 1] = -(299 / 50 : ℝ) := by
  rw [isingObjective_toyModelA_eval (isIsingSpin_vec3 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)),
    isingObjective_toyModelA_eval (isIsingSpin_vec3 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)),
    isingObjective_toyModelA_eval (isIsingSpin_vec3 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)),
    isingObjective_toyModelA_eval (isIsingSpin_vec3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl))]
  norm_num

/-- Section 4.1 (`paper.md:173, 207`): on Toy Model A, the exact minimum of `-f(s_1, s_2, s_3)`
over all Ising spin vectors is `-7.98` (`-399/50`), achieved precisely at the four spin vectors
`[1, 1, -1]`, `[-1, 1, 1]`, `[-1, -1, 1]`, and `[1, -1, -1]`. -/
theorem toyModelA_min_neg_isingObjective {s : Fin 3 → ℝ} (hs : IsIsingSpin s) :
    -(399 / 50 : ℝ) ≤ -isingObjective toyModelA s ∧
      (-isingObjective toyModelA s = -(399 / 50 : ℝ) ↔
        s = ![1, 1, -1] ∨ s = ![-1, 1, 1] ∨ s = ![-1, -1, 1] ∨ s = ![1, -1, -1]) := by
  rw [isingObjective_toyModelA_eval hs]
  rcases fin3_isIsingSpin_cases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, ⟨by norm_num, ?_⟩⟩
    rintro (h | h | h | h)
    · have := congr_fun h 2; norm_num at this
    · have := congr_fun h 0; norm_num at this
    · have := congr_fun h 0; norm_num at this
    · have := congr_fun h 1; norm_num at this
  · refine ⟨by norm_num, ⟨by norm_num, ?_⟩⟩
    rintro (h | h | h | h)
    · have := congr_fun h 0; norm_num at this
    · have := congr_fun h 1; norm_num at this
    · have := congr_fun h 2; norm_num at this
    · have := congr_fun h 0; norm_num at this
  · exact ⟨by norm_num, ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨fun _ ↦ Or.inr (Or.inr (Or.inl rfl)), fun _ ↦ by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨fun _ ↦ Or.inr (Or.inr (Or.inr rfl)), fun _ ↦ by norm_num⟩⟩
  · refine ⟨by norm_num, ⟨by norm_num, ?_⟩⟩
    rintro (h | h | h | h)
    · have := congr_fun h 1; norm_num at this
    · have := congr_fun h 0; norm_num at this
    · have := congr_fun h 0; norm_num at this
    · have := congr_fun h 2; norm_num at this
  · refine ⟨by norm_num, ⟨by norm_num, ?_⟩⟩
    rintro (h | h | h | h)
    · have := congr_fun h 0; norm_num at this
    · have := congr_fun h 2; norm_num at this
    · have := congr_fun h 1; norm_num at this
    · have := congr_fun h 0; norm_num at this

/-- Helper: compute `isingSpinOfSubset` on a concrete `Fin 3` subset via its API lemmas. -/
private theorem isingSpinOfSubset_fin3_eq (S : Finset (Fin 3)) (a b c : ℝ)
    (h0 : isingSpinOfSubset (R := ℝ) S 0 = a)
    (h1 : isingSpinOfSubset (R := ℝ) S 1 = b)
    (h2 : isingSpinOfSubset (R := ℝ) S 2 = c) :
    isingSpinOfSubset (R := ℝ) S = ![a, b, c] := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Section 4.1 (`paper.md:173`): on Toy Model A, Gaussian mutual information `I(S, Sᶜ)` is
maximized precisely when selecting `{S_1, S_2}`, `{S_2, S_3}`, or their complements `{S_3}`,
`{S_1}`. -/
theorem toyModelA_mutualInfo_optimal (μ : EuclideanSpace ℝ (Fin 3)) (S : Finset (Fin 3)) :
    gaussianMutualInfo μ toyModelA S ≤ gaussianMutualInfo μ toyModelA {0, 1} ∧
      (gaussianMutualInfo μ toyModelA S = gaussianMutualInfo μ toyModelA {0, 1} ↔
        S = {0, 1} ∨ S = {1, 2} ∨ S = {2} ∨ S = {0}) := by
  have hs01 : isingSpinOfSubset (R := ℝ) ({0, 1} : Finset (Fin 3)) = ![1, 1, -1] :=
    isingSpinOfSubset_fin3_eq _ 1 1 (-1)
      (isingSpinOfSubset_of_mem (by decide)) (isingSpinOfSubset_of_mem (by decide))
      (isingSpinOfSubset_of_not_mem (by decide))
  have hs12 : isingSpinOfSubset (R := ℝ) ({1, 2} : Finset (Fin 3)) = ![-1, 1, 1] :=
    isingSpinOfSubset_fin3_eq _ (-1) 1 1
      (isingSpinOfSubset_of_not_mem (by decide)) (isingSpinOfSubset_of_mem (by decide))
      (isingSpinOfSubset_of_mem (by decide))
  have hs2 : isingSpinOfSubset (R := ℝ) ({2} : Finset (Fin 3)) = ![-1, -1, 1] :=
    isingSpinOfSubset_fin3_eq _ (-1) (-1) 1
      (isingSpinOfSubset_of_not_mem (by decide)) (isingSpinOfSubset_of_not_mem (by decide))
      (isingSpinOfSubset_of_mem (by decide))
  have hs0 : isingSpinOfSubset (R := ℝ) ({0} : Finset (Fin 3)) = ![1, -1, -1] :=
    isingSpinOfSubset_fin3_eq _ 1 (-1) (-1)
      (isingSpinOfSubset_of_mem (by decide)) (isingSpinOfSubset_of_not_mem (by decide))
      (isingSpinOfSubset_of_not_mem (by decide))
  have hopt_val : objectiveFun toyModelA {0, 1} = 399 / 50 := by
    rw [objectiveFun_eq_isingObjective (by norm_num), hs01]
    linarith [toyModelA_neg_isingObjective_values.1]
  have hS := toyModelA_min_neg_isingObjective (isingSpinOfSubset_isIsingSpin (R := ℝ) S)
  rw [← objectiveFun_eq_isingObjective (by norm_num)] at hS
  have hle : objectiveFun toyModelA S ≤ objectiveFun toyModelA {0, 1} := by linarith [hS.1]
  constructor
  · exact (gaussianMutualInfo_le_iff_objectiveFun_le μ toyModelA_posDef S {0, 1}).mpr hle
  · have heq_iff : gaussianMutualInfo μ toyModelA S = gaussianMutualInfo μ toyModelA {0, 1} ↔
        objectiveFun toyModelA S = objectiveFun toyModelA {0, 1} := by
      constructor
      · intro h
        exact le_antisymm hle
          ((gaussianMutualInfo_le_iff_objectiveFun_le μ toyModelA_posDef {0, 1} S).mp h.ge)
      · intro h
        rw [gaussianMutualInfo_eq μ toyModelA_posDef S,
          gaussianMutualInfo_eq μ toyModelA_posDef {0, 1}, h]
    rw [heq_iff, hopt_val]
    have hneg_iff : objectiveFun toyModelA S = 399 / 50 ↔
        -objectiveFun toyModelA S = -(399 / 50 : ℝ) := by
      constructor <;> intro h <;> linarith
    rw [hneg_iff, hS.2, ← hs01, ← hs12, ← hs2, ← hs0]
    have hinj : ∀ A B : Finset (Fin 3),
        isingSpinOfSubset (R := ℝ) A = isingSpinOfSubset (R := ℝ) B ↔ A = B := by
      intro A B
      constructor
      · intro h
        have h' := congr_arg subsetOfIsingSpin h
        simpa [subsetOfIsingSpin_isingSpinOfSubset (by norm_num : (2 : ℝ) ≠ 0)] using h'
      · exact congr_arg _
    simp only [hinj]

/-- Exact evaluation of `-f(s)` on Toy Model B for all four equivalence classes of spin vectors.
-/
theorem toyModelB_neg_isingObjective_values :
    -isingObjective toyModelB ![-1, 1, 1] = -(399 / 50 : ℝ) ∧
      -isingObjective toyModelB ![1, 1, -1] = -(15 / 2 : ℝ) ∧
      -isingObjective toyModelB ![1, -1, 1] = -(6 : ℝ) ∧
      -isingObjective toyModelB ![1, 1, 1] = -(279 / 50 : ℝ) := by
  rw [isingObjective_toyModelB_eval (isIsingSpin_vec3 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)),
    isingObjective_toyModelB_eval (isIsingSpin_vec3 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)),
    isingObjective_toyModelB_eval (isIsingSpin_vec3 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)),
    isingObjective_toyModelB_eval (isIsingSpin_vec3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl))]
  norm_num

/-- Section 4.2 (`paper.md:219`): on Toy Model B, the exact minimum of `-f(s_1, s_2, s_3)` over
all Ising spin vectors is `-7.98` (`-399/50`), achieved precisely at the two complementary spin
vectors `[-1, 1, 1]` and `[1, -1, -1]`. -/
theorem toyModelB_min_neg_isingObjective {s : Fin 3 → ℝ} (hs : IsIsingSpin s) :
    -(399 / 50 : ℝ) ≤ -isingObjective toyModelB s ∧
      (-isingObjective toyModelB s = -(399 / 50 : ℝ) ↔
        s = ![-1, 1, 1] ∨ s = ![1, -1, -1]) := by
  rw [isingObjective_toyModelB_eval hs]
  rcases fin3_isIsingSpin_cases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, ⟨by norm_num, ?_⟩⟩
    rintro (h | h)
    · have := congr_fun h 0; norm_num at this
    · have := congr_fun h 1; norm_num at this
  · refine ⟨by norm_num, ⟨by norm_num, ?_⟩⟩
    rintro (h | h)
    · have := congr_fun h 1; norm_num at this
    · have := congr_fun h 0; norm_num at this
  · refine ⟨by norm_num, ⟨by norm_num, ?_⟩⟩
    rintro (h | h)
    · have := congr_fun h 0; norm_num at this
    · have := congr_fun h 1; norm_num at this
  · refine ⟨by norm_num, ⟨by norm_num, ?_⟩⟩
    rintro (h | h)
    · have := congr_fun h 1; norm_num at this
    · have := congr_fun h 0; norm_num at this
  · exact ⟨by norm_num, ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨fun _ ↦ Or.inr rfl, fun _ ↦ by norm_num⟩⟩
  · refine ⟨by norm_num, ⟨by norm_num, ?_⟩⟩
    rintro (h | h)
    · have := congr_fun h 0; norm_num at this
    · have := congr_fun h 2; norm_num at this
  · refine ⟨by norm_num, ⟨by norm_num, ?_⟩⟩
    rintro (h | h)
    · have := congr_fun h 2; norm_num at this
    · have := congr_fun h 0; norm_num at this

/-- Section 4.2 (`paper.md:219`): on Toy Model B, Gaussian mutual information `I(S, Sᶜ)` is
uniquely maximized (up to complement) by `{S_2, S_3}` and `{S_1}`. -/
theorem toyModelB_mutualInfo_optimal (μ : EuclideanSpace ℝ (Fin 3)) (S : Finset (Fin 3)) :
    gaussianMutualInfo μ toyModelB S ≤ gaussianMutualInfo μ toyModelB {1, 2} ∧
      (gaussianMutualInfo μ toyModelB S = gaussianMutualInfo μ toyModelB {1, 2} ↔
        S = {1, 2} ∨ S = {0}) := by
  have hs12 : isingSpinOfSubset (R := ℝ) ({1, 2} : Finset (Fin 3)) = ![-1, 1, 1] :=
    isingSpinOfSubset_fin3_eq _ (-1) 1 1
      (isingSpinOfSubset_of_not_mem (by decide)) (isingSpinOfSubset_of_mem (by decide))
      (isingSpinOfSubset_of_mem (by decide))
  have hs0 : isingSpinOfSubset (R := ℝ) ({0} : Finset (Fin 3)) = ![1, -1, -1] :=
    isingSpinOfSubset_fin3_eq _ 1 (-1) (-1)
      (isingSpinOfSubset_of_mem (by decide)) (isingSpinOfSubset_of_not_mem (by decide))
      (isingSpinOfSubset_of_not_mem (by decide))
  have hopt_val : objectiveFun toyModelB {1, 2} = 399 / 50 := by
    rw [objectiveFun_eq_isingObjective (by norm_num), hs12]
    linarith [toyModelB_neg_isingObjective_values.1]
  have hS := toyModelB_min_neg_isingObjective (isingSpinOfSubset_isIsingSpin (R := ℝ) S)
  rw [← objectiveFun_eq_isingObjective (by norm_num)] at hS
  have hle : objectiveFun toyModelB S ≤ objectiveFun toyModelB {1, 2} := by linarith [hS.1]
  constructor
  · exact (gaussianMutualInfo_le_iff_objectiveFun_le μ toyModelB_posDef S {1, 2}).mpr hle
  · have heq_iff : gaussianMutualInfo μ toyModelB S = gaussianMutualInfo μ toyModelB {1, 2} ↔
        objectiveFun toyModelB S = objectiveFun toyModelB {1, 2} := by
      constructor
      · intro h
        exact le_antisymm hle
          ((gaussianMutualInfo_le_iff_objectiveFun_le μ toyModelB_posDef {1, 2} S).mp h.ge)
      · intro h
        rw [gaussianMutualInfo_eq μ toyModelB_posDef S,
          gaussianMutualInfo_eq μ toyModelB_posDef {1, 2}, h]
    rw [heq_iff, hopt_val]
    have hneg_iff : objectiveFun toyModelB S = 399 / 50 ↔
        -objectiveFun toyModelB S = -(399 / 50 : ℝ) := by
      constructor <;> intro h <;> linarith
    rw [hneg_iff, hS.2, ← hs12, ← hs0]
    have hinj : ∀ A B : Finset (Fin 3),
        isingSpinOfSubset (R := ℝ) A = isingSpinOfSubset (R := ℝ) B ↔ A = B := by
      intro A B
      constructor
      · intro h
        have h' := congr_arg subsetOfIsingSpin h
        simpa [subsetOfIsingSpin_isingSpinOfSubset (by norm_num : (2 : ℝ) ≠ 0)] using h'
      · exact congr_arg _
    simp only [hinj]

/-- Verification of Tables 1 & 2 (`paper.md:186–203`): the literal printed Equation (17)
expression evaluates to `-7.60` (`-38/5`) on all four optimal spin vectors of Toy Model A,
accounting for the discrepancy with the theoretical `-7.98` reported at `paper.md:173`. -/
theorem toyModelA_paperEq17_table1_2 :
    -paperEq17Formula toyModelA ![1, 1, -1] = -(38 / 5 : ℝ) ∧
      -paperEq17Formula toyModelA ![-1, 1, 1] = -(38 / 5 : ℝ) ∧
      -paperEq17Formula toyModelA ![-1, -1, 1] = -(38 / 5 : ℝ) ∧
      -paperEq17Formula toyModelA ![1, -1, -1] = -(38 / 5 : ℝ) := by
  simp only [paperEq17Formula, toyModelA, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Verification of Tables 3 & 4 (`paper.md:232–247`): the literal printed Equation (17)
expression evaluates to `-7.60`, `-6.0`, and `-4.0` on the configurations reported for Toy Model
B, accounting for the discrepancy with the true values `-7.98`, `-7.50`, and `-6.0`. -/
theorem toyModelB_paperEq17_table3_4 :
    -paperEq17Formula toyModelB ![-1, 1, 1] = -(38 / 5 : ℝ) ∧
      -paperEq17Formula toyModelB ![1, -1, -1] = -(38 / 5 : ℝ) ∧
      -paperEq17Formula toyModelB ![1, 1, -1] = -(6 : ℝ) ∧
      -paperEq17Formula toyModelB ![-1, 1, -1] = -(4 : ℝ) := by
  simp only [paperEq17Formula, toyModelB, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Counterexample showing that the literal printed Equation (17) formula (`paper.md:155–156`)
disagrees with Equation (15) on Toy Model A (`toyModelA.PosDef`) at `s = ![1, 1, -1]`. -/
theorem paperEq17_ne_isingObjective_on_toyModelA :
    toyModelA.PosDef ∧
      IsIsingSpin (![1, 1, -1] : Fin 3 → ℝ) ∧
      paperEq17Formula toyModelA ![1, 1, -1] ≠ isingObjective toyModelA ![1, 1, -1] := by
  refine ⟨toyModelA_posDef, isIsingSpin_vec3 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl), ?_⟩
  have h1 := toyModelA_paperEq17_table1_2.1
  have h2 := toyModelA_neg_isingObjective_values.1
  linarith

/-- Strong counterexample to literal Equation (17) (`paper.md:155–156`): there exists a strictly
positive definite `3 × 3` covariance matrix with strictly positive entries on which minimizing
`-paperEq17Formula` selects a strictly suboptimal sensor partition compared to the true mutual
information objective `-isingObjective`. -/
theorem paperEq17_wrong_argmax_posDef :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℝ) (s₁ s₂ : Fin 3 → ℝ),
      M.PosDef ∧
      (∀ i j, 0 < M i j) ∧
      IsIsingSpin s₁ ∧ IsIsingSpin s₂ ∧
      isingObjective M s₂ < isingObjective M s₁ ∧
      paperEq17Formula M s₁ < paperEq17Formula M s₂ := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1
      else if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 4
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 5
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 / 2
      else 3 / 5
  have hsym : M.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hpd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
               exact hsym, fun x hx ↦ ?_⟩
    have hquad : (star x) ⬝ᵥ (M *ᵥ x) =
        (x 0 + x 1 / 5 + 3 * x 2 / 5) ^ 2 + (99 / 25 : ℝ) * (x 1 + (19 / 198 : ℝ) * x 2) ^ 2 +
          (7135 / 1980 : ℝ) * x 2 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_three, M, Matrix.of_apply]
      norm_num
      ring
    rw [hquad]
    by_contra hle
    push Not at hle
    have hx2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0 + x 1 / 5 + 3 * x 2 / 5),
        sq_nonneg (x 1 + (19 / 198 : ℝ) * x 2), sq_nonneg (x 2)]
    have hx1 : x 1 = 0 := by
      nlinarith [sq_nonneg (x 0 + x 1 / 5 + 3 * x 2 / 5),
        sq_nonneg (x 1 + (19 / 198 : ℝ) * x 2)]
    have hx0 : x 0 = 0 := by
      nlinarith [sq_nonneg (x 0 + x 1 / 5 + 3 * x 2 / 5)]
    apply hx
    ext i
    fin_cases i <;> assumption
  have hpos : ∀ i j, 0 < M i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hs1 : IsIsingSpin (![1, 1, -1] : Fin 3 → ℝ) :=
    isIsingSpin_vec3 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
  have hs2 : IsIsingSpin (![-1, 1, 1] : Fin 3 → ℝ) :=
    isIsingSpin_vec3 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
  refine ⟨M, ![1, 1, -1], ![-1, 1, 1], hpd, hpos, hs1, hs2, ?_, ?_⟩
  · rw [isingObjective_fin3_eq_of_isSymm (by norm_num) hsym hs1,
      isingObjective_fin3_eq_of_isSymm (by norm_num) hsym hs2]
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · simp only [paperEq17Formula, M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num

end ToyModelsAndEq17

section Section5HoboAndSymmetry

/-- Spin value `+1` for `true` and `-1` for `false`. -/
private def spinBool (b : Bool) : ℝ :=
  if b then 1 else -1

/-- The top Walsh–Fourier functional `∑_{b ∈ {±1}^4} (∏_i b_i) f(b)` on 4 spins. -/
private def walshTop4 (f : (Fin 4 → ℝ) → ℝ) : ℝ :=
  ∑ b : Fin 4 → Bool, (∏ i : Fin 4, spinBool (b i)) * f (fun i ↦ spinBool (b i))

/-- Flipping coordinate `k` of a Boolean vector negates `∏ i, spinBool (b i)`. -/
private theorem prod_spinBool_update_not (b : Fin 4 → Bool) (k : Fin 4) :
    (∏ i : Fin 4, spinBool (Function.update b k (!b k) i)) =
      -(∏ i : Fin 4, spinBool (b i)) := by
  have hneg : ∀ x : Bool, spinBool (!x) = -spinBool x := by
    intro x
    cases x <;> simp [spinBool]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ spinBool (b i)) (Finset.mem_univ k)]
  simp only [Function.update_self, hneg, neg_mul]
  congr 1
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

/-- Any function independent of at least one coordinate `k : Fin 4` has zero top Walsh–Fourier
coefficient. -/
private theorem walshTop4_eq_zero_of_indep (f : (Fin 4 → ℝ) → ℝ) (k : Fin 4)
    (hind : ∀ b : Fin 4 → Bool,
      f (fun i ↦ spinBool (Function.update b k (!b k) i)) = f (fun i ↦ spinBool (b i))) :
    walshTop4 f = 0 := by
  let flip : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
    { toFun := fun b ↦ Function.update b k (!b k)
      invFun := fun b ↦ Function.update b k (!b k)
      left_inv := fun b ↦ by
        ext i
        by_cases h : i = k
        · subst h; simp
        · simp [h]
      right_inv := fun b ↦ by
        ext i
        by_cases h : i = k
        · subst h; simp
        · simp [h] }
  have hneg : walshTop4 f = -walshTop4 f := by
    calc
      walshTop4 f
          = ∑ b : Fin 4 → Bool,
              (∏ i : Fin 4, spinBool (flip b i)) * f (fun i ↦ spinBool (flip b i)) :=
            (Equiv.sum_comp flip _).symm
      _ = ∑ b : Fin 4 → Bool,
            -((∏ i : Fin 4, spinBool (b i)) * f (fun i ↦ spinBool (b i))) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [flip, Equiv.coe_fn_mk, prod_spinBool_update_not, hind b, neg_mul]
      _ = -walshTop4 f := by
            rw [Finset.sum_neg_distrib, walshTop4]
  linarith

/-- Every quadratic Ising form on 4 spins has zero top Walsh–Fourier coefficient. -/
private theorem walshTop4_isingQuadraticForm_eq_zero (H : IsingQuadraticForm (Fin 4) ℝ) :
    walshTop4 H.eval = 0 := by
  have hsum : walshTop4 H.eval =
      H.const * walshTop4 (fun _ ↦ 1) +
        ∑ i : Fin 4, H.linear i * walshTop4 (fun s ↦ s i) +
        ∑ i : Fin 4, ∑ j : Fin 4, H.coupling i j * walshTop4 (fun s ↦ s i * s j) := by
    unfold walshTop4
    simp only [IsingQuadraticForm.eval, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun b _ ↦ by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsum]
  have hc : walshTop4 (fun _ ↦ 1) = 0 :=
    walshTop4_eq_zero_of_indep _ 0 (fun _ ↦ rfl)
  have hl : ∀ i : Fin 4, walshTop4 (fun s ↦ s i) = 0 := by
    intro i
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, k ≠ i := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    exact walshTop4_eq_zero_of_indep _ k fun b ↦ by simp [hk.symm]
  have hq : ∀ i j : Fin 4, walshTop4 (fun s ↦ s i * s j) = 0 := by
    intro i j
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> first
        | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
    exact walshTop4_eq_zero_of_indep _ k fun b ↦ by simp [hki.symm, hkj.symm]
  simp [hc, hl, hq]

/-- Concrete `4 × 4` block-diagonal positive definite covariance matrix witnessing the genuine
HOBO (4th-order, non-quadratic) behavior for `n = 4` sensors discussed in Section 5
(`paper.md:256`). -/
def fourSensorHoboMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1
    else 0

/-- `fourSensorHoboMatrix` is strictly positive definite. -/
theorem fourSensorHoboMatrix_posDef : fourSensorHoboMatrix.PosDef := by
  have hsym : fourSensorHoboMatrix.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fourSensorHoboMatrix]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             exact hsym, fun x hx ↦ ?_⟩
  have hquad : (star x) ⬝ᵥ (fourSensorHoboMatrix *ᵥ x) =
      (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 + (x 2 + x 3) ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_four,
      fourSensorHoboMatrix, Matrix.of_apply]
    norm_num
    ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have h0 : x 0 = 0 := by
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1),
      sq_nonneg (x 2 + x 3), sq_nonneg (x 2), sq_nonneg (x 3)]
  have h1 : x 1 = 0 := by
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1),
      sq_nonneg (x 2 + x 3), sq_nonneg (x 2), sq_nonneg (x 3)]
  have h2 : x 2 = 0 := by
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1),
      sq_nonneg (x 2 + x 3), sq_nonneg (x 2), sq_nonneg (x 3)]
  have h3 : x 3 = 0 := by
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1),
      sq_nonneg (x 2 + x 3), sq_nonneg (x 2), sq_nonneg (x 3)]
  apply hx
  ext i
  fin_cases i <;> assumption

/-- Closed-form quartic formula for `isingObjective fourSensorHoboMatrix` on any Ising spin
vector `s ∈ {+1, -1}^4`. -/
theorem isingObjective_fourSensorHoboMatrix_eq {s : Fin 4 → ℝ} (hs : IsIsingSpin s) :
    isingObjective fourSensorHoboMatrix s =
      (4 - (1 / 2 : ℝ) * (1 + s 0 * s 1)) * (4 - (1 / 2 : ℝ) * (1 + s 2 * s 3)) := by
  classical
  rw [isingObjective_eq_objectiveFun_of_isIsingSpin (by norm_num) fourSensorHoboMatrix hs,
    ← det_maskedMatrix_eq_objectiveFun]
  set S := subsetOfIsingSpin s
  have hS : isingSpinOfSubset (R := ℝ) S = s := isingSpinOfSubset_subsetOfIsingSpin hs
  let e22 : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun j ↦ ⟨j.1 + 2, by omega⟩)
      invFun := fun k ↦
        match k with
        | ⟨0, _⟩ => Sum.inl 0
        | ⟨1, _⟩ => Sum.inl 1
        | ⟨2, _⟩ => Sum.inr 0
        | ⟨3, _⟩ => Sum.inr 1
      left_inv := fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  have hM : maskedMatrix fourSensorHoboMatrix S =
      (Matrix.fromBlocks
        (Matrix.of fun i j : Fin 2 ↦
          if i = j then (2 : ℝ) else (1 / 2 : ℝ) * (s 0 * s 1 + 1))
        0 0
        (Matrix.of fun i j : Fin 2 ↦
          if i = j then (2 : ℝ) else (1 / 2 : ℝ) * (s 2 * s 3 + 1))).submatrix
        e22.symm e22.symm := by
    have hk : ∀ i j : Fin 4,
        maskingMatrix (R := ℝ) S i j = (1 / 2 : ℝ) * (s i * s j + 1) := by
      intro i j
      rw [maskingMatrix_eq_isingSpin (by norm_num) S i j, hS]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [maskedMatrix_apply, hk, fourSensorHoboMatrix, e22,
        hs.mul_self 0, hs.mul_self 1, hs.mul_self 2, hs.mul_self 3] <;>
      ring
  rw [hM, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  rcases isIsingSpin_iff.mp hs 0 with h0 | h0 <;>
    rcases isIsingSpin_iff.mp hs 1 with h1 | h1 <;>
    rcases isIsingSpin_iff.mp hs 2 with h2 | h2 <;>
    rcases isIsingSpin_iff.mp hs 3 with h3 | h3 <;>
    simp only [h0, h1, h2, h3] <;> norm_num

/-- Section 5 (`paper.md:256`): for `n = 4` sensors, the Ising objective is genuinely
higher-order (HOBO): on `fourSensorHoboMatrix` (strictly positive definite), no quadratic Ising
function agrees with `isingObjective fourSensorHoboMatrix` on `{+1, -1}^4`. -/
theorem exists_posDef_fin4_not_isQuadraticIsing :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ, M.PosDef ∧ ¬ IsQuadraticIsing (isingObjective M) := by
  refine ⟨fourSensorHoboMatrix, fourSensorHoboMatrix_posDef, ?_⟩
  rintro ⟨H, hH⟩
  have hwalsh_eq : walshTop4 (isingObjective fourSensorHoboMatrix) = walshTop4 H.eval := by
    unfold walshTop4
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hb : IsIsingSpin (fun i ↦ spinBool (b i)) :=
      isIsingSpin_iff.mpr fun i ↦ by cases b i <;> simp [spinBool]
    rw [hH _ hb]
  have hzero : walshTop4 (isingObjective fourSensorHoboMatrix) = 0 :=
    hwalsh_eq.trans (walshTop4_isingQuadraticForm_eq_zero H)
  have hfour : walshTop4 (isingObjective fourSensorHoboMatrix) = 4 := by
    have hterm : ∀ b : Fin 4 → Bool,
        isingObjective fourSensorHoboMatrix (fun i ↦ spinBool (b i)) =
          (4 - (1 / 2 : ℝ) * (1 + spinBool (b 0) * spinBool (b 1))) *
            (4 - (1 / 2 : ℝ) * (1 + spinBool (b 2) * spinBool (b 3))) := by
      intro b
      exact isingObjective_fourSensorHoboMatrix_eq
        (isIsingSpin_iff.mpr fun i ↦ by cases b i <;> simp [spinBool])
    unfold walshTop4
    simp_rw [hterm]
    have hsplit :
        (∑ b : Fin 4 → Bool,
          (∏ i : Fin 4, spinBool (b i)) *
            ((4 - (1 / 2 : ℝ) * (1 + spinBool (b 0) * spinBool (b 1))) *
              (4 - (1 / 2 : ℝ) * (1 + spinBool (b 2) * spinBool (b 3))))) =
        ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
          (spinBool b0 * spinBool b1 * spinBool b2 * spinBool b3) *
            ((4 - (1 / 2 : ℝ) * (1 + spinBool b0 * spinBool b1)) *
              (4 - (1 / 2 : ℝ) * (1 + spinBool b2 * spinBool b3))) := by
      let e : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool :=
        { toFun := fun b ↦ (b 0, b 1, b 2, b 3)
          invFun := fun p i ↦
            match i with
            | ⟨0, _⟩ => p.1
            | ⟨1, _⟩ => p.2.1
            | ⟨2, _⟩ => p.2.2.1
            | ⟨3, _⟩ => p.2.2.2
          left_inv := fun b ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
      rw [← Equiv.sum_comp e.symm]
      simp only [Fintype.sum_prod_type, Fin.prod_univ_four, e, Equiv.coe_fn_symm_mk, mul_assoc]
    rw [hsplit]
    simp only [Fintype.sum_bool, spinBool]
    norm_num
  linarith

/-- Section 5 (`paper.md:257`): for `n = 3` sensors, every nonempty proper subset `S` and its
complement `Sᶜ` cover cardinalities `{1, 2}` and achieve identical objective and mutual
information values. -/
theorem fin3_nontrivial_card_compl (μ : EuclideanSpace ℝ (Fin 3)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.PosDef) {S : Finset (Fin 3)} (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ((S.card = 1 ∧ Sᶜ.card = 2) ∨ (S.card = 2 ∧ Sᶜ.card = 1)) ∧
      objectiveFun M S = objectiveFun M Sᶜ ∧
      gaussianMutualInfo μ M S = gaussianMutualInfo μ M Sᶜ := by
  have hsum : S.card + Sᶜ.card = 3 := by simp
  have hpos : 0 < S.card := Finset.card_pos.mpr hne
  have hlt : S.card < 3 := by
    by_contra hge
    apply hproper
    have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    exact Finset.eq_univ_of_card S (by omega)
  refine ⟨by omega, (objectiveFun_compl M S).symm, (gaussianMutualInfo_compl μ hM S).symm⟩

/-- Joint non-vacuity witness on an intended-domain non-diagonal positive definite `3 × 3`
covariance matrix (Toy Model A) and nontrivial sensor partition `S = {0, 1}`, simultaneously
satisfying all standing hypotheses and yielding strictly positive mutual information. -/
theorem main_theorems_joint_nonvacuity :
    ∃ (μ : EuclideanSpace ℝ (Fin 3)) (M : Matrix (Fin 3) (Fin 3) ℝ) (S : Finset (Fin 3)),
      M.PosDef ∧
      S.Nonempty ∧ S ≠ Finset.univ ∧
      0 < gaussianMutualInfo μ M S ∧
      objectiveFun M S = isingObjective M (isingSpinOfSubset S) ∧
      (maskedMatrix M S).det = objectiveFun M S := by
  refine ⟨0, toyModelA, {0, 1}, toyModelA_posDef, by simp, by decide, ?_,
    objectiveFun_eq_isingObjective (by norm_num) toyModelA {0, 1},
    det_maskedMatrix_eq_objectiveFun toyModelA {0, 1}⟩
  have hdetA : toyModelA.det = 299 / 50 := by
    rw [← objectiveFun_univ, objectiveFun_eq_isingObjective (by norm_num)]
    have hspin : isingSpinOfSubset (R := ℝ) (Finset.univ : Finset (Fin 3)) = ![1, 1, 1] :=
      isingSpinOfSubset_fin3_eq _ 1 1 1
        (isingSpinOfSubset_of_mem (by decide)) (isingSpinOfSubset_of_mem (by decide))
        (isingSpinOfSubset_of_mem (by decide))
    rw [hspin]
    linarith [toyModelA_neg_isingObjective_values.2.2.2]
  have hobj : objectiveFun toyModelA {0, 1} = 399 / 50 := by
    rw [objectiveFun_eq_isingObjective (by norm_num)]
    have hspin : isingSpinOfSubset (R := ℝ) ({0, 1} : Finset (Fin 3)) = ![1, 1, -1] :=
      isingSpinOfSubset_fin3_eq _ 1 1 (-1)
        (isingSpinOfSubset_of_mem (by decide)) (isingSpinOfSubset_of_mem (by decide))
        (isingSpinOfSubset_of_not_mem (by decide))
    rw [hspin]
    linarith [toyModelA_neg_isingObjective_values.1]
  rw [gaussianMutualInfo_eq 0 toyModelA_posDef {0, 1}, hobj, hdetA]
  have hgt : (1 : ℝ) < (399 / 50 : ℝ) / (299 / 50 : ℝ) := by norm_num
  exact mul_pos (by positivity) (Real.log_pos hgt)

end Section5HoboAndSymmetry

end Papers.arxiv_2407_14747

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanling Deng, "Exact Eigenvalues and
   Eigenvectors for Some n-Dimensional Matrices", arXiv:2411.08239,
   https://arxiv.org/abs/2411.08239. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2411_08239.GhostFolding

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Complex.Sqrt

/-!
# Alternating Pentadiagonal and Banded Eigenvalue Problems (Sets 5 and 6)

This module formalizes Sections 3.2 (`Theorem 3.2` / `thm:set5`) and 3.3 (`Corollary 3.3` /
`thm:set6`) of Quanling Deng, *Exact Eigenvalues and Eigenvectors for Some n-Dimensional Matrices*
(`arXiv:2411.08239`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

We prove the parity-preserving ghost-reflection `mulVec` identities for `altBanded`
(`\eqref{eq:g4}`) and `altPentadiag` (`\eqref{eq:g3}`), establish exact complex and positive-real
eigenpairs, eigenbases, and eigenvalue exhaustiveness for Sets 5 and 6, and give non-symmetric
complex and real non-vacuity examples.
-/

public section

namespace Papers.arxiv_2411_08239

/-! ### 1. Ghost-Folding `mulVec` for `altBanded` and `altPentadiag` -/

section GhostSet5

/-- Ghost-extended Dirichlet sine mode `g_5 : ℤ → ℝ` with `g_5(-1) = g_5(n) = 0`,
`g_5(-2 - r) = -g_5(r)`, and `g_5(2n - r) = -g_5(r)`. -/
private noncomputable def ghostSet5 (n : ℕ) (j : Fin n) (r : ℤ) : ℝ :=
  Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((r : ℝ) + 1) / ((n : ℝ) + 1))

private lemma ghostSet5_nonneg (n : ℕ) (j : Fin n) {k : ℕ} (hk : k < n) :
    ghostSet5 n j (k : ℤ) = Matrix.discreteSineMode n j ⟨k, hk⟩ := by
  simp only [ghostSet5, Matrix.discreteSineMode_apply]; congr 1; push_cast; ring

private lemma ghostSet5_neg_reflect (n : ℕ) (j : Fin n) (r : ℤ) :
    ghostSet5 n j (-2 - r) = -ghostSet5 n j r := by
  simp only [ghostSet5]; rw [← Real.sin_neg]; congr 1; push_cast; ring

private lemma ghostSet5_at_neg_one (n : ℕ) (j : Fin n) : ghostSet5 n j (-1) = 0 := by
  simp [ghostSet5]

private lemma ghostSet5_at_n (n : ℕ) (j : Fin n) : ghostSet5 n j (n : ℤ) = 0 := by
  simp only [ghostSet5, Int.cast_natCast]; have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [show ((j.1 : ℝ) + 1) * Real.pi * ((n : ℝ) + 1) / ((n : ℝ) + 1) =
    ((j.1 + 1 : ℕ) : ℝ) * Real.pi by push_cast; field_simp, Real.sin_nat_mul_pi]

private lemma ghostSet5_right_reflect (n : ℕ) (j : Fin n) (r : ℤ) :
    ghostSet5 n j (2 * (n : ℤ) - r) = -ghostSet5 n j r := by
  simp only [ghostSet5]; have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [show ((j.1 : ℝ) + 1) * Real.pi * (((2 * (n : ℤ) - r : ℤ) : ℝ) + 1) / ((n : ℝ) + 1) =
      ((2 * (j.1 + 1) : ℕ) : ℝ) * Real.pi -
        ((j.1 : ℝ) + 1) * Real.pi * ((r : ℝ) + 1) / ((n : ℝ) + 1) by push_cast; field_simp; ring,
    Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi,
    show (-1 : ℝ) ^ (2 * (j.1 + 1)) = 1 by rw [pow_mul]; norm_num]
  ring

private lemma ghostSet5_shift_sum (n : ℕ) (j : Fin n) (r : ℤ) (l : ℕ) :
    ghostSet5 n j (r - l) + ghostSet5 n j (r + l) =
      2 * Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) *
        ghostSet5 n j r := by
  simp only [ghostSet5]
  rw [show ((j.1 : ℝ) + 1) * Real.pi * (((r - l : ℤ) : ℝ) + 1) / ((n : ℝ) + 1) =
        ((j.1 : ℝ) + 1) * Real.pi * ((r : ℝ) + 1) / ((n : ℝ) + 1) -
          (l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) by push_cast; ring,
    show ((j.1 : ℝ) + 1) * Real.pi * (((r + l : ℤ) : ℝ) + 1) / ((n : ℝ) + 1) =
        ((j.1 : ℝ) + 1) * Real.pi * ((r : ℝ) + 1) / ((n : ℝ) + 1) +
          (l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) by push_cast; ring,
    Real.sin_sub, Real.sin_add]
  ring

private lemma sum_fin_ite_eq_single {n : ℕ} (f : Fin n → ℂ) (k₀ : Fin n) (P : Fin n → Prop)
    [DecidablePred P] (hP : ∀ k : Fin n, P k ↔ k = k₀) :
    (∑ k : Fin n, if P k then f k else 0) = f k₀ := by
  have hpt : ∀ k : Fin n, (if P k then f k else 0) = if k = k₀ then f k₀ else 0 := fun k ↦ by
    by_cases hk : k = k₀
    · subst hk; simp [(hP k).mpr rfl]
    · simp [hk, mt (hP k).mp hk]
  simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_fin_ite_eq_zero {n : ℕ} (f : Fin n → ℂ) (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ k : Fin n, ¬P k) : (∑ k : Fin n, if P k then f k else 0) = 0 := by simp [hP]

/-- Core matrix-vector identity for `altBanded n m α αhat` acting on `modeSet5 n a b j`,
valid for all `m ≤ n`, arbitrary `α αhat : ℕ → ℂ`, `a b : ℂ`, and `j : Fin n`. -/
theorem altBanded_mulVec_modeSet5 {n m : ℕ} (hm : m ≤ n) (α αhat : ℕ → ℂ) (a b : ℂ)
    (j : Fin n) :
    let θ : ℝ := ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
    let evenCosSum : ℂ := α 0 + 2 * ∑ l ∈ Finset.Icc 1 m,
      (if l % 2 = 0 then α l else 0) * (Real.cos ((l : ℝ) * θ) : ℂ)
    let oddCosSum : (ℕ → ℂ) → ℂ := fun ξ ↦ 2 * ∑ l ∈ Finset.Icc 1 m,
      (if l % 2 = 1 then ξ l else 0) * (Real.cos ((l : ℝ) * θ) : ℂ)
    Matrix.mulVec (altBanded n m α αhat) (modeSet5 n a b j) =
      fun i ↦
        (if i.1 % 2 = 0 then a * evenCosSum + b * oddCosSum α
         else b * evenCosSum + a * oddCosSum αhat) * (Matrix.discreteSineMode n j i : ℂ) := by
  intro θ evenCosSum oddCosSum; ext i; dsimp only [Matrix.mulVec, dotProduct]
  let term : ℕ → Fin n → ℂ := fun l k ↦
    let c : ℂ := if i.1 % 2 = 0 ∨ l % 2 = 0 then α l else αhat l
    if l = 0 then (if i = k then c else 0)
    else (if i.1 + l = k.1 then c else 0) + (if k.1 + l = i.1 then c else 0) -
      (if i.1 + k.1 + 2 = l then c else 0) - (if 2 * n = i.1 + k.1 + l then c else 0)
  have hsum_swap : (∑ k : Fin n, altBanded n m α αhat i k * modeSet5 n a b j k) =
      ∑ l ∈ Finset.range (m + 1), ∑ k : Fin n, term l k * modeSet5 n a b j k := by
    have hentry : ∀ k : Fin n,
        altBanded n m α αhat i k = ∑ l ∈ Finset.range (m + 1), term l k := fun k ↦ by
      rw [altBanded_apply]
    simp_rw [hentry, Finset.sum_mul]; exact Finset.sum_comm
  rw [hsum_swap, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
  have hzero : (∑ k : Fin n, term 0 k * modeSet5 n a b j k) =
      (if i.1 % 2 = 0 then a else b) * α 0 * (Matrix.discreteSineMode n j i : ℂ) := by
    have hpt : ∀ k : Fin n, term 0 k * modeSet5 n a b j k = if k = i then
        (if i.1 % 2 = 0 then a else b) * α 0 * (Matrix.discreteSineMode n j i : ℂ) else 0 :=
      fun k ↦ by
        dsimp only [term]; simp only [Nat.zero_mod, or_true, ↓reduceIte, modeSet5_apply]
        by_cases hki : k = i
        · subst hki; simp; ring
        · simp [hki, Ne.symm hki]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hzero]
  change _ + ∑ l ∈ Finset.Icc 1 m, ∑ k : Fin n, term l k * modeSet5 n a b j k = _
  have hband : ∀ l ∈ Finset.Icc 1 m,
      (∑ k : Fin n, term l k * modeSet5 n a b j k) =
        2 * ((if i.1 % 2 = 0 ∨ l % 2 = 0 then α l else αhat l) *
          (if (i.1 + l) % 2 = 0 then a else b)) *
          (Real.cos ((l : ℝ) * θ) : ℂ) * (Matrix.discreteSineMode n j i : ℂ) := by
    intro l hl; have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hlm : l ≤ m := (Finset.mem_Icc.mp hl).2; have hl0 : l ≠ 0 := by omega
    let c : ℂ := if i.1 % 2 = 0 ∨ l % 2 = 0 then α l else αhat l
    let amp' : ℂ := if (i.1 + l) % 2 = 0 then a else b
    have hsplit : (∑ k : Fin n, term l k * modeSet5 n a b j k) = c * amp' *
        ((∑ k : Fin n, ((if k.1 + l = i.1 then (Matrix.discreteSineMode n j k : ℂ) else 0) -
          (if i.1 + k.1 + 2 = l then (Matrix.discreteSineMode n j k : ℂ) else 0))) +
        (∑ k : Fin n, ((if i.1 + l = k.1 then (Matrix.discreteSineMode n j k : ℂ) else 0) -
          (if 2 * n = i.1 + k.1 + l then (Matrix.discreteSineMode n j k : ℂ) else 0)))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [term]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl0), modeSet5_apply]
      by_cases hkpar : k.1 % 2 = (i.1 + l) % 2
      · rw [show (if k.1 % 2 = 0 then a else b) = amp' by simp [amp', hkpar]]
        change ((if i.1 + l = k.1 then c else 0) + (if k.1 + l = i.1 then c else 0) -
            (if i.1 + k.1 + 2 = l then c else 0) - (if 2 * n = i.1 + k.1 + l then c else 0)) *
            (amp' * (Matrix.discreteSineMode n j k : ℂ)) = _
        split_ifs <;> ring
      · simp [show i.1 + l ≠ k.1 by omega, show k.1 + l ≠ i.1 by omega,
          show i.1 + k.1 + 2 ≠ l by omega, show 2 * n ≠ i.1 + k.1 + l by omega]
    have hL : (∑ k : Fin n, ((if k.1 + l = i.1 then (Matrix.discreteSineMode n j k : ℂ) else 0) -
          (if i.1 + k.1 + 2 = l then (Matrix.discreteSineMode n j k : ℂ) else 0))) =
        (ghostSet5 n j ((i.1 : ℤ) - l) : ℂ) := by
      rw [Finset.sum_sub_distrib]
      by_cases hil : l ≤ i.1
      · have hlt : i.1 - l < n := by omega
        rw [sum_fin_ite_eq_single _ ⟨i.1 - l, hlt⟩ _ (fun k ↦ by rw [Fin.ext_iff]; dsimp; omega),
          sum_fin_ite_eq_zero _ _ (fun k ↦ by omega), sub_zero,
          show ((i.1 : ℤ) - l) = ((i.1 - l : ℕ) : ℤ) by omega, ghostSet5_nonneg n j hlt]
      · by_cases hneg1 : i.1 + 1 = l
        · rw [sum_fin_ite_eq_zero _ _ (fun k ↦ by omega),
            sum_fin_ite_eq_zero _ _ (fun k ↦ by omega),
            sub_zero, show (i.1 : ℤ) - l = -1 by omega, ghostSet5_at_neg_one, Complex.ofReal_zero]
        · have hlt : l - i.1 - 2 < n := by omega
          rw [sum_fin_ite_eq_zero _ _ (fun k ↦ by omega), sum_fin_ite_eq_single _
              ⟨l - i.1 - 2, hlt⟩ _ (fun k ↦ by rw [Fin.ext_iff]; dsimp; omega), zero_sub,
            show (i.1 : ℤ) - l = -2 - ((l - i.1 - 2 : ℕ) : ℤ) by omega,
            ghostSet5_neg_reflect, ghostSet5_nonneg n j hlt, Complex.ofReal_neg]
    have hR : (∑ k : Fin n, ((if i.1 + l = k.1 then (Matrix.discreteSineMode n j k : ℂ) else 0) -
          (if 2 * n = i.1 + k.1 + l then (Matrix.discreteSineMode n j k : ℂ) else 0))) =
        (ghostSet5 n j ((i.1 : ℤ) + l) : ℂ) := by
      have hi := i.isLt; rw [Finset.sum_sub_distrib]
      by_cases hil : i.1 + l < n
      · rw [sum_fin_ite_eq_single _ ⟨i.1 + l, hil⟩ _ (fun k ↦ by rw [Fin.ext_iff]; dsimp; omega),
          sum_fin_ite_eq_zero _ _ (fun k ↦ by have := k.isLt; omega), sub_zero,
          show ((i.1 : ℤ) + l) = ((i.1 + l : ℕ) : ℤ) by omega, ghostSet5_nonneg n j hil]
      · by_cases heqn : i.1 + l = n
        · rw [sum_fin_ite_eq_zero _ _ (fun k ↦ by have := k.isLt; omega),
            sum_fin_ite_eq_zero _ _ (fun k ↦ by have := k.isLt; omega), sub_zero,
            show (i.1 : ℤ) + l = (n : ℤ) by omega, ghostSet5_at_n, Complex.ofReal_zero]
        · have hlt : 2 * n - (i.1 + l) < n := by omega
          rw [sum_fin_ite_eq_zero _ _ (fun k ↦ by have := k.isLt; omega),
            sum_fin_ite_eq_single _ ⟨2 * n - (i.1 + l), hlt⟩ _ (fun k ↦ by
              have := k.isLt; rw [Fin.ext_iff]; dsimp; omega), zero_sub,
            show (i.1 : ℤ) + l = 2 * (n : ℤ) - ((2 * n - (i.1 + l) : ℕ) : ℤ) by omega,
            ghostSet5_right_reflect, ghostSet5_nonneg n j hlt, Complex.ofReal_neg]
    rw [hsplit, hL, hR]
    have hr := ghostSet5_shift_sum n j (i.1 : ℤ) l; rw [ghostSet5_nonneg n j i.isLt] at hr
    have hc := congrArg Complex.ofReal hr
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] at hc
    rw [hc]; change c * amp' * (2 * (Real.cos ((l : ℝ) * θ) : ℂ) *
      (Matrix.discreteSineMode n j i : ℂ)) = _; ring
  rw [Finset.sum_congr rfl hband]
  let a' : ℂ := if i.1 % 2 = 0 then a else b
  let b' : ℂ := if i.1 % 2 = 0 then b else a
  let ξ : ℕ → ℂ := if i.1 % 2 = 0 then α else αhat
  have hpt : ∀ l ∈ Finset.Icc 1 m,
      2 * ((if i.1 % 2 = 0 ∨ l % 2 = 0 then α l else αhat l) *
          (if (i.1 + l) % 2 = 0 then a else b)) *
        (Real.cos ((l : ℝ) * θ) : ℂ) * (Matrix.discreteSineMode n j i : ℂ) =
      ((a' * 2) * ((if l % 2 = 0 then α l else 0) * (Real.cos ((l : ℝ) * θ) : ℂ)) +
        (b' * 2) * ((if l % 2 = 1 then ξ l else 0) * (Real.cos ((l : ℝ) * θ) : ℂ))) *
        (Matrix.discreteSineMode n j i : ℂ) := fun l _ ↦ by
    rw [Nat.add_mod]; congr 1
    rcases Nat.mod_two_eq_zero_or_one i.1 with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;>
      simp only [a', b', ξ, hi, hl] <;> norm_num <;> ring
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  dsimp only [evenCosSum, oddCosSum]
  by_cases hev : i.1 % 2 = 0 <;> simp only [a', b', ξ, hev, ↓reduceIte] <;> ring

/-- Ghost-folding matrix-vector action of `altPentadiag n α` (`\eqref{eq:g3}`) on
`modeSet5 n a b j`, deduced directly from `altBanded_mulVec_modeSet5` at `m = 2`. -/
theorem altPentadiag_mulVec_modeSet5 {n : ℕ} (hn : 2 ≤ n) (α : ℕ → ℂ) (a b : ℂ) (j : Fin n) :
    let θ : ℝ := ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
    let diagSum : ℂ := α 0 + 2 * α 2 * (Real.cos (2 * θ) : ℂ)
    Matrix.mulVec (altPentadiag n α) (modeSet5 n a b j) =
      fun i ↦
        (if i.1 % 2 = 0 then a * diagSum + b * (2 * α 1 * (Real.cos θ : ℂ))
         else b * diagSum + a * (2 * α 3 * (Real.cos θ : ℂ))) *
          (Matrix.discreteSineMode n j i : ℂ) := by
  intro θ diagSum
  rw [altPentadiag_def, altBanded_mulVec_modeSet5 hn α (fun _ ↦ α 3) a b j]
  dsimp only [θ, diagSum]
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have h1 : (1 : ℕ) % 2 = 0 ↔ False := by decide
  have h4 : (2 : ℕ) % 2 = 1 ↔ False := by decide
  simp only [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.cast_one, one_mul,
    Nat.cast_ofNat, h1, h4, ↓reduceIte, zero_mul, add_zero, zero_add]
  ext i; split_ifs <;> ring

end GhostSet5

/-! ### 2. Theorem 3.2 (`thm:set5`, `\eqref{eq:set5}`) -/

section Set5

private lemma discreteSineMode_zero_ne_zero (n : ℕ) (j : Fin n) :
    Matrix.discreteSineMode n j ⟨0, Nat.zero_lt_of_lt j.isLt⟩ ≠ 0 := by
  rw [Matrix.discreteSineMode_apply]
  have hpos : 0 < (((0 + 1) * (j.1 + 1) : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) := by positivity
  have hlt : (((0 + 1) * (j.1 + 1) : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hj : (j.1 : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
    push_cast; nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'

private lemma discreteSineMode_one_ne_zero {n : ℕ} (hn : 2 ≤ n) {j : Fin n}
    (hmid : 2 * j.1 + 2 ≠ n + 1) : Matrix.discreteSineMode n j ⟨1, by omega⟩ ≠ 0 := by
  rw [Matrix.discreteSineMode_apply]
  let φ : ℝ := (((1 + 1) * (j.1 + 1) : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)
  change Real.sin φ ≠ 0
  have hpos : 0 < φ := by positivity
  have hlt : φ < 2 * Real.pi := by
    dsimp only [φ]; rw [div_lt_iff₀ (by positivity)]
    have hj : (j.1 : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
    push_cast; nlinarith [Real.pi_pos]
  have hne_pi : φ ≠ Real.pi := by
    intro heq
    have hmul : (((1 + 1) * (j.1 + 1) : ℕ) : ℝ) * Real.pi = ((n : ℝ) + 1) * Real.pi := by
      simpa only [φ, mul_comm Real.pi] using (div_eq_iff (by positivity : (n : ℝ) + 1 ≠ 0)).mp heq
    have hcancel := mul_right_cancel₀ Real.pi_ne_zero hmul
    exact hmid (by exact_mod_cast (by push_cast at hcancel ⊢; linarith :
      ((2 * j.1 + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ)))
  intro hsin
  rcases lt_or_gt_of_ne hne_pi with hlt_pi | hgt_pi
  · exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne' hsin
  · have hsin2 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt)
      (by linarith : 2 * Real.pi - φ < Real.pi)
    rw [Real.sin_two_pi_sub, hsin, neg_zero] at hsin2; exact lt_irrefl 0 hsin2

private lemma linearIndependent_real_of_complex {n : ℕ} {v : Fin n → Fin n → ℝ}
    (hℂ : LinearIndependent ℂ (fun j k ↦ (v j k : ℂ))) : LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff] at hℂ ⊢
  intro c hc j
  have hc_ℂ : (∑ i : Fin n, (c i : ℂ) • (fun k ↦ (v i k : ℂ))) = 0 := by
    ext k; have hk := congr_fun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
    simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum, hk, Complex.ofReal_zero]
  exact Complex.ofReal_eq_zero.mp (hℂ (fun i ↦ (c i : ℂ)) hc_ℂ j)

private lemma mem_range_of_linearIndependent {n : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin n) (Fin n) K} {v : Fin n → Fin n → K} (hli : LinearIndependent K v)
    {μ : Fin n → K} (hv : ∀ j : Fin n, Matrix.mulVec M (v j) = μ j • v j)
    {lam : K} {w : Fin n → K} (hw : w ≠ 0) (hMw : Matrix.mulVec M w = lam • w) :
    lam ∈ Set.range μ := by
  let B := basisOfLinearIndependentOfCardEqFinrank' v hli (by simp)
  have hBcoe : ⇑B = v := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hw_repr : B.repr w ≠ 0 := fun h ↦ hw (B.repr.injective (by simpa using h))
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, B.repr w j₀ ≠ 0 := DFunLike.ne_iff.mp hw_repr
  have hw_sum : w = ∑ j : Fin n, B.repr w j • B j := (B.sum_repr w).symm
  have hL : Matrix.mulVec M w = ∑ j : Fin n, (B.repr w j * μ j) • B j := by
    calc Matrix.mulVec M w = Matrix.mulVecLin M w := (Matrix.mulVecLin_apply M w).symm
      _ = ∑ j : Fin n, B.repr w j • Matrix.mulVecLin M (B j) := by
          conv_lhs => rw [hw_sum, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
      _ = ∑ j : Fin n, (B.repr w j * μ j) • B j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVecLin_apply, hBcoe, hv j, smul_smul]
  have hR : Matrix.mulVec M w = ∑ j : Fin n, (B.repr w j * lam) • B j := by
    rw [hMw]; conv_lhs => rw [hw_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
  have hsub : (∑ j : Fin n, (B.repr w j * (μ j - lam)) • B j) = 0 := by
    have hpt : ∀ j : Fin n, (B.repr w j * (μ j - lam)) • B j =
        (B.repr w j * μ j) • B j - (B.repr w j * lam) • B j := fun j ↦ by rw [mul_sub, sub_smul]
    simp_rw [hpt, Finset.sum_sub_distrib, ← hL, ← hR, sub_self]
  have hj := Fintype.linearIndependent_iff.mp B.linearIndependent
    (fun j ↦ B.repr w j * (μ j - lam)) hsub j₀
  exact ⟨j₀, eq_of_sub_eq_zero ((mul_eq_zero.mp hj).resolve_left hj₀)⟩

private lemma hasEigenvalue_mem_range_of_linearIndependent {n : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin n) (Fin n) K} {v : Fin n → Fin n → K} (hli : LinearIndependent K v)
    {μ : Fin n → K} (hv : ∀ j : Fin n, Matrix.mulVec M (v j) = μ j • v j)
    {lam : K} (hlam : Module.End.HasEigenvalue (Matrix.mulVecLin M) lam) :
    lam ∈ Set.range μ := by
  rcases hlam.exists_hasEigenvector with ⟨w, hw⟩
  exact mem_range_of_linearIndependent hli hv hw.2
    (by simpa [Matrix.mulVecLin_apply] using hw.apply_eq_smul)

private lemma complex_sqrt_ofReal {z : ℝ} (hz : 0 ≤ z) :
    Complex.sqrt (z : ℂ) = (Real.sqrt z : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz,
    Complex.ofReal_re, Complex.ofReal_im]
  simp [show (z + z) / 2 = z by ring]

private lemma complex_sqrt_ofReal_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Complex.sqrt ((x : ℂ) / (y : ℂ)) = (Real.sqrt (x / y) : ℂ) := by
  rw [← Complex.ofReal_div]; exact complex_sqrt_ofReal (div_nonneg hx hy)

/-- Exact complex eigenvalue `λ_j` for Set 5 (`\eqref{eq:set5}`). -/
noncomputable def eigValSet5 (n : ℕ) (α : ℕ → ℂ) (j : Fin n) : ℂ :=
  let θ : ℝ := ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  α 0 + 2 * (Complex.sqrt (α 3 / α 1) * α 1) * (Real.cos θ : ℂ) + 2 * α 2 * (Real.cos (2 * θ) : ℂ)

/-- Definitional expansion of `eigValSet5`. -/
theorem eigValSet5_def (n : ℕ) (α : ℕ → ℂ) :
    eigValSet5 n α = fun j ↦
      α 0 + 2 * (Complex.sqrt (α 3 / α 1) * α 1) *
          (Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) : ℂ) +
        2 * α 2 * (Real.cos (2 * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) : ℂ) := by rfl

/-- Component formula for `eigValSet5`. -/
@[simp, grind =]
theorem eigValSet5_apply (n : ℕ) (α : ℕ → ℂ) (j : Fin n) :
    eigValSet5 n α j =
      α 0 + 2 * (Complex.sqrt (α 3 / α 1) * α 1) *
          (Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) : ℂ) +
        2 * α 2 * (Real.cos (2 * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) : ℂ) := by rfl

/-- When `α 1 = 0`, `eigValSet5 n α j` simplifies to `α 0 + 2 * α 2 * cos(2(j+1)π/(n+1))`. -/
theorem eigValSet5_eq_of_alpha1_eq_zero (n : ℕ) {α : ℕ → ℂ} (hα1 : α 1 = 0) (j : Fin n) :
    eigValSet5 n α j =
      α 0 + 2 * α 2 * (Real.cos (2 * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) : ℂ) := by
  rw [eigValSet5_apply, hα1]; ring

/-- Complex eigenvector `x_j` for Set 5 (`\eqref{eq:set5}`). -/
noncomputable def eigVecSet5 (n : ℕ) (α : ℕ → ℂ) (C : ℂ) (j : Fin n) : Fin n → ℂ :=
  modeSet5 n C (C * Complex.sqrt (α 3 / α 1)) j

/-- Definitional expansion of `eigVecSet5`. -/
theorem eigVecSet5_def (n : ℕ) (α : ℕ → ℂ) (C : ℂ) (j : Fin n) :
    eigVecSet5 n α C j = modeSet5 n C (C * Complex.sqrt (α 3 / α 1)) j := by rfl

/-- Entry formula for `eigVecSet5`. -/
@[simp, grind =]
theorem eigVecSet5_apply (n : ℕ) (α : ℕ → ℂ) (C : ℂ) (j k : Fin n) :
    eigVecSet5 n α C j k =
      (if k.1 % 2 = 0 then C else C * Complex.sqrt (α 3 / α 1)) *
        (Matrix.discreteSineMode n j k : ℂ) := by rw [eigVecSet5_def, modeSet5_apply]

/-- Every `eigVecSet5 n α C j` is nonzero whenever `C ≠ 0` (even if `α 3 = 0`). -/
theorem eigVecSet5_ne_zero (n : ℕ) (α : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0) (j : Fin n) :
    eigVecSet5 n α C j ≠ 0 := by
  intro h0; have hval := congr_fun h0 ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  rw [eigVecSet5_apply, Pi.zero_apply] at hval
  simp only [Nat.zero_mod, ↓reduceIte, mul_eq_zero, Complex.ofReal_eq_zero] at hval
  exact hval.elim hC (discreteSineMode_zero_ne_zero n j)

private lemma altPentadiag_mulVec_eigVecSet5 {n : ℕ} (hn : 2 ≤ n) {α : ℕ → ℂ} (hα1 : α 1 ≠ 0)
    (C : ℂ) (j : Fin n) :
    Matrix.mulVec (altPentadiag n α) (eigVecSet5 n α C j) =
      eigValSet5 n α j • eigVecSet5 n α C j := by
  rw [eigVecSet5_def, altPentadiag_mulVec_modeSet5 hn α C (C * Complex.sqrt (α 3 / α 1)) j]
  ext k; rw [Pi.smul_apply, smul_eq_mul, modeSet5_apply, eigValSet5_apply]
  have hsq : Complex.sqrt (α 3 / α 1) * (Complex.sqrt (α 3 / α 1) * α 1) = α 3 := by
    rw [← mul_assoc, ← sq, Complex.sq_sqrt, div_mul_cancel₀ _ hα1]
  by_cases hk : k.1 % 2 = 0 <;> simp only [hk, ↓reduceIte]
  · ring
  · let c1 : ℂ := (Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) : ℂ)
    let c2 : ℂ := (Real.cos (2 * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) : ℂ)
    change (C * Complex.sqrt (α 3 / α 1) * (α 0 + 2 * α 2 * c2) + C * (2 * α 3 * c1)) *
        (Matrix.discreteSineMode n j k : ℂ) =
      (α 0 + 2 * (Complex.sqrt (α 3 / α 1) * α 1) * c1 + 2 * α 2 * c2) *
        (C * Complex.sqrt (α 3 / α 1) * (Matrix.discreteSineMode n j k : ℂ))
    linear_combination 2 * C * c1 * (Matrix.discreteSineMode n j k : ℂ) * hsq.symm

/-- **Theorem 3.2 (`thm:set5`, `\eqref{eq:set5}`)**: For `n ≥ 4`, `α 1 ≠ 0`, and `C ≠ 0`, every
pair `(eigValSet5 n α j, eigVecSet5 n α C j)` is an exact eigenpair of `altPentadiag n α`. -/
theorem thm_set5 {n : ℕ} (hn : 4 ≤ n) {α : ℕ → ℂ} (hα1 : α 1 ≠ 0) {C : ℂ} (hC : C ≠ 0)
    (j : Fin n) :
    Matrix.mulVec (altPentadiag n α) (eigVecSet5 n α C j) =
      eigValSet5 n α j • eigVecSet5 n α C j ∧
    eigVecSet5 n α C j ≠ 0 ∧
    Module.End.HasEigenvector (Matrix.mulVecLin (altPentadiag n α))
      (eigValSet5 n α j) (eigVecSet5 n α C j) := by
  have hmul := altPentadiag_mulVec_eigVecSet5 (le_trans (by decide) hn) hα1 C j
  have hne := eigVecSet5_ne_zero n α hC j
  refine ⟨hmul, hne, ?_⟩
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  exact ⟨hmul, hne⟩

/-- Linear independence of `eigVecSet5 n α C` when `α 1 ≠ 0` and `α 3 ≠ 0`. -/
theorem linearIndependent_eigVecSet5 (n : ℕ) {α : ℕ → ℂ} (hα1 : α 1 ≠ 0) (hα3 : α 3 ≠ 0)
    {C : ℂ} (hC : C ≠ 0) : LinearIndependent ℂ (eigVecSet5 n α C) := by
  have hsqrt : Complex.sqrt (α 3 / α 1) ≠ 0 := by
    intro h0; have hsq := congrArg (· ^ 2) h0
    rw [Complex.sq_sqrt, zero_pow two_ne_zero] at hsq; exact div_ne_zero hα3 hα1 hsq
  change LinearIndependent ℂ (modeSet5 n C (C * Complex.sqrt (α 3 / α 1)))
  exact linearIndependent_modeSet5 hC (mul_ne_zero hC hsqrt)

/-- Basis of `Fin n → ℂ` formed by `eigVecSet5 n α C` when `α 1 ≠ 0`, `α 3 ≠ 0`, and `C ≠ 0`. -/
noncomputable def eigVecSet5Basis {n : ℕ} {α : ℕ → ℂ} (hα1 : α 1 ≠ 0) (hα3 : α 3 ≠ 0)
    {C : ℂ} (hC : C ≠ 0) : Module.Basis (Fin n) ℂ (Fin n → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank' (eigVecSet5 n α C)
    (linearIndependent_eigVecSet5 n hα1 hα3 hC) (by simp)

/-- `eigVecSet5Basis` coerces to `eigVecSet5 n α C`. -/
@[simp]
theorem eigVecSet5Basis_coe {n : ℕ} {α : ℕ → ℂ} (hα1 : α 1 ≠ 0) (hα3 : α 3 ≠ 0)
    {C : ℂ} (hC : C ≠ 0) :
    ⇑(eigVecSet5Basis hα1 hα3 hC (n := n)) = eigVecSet5 n α C :=
  coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _

/-- **Eigenvalue exhaustiveness for Set 5**: when `n ≥ 4`, `α 1 ≠ 0`, and `α 3 ≠ 0`, every
eigenvalue of `altPentadiag n α` lies in `Set.range (eigValSet5 n α)`. -/
theorem mem_range_eigValSet5_of_mulVec_eq {n : ℕ} (hn : 4 ≤ n) {α : ℕ → ℂ}
    (hα1 : α 1 ≠ 0) (hα3 : α 3 ≠ 0) {lam : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (hMv : Matrix.mulVec (altPentadiag n α) v = lam • v) :
    lam ∈ Set.range (eigValSet5 n α) :=
  mem_range_of_linearIndependent (linearIndependent_eigVecSet5 n hα1 hα3 one_ne_zero)
    (fun j ↦ (thm_set5 hn hα1 one_ne_zero j).1) hv hMv

/-- Every `Module.End.HasEigenvalue` of `Matrix.mulVecLin (altPentadiag n α)` lies in
`Set.range (eigValSet5 n α)` when `n ≥ 4`, `α 1 ≠ 0`, and `α 3 ≠ 0`. -/
theorem mem_range_eigValSet5_of_hasEigenvalue {n : ℕ} (hn : 4 ≤ n) {α : ℕ → ℂ}
    (hα1 : α 1 ≠ 0) (hα3 : α 3 ≠ 0) {lam : ℂ}
    (hlam : Module.End.HasEigenvalue (Matrix.mulVecLin (altPentadiag n α)) lam) :
    lam ∈ Set.range (eigValSet5 n α) :=
  hasEigenvalue_mem_range_of_linearIndependent (linearIndependent_eigVecSet5 n hα1 hα3 one_ne_zero)
    (fun j ↦ (thm_set5 hn hα1 one_ne_zero j).1) hlam

/-- Combined eigenbasis and exhaustiveness theorem for Set 5 when `α 1 ≠ 0` and `α 3 ≠ 0`. -/
theorem thm_set5_basis {n : ℕ} (hn : 4 ≤ n) {α : ℕ → ℂ} (hα1 : α 1 ≠ 0) (hα3 : α 3 ≠ 0)
    {C : ℂ} (hC : C ≠ 0) :
    LinearIndependent ℂ (eigVecSet5 n α C) ∧
    (∀ j : Fin n, Module.End.HasEigenvector (Matrix.mulVecLin (altPentadiag n α))
      (eigValSet5 n α j) (eigVecSet5Basis hα1 hα3 hC j)) ∧
    (∀ {lam : ℂ}, Module.End.HasEigenvalue (Matrix.mulVecLin (altPentadiag n α)) lam →
      lam ∈ Set.range (eigValSet5 n α)) := by
  refine ⟨linearIndependent_eigVecSet5 n hα1 hα3 hC, fun j ↦ ?_,
    fun hlam ↦ mem_range_eigValSet5_of_hasEigenvalue hn hα1 hα3 hlam⟩
  rw [eigVecSet5Basis_coe]; exact (thm_set5 hn hα1 hC j).2.2

/-- Degenerate Set 5 case `α 1 = 0 ∧ α 3 = 0`: pure discrete sine modes `modeSet5 n C C` form
an eigenbasis of `altPentadiag n α` with eigenvalues `eigValSet5 n α`. -/
theorem thm_set5_of_offdiag_zero {n : ℕ} (hn : 4 ≤ n) {α : ℕ → ℂ}
    (hα1 : α 1 = 0) (hα3 : α 3 = 0) {C : ℂ} (hC : C ≠ 0) :
    (∀ j : Fin n,
      Matrix.mulVec (altPentadiag n α) (modeSet5 n C C j) =
        eigValSet5 n α j • modeSet5 n C C j ∧
      Module.End.HasEigenvector (Matrix.mulVecLin (altPentadiag n α))
        (eigValSet5 n α j) (modeSet5 n C C j)) ∧
    LinearIndependent ℂ (modeSet5 n C C) ∧
    (∀ {lam : ℂ}, Module.End.HasEigenvalue (Matrix.mulVecLin (altPentadiag n α)) lam →
      lam ∈ Set.range (eigValSet5 n α)) := by
  have heig : ∀ j : Fin n, Matrix.mulVec (altPentadiag n α) (modeSet5 n C C j) =
      eigValSet5 n α j • modeSet5 n C C j := fun j ↦ by
    rw [altPentadiag_mulVec_modeSet5 (le_trans (by decide) hn) α C C j]; ext k
    rw [Pi.smul_apply, smul_eq_mul, modeSet5_apply, eigValSet5_eq_of_alpha1_eq_zero n hα1 j,
      hα1, hα3]
    split_ifs <;> ring
  have hli : LinearIndependent ℂ (modeSet5 n C C) := linearIndependent_modeSet5 (n := n) hC hC
  refine ⟨fun j ↦ ⟨heig j, ?_⟩, hli,
    fun hlam ↦ hasEigenvalue_mem_range_of_linearIndependent hli heig hlam⟩
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  exact ⟨heig j, modeSet5_ne_zero hC hC j⟩

section Set5Total

/-- Total Set 5 eigenvector covering all `(α 1, α 3)` regimes, including `α 1 = 0, α 3 ≠ 0`. -/
noncomputable def eigVecSet5Total (n : ℕ) (α : ℕ → ℂ) (C : ℂ) (j : Fin n) : Fin n → ℂ :=
  let _ := Classical.decEq ℂ
  if α 1 ≠ 0 then eigVecSet5 n α C j
  else if α 3 = 0 then modeSet5 n C C j
  else if 2 * j.1 + 2 ≠ n + 1 then modeSet5 n 0 C j else modeSet5 n C 0 j

/-- Definitional expansion of `eigVecSet5Total`. -/
theorem eigVecSet5Total_def (n : ℕ) (α : ℕ → ℂ) (C : ℂ) (j : Fin n) :
    eigVecSet5Total n α C j =
      let _ := Classical.decEq ℂ
      if α 1 ≠ 0 then eigVecSet5 n α C j
      else if α 3 = 0 then modeSet5 n C C j
      else if 2 * j.1 + 2 ≠ n + 1 then modeSet5 n 0 C j else modeSet5 n C 0 j := by rfl

/-- Every `eigVecSet5Total n α C j` is nonzero whenever `n ≥ 2` and `C ≠ 0`. -/
theorem eigVecSet5Total_ne_zero {n : ℕ} (hn : 2 ≤ n) (α : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0)
    (j : Fin n) : eigVecSet5Total n α C j ≠ 0 := by
  rw [eigVecSet5Total_def]; split_ifs with hα1 hα3 hmid
  · exact eigVecSet5_ne_zero n α hC j
  · exact modeSet5_ne_zero hC hC j
  · intro h0; have h1 := congr_fun h0 ⟨1, by omega⟩; rw [modeSet5_apply, Pi.zero_apply] at h1
    simp only [Nat.one_mod, one_ne_zero, ↓reduceIte, mul_eq_zero, Complex.ofReal_eq_zero] at h1
    exact h1.elim hC (discreteSineMode_one_ne_zero hn hmid)
  · intro h0; have hval := congr_fun h0 ⟨0, Nat.zero_lt_of_lt j.isLt⟩
    rw [modeSet5_apply, Pi.zero_apply] at hval
    simp only [Nat.zero_mod, ↓reduceIte, mul_eq_zero, Complex.ofReal_eq_zero] at hval
    exact hval.elim hC (discreteSineMode_zero_ne_zero n j)

/-- Universal Set 5 eigenpair theorem for all `n ≥ 2` and all `α : ℕ → ℂ` (including `α 1 = 0`).
-/
theorem thm_set5_total {n : ℕ} (hn : 2 ≤ n) (α : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0) (j : Fin n) :
    Matrix.mulVec (altPentadiag n α) (eigVecSet5Total n α C j) =
      eigValSet5 n α j • eigVecSet5Total n α C j ∧
    eigVecSet5Total n α C j ≠ 0 ∧
    Module.End.HasEigenvector (Matrix.mulVecLin (altPentadiag n α))
      (eigValSet5 n α j) (eigVecSet5Total n α C j) := by
  have hne := eigVecSet5Total_ne_zero hn α hC j
  have hmul : Matrix.mulVec (altPentadiag n α) (eigVecSet5Total n α C j) =
      eigValSet5 n α j • eigVecSet5Total n α C j := by
    rw [eigVecSet5Total_def]; split_ifs with hα1 hα3 hmid
    · exact altPentadiag_mulVec_eigVecSet5 hn hα1 C j
    · have hα1_eq : α 1 = 0 := not_not.mp hα1
      rw [altPentadiag_mulVec_modeSet5 hn α C C j]; ext k
      rw [Pi.smul_apply, smul_eq_mul, modeSet5_apply, eigValSet5_eq_of_alpha1_eq_zero n hα1_eq j,
        hα1_eq, hα3]; split_ifs <;> ring
    · have hα1_eq : α 1 = 0 := not_not.mp hα1
      rw [altPentadiag_mulVec_modeSet5 hn α 0 C j]; ext k
      rw [Pi.smul_apply, smul_eq_mul, modeSet5_apply, eigValSet5_eq_of_alpha1_eq_zero n hα1_eq j,
        hα1_eq]; split_ifs <;> ring
    · have hα1_eq : α 1 = 0 := not_not.mp hα1
      have hmid_eq : 2 * j.1 + 2 = n + 1 := not_not.mp hmid
      have hcos0 : Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) = 0 := by
        have harg : ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) = Real.pi / 2 := by
          have hcast : 2 * ((j.1 : ℝ) + 1) = (n : ℝ) + 1 := by exact_mod_cast hmid_eq
          rw [div_eq_div_iff (by positivity) two_ne_zero]; linear_combination Real.pi * hcast
        rw [harg, Real.cos_pi_div_two]
      rw [altPentadiag_mulVec_modeSet5 hn α C 0 j]; ext k
      rw [Pi.smul_apply, smul_eq_mul, modeSet5_apply, eigValSet5_eq_of_alpha1_eq_zero n hα1_eq j,
        hcos0]; split_ifs <;> simp; ring
  refine ⟨hmul, hne, ?_⟩
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  exact ⟨hmul, hne⟩

end Set5Total

private lemma real_altBanded_mulVec_of_complex {n m : ℕ} (α αhat : ℕ → ℝ) (v : Fin n → ℝ)
    (lam : ℝ)
    (hℂ : Matrix.mulVec (altBanded n m (fun k ↦ (α k : ℂ)) (fun k ↦ (αhat k : ℂ)))
        (Complex.ofReal ∘ v) = (lam : ℂ) • (Complex.ofReal ∘ v)) :
    Matrix.mulVec (altBanded n m α αhat) v = lam • v := by
  ext i; have hi := congrArg Complex.re (congr_fun hℂ i)
  have hmat : ∀ k : Fin n,
      altBanded n m (fun r ↦ (α r : ℂ)) (fun r ↦ (αhat r : ℂ)) i k =
        ((altBanded n m α αhat i k : ℝ) : ℂ) := fun k ↦ by
    simp only [altBanded_apply]; push_cast
    exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Function.comp_apply, hmat,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re] at hi
  exact hi

/-- **Positive-real specialization of Theorem 3.2 (`\eqref{eq:set5}` literally)**. -/
theorem thm_set5_pos {n : ℕ} (hn : 4 ≤ n) {α : ℕ → ℝ} (hα1 : 0 < α 1) (hα3 : 0 < α 3)
    {C : ℝ} (hC : C ≠ 0) (j : Fin n) :
    let θ : ℝ := ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
    let lam : ℝ := α 0 + 2 * Real.sqrt (α 1 * α 3) * Real.cos θ + 2 * α 2 * Real.cos (2 * θ)
    let v : Fin n → ℝ := fun k ↦
      (if k.1 % 2 = 0 then C else C * Real.sqrt (α 3 / α 1)) * Matrix.discreteSineMode n j k
    Matrix.mulVec (altPentadiag n α) v = lam • v ∧
    v ≠ 0 ∧
    Module.End.HasEigenvector (Matrix.mulVecLin (altPentadiag n α)) lam v := by
  intro θ lam v
  let αℂ : ℕ → ℂ := fun k ↦ (α k : ℂ)
  have hℂ_1 : αℂ 1 ≠ 0 := Complex.ofReal_ne_zero.mpr hα1.ne'
  have hC_ℂ : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC
  have hsqrt_div : Complex.sqrt (αℂ 3 / αℂ 1) = (Real.sqrt (α 3 / α 1) : ℂ) :=
    complex_sqrt_ofReal_div hα3.le hα1.le
  have hsqrt_prod : Real.sqrt (α 3 / α 1) * α 1 = Real.sqrt (α 1 * α 3) := by
    calc Real.sqrt (α 3 / α 1) * α 1
        = Real.sqrt (α 3 / α 1) * Real.sqrt (α 1 ^ 2) := by rw [Real.sqrt_sq hα1.le]
      _ = Real.sqrt ((α 3 / α 1) * α 1 ^ 2) := (Real.sqrt_mul (div_nonneg hα3.le hα1.le) _).symm
      _ = Real.sqrt (α 1 * α 3) := by congr 1; field_simp [hα1.ne']
  have hv_eq : eigVecSet5 n αℂ (C : ℂ) j = Complex.ofReal ∘ v := by
    ext k; simp only [eigVecSet5_apply, Function.comp_apply, v, hsqrt_div]
    split_ifs <;> push_cast <;> rfl
  have hlam_eq : eigValSet5 n αℂ j = (lam : ℂ) := by
    rw [eigValSet5_apply, hsqrt_div]; dsimp only [αℂ, lam]
    rw [← Complex.ofReal_mul, hsqrt_prod, Complex.ofReal_add, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  have h5 := (thm_set5 hn hℂ_1 hC_ℂ j).1; rw [hv_eq, hlam_eq] at h5
  have hmul : Matrix.mulVec (altPentadiag n α) v = lam • v := by
    simpa only [altPentadiag_def] using real_altBanded_mulVec_of_complex α (fun _ ↦ α 3) v lam h5
  have hne : v ≠ 0 := fun h0 ↦ (thm_set5 hn hℂ_1 hC_ℂ j).2.1 (by rw [hv_eq, h0]; rfl)
  refine ⟨hmul, hne, ?_⟩
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  exact ⟨hmul, hne⟩

/-- Real eigenbasis and eigenvalue exhaustiveness for positive-real Set 5 matrices. -/
theorem thm_set5_pos_basis {n : ℕ} (hn : 4 ≤ n) {α : ℕ → ℝ} (hα1 : 0 < α 1) (hα3 : 0 < α 3)
    {C : ℝ} (hC : C ≠ 0) :
    let v : Fin n → Fin n → ℝ := fun j k ↦
      (if k.1 % 2 = 0 then C else C * Real.sqrt (α 3 / α 1)) * Matrix.discreteSineMode n j k
    let lam : Fin n → ℝ := fun j ↦
      let θ : ℝ := ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
      α 0 + 2 * Real.sqrt (α 1 * α 3) * Real.cos θ + 2 * α 2 * Real.cos (2 * θ)
    LinearIndependent ℝ v ∧
    (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.mulVecLin (altPentadiag n α)) μ →
      μ ∈ Set.range lam) := by
  intro v lam; let αℂ : ℕ → ℂ := fun k ↦ (α k : ℂ)
  have hsqrt_div : Complex.sqrt (αℂ 3 / αℂ 1) = (Real.sqrt (α 3 / α 1) : ℂ) :=
    complex_sqrt_ofReal_div hα3.le hα1.le
  have hli_ℂ := linearIndependent_eigVecSet5 n (α := αℂ)
    (Complex.ofReal_ne_zero.mpr hα1.ne') (Complex.ofReal_ne_zero.mpr hα3.ne')
    (Complex.ofReal_ne_zero.mpr hC)
  have hli : LinearIndependent ℝ v := by
    refine linearIndependent_real_of_complex ?_
    convert hli_ℂ using 2 with j
    ext k; rw [eigVecSet5_apply, hsqrt_div]; simp only [v]; split_ifs <;> push_cast <;> rfl
  exact ⟨hli, fun μ hμ ↦ hasEigenvalue_mem_range_of_linearIndependent hli
    (fun j ↦ (thm_set5_pos hn hα1 hα3 hC j).1) hμ⟩

end Set5

/-! ### 3. Corollary 3.3 (`thm:set6`, `\eqref{eq:set6}`) -/

section Set6

/-- Exact complex eigenvalue `λ_j` for Set 6 (`\eqref{eq:set6}`). -/
noncomputable def eigValSet6 (n m : ℕ) (α αhat : ℕ → ℂ) (j : Fin n) : ℂ :=
  let θ : ℝ := ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  α 0 + 2 * ∑ l ∈ Finset.Icc 1 m,
    (if l % 2 = 1 then Complex.sqrt (αhat 1 / α 1) * α l else α l) * (Real.cos ((l : ℝ) * θ) : ℂ)

/-- Definitional expansion of `eigValSet6`. -/
theorem eigValSet6_def (n m : ℕ) (α αhat : ℕ → ℂ) :
    eigValSet6 n m α αhat = fun j ↦
      α 0 + 2 * ∑ l ∈ Finset.Icc 1 m,
        (if l % 2 = 1 then Complex.sqrt (αhat 1 / α 1) * α l else α l) *
          (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) : ℂ) := by rfl

/-- Component formula for `eigValSet6`. -/
@[simp, grind =]
theorem eigValSet6_apply (n m : ℕ) (α αhat : ℕ → ℂ) (j : Fin n) :
    eigValSet6 n m α αhat j =
      α 0 + 2 * ∑ l ∈ Finset.Icc 1 m,
        (if l % 2 = 1 then Complex.sqrt (αhat 1 / α 1) * α l else α l) *
          (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) : ℂ) := by rfl

/-- `eigValSet6` at `m = 2` and `αhat = fun _ ↦ α 3` recovers `eigValSet5`. -/
theorem eigValSet6_two_eq_eigValSet5 (n : ℕ) (α : ℕ → ℂ) (j : Fin n) :
    eigValSet6 n 2 α (fun _ ↦ α 3) j = eigValSet5 n α j := by
  rw [eigValSet6_apply, eigValSet5_apply]
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  simp only [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.cast_one, one_mul,
    Nat.cast_ofNat]
  norm_num; ring

/-- Complex eigenvector `x_j` for Set 6 (`\eqref{eq:set6}`). -/
noncomputable def eigVecSet6 (n : ℕ) (α αhat : ℕ → ℂ) (C : ℂ) (j : Fin n) : Fin n → ℂ :=
  modeSet5 n C (C * Complex.sqrt (αhat 1 / α 1)) j

/-- Definitional expansion of `eigVecSet6`. -/
theorem eigVecSet6_def (n : ℕ) (α αhat : ℕ → ℂ) (C : ℂ) (j : Fin n) :
    eigVecSet6 n α αhat C j = modeSet5 n C (C * Complex.sqrt (αhat 1 / α 1)) j := by rfl

/-- Entry formula for `eigVecSet6`. -/
@[simp, grind =]
theorem eigVecSet6_apply (n : ℕ) (α αhat : ℕ → ℂ) (C : ℂ) (j k : Fin n) :
    eigVecSet6 n α αhat C j k =
      (if k.1 % 2 = 0 then C else C * Complex.sqrt (αhat 1 / α 1)) *
        (Matrix.discreteSineMode n j k : ℂ) := by rw [eigVecSet6_def, modeSet5_apply]

/-- Every `eigVecSet6 n α αhat C j` is nonzero whenever `C ≠ 0`. -/
theorem eigVecSet6_ne_zero (n : ℕ) (α αhat : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0) (j : Fin n) :
    eigVecSet6 n α αhat C j ≠ 0 := by
  intro h0; have hval := congr_fun h0 ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  rw [eigVecSet6_apply, Pi.zero_apply] at hval
  simp only [Nat.zero_mod, ↓reduceIte, mul_eq_zero, Complex.ofReal_eq_zero] at hval
  exact hval.elim hC (discreteSineMode_zero_ne_zero n j)

/-- **Corollary 3.3 (`thm:set6`, `\eqref{eq:set6}`)**: For `n ≥ 4`, `2 ≤ m ∧ m ≤ n - 2`,
`α 1 ≠ 0`, `∀ l ∈ Icc 1 m, Odd l → α 1 * αhat l = αhat 1 * α l`, and `C ≠ 0`,
`(eigValSet6 n m α αhat j, eigVecSet6 n α αhat C j)` is an exact eigenpair of
`altBanded n m α αhat`. -/
theorem thm_set6 {n m : ℕ} (hn : 4 ≤ n) (hm : 2 ≤ m ∧ m ≤ n - 2)
    {α αhat : ℕ → ℂ} (hα1 : α 1 ≠ 0)
    (hprop : ∀ l ∈ Finset.Icc 1 m, Odd l → α 1 * αhat l = αhat 1 * α l)
    {C : ℂ} (hC : C ≠ 0) (j : Fin n) :
    Matrix.mulVec (altBanded n m α αhat) (eigVecSet6 n α αhat C j) =
      eigValSet6 n m α αhat j • eigVecSet6 n α αhat C j ∧
    eigVecSet6 n α αhat C j ≠ 0 ∧
    Module.End.HasEigenvector (Matrix.mulVecLin (altBanded n m α αhat))
      (eigValSet6 n m α αhat j) (eigVecSet6 n α αhat C j) := by
  have hm_le : m ≤ n := Nat.le_trans (Nat.le_add_right m 2)
    (Nat.add_le_of_le_sub (Nat.le_trans (by decide) hn) hm.2)
  let r : ℂ := Complex.sqrt (αhat 1 / α 1)
  have hmul : Matrix.mulVec (altBanded n m α αhat) (eigVecSet6 n α αhat C j) =
      eigValSet6 n m α αhat j • eigVecSet6 n α αhat C j := by
    rw [eigVecSet6_def, altBanded_mulVec_modeSet5 hm_le α αhat C (C * r) j]
    ext k; let θ : ℝ := ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
    rw [Pi.smul_apply, smul_eq_mul, modeSet5_apply, eigValSet6_apply]
    have hsq : ∀ l ∈ Finset.Icc 1 m, l % 2 = 1 → r ^ 2 * α l = αhat l := fun l hl hl1 ↦ by
      calc r ^ 2 * α l = (αhat 1 / α 1) * α l := by rw [Complex.sq_sqrt]
        _ = (α 1 * αhat l) / α 1 := by rw [div_mul_eq_mul_div, hprop l hl (Nat.odd_iff.mpr hl1)]
        _ = αhat l := mul_div_cancel_left₀ _ hα1
    have hsumE :
        (∑ l ∈ Finset.Icc 1 m, (if l % 2 = 0 then α l else 0) * (Real.cos ((l : ℝ) * θ) : ℂ)) +
          r * ∑ l ∈ Finset.Icc 1 m,
            (if l % 2 = 1 then α l else 0) * (Real.cos ((l : ℝ) * θ) : ℂ) =
        ∑ l ∈ Finset.Icc 1 m,
          (if l % 2 = 1 then r * α l else α l) * (Real.cos ((l : ℝ) * θ) : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rcases Nat.mod_two_eq_zero_or_one l with hl0 | hl1
      · simp [hl0]
      · simp [hl1]; ring
    have hsumO :
        r * ∑ l ∈ Finset.Icc 1 m,
            (if l % 2 = 0 then α l else 0) * (Real.cos ((l : ℝ) * θ) : ℂ) +
          ∑ l ∈ Finset.Icc 1 m,
            (if l % 2 = 1 then αhat l else 0) * (Real.cos ((l : ℝ) * θ) : ℂ) =
        r * ∑ l ∈ Finset.Icc 1 m,
          (if l % 2 = 1 then r * α l else α l) * (Real.cos ((l : ℝ) * θ) : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rcases Nat.mod_two_eq_zero_or_one l with hl0 | hl1
      · simp [hl0]
      · simp [hl1, ← hsq l hl hl1]; ring
    by_cases hk : k.1 % 2 = 0 <;> simp only [hk, ↓reduceIte]
    · linear_combination (2 * C * (Matrix.discreteSineMode n j k : ℂ)) * hsumE
    · linear_combination (2 * C * (Matrix.discreteSineMode n j k : ℂ)) * hsumO
  have hne := eigVecSet6_ne_zero n α αhat hC j
  refine ⟨hmul, hne, ?_⟩
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  exact ⟨hmul, hne⟩

/-- Quotient formulation of Corollary 3.3 matching `\hat{\alpha}_l / \alpha_l =
\hat{\alpha}_1 / \alpha_1` in `\ref{thm:set6}`. -/
theorem thm_set6_of_div_eq {n m : ℕ} (hn : 4 ≤ n) (hm : 2 ≤ m ∧ m ≤ n - 2)
    {α αhat : ℕ → ℂ} (hα_ne : ∀ l ∈ Finset.Icc 1 m, Odd l → α l ≠ 0)
    (hdiv : ∀ l ∈ Finset.Icc 1 m, Odd l → αhat l / α l = αhat 1 / α 1)
    {C : ℂ} (hC : C ≠ 0) (j : Fin n) :
    Matrix.mulVec (altBanded n m α αhat) (eigVecSet6 n α αhat C j) =
      eigValSet6 n m α αhat j • eigVecSet6 n α αhat C j ∧
    eigVecSet6 n α αhat C j ≠ 0 ∧
    Module.End.HasEigenvector (Matrix.mulVecLin (altBanded n m α αhat))
      (eigValSet6 n m α αhat j) (eigVecSet6 n α αhat C j) := by
  have hα1 : α 1 ≠ 0 := hα_ne 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_trans (by decide) hm.1⟩) odd_one
  refine thm_set6 hn hm hα1 (fun l hl hodd ↦ ?_) hC j
  calc α 1 * αhat l = α 1 * ((αhat l / α l) * α l) := by rw [div_mul_cancel₀ _ (hα_ne l hl hodd)]
    _ = α 1 * ((αhat 1 / α 1) * α l) := by rw [hdiv l hl hodd]
    _ = αhat 1 * α l := by rw [← mul_assoc, mul_div_cancel₀ _ hα1]

/-- Linear independence of `eigVecSet6 n α αhat C` when `α 1 ≠ 0` and `αhat 1 ≠ 0`. -/
theorem linearIndependent_eigVecSet6 (n : ℕ) {α αhat : ℕ → ℂ} (hα1 : α 1 ≠ 0)
    (hαhat1 : αhat 1 ≠ 0) {C : ℂ} (hC : C ≠ 0) :
    LinearIndependent ℂ (eigVecSet6 n α αhat C) := by
  have hsqrt : Complex.sqrt (αhat 1 / α 1) ≠ 0 := by
    intro h0; have hsq := congrArg (· ^ 2) h0
    rw [Complex.sq_sqrt, zero_pow two_ne_zero] at hsq; exact div_ne_zero hαhat1 hα1 hsq
  change LinearIndependent ℂ (modeSet5 n C (C * Complex.sqrt (αhat 1 / α 1)))
  exact linearIndependent_modeSet5 hC (mul_ne_zero hC hsqrt)

/-- Basis of `Fin n → ℂ` formed by `eigVecSet6 n α αhat C` when `α 1 ≠ 0`, `αhat 1 ≠ 0`,
and `C ≠ 0`. -/
noncomputable def eigVecSet6Basis {n : ℕ} {α αhat : ℕ → ℂ} (hα1 : α 1 ≠ 0)
    (hαhat1 : αhat 1 ≠ 0) {C : ℂ} (hC : C ≠ 0) : Module.Basis (Fin n) ℂ (Fin n → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank' (eigVecSet6 n α αhat C)
    (linearIndependent_eigVecSet6 n hα1 hαhat1 hC) (by simp)

/-- `eigVecSet6Basis` coerces to `eigVecSet6 n α αhat C`. -/
@[simp]
theorem eigVecSet6Basis_coe {n : ℕ} {α αhat : ℕ → ℂ} (hα1 : α 1 ≠ 0) (hαhat1 : αhat 1 ≠ 0)
    {C : ℂ} (hC : C ≠ 0) :
    ⇑(eigVecSet6Basis hα1 hαhat1 hC (n := n)) = eigVecSet6 n α αhat C :=
  coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _

/-- **Eigenvalue exhaustiveness for Set 6**: every eigenvalue of `altBanded n m α αhat` lies in
`Set.range (eigValSet6 n m α αhat)` under the hypotheses of `thm_set6` with `αhat 1 ≠ 0`. -/
theorem mem_range_eigValSet6_of_mulVec_eq {n m : ℕ} (hn : 4 ≤ n) (hm : 2 ≤ m ∧ m ≤ n - 2)
    {α αhat : ℕ → ℂ} (hα1 : α 1 ≠ 0) (hαhat1 : αhat 1 ≠ 0)
    (hprop : ∀ l ∈ Finset.Icc 1 m, Odd l → α 1 * αhat l = αhat 1 * α l)
    {lam : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (hMv : Matrix.mulVec (altBanded n m α αhat) v = lam • v) :
    lam ∈ Set.range (eigValSet6 n m α αhat) :=
  mem_range_of_linearIndependent (linearIndependent_eigVecSet6 n hα1 hαhat1 one_ne_zero)
    (fun j ↦ (thm_set6 hn hm hα1 hprop one_ne_zero j).1) hv hMv

/-- Every `Module.End.HasEigenvalue` of `Matrix.mulVecLin (altBanded n m α αhat)` lies in
`Set.range (eigValSet6 n m α αhat)`. -/
theorem mem_range_eigValSet6_of_hasEigenvalue {n m : ℕ} (hn : 4 ≤ n) (hm : 2 ≤ m ∧ m ≤ n - 2)
    {α αhat : ℕ → ℂ} (hα1 : α 1 ≠ 0) (hαhat1 : αhat 1 ≠ 0)
    (hprop : ∀ l ∈ Finset.Icc 1 m, Odd l → α 1 * αhat l = αhat 1 * α l)
    {lam : ℂ} (hlam : Module.End.HasEigenvalue (Matrix.mulVecLin (altBanded n m α αhat)) lam) :
    lam ∈ Set.range (eigValSet6 n m α αhat) :=
  hasEigenvalue_mem_range_of_linearIndependent
    (linearIndependent_eigVecSet6 n hα1 hαhat1 one_ne_zero)
    (fun j ↦ (thm_set6 hn hm hα1 hprop one_ne_zero j).1) hlam

/-- Combined eigenbasis and exhaustiveness theorem for Set 6 when `α 1 ≠ 0` and `αhat 1 ≠ 0`. -/
theorem thm_set6_basis {n m : ℕ} (hn : 4 ≤ n) (hm : 2 ≤ m ∧ m ≤ n - 2)
    {α αhat : ℕ → ℂ} (hα1 : α 1 ≠ 0) (hαhat1 : αhat 1 ≠ 0)
    (hprop : ∀ l ∈ Finset.Icc 1 m, Odd l → α 1 * αhat l = αhat 1 * α l)
    {C : ℂ} (hC : C ≠ 0) :
    LinearIndependent ℂ (eigVecSet6 n α αhat C) ∧
    (∀ j : Fin n, Module.End.HasEigenvector (Matrix.mulVecLin (altBanded n m α αhat))
      (eigValSet6 n m α αhat j) (eigVecSet6Basis hα1 hαhat1 hC j)) ∧
    (∀ {lam : ℂ}, Module.End.HasEigenvalue (Matrix.mulVecLin (altBanded n m α αhat)) lam →
      lam ∈ Set.range (eigValSet6 n m α αhat)) := by
  refine ⟨linearIndependent_eigVecSet6 n hα1 hαhat1 hC, fun j ↦ ?_,
    fun hlam ↦ mem_range_eigValSet6_of_hasEigenvalue hn hm hα1 hαhat1 hprop hlam⟩
  rw [eigVecSet6Basis_coe]; exact (thm_set6 hn hm hα1 hprop hC j).2.2

private lemma sum_Icc_split_parity {R : Type*} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) :
    (∑ k ∈ Finset.Icc 1 m, f k) =
      (∑ l ∈ Finset.Icc 1 ((m + 1) / 2), f (2 * l - 1)) +
        (∑ l ∈ Finset.Icc 1 (m / 2), f (2 * l)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) (fun k ↦ k % 2 = 1)]; congr 1
  · refine Finset.sum_bij' (fun k _ ↦ (k + 1) / 2) (fun l _ ↦ 2 * l - 1)
      (fun k hk ↦ by rw [Finset.mem_filter, Finset.mem_Icc] at hk; rw [Finset.mem_Icc]; omega)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [Finset.mem_filter, Finset.mem_Icc]; omega)
      (fun k hk ↦ by rw [Finset.mem_filter, Finset.mem_Icc] at hk; omega)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl; omega)
      (fun k hk ↦ by rw [Finset.mem_filter, Finset.mem_Icc] at hk; congr 1; omega)
  · refine Finset.sum_bij' (fun k _ ↦ k / 2) (fun l _ ↦ 2 * l)
      (fun k hk ↦ by rw [Finset.mem_filter, Finset.mem_Icc] at hk; rw [Finset.mem_Icc]; omega)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [Finset.mem_filter, Finset.mem_Icc]; omega)
      (fun k hk ↦ by rw [Finset.mem_filter, Finset.mem_Icc] at hk; omega)
      (fun _ _ ↦ by omega)
      (fun k hk ↦ by rw [Finset.mem_filter, Finset.mem_Icc] at hk; congr 1; omega)

/-- **Positive-real specialization of Corollary 3.3 (`\eqref{eq:set6}` literally)**. -/
theorem thm_set6_pos {n m : ℕ} (hn : 4 ≤ n) (hm : 2 ≤ m ∧ m ≤ n - 2)
    {α αhat : ℕ → ℝ} (hα_pos : ∀ l ∈ Finset.Icc 1 ((m + 1) / 2), 0 < α (2 * l - 1))
    (hαhat1 : 0 < αhat 1)
    (hdiv : ∀ l ∈ Finset.Icc 1 ((m + 1) / 2), αhat (2 * l - 1) / α (2 * l - 1) = αhat 1 / α 1)
    {C : ℝ} (hC : C ≠ 0) (j : Fin n) :
    let θ : ℝ := ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
    let lam : ℝ := α 0 +
      2 * ∑ l ∈ Finset.Icc 1 ((m + 1) / 2),
        Real.sqrt (α (2 * l - 1) * αhat (2 * l - 1)) * Real.cos (((2 * l - 1 : ℕ) : ℝ) * θ) +
      2 * ∑ l ∈ Finset.Icc 1 (m / 2), α (2 * l) * Real.cos (((2 * l : ℕ) : ℝ) * θ)
    let v : Fin n → ℝ := fun k ↦
      (if k.1 % 2 = 0 then C else C * Real.sqrt (αhat 1 / α 1)) * Matrix.discreteSineMode n j k
    Matrix.mulVec (altBanded n m α αhat) v = lam • v ∧
    v ≠ 0 ∧
    Module.End.HasEigenvector (Matrix.mulVecLin (altBanded n m α αhat)) lam v := by
  intro θ lam v
  have hα1 : 0 < α 1 := hα_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  let αℂ : ℕ → ℂ := fun k ↦ (α k : ℂ)
  let αhatℂ : ℕ → ℂ := fun k ↦ (αhat k : ℂ)
  have hα1_ℂ : αℂ 1 ≠ 0 := Complex.ofReal_ne_zero.mpr hα1.ne'
  have hC_ℂ : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC
  have hprop_ℂ : ∀ k ∈ Finset.Icc 1 m, Odd k → αℂ 1 * αhatℂ k = αhatℂ 1 * αℂ k := by
    intro k hk hodd; rw [Finset.mem_Icc] at hk; have hk1 := Nat.odd_iff.mp hodd
    have hl_mem : (k + 1) / 2 ∈ Finset.Icc 1 ((m + 1) / 2) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hreal : α 1 * αhat k = αhat 1 * α k := by
      rw [show k = 2 * ((k + 1) / 2) - 1 by omega]
      calc α 1 * αhat (2 * ((k + 1) / 2) - 1)
          = α 1 * ((αhat _ / α _) * α _) := by rw [div_mul_cancel₀ _ (hα_pos _ hl_mem).ne']
        _ = α 1 * ((αhat 1 / α 1) * α _) := by rw [hdiv _ hl_mem]
        _ = αhat 1 * α _ := by rw [← mul_assoc, mul_div_cancel₀ _ hα1.ne']
    dsimp only [αℂ, αhatℂ]; exact_mod_cast hreal
  have hsqrt_div : Complex.sqrt (αhatℂ 1 / αℂ 1) = (Real.sqrt (αhat 1 / α 1) : ℂ) :=
    complex_sqrt_ofReal_div hαhat1.le hα1.le
  have hv_eq : eigVecSet6 n αℂ αhatℂ (C : ℂ) j = Complex.ofReal ∘ v := by
    ext k; simp only [eigVecSet6_apply, Function.comp_apply, v, hsqrt_div]
    split_ifs <;> push_cast <;> rfl
  have hlam_eq : eigValSet6 n m αℂ αhatℂ j = (lam : ℂ) := by
    rw [eigValSet6_apply, hsqrt_div]
    have hsplit := sum_Icc_split_parity m (fun l ↦
      (if l % 2 = 1 then (Real.sqrt (αhat 1 / α 1) : ℂ) * αℂ l else αℂ l) *
        (Real.cos ((l : ℝ) * θ) : ℂ))
    change αℂ 0 + 2 * ∑ l ∈ Finset.Icc 1 m, _ = (lam : ℂ); rw [hsplit]
    have hsum1 :
        (∑ l ∈ Finset.Icc 1 ((m + 1) / 2),
          (if (2 * l - 1) % 2 = 1 then (Real.sqrt (αhat 1 / α 1) : ℂ) * αℂ (2 * l - 1)
           else αℂ (2 * l - 1)) * (Real.cos (((2 * l - 1 : ℕ) : ℝ) * θ) : ℂ)) =
        ((∑ l ∈ Finset.Icc 1 ((m + 1) / 2),
          Real.sqrt (α (2 * l - 1) * αhat (2 * l - 1)) *
            Real.cos (((2 * l - 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl1 := (Finset.mem_Icc.mp hl).1; have hhl : (2 * l - 1) % 2 = 1 := by omega
      have hαl := hα_pos l hl
      have hsqrt_odd : Real.sqrt (αhat 1 / α 1) * α (2 * l - 1) =
          Real.sqrt (α (2 * l - 1) * αhat (2 * l - 1)) := by
        calc Real.sqrt (αhat 1 / α 1) * α (2 * l - 1)
            = Real.sqrt (αhat 1 / α 1) * Real.sqrt (α (2 * l - 1) ^ 2) := by
                rw [Real.sqrt_sq hαl.le]
          _ = Real.sqrt ((αhat 1 / α 1) * α (2 * l - 1) ^ 2) :=
                (Real.sqrt_mul (div_nonneg hαhat1.le hα1.le) _).symm
          _ = Real.sqrt (α (2 * l - 1) * αhat (2 * l - 1)) := by
                congr 1; rw [(div_eq_iff hαl.ne').mp (hdiv l hl)]; ring
      simp only [hhl, ↓reduceIte, αℂ]; rw [← Complex.ofReal_mul, hsqrt_odd, Complex.ofReal_mul]
    have hsum2 :
        (∑ l ∈ Finset.Icc 1 (m / 2),
          (if (2 * l) % 2 = 1 then (Real.sqrt (αhat 1 / α 1) : ℂ) * αℂ (2 * l)
           else αℂ (2 * l)) * (Real.cos (((2 * l : ℕ) : ℝ) * θ) : ℂ)) =
        ((∑ l ∈ Finset.Icc 1 (m / 2), α (2 * l) * Real.cos (((2 * l : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [show (2 * l) % 2 ≠ 1 by omega, ↓reduceIte, αℂ, Complex.ofReal_mul]
    rw [hsum1, hsum2]; dsimp only [αℂ, lam]; push_cast; ring
  have h6 := (thm_set6 hn hm hα1_ℂ hprop_ℂ hC_ℂ j).1; rw [hv_eq, hlam_eq] at h6
  have hmul := real_altBanded_mulVec_of_complex α αhat v lam h6
  have hne : v ≠ 0 := fun h0 ↦ (thm_set6 hn hm hα1_ℂ hprop_ℂ hC_ℂ j).2.1 (by rw [hv_eq, h0]; rfl)
  refine ⟨hmul, hne, ?_⟩
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  exact ⟨hmul, hne⟩

/-- Real eigenbasis and eigenvalue exhaustiveness for positive-real Set 6 matrices. -/
theorem thm_set6_pos_basis {n m : ℕ} (hn : 4 ≤ n) (hm : 2 ≤ m ∧ m ≤ n - 2)
    {α αhat : ℕ → ℝ} (hα_pos : ∀ l ∈ Finset.Icc 1 ((m + 1) / 2), 0 < α (2 * l - 1))
    (hαhat1 : 0 < αhat 1)
    (hdiv : ∀ l ∈ Finset.Icc 1 ((m + 1) / 2), αhat (2 * l - 1) / α (2 * l - 1) = αhat 1 / α 1)
    {C : ℝ} (hC : C ≠ 0) :
    let v : Fin n → Fin n → ℝ := fun j k ↦
      (if k.1 % 2 = 0 then C else C * Real.sqrt (αhat 1 / α 1)) * Matrix.discreteSineMode n j k
    let lam : Fin n → ℝ := fun j ↦
      let θ : ℝ := ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
      α 0 +
        2 * ∑ l ∈ Finset.Icc 1 ((m + 1) / 2),
          Real.sqrt (α (2 * l - 1) * αhat (2 * l - 1)) * Real.cos (((2 * l - 1 : ℕ) : ℝ) * θ) +
        2 * ∑ l ∈ Finset.Icc 1 (m / 2), α (2 * l) * Real.cos (((2 * l : ℕ) : ℝ) * θ)
    LinearIndependent ℝ v ∧
    (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.mulVecLin (altBanded n m α αhat)) μ →
      μ ∈ Set.range lam) := by
  intro v lam; have hα1 : 0 < α 1 := hα_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  let αℂ : ℕ → ℂ := fun k ↦ (α k : ℂ)
  let αhatℂ : ℕ → ℂ := fun k ↦ (αhat k : ℂ)
  have hsqrt_div : Complex.sqrt (αhatℂ 1 / αℂ 1) = (Real.sqrt (αhat 1 / α 1) : ℂ) :=
    complex_sqrt_ofReal_div hαhat1.le hα1.le
  have hli_ℂ := linearIndependent_eigVecSet6 n (α := αℂ) (αhat := αhatℂ)
    (Complex.ofReal_ne_zero.mpr hα1.ne') (Complex.ofReal_ne_zero.mpr hαhat1.ne')
    (Complex.ofReal_ne_zero.mpr hC)
  have hli : LinearIndependent ℝ v := by
    refine linearIndependent_real_of_complex ?_
    convert hli_ℂ using 2 with j
    ext k; rw [eigVecSet6_apply, hsqrt_div]; simp only [v]; split_ifs <;> push_cast <;> rfl
  exact ⟨hli, fun μ hμ ↦ hasEigenvalue_mem_range_of_linearIndependent hli
    (fun j ↦ (thm_set6_pos hn hm hα_pos hαhat1 hdiv hC j).1) hμ⟩

end Set6

/-! ### 4. Intended-Domain Non-Vacuity Examples -/

section NonVacuity

/-- Non-vacuity witness for Set 5 at `n = 4` with negative real entries (`α 1 = -1`, `α 3 = -4`):
cross-coefficient is `-2` rather than `+√|α 1 * α 3| = +2`. -/
theorem nonvacuity_set5_fin4_negReal :
    let α : ℕ → ℂ := fun l ↦ match l with | 0 => 5 | 1 => -1 | 2 => 2 | 3 => -4 | _ => 0
    altPentadiag 4 α 0 1 ≠ altPentadiag 4 α 1 0 ∧
    (∀ j : Fin 4, Module.End.HasEigenvector (Matrix.mulVecLin (altPentadiag 4 α))
      (eigValSet5 4 α j) (eigVecSet5 4 α 1 j)) ∧
    LinearIndependent ℂ (eigVecSet5 4 α 1) ∧
    eigValSet5 4 α 0 = 5 - 4 * (Real.cos (Real.pi / 5) : ℂ) +
      4 * (Real.cos (2 * Real.pi / 5) : ℂ) := by
  intro α
  have hns : altPentadiag 4 α 0 1 ≠ altPentadiag 4 α 1 0 := by
    rw [altPentadiag_apply 4 α (by decide)]; norm_num [α]
  have h1 : α 1 ≠ 0 := by norm_num [α]
  have h3 : α 3 ≠ 0 := by norm_num [α]
  refine ⟨hns, fun j ↦ (thm_set5 (by decide) h1 one_ne_zero j).2.2,
    linearIndependent_eigVecSet5 4 h1 h3 one_ne_zero, ?_⟩
  rw [eigValSet5_apply]
  rw [show Complex.sqrt (α 3 / α 1) = 2 by
    rw [show α 3 / α 1 = ((4 : ℝ) : ℂ) by norm_num [α], complex_sqrt_ofReal (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, Nat.cast_ofNat, α]
  rw [show 2 * (Real.pi / ((4 : ℝ) + 1)) = 2 * Real.pi / 5 by ring,
    show Real.pi / ((4 : ℝ) + 1) = Real.pi / 5 by ring]; ring

/-- Non-vacuity witness for Set 5 at `n = 4` with complex non-Hermitian entries. -/
theorem nonvacuity_set5_fin4_complex :
    let α : ℕ → ℂ := fun l ↦
      match l with | 0 => 2 + Complex.I | 1 => 1 | 2 => -Complex.I | 3 => -4 | _ => 0
    altPentadiag 4 α 0 1 ≠ altPentadiag 4 α 1 0 ∧
    (∀ j : Fin 4, Module.End.HasEigenvector (Matrix.mulVecLin (altPentadiag 4 α))
      (eigValSet5 4 α j) (eigVecSet5 4 α 1 j)) ∧
    LinearIndependent ℂ (eigVecSet5 4 α 1) := by
  intro α
  have hns : altPentadiag 4 α 0 1 ≠ altPentadiag 4 α 1 0 := by
    rw [altPentadiag_apply 4 α (by decide)]; norm_num [α]
  have h1 : α 1 ≠ 0 := by norm_num [α]
  have h3 : α 3 ≠ 0 := by norm_num [α]
  exact ⟨hns, fun j ↦ (thm_set5 (by decide) h1 one_ne_zero j).2.2,
    linearIndependent_eigVecSet5 4 h1 h3 one_ne_zero⟩

/-- Non-vacuity witness for Set 6 at `n = 6, m = 3` with non-symmetric positive real entries. -/
theorem nonvacuity_set6_fin6_pos :
    let α : ℕ → ℝ := fun l ↦ match l with | 0 => 6 | 1 => 1 | 2 => 1 / 2 | 3 => 2 | _ => 0
    let αhat : ℕ → ℝ := fun l ↦ match l with | 1 => 4 | 3 => 8 | _ => 0
    altBanded 6 3 α αhat 0 1 ≠ altBanded 6 3 α αhat 1 0 ∧
    (∀ j : Fin 6,
      let θ : ℝ := ((j.1 : ℝ) + 1) * Real.pi / 7
      let lam : ℝ := α 0 +
        2 * ∑ l ∈ Finset.Icc 1 2,
          Real.sqrt (α (2 * l - 1) * αhat (2 * l - 1)) * Real.cos (((2 * l - 1 : ℕ) : ℝ) * θ) +
        2 * ∑ l ∈ Finset.Icc 1 1, α (2 * l) * Real.cos (((2 * l : ℕ) : ℝ) * θ)
      let v : Fin 6 → ℝ := fun k ↦
        (if k.1 % 2 = 0 then (1 : ℝ) else 2) * Matrix.discreteSineMode 6 j k
      Module.End.HasEigenvector (Matrix.mulVecLin (altBanded 6 3 α αhat)) lam v) := by
  intro α αhat
  have hns : altBanded 6 3 α αhat 0 1 ≠ altBanded 6 3 α αhat 1 0 := by
    simp only [altBanded_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Fin.val_zero, Fin.val_one]
    norm_num [α, αhat]
  have hα_pos : ∀ l ∈ Finset.Icc 1 ((3 + 1) / 2), 0 < α (2 * l - 1) := by
    intro l hl; rw [show Finset.Icc 1 ((3 + 1) / 2) = {1, 2} by decide, Finset.mem_insert,
      Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> norm_num [α]
  have hαhat1 : 0 < αhat 1 := by norm_num [αhat]
  have hdiv : ∀ l ∈ Finset.Icc 1 ((3 + 1) / 2),
      αhat (2 * l - 1) / α (2 * l - 1) = αhat 1 / α 1 := by
    intro l hl; rw [show Finset.Icc 1 ((3 + 1) / 2) = {1, 2} by decide, Finset.mem_insert,
      Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> norm_num [α, αhat]
  refine ⟨hns, fun j ↦ ?_⟩
  have h6 := (thm_set6_pos (n := 6) (m := 3) (by decide) ⟨by decide, by decide⟩
    hα_pos hαhat1 hdiv one_ne_zero j).2.2
  have hsqrt : Real.sqrt (αhat 1 / α 1) = 2 := by
    rw [show αhat 1 / α 1 = 2 * 2 by norm_num [α, αhat], Real.sqrt_mul_self (by norm_num)]
  simpa only [Nat.cast_ofNat, show (6 : ℝ) + 1 = 7 by norm_num, hsqrt, one_mul,
    show (3 + 1) / 2 = 2 by decide, show (3 : ℕ) / 2 = 1 by decide] using h6

/-- Non-vacuity witness for Set 6 at `n = 6, m = 3` with non-symmetric complex entries. -/
theorem nonvacuity_set6_fin6_complex :
    let α : ℕ → ℂ := fun l ↦
      match l with
      | 0 => 3 - Complex.I | 1 => 1 + Complex.I | 2 => 2 | 3 => 1 - Complex.I | _ => 0
    let αhat : ℕ → ℂ := fun l ↦
      match l with | 1 => -4 * (1 + Complex.I) | 3 => -4 * (1 - Complex.I) | _ => 0
    altBanded 6 3 α αhat 0 1 ≠ altBanded 6 3 α αhat 1 0 ∧
    (∀ j : Fin 6, Module.End.HasEigenvector (Matrix.mulVecLin (altBanded 6 3 α αhat))
      (eigValSet6 6 3 α αhat j) (eigVecSet6 6 α αhat 1 j)) ∧
    LinearIndependent ℂ (eigVecSet6 6 α αhat 1) := by
  intro α αhat
  have h01 : altBanded 6 3 α αhat 0 1 = 2 * Complex.I := by
    simp only [altBanded_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp [α]; ring
  have h10 : altBanded 6 3 α αhat 1 0 = -8 * Complex.I := by
    simp only [altBanded_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp [αhat]; ring
  have hns : altBanded 6 3 α αhat 0 1 ≠ altBanded 6 3 α αhat 1 0 := by
    rw [h01, h10]; intro h; have him := congrArg Complex.im h; norm_num at him
  have hα1 : α 1 ≠ 0 := by intro h; have hre := congrArg Complex.re h; norm_num [α] at hre
  have hαhat1 : αhat 1 ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; norm_num [αhat] at hre
  have hprop : ∀ l ∈ Finset.Icc 1 3, Odd l → α 1 * αhat l = αhat 1 * α l := by
    intro l hl hodd
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · ring
    · exfalso; exact Nat.not_odd_iff_even.mpr (by decide) hodd
    · dsimp [α, αhat]; apply Complex.ext <;> norm_num
  exact ⟨hns, fun j ↦ (thm_set6 (n := 6) (m := 3) (by decide) ⟨by decide, by decide⟩
      hα1 hprop one_ne_zero j).2.2,
    linearIndependent_eigVecSet6 6 hα1 hαhat1 one_ne_zero⟩

end NonVacuity

end Papers.arxiv_2411_08239

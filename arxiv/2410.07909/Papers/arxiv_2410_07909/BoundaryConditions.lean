module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Over, Sergio Bengoechea, Peter
   Brearley, Sylvain Laizet, Thomas Rung, "Quantum Algorithm for the Advection-Diffusion
   Equation by Direct Block Encoding of the Time-Marching Operator", arXiv:2410.07909,
   https://arxiv.org/abs/2410.07909, DOI: https://doi.org/10.1103/d8hb-fv93. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07909.OneDimensional

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary Conditions: Reflection Subspace and Additional LCU Unitaries

This module formalizes both boundary-condition methodologies of Section II.E (`sec:boundary`,
`main.tex:293–301`) of `arXiv:2410.07909` (Over, Bengoechea, Brearley, Laizet, Rung):

1. **Methodology 1 — Extended periodic domain with reflection symmetry** (`main.tex:298`):
   Doubling an `N`-point domain to a `2 N`-point periodic domain using one additional ancilla qubit
   and a unitary reflection operator `R_±` prepares even-symmetric (homogeneous Neumann) or
   odd-symmetric (homogeneous Dirichlet) states. The `2 N`-point periodic diffusion operator
   preserves each symmetric subspace, and uncomputation by `R_±ᴴ` recovers the exact boundary
   time-marching operator on `|0⟩` with zero leakage into `|1⟩`, retaining exact `α = 1`
   subnormalization and linear `O(T)` simulation-time complexity.
2. **Methodology 2 — Additional pairs of LCU unitaries** (`main.tex:300`):
   Adjusting the boundary diagonal entries (`1 - 2 r_h ↦ 1 - r_h`) and cancelling the periodic
   corner entries (`r_h ↦ 0`) of the 1D diffusion matrix via two explicit pairs of unitary
   operators (`U₁₊, U₁₋` and `U₂₊, U₂₋`) weighted by `r_h / 2` yields the exact homogeneous
   Neumann operator, but increases the LCU subnormalization factor to `α = 1 + 2 r_h > 1`
   (for `0 < r_h < 1 / 2`), losing the direct `α = 1` block encoding.

## Main definitions

* `Papers.arxiv_2410_07909.reflectedDiffusionOp1D`,
  `Papers.arxiv_2410_07909.neumannDiffusionOp1D`,
  `Papers.arxiv_2410_07909.dirichletDiffusionOp1D`: 1D finite-domain diffusion operators with
  homogeneous Neumann and Dirichlet boundary conditions.
* `Papers.arxiv_2410_07909.reflectionUnitary`, `Papers.arxiv_2410_07909.doubledGridEquiv`:
  the 1-ancilla-qubit reflection unitary `R_±` and doubling equivalence `Bool × Fin N ≃ ZMod (2N)`.
* `Papers.arxiv_2410_07909.neumannDiagPlus`, `Papers.arxiv_2410_07909.neumannDiagMinus`,
  `Papers.arxiv_2410_07909.neumannCornerPlus`, `Papers.arxiv_2410_07909.neumannCornerMinus`:
  the two pairs of LCU correction unitaries for homogeneous Neumann boundaries.

## Main results

* `Papers.arxiv_2410_07909.reflectionUnitary_mem_unitaryGroup` and
  `Papers.arxiv_2410_07909.reflection_conjugate_exact` (with Neumann/Dirichlet corollaries):
  exact unitary conjugation of the `2 N`-point periodic diffusion operator to the `N`-point
  boundary operator with zero ancilla leakage, preserving `α = 1`.
* `Papers.arxiv_2410_07909.neumann_eq_periodic_add_two_pairs` and
  `Papers.arxiv_2410_07909.neumann_lcu_subnormalization`: exact two-pair unitary decomposition
  of the homogeneous Neumann operator and proof that its LCU subnormalization is
  `α = 1 + 2 r_h > 1`.
-/

public section

namespace Papers.arxiv_2410_07909

open Matrix Cslib.Quantum
open scoped Matrix

section BoundaryOperators

/-- Periodic 1D diffusion operator `A_per` on `Fin N` (`N ≥ 2`): `(1 - 2 r_h) I + r_h Sᴴ + r_h S`
with wrap-around between `0` and `N - 1`. -/
noncomputable def periodicDiffusionFin (N : ℕ) (r_h : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j =>
    (if i = j then ((1 - 2 * r_h : ℝ) : ℂ) else 0) +
      (if (i.1 + 1) % N = j.1 then (r_h : ℂ) else 0) +
      (if (j.1 + 1) % N = i.1 then (r_h : ℂ) else 0)

/-- Unified 1D diffusion operator with reflection parity `sign ∈ {1, -1}` at both endpoints
(`sign = 1` for homogeneous Neumann, `sign = -1` for homogeneous Dirichlet). -/
noncomputable def reflectedDiffusionOp1D (N : ℕ) (r_h sign : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j =>
    (if i = j then ((1 - 2 * r_h : ℝ) : ℂ) else 0) +
      (if i.1 = 0 then (if j = i then ((sign * r_h : ℝ) : ℂ) else 0)
        else if j.1 + 1 = i.1 then (r_h : ℂ) else 0) +
      (if i.1 + 1 = N then (if j = i then ((sign * r_h : ℝ) : ℂ) else 0)
        else if i.1 + 1 = j.1 then (r_h : ℂ) else 0)

/-- One-dimensional homogeneous Neumann (insulated boundary) diffusion operator (`sign = 1`,
Section II.E, `main.tex:300`). -/
noncomputable def neumannDiffusionOp1D (N : ℕ) (r_h : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  reflectedDiffusionOp1D N r_h 1

/-- One-dimensional homogeneous Dirichlet (odd-reflection boundary) diffusion operator
(`sign = -1`, Section II.E, `main.tex:298`). -/
noncomputable def dirichletDiffusionOp1D (N : ℕ) (r_h : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  reflectedDiffusionOp1D N r_h (-1)

/-- First boundary row of `neumannDiffusionOp1D N r_h` (`N ≥ 2`) is `[1 - r_h, r_h, 0, ..., 0]`
(`main.tex:300`). -/
theorem neumannDiffusionOp1D_row_zero {N : ℕ} (hN : 2 ≤ N) (r_h : ℝ) (j : Fin N) :
    neumannDiffusionOp1D N r_h ⟨0, by omega⟩ j =
      if j.1 = 0 then ((1 - r_h : ℝ) : ℂ)
      else if j.1 = 1 then (r_h : ℂ)
      else 0 := by
  simp only [neumannDiffusionOp1D, reflectedDiffusionOp1D, Matrix.of_apply, one_mul]
  have hne : ¬ (0 + 1 = N) := by omega
  simp only [hne, ite_false, ite_true, zero_add]
  by_cases hj0 : j.1 = 0
  · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hjeq]
    simp only [ite_true, Nat.one_ne_zero, ite_false, add_zero]
    push_cast
    ring
  · have hjne : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
    simp only [hj0, hjne, hjne.symm, ite_false, zero_add]
    by_cases hj1 : j.1 = 1
    · simp [hj1]
    · have h1j : ¬ 1 = j.1 := Ne.symm hj1
      simp [hj1, h1j]

/-- Action of `reflectedDiffusionOp1D N r_h sign` on a vector `φ : Fin N → ℂ`. -/
theorem reflectedDiffusionOp1D_mulVec {N : ℕ} (r_h sign : ℝ)
    (φ : Fin N → ℂ) (i : Fin N) :
    (reflectedDiffusionOp1D N r_h sign *ᵥ φ) i =
      ((1 - 2 * r_h : ℝ) : ℂ) * φ i +
        (if _ : i.1 = 0 then ((sign * r_h : ℝ) : ℂ) * φ i
          else (r_h : ℂ) * φ ⟨i.1 - 1, by omega⟩) +
        (if _ : i.1 + 1 = N then ((sign * r_h : ℝ) : ℂ) * φ i
          else (r_h : ℂ) * φ ⟨i.1 + 1, by omega⟩) := by
  simp only [Matrix.mulVec, dotProduct, reflectedDiffusionOp1D, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib]
  have h1 : ∑ j : Fin N, (if i = j then ((1 - 2 * r_h : ℝ) : ℂ) else 0) * φ j =
      ((1 - 2 * r_h : ℝ) : ℂ) * φ i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h2 : ∑ j : Fin N,
      (if i.1 = 0 then (if j = i then ((sign * r_h : ℝ) : ℂ) else 0)
        else if j.1 + 1 = i.1 then (r_h : ℂ) else 0) * φ j =
      if hi0 : i.1 = 0 then ((sign * r_h : ℝ) : ℂ) * φ i
      else (r_h : ℂ) * φ ⟨i.1 - 1, by omega⟩ := by
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ite_true, dite_true]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [hi0, ite_false, dite_false]
      rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · have hpred : (⟨i.1 - 1, by omega⟩ : Fin N).1 + 1 = i.1 := by dsimp; omega
        simp [hpred]
      · intro j _ hj
        have hne : ¬ j.1 + 1 = i.1 := fun h => hj (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : ∑ j : Fin N,
      (if i.1 + 1 = N then (if j = i then ((sign * r_h : ℝ) : ℂ) else 0)
        else if i.1 + 1 = j.1 then (r_h : ℂ) else 0) * φ j =
      if hiN : i.1 + 1 = N then ((sign * r_h : ℝ) : ℂ) * φ i
      else (r_h : ℂ) * φ ⟨i.1 + 1, by omega⟩ := by
    by_cases hiN : i.1 + 1 = N
    · simp only [hiN, ite_true, dite_true]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [hiN, ite_false, dite_false]
      rw [Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
      · simp
      · intro j _ hj
        have hne : ¬ i.1 + 1 = j.1 := fun h => hj (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, h3]

end BoundaryOperators

section ReflectionMethod

/-- Bijection between the doubled register `Bool × Fin N` (1 reflection ancilla + `N` grid points)
and the `2 N`-point periodic domain `ZMod (2 * N)`: `(false, m) ↦ m`, `(true, m) ↦ N + m`. -/
def doubledGridEquiv (N : ℕ) [NeZero N] : Bool × Fin N ≃ ZMod (2 * N) where
  toFun p := match p.1 with
    | false => (p.2.1 : ZMod (2 * N))
    | true => ((N + p.2.1 : ℕ) : ZMod (2 * N))
  invFun z :=
    if h : z.val < N then (false, ⟨z.val, h⟩)
    else (true, ⟨z.val - N, by
      have hz := z.val_lt
      omega⟩)
  left_inv p := by
    have h2N : 0 < 2 * N := by have := NeZero.pos N; omega
    obtain ⟨b, m⟩ := p
    cases b
    · have hv : ((m.1 : ZMod (2 * N))).val = m.1 := by
        rw [ZMod.val_natCast (n := 2 * N) m.1, Nat.mod_eq_of_lt (by omega)]
      simp only [hv, m.2, dite_true]
    · have hv : (((N + m.1 : ℕ) : ZMod (2 * N))).val = N + m.1 := by
        rw [ZMod.val_natCast (n := 2 * N) (N + m.1), Nat.mod_eq_of_lt (by omega)]
      have hnot : ¬ N + m.1 < N := by omega
      simp only [hv, hnot, dite_false, Prod.mk.injEq, true_and]
      exact Fin.ext (by dsimp only; omega)
  right_inv z := by
    have hz : z.val < 2 * N := z.val_lt
    by_cases h : z.val < N
    · simp only [h, dite_true, ZMod.natCast_zmod_val]
    · simp only [h, dite_false]
      have hadd : N + (z.val - N) = z.val := by omega
      rw [hadd, ZMod.natCast_zmod_val]

/-- The 1-ancilla-qubit unitary reflection operator `R_±` on `Bool × Fin N` (Section II.E,
`main.tex:298`): maps `|0⟩ ⊗ |m⟩ ↦ (1/√2)(|0⟩ ⊗ |m⟩ + sign • |1⟩ ⊗ |m.rev⟩)` and
`|1⟩ ⊗ |m⟩ ↦ (1/√2)(|0⟩ ⊗ |m⟩ - sign • |1⟩ ⊗ |m.rev⟩)`. -/
noncomputable def reflectionUnitary (N : ℕ) (sign : ℝ) :
    Matrix (Bool × Fin N) (Bool × Fin N) ℂ :=
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  Matrix.of fun p q =>
    match p.1, q.1 with
    | false, false => if p.2 = q.2 then c else 0
    | false, true => if p.2 = q.2 then c else 0
    | true, false => if p.2 = q.2.rev then (sign : ℂ) * c else 0
    | true, true => if p.2 = q.2.rev then -(sign : ℂ) * c else 0

/-- `reflectionUnitary N sign` is unitary for `sign = 1` (even / Neumann) and `sign = -1`
(odd / Dirichlet). -/
theorem reflectionUnitary_mem_unitaryGroup (N : ℕ) {sign : ℝ} (hsign : sign ^ 2 = 1) :
    reflectionUnitary N sign ∈ Matrix.unitaryGroup (Bool × Fin N) ℂ := by
  have hc2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Complex.ofReal_ofNat]
  have hsignC : (sign : ℂ) * (sign : ℂ) = 1 := by exact_mod_cast (by simpa [pow_two] using hsign)
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
    reflectionUnitary, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Prod.mk.injEq]
  have hsum_id : ∀ (u v : ℂ),
      ∑ k : Fin N, (if k = i then u else 0) * (if k = j then v else 0) =
        if i = j then u * v else 0 := by
    intro u v
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsum_rev : ∀ (u v : ℂ),
      ∑ k : Fin N, (if k = i.rev then u else 0) * (if k = j.rev then v else 0) =
        if i = j then u * v else 0 := by
    intro u v
    rw [Finset.sum_eq_single i.rev]
    · simp only [ite_true]
      have hiff : i.rev = j.rev ↔ i = j := Fin.rev_inj
      by_cases hij : i = j
      · simp [hij]
      · have hne : i.rev ≠ j.rev := fun h => hij (hiff.mp h)
        simp [hij, hne]
    · intro k _ hki; simp [hki]
    · intro h; exact absurd (Finset.mem_univ i.rev) h
  cases a <;> cases b <;>
    simp only [Complex.star_def, map_inv₀, map_mul, map_neg, Complex.conj_ofReal,
      ite_false, true_and, false_and, reduceCtorEq,
      apply_ite (starRingEnd ℂ), map_zero, hsum_id, hsum_rev]
  · by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      calc
        _ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (1 + (sign : ℂ) * (sign : ℂ)) := by ring
        _ = (2 : ℂ)⁻¹ * (1 + 1) := by rw [hc2, hsignC]
        _ = 1 := by norm_num
    · simp [hij]
  · by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      calc
        _ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (1 - (sign : ℂ) * (sign : ℂ)) := by ring
        _ = (2 : ℂ)⁻¹ * (1 - 1) := by rw [hc2, hsignC]
        _ = 0 := by norm_num
    · simp [hij]
  · by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      calc
        _ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (1 - (sign : ℂ) * (sign : ℂ)) := by ring
        _ = (2 : ℂ)⁻¹ * (1 - 1) := by rw [hc2, hsignC]
        _ = 0 := by norm_num
    · simp [hij]
  · by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      calc
        _ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (1 + (sign : ℂ) * (sign : ℂ)) := by ring
        _ = (2 : ℂ)⁻¹ * (1 + 1) := by rw [hc2, hsignC]
        _ = 1 := by norm_num
    · simp [hij]

/-- The `2 N`-point periodic pure-diffusion operator transported to `Bool × Fin N` via
`doubledGridEquiv N`. -/
noncomputable def doubledPeriodicDiffusion (N : ℕ) [NeZero N] (r_h : ℝ) :
    Matrix (Bool × Fin N) (Bool × Fin N) ℂ :=
  Matrix.reindex (doubledGridEquiv N).symm (doubledGridEquiv N).symm
    (advectionDiffusionOp1D (2 * N) 0 r_h)

/-- **Exact Reflection Subspace Theorem** (Section II.E, Methodology 1, `main.tex:298`):
for `N ≥ 2` and `sign ∈ {1, -1}` (`sign ^ 2 = 1`), conjugating the `2 N`-point periodic diffusion
operator by the 1-ancilla-qubit reflection unitary `R_±` maps `|0⟩ ⊗ φ` to
`|0⟩ ⊗ (reflectedDiffusionOp1D N r_h sign *ᵥ φ)` with zero leakage into `|1⟩`. Hence combining
with the periodic `α = 1` block encoding preserves `α = 1` and linear `O(T)` time scaling. -/
theorem reflection_conjugate_exact {N : ℕ} [NeZero N] (hN : 2 ≤ N) (r_h : ℝ)
    {sign : ℝ} (hsign : sign ^ 2 = 1) (φ : EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((reflectionUnitary N sign)ᴴ * doubledPeriodicDiffusion N r_h * reflectionUnitary N sign)
        (prodState (ket false) φ) =
      prodState (ket false)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (reflectedDiffusionOp1D N r_h sign) φ) := by
  have : NeZero (2 * N) := ⟨by omega⟩
  let c : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  have hc2 : c * c = (2 : ℂ)⁻¹ := by
    simp only [c]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Complex.ofReal_ofNat]
  have hsignC : (sign : ℂ) * (sign : ℂ) = 1 := by exact_mod_cast (by simpa [pow_two] using hsign)
  -- Step 1: Compute `ψ := R_± (|0⟩ ⊗ φ)`: even/odd symmetric on `Bool × Fin N`
  let ψ : Bool × Fin N → ℂ := fun p =>
    match p.1 with
    | false => c * φ.ofLp p.2
    | true => (sign : ℂ) * c * φ.ofLp p.2.rev
  have hR_apply : reflectionUnitary N sign *ᵥ (prodState (ket false) φ).ofLp = ψ := by
    ext ⟨a, i⟩
    simp only [Matrix.mulVec, dotProduct, prodState_apply, ket_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, reduceCtorEq, ite_false, ite_true, zero_mul, one_mul, mul_zero,
      Finset.sum_const_zero, zero_add, reflectionUnitary, Matrix.of_apply, ψ]
    cases a
    · rw [Finset.sum_eq_single i]
      · simp [c]
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [Finset.sum_eq_single i.rev]
      · simp [c, Fin.rev_rev]
      · intro k _ hki
        have hne : i ≠ k.rev := fun h => hki (by rw [h, Fin.rev_rev])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ i.rev) h
  -- Step 2: Compute `A_2N ψ`: preserves symmetry and applies `reflectedDiffusionOp1D`
  let χ : Fin N → ℂ := reflectedDiffusionOp1D N r_h sign *ᵥ φ.ofLp
  let ψ' : Bool × Fin N → ℂ := fun p =>
    match p.1 with
    | false => c * χ p.2
    | true => (sign : ℂ) * c * χ p.2.rev
  have hA_apply : doubledPeriodicDiffusion N r_h *ᵥ ψ = ψ' := by
    -- Pull back via `e := doubledGridEquiv N`
    let e := doubledGridEquiv N
    have hmul_e : ∀ p : Bool × Fin N,
        (doubledPeriodicDiffusion N r_h *ᵥ ψ) p =
          (advectionDiffusionOp1D (2 * N) 0 r_h *ᵥ (ψ ∘ e.symm)) (e p) := by
      intro p
      simp only [doubledPeriodicDiffusion, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, Function.comp_apply]
      exact Fintype.sum_equiv e _ _ fun q => by simp [e]
    -- Helper: neighbors of `e (false, i)` and `e (true, i)` in `ZMod (2 * N)`
    have hval_false_sub : ∀ i : Fin N,
        (ψ ∘ e.symm) (e (false, i) - 1) =
          if i.1 = 0 then (sign : ℂ) * c * φ.ofLp i
          else c * φ.ofLp ⟨i.1 - 1, by omega⟩ := by
      intro i
      by_cases hi0 : i.1 = 0
      · have hprev : e (false, i) - 1 = e (true, ⟨N - 1, by omega⟩) := by
          simp only [e, doubledGridEquiv, Equiv.coe_fn_mk, hi0, Nat.cast_zero, zero_sub]
          have hsum : (N + (N - 1) : ℕ) + 1 = 2 * N := by omega
          have hmod : (((N + (N - 1) : ℕ) : ZMod (2 * N)) + 1) = 0 := by
            rw [← Nat.cast_one (R := ZMod (2 * N)), ← Nat.cast_add, hsum, ZMod.natCast_self]
          linear_combination -hmod
        rw [hprev, Function.comp_apply, e.symm_apply_apply]
        have hrev : (⟨N - 1, by omega⟩ : Fin N).rev = i :=
          Fin.ext (by simp only [Fin.val_rev]; omega)
        simp [ψ, hi0, hrev]
      · have hprev : e (false, i) - 1 = e (false, ⟨i.1 - 1, by omega⟩) := by
          simp only [e, doubledGridEquiv, Equiv.coe_fn_mk]
          have hadd : (i.1 - 1 : ℕ) + 1 = i.1 := by omega
          have := congrArg (fun k : ℕ => (k : ZMod (2 * N))) hadd
          simp only [Nat.cast_add, Nat.cast_one] at this
          linear_combination -this
        rw [hprev, Function.comp_apply, e.symm_apply_apply]
        simp [ψ, hi0]
    have hval_false_add : ∀ i : Fin N,
        (ψ ∘ e.symm) (e (false, i) + 1) =
          if _ : i.1 + 1 = N then (sign : ℂ) * c * φ.ofLp i
          else c * φ.ofLp ⟨i.1 + 1, by omega⟩ := by
      intro i
      by_cases hiN : i.1 + 1 = N
      · have hnext : e (false, i) + 1 = e (true, ⟨0, by omega⟩) := by
          simp only [e, doubledGridEquiv, Equiv.coe_fn_mk, add_zero]
          have := congrArg (fun k : ℕ => (k : ZMod (2 * N))) hiN
          simpa using this
        rw [hnext, Function.comp_apply, e.symm_apply_apply]
        have hrev : (⟨0, by omega⟩ : Fin N).rev = i :=
          Fin.ext (by simp only [Fin.val_rev]; omega)
        simp only [ψ, hiN, dite_true, hrev]
      · have hnext : e (false, i) + 1 = e (false, ⟨i.1 + 1, by omega⟩) := by
          simp [e, doubledGridEquiv]
        rw [hnext, Function.comp_apply, e.symm_apply_apply]
        simp [ψ, hiN]
    have hval_true_sub : ∀ i : Fin N,
        (ψ ∘ e.symm) (e (true, i) - 1) =
          if i.1 = 0 then c * φ.ofLp i.rev
          else (sign : ℂ) * c * φ.ofLp (⟨i.1 - 1, by omega⟩ : Fin N).rev := by
      intro i
      by_cases hi0 : i.1 = 0
      · have hprev : e (true, i) - 1 = e (false, ⟨N - 1, by omega⟩) := by
          simp only [e, doubledGridEquiv, Equiv.coe_fn_mk, hi0, add_zero]
          have hadd : (N - 1 : ℕ) + 1 = N := by omega
          have := congrArg (fun k : ℕ => (k : ZMod (2 * N))) hadd
          simp only [Nat.cast_add, Nat.cast_one] at this
          linear_combination -this
        rw [hprev, Function.comp_apply, e.symm_apply_apply]
        have hrev : i.rev = ⟨N - 1, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_rev]; omega)
        simp [ψ, hi0, hrev]
      · have hprev : e (true, i) - 1 = e (true, ⟨i.1 - 1, by omega⟩) := by
          simp only [e, doubledGridEquiv, Equiv.coe_fn_mk, Nat.cast_add]
          have hadd : (N + (i.1 - 1) : ℕ) + 1 = N + i.1 := by omega
          have := congrArg (fun k : ℕ => (k : ZMod (2 * N))) hadd
          simp only [Nat.cast_add, Nat.cast_one] at this
          linear_combination -this
        rw [hprev, Function.comp_apply, e.symm_apply_apply]
        simp [ψ, hi0]
    have hval_true_add : ∀ i : Fin N,
        (ψ ∘ e.symm) (e (true, i) + 1) =
          if _ : i.1 + 1 = N then c * φ.ofLp i.rev
          else (sign : ℂ) * c * φ.ofLp (⟨i.1 + 1, by omega⟩ : Fin N).rev := by
      intro i
      by_cases hiN : i.1 + 1 = N
      · have hnext : e (true, i) + 1 = e (false, ⟨0, by omega⟩) := by
          simp only [e, doubledGridEquiv, Equiv.coe_fn_mk, Nat.cast_zero]
          have hsum : (N + i.1 : ℕ) + 1 = 2 * N := by omega
          have := congrArg (fun k : ℕ => (k : ZMod (2 * N))) hsum
          simpa [ZMod.natCast_self] using this
        rw [hnext, Function.comp_apply, e.symm_apply_apply]
        have hrev : i.rev = ⟨0, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_rev]; omega)
        simp [ψ, hiN, hrev]
      · have hnext : e (true, i) + 1 = e (true, ⟨i.1 + 1, by omega⟩) := by
          simp only [e, doubledGridEquiv, Equiv.coe_fn_mk]
          have hadd : (N + i.1 : ℕ) + 1 = N + (i.1 + 1) := by omega
          have := congrArg (fun k : ℕ => (k : ZMod (2 * N))) hadd
          simpa using this
        rw [hnext, Function.comp_apply, e.symm_apply_apply]
        simp [ψ, hiN]
    have h1N : ¬ (1 : ℕ) = N := by omega
    ext ⟨a, i⟩
    rw [hmul_e, advectionDiffusionOp1D_mulVec]
    simp only [zero_div, add_zero, sub_zero]
    cases a
    · rw [hval_false_sub i, hval_false_add i]
      simp only [Function.comp_apply, e.symm_apply_apply, ψ, ψ', χ, reflectedDiffusionOp1D_mulVec]
      by_cases hi0 : i.1 = 0 <;> by_cases hiN : i.1 + 1 = N
      · omega
      · simp only [hi0, zero_add, h1N, ite_true, dite_true, dite_false]
        push_cast; ring
      · simp only [hi0, hiN, ite_false, dite_true, dite_false]
        push_cast; ring
      · simp only [hi0, hiN, ite_false, dite_false]
        push_cast; ring
    · rw [hval_true_sub i, hval_true_add i]
      simp only [Function.comp_apply, e.symm_apply_apply, ψ, ψ', χ, reflectedDiffusionOp1D_mulVec]
      have hrev0 : i.rev.1 = 0 ↔ i.1 + 1 = N := by simp only [Fin.val_rev]; omega
      have hrevN : i.rev.1 + 1 = N ↔ i.1 = 0 := by simp only [Fin.val_rev]; omega
      by_cases hi0 : i.1 = 0 <;> by_cases hiN : i.1 + 1 = N
      · omega
      · have h1 : ¬ i.rev.1 = 0 := fun h => hiN (hrev0.mp h)
        have h2 : i.rev.1 + 1 = N := hrevN.mpr hi0
        have hidx : (⟨i.rev.1 - 1, by omega⟩ : Fin N) = (⟨i.1 + 1, by omega⟩ : Fin N).rev :=
          Fin.ext (by simp only [Fin.val_rev]; omega)
        simp only [hi0, zero_add, h1N, h1, h2, ite_true, dite_true, dite_false, hidx]
        push_cast
        linear_combination (r_h : ℂ) * c * φ.ofLp i.rev * hsignC.symm
      · have h1 : i.rev.1 = 0 := hrev0.mpr hiN
        have hidx : (⟨1, by omega⟩ : Fin N) = (⟨i.1 - 1, by omega⟩ : Fin N).rev :=
          Fin.ext (by simp only [Fin.val_rev]; omega)
        simp only [hi0, hiN, h1, zero_add, h1N, ite_false, dite_true, dite_false, hidx]
        push_cast
        linear_combination (r_h : ℂ) * c * φ.ofLp i.rev * hsignC.symm
      · have h1 : ¬ i.rev.1 = 0 := fun h => hiN (hrev0.mp h)
        have h2 : ¬ i.rev.1 + 1 = N := fun h => hi0 (hrevN.mp h)
        have hidx1 : (⟨i.rev.1 - 1, by omega⟩ : Fin N) = (⟨i.1 + 1, by omega⟩ : Fin N).rev :=
          Fin.ext (by simp only [Fin.val_rev]; omega)
        have hidx2 : (⟨i.rev.1 + 1, by omega⟩ : Fin N) = (⟨i.1 - 1, by omega⟩ : Fin N).rev :=
          Fin.ext (by simp only [Fin.val_rev]; omega)
        simp only [hi0, hiN, h1, h2, ite_false, dite_false, hidx1, hidx2]
        push_cast
        ring
  -- Step 3: Uncompute with `R_±ᴴ`: maps `ψ'` to `|0⟩ ⊗ χ` with zero amplitude in `|1⟩`
  ext ⟨a, i⟩
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hR_apply, hA_apply, prodState_apply, ket_apply, Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, reflectionUnitary, Matrix.of_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, ψ']
  cases a
  · simp only [ite_true, one_mul, Complex.star_def, apply_ite (starRingEnd ℂ), map_zero,
      map_mul, map_inv₀, Complex.conj_ofReal]
    rw [Finset.sum_eq_single i.rev, Finset.sum_eq_single i]
    · simp only [ite_true, Fin.rev_rev]
      calc
        _ = (c * c) * (1 + (sign : ℂ) * (sign : ℂ)) * χ i := by simp only [c]; ring
        _ = (2 : ℂ)⁻¹ * (1 + 1) * χ i := by rw [hc2, hsignC]
        _ = χ i := by ring
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ i) h
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ i.rev) h
  · simp only [ite_false, zero_mul, reduceCtorEq, Complex.star_def, apply_ite (starRingEnd ℂ),
      map_zero, map_mul, map_neg, map_inv₀, Complex.conj_ofReal]
    rw [Finset.sum_eq_single i.rev, Finset.sum_eq_single i]
    · simp only [ite_true, Fin.rev_rev]
      calc
        _ = (c * c) * (1 - (sign : ℂ) * (sign : ℂ)) * χ i := by simp only [c]; ring
        _ = (2 : ℂ)⁻¹ * (1 - 1) * χ i := by rw [hc2, hsignC]
        _ = 0 := by ring
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ i) h
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ i.rev) h

/-- Corollary of Methodology 1 for homogeneous Neumann boundary conditions (`sign = 1`, Fig. 1c
& `main.tex:298`). -/
theorem reflection_neumann_exact {N : ℕ} [NeZero N] (hN : 2 ≤ N) (r_h : ℝ)
    (φ : EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((reflectionUnitary N 1)ᴴ * doubledPeriodicDiffusion N r_h * reflectionUnitary N 1)
        (prodState (ket false) φ) =
      prodState (ket false)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (neumannDiffusionOp1D N r_h) φ) :=
  reflection_conjugate_exact hN r_h (by norm_num) φ

/-- Corollary of Methodology 1 for homogeneous Dirichlet boundary conditions (`sign = -1`,
`main.tex:298`). -/
theorem reflection_dirichlet_exact {N : ℕ} [NeZero N] (hN : 2 ≤ N) (r_h : ℝ)
    (φ : EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((reflectionUnitary N (-1))ᴴ * doubledPeriodicDiffusion N r_h * reflectionUnitary N (-1))
        (prodState (ket false) φ) =
      prodState (ket false)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (dirichletDiffusionOp1D N r_h) φ) :=
  reflection_conjugate_exact hN r_h (by norm_num) φ

end ReflectionMethod

section AdditionalLCUUnitaries

/-- Pair 1, first unitary `U₁₊ = I` for diagonal boundary correction (`main.tex:300`). -/
def neumannDiagPlus (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  1

/-- Pair 1, second unitary `U₁₋ = diag(1, -1, ..., -1, 1)` (`main.tex:300`): negative identity
with boundary values `+1`, so `U₁₊ + U₁₋ = diag(2, 0, ..., 0, 2)`. -/
def neumannDiagMinus (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i : Fin N => if i.1 = 0 ∨ i.1 + 1 = N then (1 : ℂ) else -1

/-- Endpoint-swap involution on `Fin N`: swaps `0 ↔ N - 1` and fixes interior points. -/
private def swapEndpoints (N : ℕ) (i : Fin N) : Fin N :=
  if h0 : i.1 = 0 then ⟨N - 1, by omega⟩
  else if hN : i.1 + 1 = N then ⟨0, by omega⟩
  else i

private lemma swapEndpoints_involutive (N : ℕ) (i : Fin N) :
    swapEndpoints N (swapEndpoints N i) = i := by
  by_cases h1 : N = 1
  · subst h1; exact Subsingleton.elim _ _
  · by_cases h0 : i.1 = 0
    · have hN1 : ¬ (N - 1 = 0) := by omega
      have hN2 : (N - 1) + 1 = N := by omega
      simp only [swapEndpoints, h0, dite_true, hN1, hN2, dite_false]
      exact Fin.ext (by dsimp only; omega)
    · by_cases hN : i.1 + 1 = N
      · simp only [swapEndpoints, h0, hN, dite_false, dite_true]
        exact Fin.ext (by dsimp only; omega)
      · simp [swapEndpoints, h0, hN]

/-- Pair 2, first unitary `U₂₊`: `-1` on the corner swap `(0, N-1)`, `(N-1, 0)` and `-1` on the
interior diagonal (`main.tex:300`). -/
def neumannCornerPlus (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if swapEndpoints N i = j then (-1 : ℂ) else 0

/-- Pair 2, second unitary `U₂₋`: `-1` on the corner swap `(0, N-1)`, `(N-1, 0)` and `+1` on the
interior diagonal (`main.tex:300`), so `U₂₊ + U₂₋` cancels the periodic corners with `-2`. -/
def neumannCornerMinus (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j =>
    if swapEndpoints N i = j then
      (if i.1 = 0 ∨ i.1 + 1 = N then (-1 : ℂ) else 1)
    else 0

/-- All four Neumann boundary correction operators `U₁₊, U₁₋, U₂₊, U₂₋` are unitary
(`main.tex:300`). -/
theorem neumann_correction_unitaries_mem_unitaryGroup (N : ℕ) :
    neumannDiagPlus N ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      neumannDiagMinus N ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      neumannCornerPlus N ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      neumannCornerMinus N ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  refine ⟨Submonoid.one_mem _, ?_, ?_, ?_⟩
  · have hH : (neumannDiagMinus N).IsHermitian := by
      change (neumannDiagMinus N)ᴴ = neumannDiagMinus N
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hb : i.1 = 0 ∨ i.1 + 1 = N <;> simp [neumannDiagMinus, hb]
      · simp [neumannDiagMinus, conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
          Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    have h2 : neumannDiagMinus N * neumannDiagMinus N = 1 := by
      rw [neumannDiagMinus, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hb : i.1 = 0 ∨ i.1 + 1 = N <;> simp [hb]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    exact hH.mem_unitaryGroup_of_mul_self h2
  · have hH : (neumannCornerPlus N).IsHermitian := by
      change (neumannCornerPlus N)ᴴ = neumannCornerPlus N
      ext i j
      have hiff : swapEndpoints N j = i ↔ swapEndpoints N i = j := by
        constructor <;> (intro h; rw [← h, swapEndpoints_involutive])
      by_cases h : swapEndpoints N i = j
      · simp [neumannCornerPlus, h, hiff.mpr h]
      · have h' : ¬ swapEndpoints N j = i := fun h2 => h (hiff.mp h2)
        simp [neumannCornerPlus, h, h']
    have h2 : neumannCornerPlus N * neumannCornerPlus N = 1 := by
      ext i j
      simp only [Matrix.mul_apply, neumannCornerPlus, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (swapEndpoints N i)]
      · simp [swapEndpoints_involutive]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hH.mem_unitaryGroup_of_mul_self h2
  · have hH : (neumannCornerMinus N).IsHermitian := by
      change (neumannCornerMinus N)ᴴ = neumannCornerMinus N
      ext i j
      have hiff : swapEndpoints N j = i ↔ swapEndpoints N i = j := by
        constructor <;> (intro h; rw [← h, swapEndpoints_involutive])
      have hb_iff : swapEndpoints N i = j →
          ((j.1 = 0 ∨ j.1 + 1 = N) ↔ (i.1 = 0 ∨ i.1 + 1 = N)) := by
        intro h; subst h
        by_cases h1 : N = 1
        · subst h1; omega
        · by_cases h0 : i.1 = 0
          · simp [swapEndpoints, h0]; omega
          · by_cases hN : i.1 + 1 = N
            · simp [swapEndpoints, h0, hN]
            · simp [swapEndpoints, h0, hN]
      by_cases h : swapEndpoints N i = j
      · have h' := hiff.mpr h
        by_cases hb : i.1 = 0 ∨ i.1 + 1 = N
        · simp [neumannCornerMinus, h, h', hb, (hb_iff h).mpr hb]
        · have hb' : ¬ (j.1 = 0 ∨ j.1 + 1 = N) := fun h2 => hb ((hb_iff h).mp h2)
          simp [neumannCornerMinus, h, h', hb, hb']
      · have h' : ¬ swapEndpoints N j = i := fun h2 => h (hiff.mp h2)
        simp [neumannCornerMinus, h, h']
    have h2 : neumannCornerMinus N * neumannCornerMinus N = 1 := by
      ext i j
      simp only [Matrix.mul_apply, neumannCornerMinus, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (swapEndpoints N i)]
      · simp only [ite_true, swapEndpoints_involutive]
        by_cases hij : i = j
        · subst hij
          have hb_iff : ((swapEndpoints N i).1 = 0 ∨ (swapEndpoints N i).1 + 1 = N) ↔
              (i.1 = 0 ∨ i.1 + 1 = N) := by
            by_cases h1 : N = 1
            · subst h1; omega
            · by_cases h0 : i.1 = 0
              · simp [swapEndpoints, h0]; omega
              · by_cases hN : i.1 + 1 = N
                · simp [swapEndpoints, h0, hN]
                · simp [swapEndpoints, h0, hN]
          by_cases hb : i.1 = 0 ∨ i.1 + 1 = N <;> simp [hb, hb_iff.mpr, hb_iff]
        · simp [hij]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hH.mem_unitaryGroup_of_mul_self h2

/-- Pair 1 sums to a zero matrix with boundary diagonal entries `2` (`main.tex:300`). -/
theorem neumannDiagPlus_add_minus (N : ℕ) (i j : Fin N) :
    (neumannDiagPlus N + neumannDiagMinus N) i j =
      if i = j ∧ (i.1 = 0 ∨ i.1 + 1 = N) then (2 : ℂ) else 0 := by
  simp only [Matrix.add_apply, neumannDiagPlus, neumannDiagMinus, Matrix.one_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hb : i.1 = 0 ∨ i.1 + 1 = N <;> simp [hb]
    norm_num
  · simp [hij]

/-- Pair 2 sums to `-2` on the periodic corners `(0, N - 1)` and `(N - 1, 0)` and `0` elsewhere
for `N ≥ 2` (`main.tex:300`). -/
theorem neumannCornerPlus_add_minus {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    (neumannCornerPlus N + neumannCornerMinus N) i j =
      if (i.1 = 0 ∧ j.1 + 1 = N) ∨ (i.1 + 1 = N ∧ j.1 = 0) then (-2 : ℂ) else 0 := by
  simp only [Matrix.add_apply, neumannCornerPlus, neumannCornerMinus, Matrix.of_apply]
  by_cases h0 : i.1 = 0
  · have hsw : swapEndpoints N i = ⟨N - 1, by omega⟩ := by simp [swapEndpoints, h0]
    rw [hsw]
    have hiff : (⟨N - 1, by omega⟩ : Fin N) = j ↔ j.1 + 1 = N := by
      constructor
      · intro h; rw [← h]; dsimp; omega
      · intro h; exact Fin.ext (by dsimp; omega)
    have h1N : ¬ (1 : ℕ) = N := by omega
    by_cases hj : j.1 + 1 = N
    · simp [h0, hj, hiff.mpr hj]
      norm_num
    · simp [h0, h1N, hj, hiff]
  · by_cases hN1 : i.1 + 1 = N
    · have hsw : swapEndpoints N i = ⟨0, by omega⟩ := by simp [swapEndpoints, h0, hN1]
      rw [hsw]
      have hiff : (⟨0, by omega⟩ : Fin N) = j ↔ j.1 = 0 := by
        constructor
        · intro h; rw [← h]
        · intro h; exact Fin.ext (by dsimp; omega)
      by_cases hj : j.1 = 0
      · simp [h0, hN1, hj, hiff.mpr hj]
        norm_num
      · simp [h0, hN1, hj, hiff]
    · have hsw : swapEndpoints N i = i := by simp [swapEndpoints, h0, hN1]
      rw [hsw]
      by_cases hij : i = j
      · subst hij; simp [h0, hN1]
      · simp [h0, hN1, hij]

/-- **Homogeneous Neumann Two-Pair Unitary Decomposition** (Section II.E, Methodology 2,
`main.tex:300`): for `N ≥ 2`, adding `(r_h / 2) • (U₁₊ + U₁₋ + U₂₊ + U₂₋)` to the periodic
diffusion operator yields `neumannDiffusionOp1D N r_h` identically. -/
theorem neumann_eq_periodic_add_two_pairs {N : ℕ} (hN : 2 ≤ N) (r_h : ℝ) :
    neumannDiffusionOp1D N r_h =
      periodicDiffusionFin N r_h +
        ((r_h / 2 : ℝ) : ℂ) •
          ((neumannDiagPlus N + neumannDiagMinus N) +
            (neumannCornerPlus N + neumannCornerMinus N)) := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    neumannDiagPlus_add_minus, neumannCornerPlus_add_minus hN]
  simp only [neumannDiffusionOp1D, reflectedDiffusionOp1D, periodicDiffusionFin, Matrix.of_apply,
    one_mul]
  have hmod_add : ∀ a : Fin N,
      (a.1 + 1) % N = if a.1 + 1 = N then 0 else a.1 + 1 := by
    intro a
    by_cases ha : a.1 + 1 = N
    · simp [ha]
    · simp [ha, Nat.mod_eq_of_lt (by omega : a.1 + 1 < N)]
  rw [hmod_add i, hmod_add j]
  have h1N : ¬ (1 : ℕ) = N := by omega
  by_cases hi0 : i.1 = 0
  · have hmod_j : ((if j.1 + 1 = N then 0 else j.1 + 1) = 0) ↔ j.1 + 1 = N := by
      by_cases h : j.1 + 1 = N <;> simp [h]
    simp only [hi0, zero_add, h1N, ite_true, ite_false, and_true, true_and, false_and,
      or_false, hmod_j]
    have hji : (j = i) ↔ (i = j) := eq_comm
    simp only [hji]
    by_cases hij : i = j
    · have hjN : ¬ j.1 + 1 = N := by subst hij; omega
      simp only [hij, hjN, ite_true, ite_false, add_zero]
      push_cast; ring
    · by_cases hjN : j.1 + 1 = N
      · simp only [hij, hjN, ite_true, ite_false, zero_add]
        push_cast; ring
      · simp only [hij, hjN, ite_false, zero_add, add_zero, mul_zero]
  · by_cases hiN : i.1 + 1 = N
    · have hmod_j : ((if j.1 + 1 = N then 0 else j.1 + 1) = i.1) ↔ j.1 + 1 = i.1 := by
        by_cases h : j.1 + 1 = N
        · have hne : ¬ (0 : ℕ) = i.1 := by omega
          have hNi : ¬ N = i.1 := by omega
          simp [h, hne, hNi]
        · simp [h]
      simp only [hi0, hiN, ite_true, ite_false, or_true, and_true, true_and, false_and, false_or,
        hmod_j]
      have hji : (j = i) ↔ (i = j) := eq_comm
      have hj0_comm : (0 = j.1) ↔ (j.1 = 0) := eq_comm
      simp only [hji, hj0_comm]
      by_cases hij : i = j
      · have hj0 : ¬ j.1 = 0 := by subst hij; omega
        simp only [hij, hj0, ite_true, ite_false, add_zero]
        push_cast; ring
      · by_cases hj0 : j.1 = 0
        · simp only [hij, hj0, ite_true, ite_false, zero_add]
          push_cast; ring
        · simp only [hij, hj0, ite_false, zero_add, add_zero, mul_zero]
    · have hmod_j : ((if j.1 + 1 = N then 0 else j.1 + 1) = i.1) ↔ j.1 + 1 = i.1 := by
        by_cases h : j.1 + 1 = N
        · have hne : ¬ (0 : ℕ) = i.1 := by omega
          have hNi : ¬ N = i.1 := by omega
          simp [h, hne, hNi]
        · simp [h]
      simp only [hi0, hiN, ite_false, or_self, and_false, false_and, add_zero, mul_zero, hmod_j]
      ring

/-- **Loss of Direct Encoding in Methodology 2** (Section II.E, `main.tex:300`):
adding the four Neumann correction unitaries with weight `(r_h / 2) / (1 - 2 r_h)` each to the
scaled LCU sum gives total weight `(1 + 2 r_h) / (1 - 2 r_h)` and subnormalization
`α = (1 - 2 r_h) * ∑ κ = 1 + 2 r_h`, which strictly exceeds `1` for every `0 < r_h < 1 / 2`. -/
theorem neumann_lcu_subnormalization {r_h : ℝ} (hr0 : 0 < r_h) (hr1 : 2 * r_h < 1) :
    let sumKappa := (1 : ℝ) + 2 * r_h / (1 - 2 * r_h) + 4 * ((r_h / 2) / (1 - 2 * r_h))
    let α := (1 - 2 * r_h) * sumKappa
    sumKappa = (1 + 2 * r_h) / (1 - 2 * r_h) ∧ α = 1 + 2 * r_h ∧ 1 < α := by
  intro sumKappa α
  have hden : 1 - 2 * r_h ≠ 0 := by linarith
  have h1 : sumKappa = (1 + 2 * r_h) / (1 - 2 * r_h) := by
    dsimp only [sumKappa]
    field_simp [hden]
    ring
  have h2 : α = 1 + 2 * r_h := by
    dsimp only [α]
    rw [h1, mul_div_cancel₀ _ hden]
  exact ⟨h1, h2, by linarith⟩

end AdditionalLCUUnitaries

end Papers.arxiv_2410_07909

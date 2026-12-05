module

/- Source paper attribution (adapted work):
   Title: "Arbitrarily Finely Divisible Matrices"
   Authors: Priyanka Joshi, Helena Šmigoc (2024)
   Source: arXiv:2409.11125 (https://arxiv.org/abs/2409.11125)
   Copyright © 2024 Priyanka Joshi, Helena Šmigoc.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (CC BY 4.0, Section 5).
   Adaptation: Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Papers.arxiv_2409_11125.Basic

/-!
# Stochastic Roots of 2 × 2 Matrices (`arXiv:2409.11125`, Section 5)

Complete formalization of Section 5 of Priyanka Joshi and Helena Šmigoc,
*Arbitrarily Finely Divisible Matrices* (`arXiv:2409.11125`), inside
`namespace Papers.arxiv_2409_11125`:

1. **Parametric family `twoByTwoStochastic`**:
   `twoByTwoStochastic s t = ![![t, 1 - t], ![1 - s, s]]` for `s, t ∈ [0, 1)`, its row-stochasticity
   and irreducibility, determinant `s + t - 1`, trace `s + t`, and characteristic polynomial
   `(X - 1) * (X - C (s + t - 1))`.
2. **Complete parameterization of 2 × 2 stochastic roots (`twoByTwoRoot`)**:
   Every row-stochastic matrix `B` satisfying `B ^ c = twoByTwoStochastic s t` (`s, t ∈ [0, 1)`,
   `1 ≤ c`) has the exact form `twoByTwoRoot s t B.det` with `B.det ^ c = s + t - 1`, and
   `twoByTwoRoot s t` defines a multiplicative semigroup homomorphism on `ℝ` (`a, b ↦ a * b`)
   whenever `s + t ≠ 2`.
3. **Logarithmic odd-root bound `oddRootBound`**:
   `oddRootBound s t = |Real.log |s + t - 1|| / |Real.log (1 - s) - Real.log (1 - t)|`, proved to
   satisfy `1 ≤ oddRootBound s t` whenever `s, t ∈ [0, 1)`, `s + t - 1 < 0`, and `s ≠ t`.
4. **Classification of `P_+(A)` and `L_+(A)`**:
   - Repaired classification of stochastic root exponents (handling both `i = 0` and `i ≥ 1` in
     the finite odd-exponent case), together with an explicit `s = 0, t = 1 / 2` witness with
     `stochasticRootExponents A = {1}`.
   - Singular 2 × 2 stochastic matrices (`s + t = 1`), showing `A ^ 2 = A`,
     `stochasticRootExponents A = posNat`, and `stochasticRootLimits A = {A}`.
   - Exhaustive classification of `stochasticRootLimits (twoByTwoStochastic s t)` and finiteness
     of `stochasticRootExponents (twoByTwoStochastic s t)` across `s, t ∈ [0, 1)`.

## Main declarations

* `twoByTwoStochastic`, `twoByTwoStochastic_mem_rowStochastic_iff`,
  `isIrreducible_twoByTwoStochastic_of_mem_Ico`, `det_twoByTwoStochastic`,
  `charpoly_twoByTwoStochastic`
* `twoByTwoRoot`, `twoByTwoRoot_pow`,
  `pow_eq_twoByTwoStochastic_iff`
* `oddRootBound`, `one_le_oddRootBound`
* `stochasticRootExponents_twoByTwoStochastic_eq_posNat_iff`,
  `stochasticRootExponents_twoByTwoStochastic_eq_odd_le_iff`,
  `exists_stochasticRootExponents_eq_odd_le_iff`,
  `stochasticRootExponents_twoByTwoStochastic_eq_odd_iff`,
  `twoByTwoStochastic_prop_hegunn`,
  `twoByTwoStochastic_zero_half_counterexample`
* `twoByTwoStochastic_singular_properties`
* `stochasticRootLimits_twoByTwoStochastic_eq_singleton_one_iff`,
  `stochasticRootLimits_twoByTwoStochastic_eq_pair_iff`,
  `stochasticRootLimits_twoByTwoStochastic_eq_singleton_cycle_iff`,
  `finite_stochasticRootExponents_twoByTwoStochastic_iff`,
  `twoByTwoStochastic_cor_limits`

## Source correspondence

Corresponds to `AFDmatrices.tex` (`arXiv:2409.11125`), Section 5:
* `\label{eq:2x2root}`: `twoByTwoRoot`, `twoByTwoRoot_pow`,
  `pow_eq_twoByTwoStochastic_iff`.
* `\label{eq:oddrootbound}`: `oddRootBound`, `one_le_oddRootBound`.
* Proposition `\label{prop:hegunn}`:
  `stochasticRootExponents_twoByTwoStochastic_eq_posNat_iff`,
  `stochasticRootExponents_twoByTwoStochastic_eq_odd_le_iff`,
  `exists_stochasticRootExponents_eq_odd_le_iff`,
  `stochasticRootExponents_twoByTwoStochastic_eq_odd_iff`,
  `twoByTwoStochastic_prop_hegunn`.
* Remark following Proposition `\label{prop:hegunn}`:
  `twoByTwoStochastic_singular_properties`.
* Corollary `\label{cor:2x2limits}`:
  `stochasticRootLimits_twoByTwoStochastic_eq_singleton_one_iff`,
  `stochasticRootLimits_twoByTwoStochastic_eq_pair_iff`,
  `stochasticRootLimits_twoByTwoStochastic_eq_singleton_cycle_iff`,
  `finite_stochasticRootExponents_twoByTwoStochastic_iff`,
  `twoByTwoStochastic_cor_limits`.

## Formalization Notes

In `arXiv:2409.11125`, Proposition `\label{prop:hegunn}`(2) states that
`P_+(A) = {1, 3, ..., 2i + 1}` for `i ∈ ℕ` (where `ℕ = {1, 2, ...}` per Section 2) when
`-1 < s + t - 1 < 0` and `s ≠ t`. However, when `1 ≤ b < 3` (for example `s = 0`, `t = 1 / 2`,
where `b = 1`), the matrix `A` has `P_+(A) = {1}`, corresponding to `i = 0 ∈ ℕ₀` rather than
`i ≥ 1`. This module formalizes the sharp repaired statement over `i : ℕ` (including `0`) and
certifies the boundary witness in `twoByTwoStochastic_zero_half_counterexample`.
-/

@[expose] public section

open Filter Matrix Polynomial
open scoped Matrix Topology

namespace Papers.arxiv_2409_11125

/-! ### 1. The 2 × 2 stochastic family and its spectral invariants -/

section TwoByTwoMatrix

/-- Parametric 2 × 2 row-stochastic matrix `[[t, 1 - t], [1 - s, s]]`. -/
def twoByTwoStochastic (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![t, 1 - t], ![1 - s, s]]

/-- Definitional expansion of `twoByTwoStochastic`. -/
theorem twoByTwoStochastic_def (s t : ℝ) :
    twoByTwoStochastic s t = Matrix.of ![![t, 1 - t], ![1 - s, s]] := rfl

@[simp, grind =]
theorem twoByTwoStochastic_apply_zero_zero (s t : ℝ) : twoByTwoStochastic s t 0 0 = t := rfl

@[simp, grind =]
theorem twoByTwoStochastic_apply_zero_one (s t : ℝ) :
    twoByTwoStochastic s t 0 1 = 1 - t := rfl

@[simp, grind =]
theorem twoByTwoStochastic_apply_one_zero (s t : ℝ) :
    twoByTwoStochastic s t 1 0 = 1 - s := rfl

@[simp, grind =]
theorem twoByTwoStochastic_apply_one_one (s t : ℝ) : twoByTwoStochastic s t 1 1 = s := rfl

/-- At `s = 0, t = 0`, `twoByTwoStochastic 0 0` equals `Matrix.directedCycle ℝ 2`. -/
theorem twoByTwoStochastic_zero_zero_eq_directedCycle :
    twoByTwoStochastic 0 0 = directedCycle ℝ 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [directedCycle_apply, Nat.ModEq]

/-- `twoByTwoStochastic s t` is row-stochastic iff `s ∈ [0, 1]` and `t ∈ [0, 1]`. -/
theorem twoByTwoStochastic_mem_rowStochastic_iff (s t : ℝ) :
    twoByTwoStochastic s t ∈ rowStochastic ℝ (Fin 2) ↔ s ∈ Set.Icc 0 1 ∧ t ∈ Set.Icc 0 1 := by
  rw [mem_rowStochastic_iff_sum]
  constructor
  · rintro ⟨hnn, _⟩
    have h00 : 0 ≤ twoByTwoStochastic s t 0 0 := hnn 0 0
    have h01 : 0 ≤ twoByTwoStochastic s t 0 1 := hnn 0 1
    have h10 : 0 ≤ twoByTwoStochastic s t 1 0 := hnn 1 0
    have h11 : 0 ≤ twoByTwoStochastic s t 1 1 := hnn 1 1
    simp only [twoByTwoStochastic_apply_zero_zero, twoByTwoStochastic_apply_zero_one,
      twoByTwoStochastic_apply_one_zero, twoByTwoStochastic_apply_one_one] at h00 h01 h10 h11
    exact ⟨⟨h11, by linarith⟩, ⟨h00, by linarith⟩⟩
  · rintro ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> dsimp only <;> simp <;> linarith
    · fin_cases i <;> simp [Fin.sum_univ_two]

theorem twoByTwoStochastic_mem_rowStochastic_of_mem_Ico {s t : ℝ} (hs : s ∈ Set.Ico 0 1)
    (ht : t ∈ Set.Ico 0 1) : twoByTwoStochastic s t ∈ rowStochastic ℝ (Fin 2) :=
  (twoByTwoStochastic_mem_rowStochastic_iff s t).mpr ⟨⟨hs.1, hs.2.le⟩, ⟨ht.1, ht.2.le⟩⟩

/-- Every 2 × 2 row-stochastic real matrix belongs to the `twoByTwoStochastic` family. -/
theorem eq_twoByTwoStochastic_of_mem_rowStochastic {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B ∈ rowStochastic ℝ (Fin 2)) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1, B = twoByTwoStochastic u v := by
  refine ⟨B 1 1, ⟨nonneg_of_mem_rowStochastic hB, le_one_of_mem_rowStochastic hB⟩,
    B 0 0, ⟨nonneg_of_mem_rowStochastic hB, le_one_of_mem_rowStochastic hB⟩, ?_⟩
  have h0 : B 0 0 + B 0 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_row_of_mem_rowStochastic hB 0
  have h1 : B 1 0 + B 1 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_row_of_mem_rowStochastic hB 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- When `s, t ∈ [0, 1)`, `twoByTwoStochastic s t` is irreducible. -/
theorem isIrreducible_twoByTwoStochastic_of_mem_Ico {s t : ℝ} (hs : s ∈ Set.Ico 0 1)
    (ht : t ∈ Set.Ico 0 1) : (twoByTwoStochastic s t).IsIrreducible := by
  have hsto := twoByTwoStochastic_mem_rowStochastic_of_mem_Ico hs ht
  rw [isIrreducible_iff_forall_hasAccess hsto.1]
  have h01 : 0 < twoByTwoStochastic s t 0 1 := by simp; linarith [ht.2]
  have h10 : 0 < twoByTwoStochastic s t 1 0 := by simp; linarith [hs.2]
  intro i j
  fin_cases i <;> fin_cases j
  · exact (hasAccess_of_pos h01).trans hsto.1 (hasAccess_of_pos h10)
  · exact hasAccess_of_pos h01
  · exact hasAccess_of_pos h10
  · exact (hasAccess_of_pos h10).trans hsto.1 (hasAccess_of_pos h01)

@[simp]
theorem det_twoByTwoStochastic (s t : ℝ) : (twoByTwoStochastic s t).det = s + t - 1 := by
  rw [Matrix.det_fin_two]
  simp only [twoByTwoStochastic_apply_zero_zero, twoByTwoStochastic_apply_zero_one,
    twoByTwoStochastic_apply_one_zero, twoByTwoStochastic_apply_one_one]
  ring

@[simp]
theorem trace_twoByTwoStochastic (s t : ℝ) : (twoByTwoStochastic s t).trace = s + t := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    twoByTwoStochastic_apply_zero_zero, twoByTwoStochastic_apply_one_one]
  ring

/-- Characteristic polynomial of `twoByTwoStochastic s t`: `(X - 1) * (X - C (s + t - 1))`. -/
theorem charpoly_twoByTwoStochastic (s t : ℝ) :
    (twoByTwoStochastic s t).charpoly = (X - 1) * (X - C (s + t - 1)) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    twoByTwoStochastic_apply_zero_zero, twoByTwoStochastic_apply_zero_one,
    twoByTwoStochastic_apply_one_zero, twoByTwoStochastic_apply_one_one, map_sub, map_add,
    map_one]
  ring

theorem isRoot_charpoly_twoByTwoStochastic_iff (s t lam : ℝ) :
    (twoByTwoStochastic s t).charpoly.IsRoot lam ↔ lam = 1 ∨ lam = s + t - 1 := by
  rw [Polynomial.IsRoot, charpoly_twoByTwoStochastic]
  simp [sub_eq_zero]

theorem isRoot_charpoly_map_ofReal_twoByTwoStochastic_iff (s t : ℝ) (lam : ℂ) :
    ((twoByTwoStochastic s t).map Complex.ofReal).charpoly.IsRoot lam ↔
      lam = 1 ∨ lam = ((s + t - 1 : ℝ) : ℂ) := by
  have hchar : ((twoByTwoStochastic s t).map Complex.ofReal).charpoly =
      (X - 1) * (X - C ((s + t - 1 : ℝ) : ℂ)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      Matrix.map_apply, twoByTwoStochastic_apply_zero_zero, twoByTwoStochastic_apply_zero_one,
      twoByTwoStochastic_apply_one_zero, twoByTwoStochastic_apply_one_one, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_add, map_sub, map_add, map_one]
    ring
  rw [Polynomial.IsRoot, hchar]
  simp [sub_eq_zero]

end TwoByTwoMatrix

/-! ### 2. Explicit 2 × 2 root family and uniqueness -/

section TwoByTwoRoots

/-- Parametric family `B(μ)` of 2 × 2 roots matching `twoByTwoStochastic s t` eigenspaces. -/
noncomputable def twoByTwoRoot (s t μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 - s - t)⁻¹ • Matrix.of
    ![![(1 - s) + (1 - t) * μ, (1 - t) * (1 - μ)],
      ![(1 - s) * (1 - μ), (1 - t) + (1 - s) * μ]]

/-- Definitional expansion of `twoByTwoRoot`. -/
theorem twoByTwoRoot_def (s t μ : ℝ) :
    twoByTwoRoot s t μ = (2 - s - t)⁻¹ • Matrix.of
      ![![(1 - s) + (1 - t) * μ, (1 - t) * (1 - μ)],
        ![(1 - s) * (1 - μ), (1 - t) + (1 - s) * μ]] := rfl

@[simp, grind =]
theorem twoByTwoRoot_apply_zero_zero (s t μ : ℝ) :
    twoByTwoRoot s t μ 0 0 = (2 - s - t)⁻¹ * ((1 - s) + (1 - t) * μ) := rfl

@[simp, grind =]
theorem twoByTwoRoot_apply_zero_one (s t μ : ℝ) :
    twoByTwoRoot s t μ 0 1 = (2 - s - t)⁻¹ * ((1 - t) * (1 - μ)) := rfl

@[simp, grind =]
theorem twoByTwoRoot_apply_one_zero (s t μ : ℝ) :
    twoByTwoRoot s t μ 1 0 = (2 - s - t)⁻¹ * ((1 - s) * (1 - μ)) := rfl

@[simp, grind =]
theorem twoByTwoRoot_apply_one_one (s t μ : ℝ) :
    twoByTwoRoot s t μ 1 1 = (2 - s - t)⁻¹ * ((1 - t) + (1 - s) * μ) := rfl

theorem twoByTwoRoot_one {s t : ℝ} (hst : s + t ≠ 2) : twoByTwoRoot s t 1 = 1 := by
  have hd : 2 - s - t ≠ 0 := by intro h; apply hst; linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.one_apply,
      twoByTwoRoot_apply_zero_zero, twoByTwoRoot_apply_zero_one,
      twoByTwoRoot_apply_one_zero, twoByTwoRoot_apply_one_one] <;>
    split_ifs <;> first | contradiction | (field_simp [hd]; ring)

theorem twoByTwoRoot_neg_one_self {s : ℝ} (hs : s ≠ 1) :
    twoByTwoRoot s s (-1) = directedCycle ℝ 2 := by
  have hd : 2 - s - s ≠ 0 := by intro h; apply hs; linarith
  rw [← twoByTwoStochastic_zero_zero_eq_directedCycle]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, twoByTwoRoot_apply_zero_zero,
      twoByTwoRoot_apply_zero_one, twoByTwoRoot_apply_one_zero, twoByTwoRoot_apply_one_one,
      twoByTwoStochastic_apply_zero_zero, twoByTwoStochastic_apply_zero_one,
      twoByTwoStochastic_apply_one_zero, twoByTwoStochastic_apply_one_one] <;>
    field_simp [hd] <;> ring

theorem twoByTwoRoot_self_det {s t : ℝ} (hst : s + t ≠ 2) :
    twoByTwoRoot s t (s + t - 1) = twoByTwoStochastic s t := by
  have hd : 2 - s - t ≠ 0 := by intro h; apply hst; linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, twoByTwoRoot_apply_zero_zero,
      twoByTwoRoot_apply_zero_one, twoByTwoRoot_apply_one_zero, twoByTwoRoot_apply_one_one,
      twoByTwoStochastic_apply_zero_zero, twoByTwoStochastic_apply_zero_one,
      twoByTwoStochastic_apply_one_zero, twoByTwoStochastic_apply_one_one] <;>
    field_simp [hd] <;> ring

theorem twoByTwoRoot_mul {s t : ℝ} (hst : s + t ≠ 2) (a b : ℝ) :
    twoByTwoRoot s t a * twoByTwoRoot s t b = twoByTwoRoot s t (a * b) := by
  have hd : 2 - s - t ≠ 0 := by intro h; apply hst; linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      twoByTwoRoot_apply_zero_zero, twoByTwoRoot_apply_zero_one,
      twoByTwoRoot_apply_one_zero, twoByTwoRoot_apply_one_one] <;>
    field_simp [hd] <;> ring

theorem twoByTwoRoot_pow {s t : ℝ} (hst : s + t ≠ 2) (μ : ℝ) (c : ℕ) :
    twoByTwoRoot s t μ ^ c = twoByTwoRoot s t (μ ^ c) := by
  induction c with
  | zero => simpa using (twoByTwoRoot_one hst).symm
  | succ c ih => rw [pow_succ, ih, pow_succ, twoByTwoRoot_mul hst]

theorem det_twoByTwoRoot {s t : ℝ} (hst : s + t ≠ 2) (μ : ℝ) :
    (twoByTwoRoot s t μ).det = μ := by
  have hd : 2 - s - t ≠ 0 := by intro h; apply hst; linarith
  rw [Matrix.det_fin_two]
  simp only [twoByTwoRoot_apply_zero_zero, twoByTwoRoot_apply_zero_one,
    twoByTwoRoot_apply_one_zero, twoByTwoRoot_apply_one_one]
  field_simp [hd]
  ring

theorem continuous_twoByTwoRoot (s t : ℝ) : Continuous (twoByTwoRoot s t) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [show (fun μ ↦ twoByTwoRoot s t μ 0 0) =
      fun μ ↦ (2 - s - t)⁻¹ * ((1 - s) + (1 - t) * μ) from rfl]
    fun_prop
  · rw [show (fun μ ↦ twoByTwoRoot s t μ 0 1) =
      fun μ ↦ (2 - s - t)⁻¹ * ((1 - t) * (1 - μ)) from rfl]
    fun_prop
  · rw [show (fun μ ↦ twoByTwoRoot s t μ 1 0) =
      fun μ ↦ (2 - s - t)⁻¹ * ((1 - s) * (1 - μ)) from rfl]
    fun_prop
  · rw [show (fun μ ↦ twoByTwoRoot s t μ 1 1) =
      fun μ ↦ (2 - s - t)⁻¹ * ((1 - t) + (1 - s) * μ) from rfl]
    fun_prop

theorem twoByTwoRoot_rowSum_eq_one {s t : ℝ} (hst : s + t ≠ 2) (μ : ℝ) (i : Fin 2) :
    ∑ j : Fin 2, twoByTwoRoot s t μ i j = 1 := by
  have hd : 2 - s - t ≠ 0 := by intro h; apply hst; linarith
  fin_cases i <;> simp [Fin.sum_univ_two] <;> field_simp [hd] <;> ring

theorem twoByTwoRoot_mem_rowStochastic_iff {s t : ℝ} (hs : s ∈ Set.Ico 0 1)
    (ht : t ∈ Set.Ico 0 1) (μ : ℝ) :
    twoByTwoRoot s t μ ∈ rowStochastic ℝ (Fin 2) ↔
      0 ≤ (1 - s) + (1 - t) * μ ∧ 0 ≤ (1 - t) * (1 - μ) ∧
        0 ≤ (1 - s) * (1 - μ) ∧ 0 ≤ (1 - t) + (1 - s) * μ := by
  have hlt : s + t < 2 := by linarith [hs.2, ht.2]
  have hd_pos : 0 < 2 - s - t := by linarith
  have hd_inv_pos : 0 < (2 - s - t)⁻¹ := inv_pos.mpr hd_pos
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun ⟨hnn, _⟩ ↦ ?_, fun ⟨h00, h01, h10, h11⟩ ↦ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact (mul_nonneg_iff_of_pos_left hd_inv_pos).mp (by simpa using hnn 0 0)
    · exact (mul_nonneg_iff_of_pos_left hd_inv_pos).mp (by simpa using hnn 0 1)
    · exact (mul_nonneg_iff_of_pos_left hd_inv_pos).mp (by simpa using hnn 1 0)
    · exact (mul_nonneg_iff_of_pos_left hd_inv_pos).mp (by simpa using hnn 1 1)
  · refine ⟨fun i j ↦ ?_, fun i ↦ twoByTwoRoot_rowSum_eq_one hlt.ne μ i⟩
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · rw [twoByTwoRoot_apply_zero_zero]; positivity
    · rw [twoByTwoRoot_apply_zero_one]; positivity
    · rw [twoByTwoRoot_apply_one_zero]; positivity
    · rw [twoByTwoRoot_apply_one_one]; positivity

theorem twoByTwoRoot_mem_rowStochastic_of_nonneg_of_le_one {s t : ℝ} (hs : s ∈ Set.Ico 0 1)
    (ht : t ∈ Set.Ico 0 1) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    twoByTwoRoot s t μ ∈ rowStochastic ℝ (Fin 2) := by
  rw [twoByTwoRoot_mem_rowStochastic_iff hs ht]
  have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
  have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
  have h1μ : 0 ≤ 1 - μ := by linarith
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

/-- Every stochastic `c`-th root `B` of `twoByTwoStochastic s t` (`s, t ∈ [0, 1)`, `1 ≤ c`)
is uniquely parameterized as `twoByTwoRoot s t B.det` with `B.det ^ c = s + t - 1`. -/
theorem twoByTwoRoot_eq_of_mem_rowStochastic_pow_eq {s t : ℝ} (hs : s ∈ Set.Ico 0 1)
    (ht : t ∈ Set.Ico 0 1) {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B ∈ rowStochastic ℝ (Fin 2))
    {c : ℕ} (_hc : 1 ≤ c) (hpow : B ^ c = twoByTwoStochastic s t) :
    B = twoByTwoRoot s t B.det ∧ B.det ^ c = s + t - 1 := by
  obtain ⟨u, hu, v, hv, rfl⟩ := eq_twoByTwoStochastic_of_mem_rowStochastic hB
  have hdet_pow : (u + v - 1) ^ c = s + t - 1 := by
    have hdet := congrArg Matrix.det hpow
    rw [det_pow, det_twoByTwoStochastic, det_twoByTwoStochastic] at hdet
    exact hdet
  have huv_ne : u + v ≠ 2 := by
    intro huv2
    have hu1 : u = 1 := by linarith [hu.2, hv.2]
    have hv1 : v = 1 := by linarith [hu.2, hv.2]
    have hB1 : twoByTwoStochastic u v = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hu1, hv1]
    rw [hB1, one_pow] at hpow
    have h00 := congrFun (congrFun hpow 0) 0
    simp at h00
    linarith [ht.2]
  have hBc : twoByTwoStochastic u v ^ c = twoByTwoRoot u v (s + t - 1) := by
    rw [← twoByTwoRoot_self_det huv_ne, twoByTwoRoot_pow huv_ne, hdet_pow]
  rw [hpow] at hBc
  have h1lam : 2 - s - t ≠ 0 := by linarith [hs.2, ht.2]
  have h01 := congrFun (congrFun hBc 0) 1
  have h10 := congrFun (congrFun hBc 1) 0
  simp only [twoByTwoStochastic_apply_zero_one, twoByTwoStochastic_apply_one_zero,
    twoByTwoRoot_apply_zero_one, twoByTwoRoot_apply_one_zero] at h01 h10
  have hlam1 : 1 - (s + t - 1) = 2 - s - t := by ring
  rw [hlam1] at h01 h10
  have hfrac_v : (2 - u - v)⁻¹ * (1 - v) = (2 - s - t)⁻¹ * (1 - t) := by
    have hmul : (2 - u - v)⁻¹ * (1 - v) * (2 - s - t) = 1 - t := by
      calc (2 - u - v)⁻¹ * (1 - v) * (2 - s - t)
          = (2 - u - v)⁻¹ * ((1 - v) * (2 - s - t)) := by ring
        _ = 1 - t := h01.symm
    calc (2 - u - v)⁻¹ * (1 - v)
        = (2 - s - t)⁻¹ * ((2 - u - v)⁻¹ * (1 - v) * (2 - s - t)) := by
            field_simp [h1lam]
      _ = (2 - s - t)⁻¹ * (1 - t) := by rw [hmul]
  have hfrac_u : (2 - u - v)⁻¹ * (1 - u) = (2 - s - t)⁻¹ * (1 - s) := by
    have hmul : (2 - u - v)⁻¹ * (1 - u) * (2 - s - t) = 1 - s := by
      calc (2 - u - v)⁻¹ * (1 - u) * (2 - s - t)
          = (2 - u - v)⁻¹ * ((1 - u) * (2 - s - t)) := by ring
        _ = 1 - s := h10.symm
    calc (2 - u - v)⁻¹ * (1 - u)
        = (2 - s - t)⁻¹ * ((2 - u - v)⁻¹ * (1 - u) * (2 - s - t)) := by
            field_simp [h1lam]
      _ = (2 - s - t)⁻¹ * (1 - s) := by rw [hmul]
  have h_eq : twoByTwoStochastic u v = twoByTwoRoot s t (u + v - 1) := by
    rw [← twoByTwoRoot_self_det huv_ne]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, twoByTwoRoot_apply_zero_zero,
        twoByTwoRoot_apply_zero_one, twoByTwoRoot_apply_one_zero, twoByTwoRoot_apply_one_one]
    · calc (2 - u - v)⁻¹ * (1 - u + (1 - v) * (u + v - 1))
          = (2 - u - v)⁻¹ * (1 - u) + ((2 - u - v)⁻¹ * (1 - v)) * (u + v - 1) := by ring
        _ = (2 - s - t)⁻¹ * (1 - s) + ((2 - s - t)⁻¹ * (1 - t)) * (u + v - 1) := by
            rw [hfrac_u, hfrac_v]
        _ = (2 - s - t)⁻¹ * (1 - s + (1 - t) * (u + v - 1)) := by ring
    · calc (2 - u - v)⁻¹ * ((1 - v) * (1 - (u + v - 1)))
          = ((2 - u - v)⁻¹ * (1 - v)) * (1 - (u + v - 1)) := by ring
        _ = ((2 - s - t)⁻¹ * (1 - t)) * (1 - (u + v - 1)) := by rw [hfrac_v]
        _ = (2 - s - t)⁻¹ * ((1 - t) * (1 - (u + v - 1))) := by ring
    · calc (2 - u - v)⁻¹ * ((1 - u) * (1 - (u + v - 1)))
          = ((2 - u - v)⁻¹ * (1 - u)) * (1 - (u + v - 1)) := by ring
        _ = ((2 - s - t)⁻¹ * (1 - s)) * (1 - (u + v - 1)) := by rw [hfrac_u]
        _ = (2 - s - t)⁻¹ * ((1 - s) * (1 - (u + v - 1))) := by ring
    · calc (2 - u - v)⁻¹ * (1 - v + (1 - u) * (u + v - 1))
          = (2 - u - v)⁻¹ * (1 - v) + ((2 - u - v)⁻¹ * (1 - u)) * (u + v - 1) := by ring
        _ = (2 - s - t)⁻¹ * (1 - t) + ((2 - s - t)⁻¹ * (1 - s)) * (u + v - 1) := by
            rw [hfrac_v, hfrac_u]
        _ = (2 - s - t)⁻¹ * (1 - t + (1 - s) * (u + v - 1)) := by ring
  rw [det_twoByTwoStochastic]
  exact ⟨h_eq, hdet_pow⟩

/-- Exact characterization of all row-stochastic `c`-th roots of `twoByTwoStochastic s t`
for `s, t ∈ [0, 1)` and `1 ≤ c`. -/
theorem pow_eq_twoByTwoStochastic_iff {s t : ℝ} (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1)
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B ∈ rowStochastic ℝ (Fin 2)) {c : ℕ} (hc : 1 ≤ c) :
    B ^ c = twoByTwoStochastic s t ↔
      ∃ μ : ℝ, μ ^ c = s + t - 1 ∧ twoByTwoRoot s t μ ∈ rowStochastic ℝ (Fin 2) ∧
        B = twoByTwoRoot s t μ := by
  have hst_ne : s + t ≠ 2 := by linarith [hs.2, ht.2]
  constructor
  · intro hpow
    obtain ⟨hBeq, hdet⟩ := twoByTwoRoot_eq_of_mem_rowStochastic_pow_eq hs ht hB hc hpow
    exact ⟨B.det, hdet, hBeq ▸ hB, hBeq⟩
  · rintro ⟨μ, hμ, _, rfl⟩
    rw [twoByTwoRoot_pow hst_ne, hμ, twoByTwoRoot_self_det hst_ne]

end TwoByTwoRoots

/-! ### 3. Odd-root bound and negative-eigenvalue root criterion -/

section OddRootBound

/-- Logarithmic upper bound `|log |s + t - 1|| / |log (1 - s) - log (1 - t)|` for odd
stochastic root orders of `twoByTwoStochastic s t`. -/
noncomputable def oddRootBound (s t : ℝ) : ℝ :=
  |Real.log (|s + t - 1|)| / |Real.log (1 - s) - Real.log (1 - t)|

/-- Definitional expansion of `oddRootBound`. -/
theorem oddRootBound_def (s t : ℝ) :
    oddRootBound s t = |Real.log (|s + t - 1|)| / |Real.log (1 - s) - Real.log (1 - t)| := rfl

private lemma abs_log_sub_pos {s t : ℝ} (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1)
    (hne : s ≠ t) : 0 < |Real.log (1 - s) - Real.log (1 - t)| := by
  have hs1 : 0 < 1 - s := by linarith [hs.2]
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  have h1ne : (1 - s : ℝ) ≠ 1 - t := fun h ↦ hne (by linarith)
  have hlog_ne : Real.log (1 - s) ≠ Real.log (1 - t) :=
    fun h ↦ h1ne (Real.log_injOn_pos hs1 ht1 h)
  exact abs_pos.mpr (sub_ne_zero.mpr hlog_ne)

private lemma neg_log_min_ratio {s t : ℝ} (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1)
    (hne : s ≠ t) :
    -Real.log (min ((1 - t) / (1 - s)) ((1 - s) / (1 - t))) =
      |Real.log (1 - s) - Real.log (1 - t)| := by
  have hs1 : 0 < 1 - s := by linarith [hs.2]
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  rcases lt_or_gt_of_ne hne with hst | hts
  · have hlt : (1 - t) / (1 - s) ≤ (1 - s) / (1 - t) := by
      rw [div_le_div_iff₀ hs1 ht1]
      nlinarith
    rw [min_eq_left hlt, Real.log_div ht1.ne' hs1.ne']
    have hlog_lt : Real.log (1 - t) < Real.log (1 - s) := Real.log_lt_log ht1 (by linarith)
    rw [abs_of_pos (sub_pos.mpr hlog_lt)]
    ring
  · have hlt : (1 - s) / (1 - t) ≤ (1 - t) / (1 - s) := by
      rw [div_le_div_iff₀ ht1 hs1]
      nlinarith
    rw [min_eq_right hlt, Real.log_div hs1.ne' ht1.ne']
    have hlog_lt : Real.log (1 - s) < Real.log (1 - t) := Real.log_lt_log hs1 (by linarith)
    rw [abs_of_neg (sub_neg.mpr hlog_lt)]

/-- For `s, t ∈ [0, 1)` with `s + t - 1 < 0` and `s ≠ t`, a negative real root
`twoByTwoRoot s t (-(|s + t - 1| ^ (1 / c)))` is row-stochastic iff `c ≤ oddRootBound s t`. -/
theorem twoByTwoRoot_neg_rpow_mem_rowStochastic_iff {s t : ℝ} (hs : s ∈ Set.Ico 0 1)
    (ht : t ∈ Set.Ico 0 1) (hlt : s + t - 1 < 0) (hne : s ≠ t) {c : ℕ} (hc : 1 ≤ c) :
    twoByTwoRoot s t (-(|s + t - 1| ^ ((c : ℝ)⁻¹))) ∈ rowStochastic ℝ (Fin 2) ↔
      (c : ℝ) ≤ oddRootBound s t := by
  set r : ℝ := |s + t - 1| ^ ((c : ℝ)⁻¹)
  have hgt : -1 < s + t - 1 := by rcases lt_or_gt_of_ne hne with h | h <;> linarith [hs.1, ht.1]
  have hlam_pos : 0 < |s + t - 1| := abs_pos.mpr hlt.ne
  have hlam_lt1 : |s + t - 1| < 1 := by rw [abs_of_neg hlt]; linarith
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hlam_pos _
  have hs1 : 0 < 1 - s := by linarith [hs.2]
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  have hrow_iff :
      twoByTwoRoot s t (-r) ∈ rowStochastic ℝ (Fin 2) ↔
        r ≤ min ((1 - t) / (1 - s)) ((1 - s) / (1 - t)) := by
    rw [twoByTwoRoot_mem_rowStochastic_iff hs ht]
    have h01 : 0 ≤ (1 - t) * (1 - (-r)) := mul_nonneg ht1.le (by linarith)
    have h10 : 0 ≤ (1 - s) * (1 - (-r)) := mul_nonneg hs1.le (by linarith)
    have hdiag0 : 0 ≤ (1 - s) + (1 - t) * (-r) ↔ r ≤ (1 - s) / (1 - t) := by
      rw [le_div_iff₀ ht1]; constructor <;> intro h <;> linarith
    have hdiag1 : 0 ≤ (1 - t) + (1 - s) * (-r) ↔ r ≤ (1 - t) / (1 - s) := by
      rw [le_div_iff₀ hs1]; constructor <;> intro h <;> linarith
    simp only [h01, h10, true_and, hdiag0, hdiag1, le_min_iff, and_comm]
  have hq_pos : 0 < min ((1 - t) / (1 - s)) ((1 - s) / (1 - t)) :=
    lt_min (div_pos ht1 hs1) (div_pos hs1 ht1)
  rw [hrow_iff, ← Real.log_le_log_iff hr_pos hq_pos]
  have hlog_r : Real.log r = (c : ℝ)⁻¹ * Real.log |s + t - 1| := by
    simp only [r, Real.log_rpow hlam_pos]
  have hlog_lam_neg : Real.log |s + t - 1| < 0 := Real.log_neg hlam_pos hlam_lt1
  have hden_pos : 0 < |Real.log (1 - s) - Real.log (1 - t)| := abs_log_sub_pos hs ht hne
  have hlog_eq : -((c : ℝ)⁻¹ * Real.log |s + t - 1|) = (c : ℝ)⁻¹ * |Real.log (|s + t - 1|)| := by
    rw [abs_of_neg hlog_lam_neg]
    ring
  rw [hlog_r, ← neg_le_neg_iff, neg_log_min_ratio hs ht hne, oddRootBound_def,
    le_div_iff₀ hden_pos, hlog_eq]
  calc |Real.log (1 - s) - Real.log (1 - t)| ≤ (c : ℝ)⁻¹ * |Real.log (|s + t - 1|)|
      ↔ (c : ℝ) * |Real.log (1 - s) - Real.log (1 - t)| ≤
          (c : ℝ) * ((c : ℝ)⁻¹ * |Real.log (|s + t - 1|)|) := by
        rw [mul_le_mul_iff_right₀ hc_pos]
    _ ↔ (c : ℝ) * |Real.log (1 - s) - Real.log (1 - t)| ≤ |Real.log (|s + t - 1|)| := by
        rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

/-- The logarithmic bound `oddRootBound s t` is always at least `1` when
`s, t ∈ [0, 1)`, `s + t - 1 < 0`, and `s ≠ t`. -/
theorem one_le_oddRootBound {s t : ℝ} (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1)
    (hlt : s + t - 1 < 0) (hne : s ≠ t) : 1 ≤ oddRootBound s t := by
  have hiff := twoByTwoRoot_neg_rpow_mem_rowStochastic_iff hs ht hlt hne (c := 1) le_rfl
  have hneg : -(|s + t - 1| ^ (((1 : ℕ) : ℝ)⁻¹)) = s + t - 1 := by
    simp [abs_of_neg hlt]
  have hst_ne : s + t ≠ 2 := by linarith [hs.2, ht.2]
  rw [hneg, twoByTwoRoot_self_det hst_ne] at hiff
  simpa using hiff.mp (twoByTwoStochastic_mem_rowStochastic_of_mem_Ico hs ht)

theorem oddRootBound_pos {s t : ℝ} (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1)
    (hlt : s + t - 1 < 0) (hne : s ≠ t) : 0 < oddRootBound s t :=
  lt_of_lt_of_le zero_lt_one (one_le_oddRootBound hs ht hlt hne)

end OddRootBound

/-! ### 4. Classification of `P_+(A)` (Proposition 5.1) and singular remark (Remark 5.2) -/

section PropHegunn

private lemma pos_root_mem_stochasticRootExponents_of_nonneg {s t : ℝ} (hs : s ∈ Set.Ico 0 1)
    (ht : t ∈ Set.Ico 0 1) (hlam : 0 ≤ s + t - 1) :
    stochasticRootExponents (twoByTwoStochastic s t) = posNat := by
  have hst_ne : s + t ≠ 2 := by linarith [hs.2, ht.2]
  refine Set.Subset.antisymm (rootExponents_subset_posNat _ _) fun c hc ↦ ?_
  rw [mem_posNat] at hc
  rw [mem_stochasticRootExponents]
  refine ⟨hc, ?_⟩
  rcases eq_or_lt_of_le hlam with h0 | hpos
  · refine ⟨twoByTwoStochastic s t, twoByTwoStochastic_mem_rowStochastic_of_mem_Ico hs ht, ?_⟩
    rw [← twoByTwoRoot_self_det hst_ne, ← h0, twoByTwoRoot_pow hst_ne, zero_pow (by omega)]
  · have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
    have hlam_le1 : s + t - 1 ≤ 1 := by linarith [hs.2, ht.2]
    set μ : ℝ := (s + t - 1) ^ ((c : ℝ)⁻¹)
    have hμ_nn : 0 ≤ μ := Real.rpow_nonneg hlam _
    have hμ_le1 : μ ≤ 1 := Real.rpow_le_one hlam hlam_le1 (inv_nonneg.mpr hc_pos.le)
    have hμ_pow : μ ^ c = s + t - 1 := by
      have h := Real.rpow_natCast μ c
      rw [← Real.rpow_mul hlam, inv_mul_cancel₀ hc_pos.ne', Real.rpow_one] at h
      exact h.symm
    refine ⟨twoByTwoRoot s t μ,
      twoByTwoRoot_mem_rowStochastic_of_nonneg_of_le_one hs ht hμ_nn hμ_le1, ?_⟩
    rw [twoByTwoRoot_pow hst_ne, hμ_pow, twoByTwoRoot_self_det hst_ne]

private lemma odd_mem_stochasticRootExponents_of_neg_self {s : ℝ} (hs : s ∈ Set.Ico 0 1)
    (h2s : 2 * s < 1) :
    stochasticRootExponents (twoByTwoStochastic s s) = {c : ℕ | Odd c} := by
  have hlam_neg : s + s - 1 < 0 := by linarith
  have hst_ne : s + s ≠ 2 := by linarith [hs.2]
  ext c
  rw [mem_stochasticRootExponents, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hc1, B, hB, hpow⟩
    obtain ⟨_, hdet⟩ := twoByTwoRoot_eq_of_mem_rowStochastic_pow_eq hs hs hB hc1 hpow
    rcases Nat.even_or_odd c with ⟨k, rfl⟩ | hodd
    · have hsq : 0 ≤ (B.det ^ k) ^ 2 := sq_nonneg _
      have hpow2 : B.det ^ (k + k) = (B.det ^ k) ^ 2 := by rw [← two_mul, pow_mul']
      linarith
    · exact hodd
  · intro hodd
    have hc1 : 1 ≤ c := Nat.succ_le_of_lt hodd.pos
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc1
    have hlam_abs : |s + s - 1| = 1 - 2 * s := by rw [abs_of_neg hlam_neg]; ring
    have hlam_le1 : |s + s - 1| ≤ 1 := by rw [hlam_abs]; linarith [hs.1]
    set r : ℝ := |s + s - 1| ^ ((c : ℝ)⁻¹)
    have hr_nn : 0 ≤ r := Real.rpow_nonneg (abs_nonneg _) _
    have hr_le1 : r ≤ 1 := Real.rpow_le_one (abs_nonneg _) hlam_le1 (inv_nonneg.mpr hc_pos.le)
    have hr_pow : r ^ c = |s + s - 1| := by
      have h := Real.rpow_natCast r c
      rw [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ hc_pos.ne', Real.rpow_one] at h
      exact h.symm
    have hneg_pow : (-r) ^ c = s + s - 1 := by
      rw [hodd.neg_pow, hr_pow, abs_of_neg hlam_neg]
      ring
    have hsto : twoByTwoRoot s s (-r) ∈ rowStochastic ℝ (Fin 2) := by
      rw [twoByTwoRoot_mem_rowStochastic_iff hs hs]
      have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h : (1 - s) + (1 - s) * (-r) = (1 - s) * (1 - r) := by ring
        rw [h]; exact mul_nonneg hs1 (by linarith)
      · exact mul_nonneg hs1 (by linarith)
      · exact mul_nonneg hs1 (by linarith)
      · have h : (1 - s) + (1 - s) * (-r) = (1 - s) * (1 - r) := by ring
        rw [h]; exact mul_nonneg hs1 (by linarith)
    refine ⟨hc1, twoByTwoRoot s s (-r), hsto, ?_⟩
    rw [twoByTwoRoot_pow hst_ne, hneg_pow, twoByTwoRoot_self_det hst_ne]

private lemma odd_le_mem_stochasticRootExponents_of_neg_ne {s t : ℝ} (hs : s ∈ Set.Ico 0 1)
    (ht : t ∈ Set.Ico 0 1) (hlt : s + t - 1 < 0) (hne : s ≠ t) :
    stochasticRootExponents (twoByTwoStochastic s t) =
      {c : ℕ | Odd c ∧ (c : ℝ) ≤ oddRootBound s t} := by
  have hst_ne : s + t ≠ 2 := by linarith [hs.2, ht.2]
  ext c
  rw [mem_stochasticRootExponents, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hc1, B, hB, hpow⟩
    obtain ⟨hBeq, hdet⟩ := twoByTwoRoot_eq_of_mem_rowStochastic_pow_eq hs ht hB hc1 hpow
    have hodd : Odd c := by
      rcases Nat.even_or_odd c with ⟨k, rfl⟩ | hodd
      · have hsq : 0 ≤ (B.det ^ k) ^ 2 := sq_nonneg _
        have hpow2 : B.det ^ (k + k) = (B.det ^ k) ^ 2 := by rw [← two_mul, pow_mul']
        linarith
      · exact hodd
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc1
    have hneg_det : B.det < 0 := by
      by_contra! hnn
      exact hlt.not_ge (hdet ▸ pow_nonneg hnn c)
    have habs_pow : (-B.det) ^ c = |s + t - 1| := by
      rw [hodd.neg_pow, hdet, abs_of_neg hlt]
    have hr_eq : |s + t - 1| ^ ((c : ℝ)⁻¹) = -B.det := by
      rw [← habs_pow, ← Real.rpow_natCast (-B.det) c, ← Real.rpow_mul (by linarith),
        mul_inv_cancel₀ hc_pos.ne', Real.rpow_one]
    have hsto : twoByTwoRoot s t (-(|s + t - 1| ^ ((c : ℝ)⁻¹))) ∈ rowStochastic ℝ (Fin 2) := by
      rw [hr_eq, neg_neg, ← hBeq]
      exact hB
    exact ⟨hodd, (twoByTwoRoot_neg_rpow_mem_rowStochastic_iff hs ht hlt hne hc1).mp hsto⟩
  · rintro ⟨hodd, hle⟩
    have hc1 : 1 ≤ c := Nat.succ_le_of_lt hodd.pos
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc1
    have hsto := (twoByTwoRoot_neg_rpow_mem_rowStochastic_iff hs ht hlt hne hc1).mpr hle
    have hpow : (-(|s + t - 1| ^ ((c : ℝ)⁻¹))) ^ c = s + t - 1 := by
      rw [hodd.neg_pow, ← Real.rpow_natCast _ c, ← Real.rpow_mul (abs_nonneg _),
        inv_mul_cancel₀ hc_pos.ne', Real.rpow_one, abs_of_neg hlt]
      ring
    refine ⟨hc1, twoByTwoRoot s t (-(|s + t - 1| ^ ((c : ℝ)⁻¹))), hsto, ?_⟩
    rw [twoByTwoRoot_pow hst_ne, hpow, twoByTwoRoot_self_det hst_ne]

private lemma odd_le_eq_odd_le_bound_of_bounds {b : ℝ} {i : ℕ}
    (hlo : (2 * i + 1 : ℝ) ≤ b) (hhi : b < (2 * (i + 1) + 1 : ℝ)) :
    {c : ℕ | Odd c ∧ (c : ℝ) ≤ b} = {c : ℕ | Odd c ∧ c ≤ 2 * i + 1} := by
  ext c
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hodd
  constructor
  · intro hcb
    by_contra! hgt
    obtain ⟨k, rfl⟩ := hodd
    have hle_nat : 2 * (i + 1) + 1 ≤ 2 * k + 1 := by omega
    have hle_real : (2 * (i + 1) + 1 : ℝ) ≤ (2 * k + 1 : ℕ) := by exact_mod_cast hle_nat
    linarith
  · intro hle
    have hle_real : (c : ℝ) ≤ (2 * i + 1 : ℝ) := by exact_mod_cast hle
    exact hle_real.trans hlo

private lemma exists_unique_odd_interval_of_one_le {b : ℝ} (hb : 1 ≤ b) :
    ∃ i : ℕ, (2 * i + 1 : ℝ) ≤ b ∧ b < (2 * (i + 1) + 1 : ℝ) := by
  let i : ℕ := Nat.floor ((b - 1) / 2)
  have h0 : 0 ≤ (b - 1) / 2 := by linarith
  have h1 : (i : ℝ) ≤ (b - 1) / 2 := Nat.floor_le h0
  have h2 : (b - 1) / 2 < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  exact ⟨i, by linarith, by linarith⟩

private lemma odd_le_infinite_false {i : ℕ} {S : Set ℕ} (hinf : S.Infinite)
    (heq : S = {c : ℕ | Odd c ∧ c ≤ 2 * i + 1}) : False := by
  have hsub : S ⊆ Set.Iic (2 * i + 1) := by
    rw [heq]
    intro c hc
    exact hc.2
  exact hinf ((Set.finite_Iic (2 * i + 1)).subset hsub)

/-- Proposition 5.1(1) (`prop:hegunn`): for `s, t ∈ [0, 1)`,
`P_+(twoByTwoStochastic s t) = posNat` iff `0 ≤ s + t - 1`. -/
theorem stochasticRootExponents_twoByTwoStochastic_eq_posNat_iff {s t : ℝ}
    (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1) :
    stochasticRootExponents (twoByTwoStochastic s t) = posNat ↔ 0 ≤ s + t - 1 := by
  constructor
  · intro heq
    have h2 : 2 ∈ stochasticRootExponents (twoByTwoStochastic s t) := by
      rw [heq]; simp
    obtain ⟨_, B, hB, hpow⟩ := mem_stochasticRootExponents.mp h2
    obtain ⟨_, hdet⟩ := twoByTwoRoot_eq_of_mem_rowStochastic_pow_eq hs ht hB (by omega) hpow
    rw [← hdet]
    exact sq_nonneg B.det
  · exact pos_root_mem_stochasticRootExponents_of_nonneg hs ht

/-- Proposition 5.1(3) (`prop:hegunn`): for `s, t ∈ [0, 1)`,
`P_+(twoByTwoStochastic s t) = arithProgNat 2 1` iff `s = t ∧ 2 * s < 1`. -/
theorem stochasticRootExponents_twoByTwoStochastic_eq_odd_iff {s t : ℝ}
    (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1) :
    stochasticRootExponents (twoByTwoStochastic s t) = arithProgNat 2 1 ↔ s = t ∧ 2 * s < 1 := by
  rw [arithProgNat_two_one_eq_odd]
  constructor
  · intro heq
    have hnot2 : 2 ∉ stochasticRootExponents (twoByTwoStochastic s t) := by
      rw [heq]; simp
    have hlt : s + t - 1 < 0 := by
      by_contra! hnn
      exact hnot2 ((stochasticRootExponents_twoByTwoStochastic_eq_posNat_iff hs ht).mpr hnn ▸
        by simp)
    have hEq : s = t := by
      by_contra hne
      have hgt : -1 < s + t - 1 := by
        rcases lt_or_gt_of_ne hne with h | h <;> linarith [hs.1, ht.1]
      have hfin : (stochasticRootExponents (twoByTwoStochastic s t)).Finite := by
        rw [odd_le_mem_stochasticRootExponents_of_neg_ne hs ht hlt hne]
        obtain ⟨i, hlo, hhi⟩ := exists_unique_odd_interval_of_one_le
          (one_le_oddRootBound hs ht hlt hne)
        rw [odd_le_eq_odd_le_bound_of_bounds hlo hhi]
        exact (Set.finite_Iic (2 * i + 1)).subset fun _ hc ↦ hc.2
      have hinf_odd : ({c : ℕ | Odd c} : Set ℕ).Infinite :=
        Set.infinite_iff_exists_gt.mpr fun n ↦ ⟨2 * n + 1, ⟨n, rfl⟩, by omega⟩
      rw [← heq] at hinf_odd
      exact hinf_odd hfin
    exact ⟨hEq, by linarith⟩
  · rintro ⟨rfl, h2s⟩
    exact odd_mem_stochasticRootExponents_of_neg_self hs h2s

/-- Proposition 5.1(2), repaired for `i : ℕ` (including `i = 0`), fixed-`i` version:
`P_+(twoByTwoStochastic s t) = {1, 3, ..., 2 * i + 1}` iff `-1 < s + t - 1 < 0`, `s ≠ t`, and
`2 * i + 1 ≤ oddRootBound s t < 2 * (i + 1) + 1`. -/
theorem stochasticRootExponents_twoByTwoStochastic_eq_odd_le_iff {s t : ℝ}
    (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1) (i : ℕ) :
    stochasticRootExponents (twoByTwoStochastic s t) = {c : ℕ | Odd c ∧ c ≤ 2 * i + 1} ↔
      -1 < s + t - 1 ∧ s + t - 1 < 0 ∧ s ≠ t ∧
        (2 * i + 1 : ℝ) ≤ oddRootBound s t ∧ oddRootBound s t < (2 * (i + 1) + 1 : ℝ) := by
  constructor
  · intro heq
    have hlt : s + t - 1 < 0 := by
      by_contra! hnn
      have heq_pos := (stochasticRootExponents_twoByTwoStochastic_eq_posNat_iff hs ht).mpr hnn
      exact odd_le_infinite_false infinite_posNat (heq_pos.symm.trans heq)
    have hne : s ≠ t := by
      rintro rfl
      have h2s : 2 * s < 1 := by linarith
      have heq_odd := odd_mem_stochasticRootExponents_of_neg_self hs h2s
      have hinf_odd : ({c : ℕ | Odd c} : Set ℕ).Infinite :=
        Set.infinite_iff_exists_gt.mpr fun n ↦ ⟨2 * n + 1, ⟨n, rfl⟩, by omega⟩
      exact odd_le_infinite_false hinf_odd (heq_odd.symm.trans heq)
    have hgt : -1 < s + t - 1 := by
      rcases lt_or_gt_of_ne hne with h | h <;> linarith [hs.1, ht.1]
    have heq_b := odd_le_mem_stochasticRootExponents_of_neg_ne hs ht hlt hne
    rw [heq] at heq_b
    have hmem_i : 2 * i + 1 ∈ {c : ℕ | Odd c ∧ c ≤ 2 * i + 1} := ⟨⟨i, rfl⟩, le_rfl⟩
    have hnot_i1 : 2 * (i + 1) + 1 ∉ {c : ℕ | Odd c ∧ c ≤ 2 * i + 1} := by
      intro h; exact absurd h.2 (by omega)
    rw [heq_b] at hmem_i hnot_i1
    have hlo : (2 * i + 1 : ℝ) ≤ oddRootBound s t := by
      exact_mod_cast hmem_i.2
    have hhi : oddRootBound s t < (2 * (i + 1) + 1 : ℝ) := by
      by_contra! hge
      apply hnot_i1
      refine ⟨⟨i + 1, rfl⟩, ?_⟩
      exact_mod_cast hge
    exact ⟨hgt, hlt, hne, hlo, hhi⟩
  · rintro ⟨_, hlt, hne, hlo, hhi⟩
    rw [odd_le_mem_stochasticRootExponents_of_neg_ne hs ht hlt hne,
      odd_le_eq_odd_le_bound_of_bounds hlo hhi]

/-- Proposition 5.1(2), repaired existential form over `i : ℕ` (including `i = 0`). -/
theorem exists_stochasticRootExponents_eq_odd_le_iff {s t : ℝ} (hs : s ∈ Set.Ico 0 1)
    (ht : t ∈ Set.Ico 0 1) :
    (∃ i : ℕ, (2 * i + 1 : ℝ) ≤ oddRootBound s t ∧ oddRootBound s t < (2 * (i + 1) + 1 : ℝ) ∧
        stochasticRootExponents (twoByTwoStochastic s t) = {c : ℕ | Odd c ∧ c ≤ 2 * i + 1}) ↔
      -1 < s + t - 1 ∧ s + t - 1 < 0 ∧ s ≠ t := by
  constructor
  · rintro ⟨i, _, _, heq⟩
    have h := (stochasticRootExponents_twoByTwoStochastic_eq_odd_le_iff hs ht i).mp heq
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · rintro ⟨hgt, hlt, hne⟩
    obtain ⟨i, hlo, hhi⟩ :=
      exists_unique_odd_interval_of_one_le (one_le_oddRootBound hs ht hlt hne)
    exact ⟨i, hlo, hhi,
      (stochasticRootExponents_twoByTwoStochastic_eq_odd_le_iff hs ht i).mpr
        ⟨hgt, hlt, hne, hlo, hhi⟩⟩

/-- Bundled Proposition 5.1 (`prop:hegunn`) for `twoByTwoStochastic s t` (`s, t ∈ [0, 1)`),
combining row-stochasticity, eigenvalues `1` and `s + t - 1`, and all three `P_+(A)` regimes
(with the repaired `i : ℕ` domain in part 2). -/
theorem twoByTwoStochastic_prop_hegunn {s t : ℝ} (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1) :
    let A := twoByTwoStochastic s t
    A ∈ rowStochastic ℝ (Fin 2) ∧
      (∀ lam : ℝ, A.charpoly.IsRoot lam ↔ lam = 1 ∨ lam = s + t - 1) ∧
      (stochasticRootExponents A = posNat ↔ 0 ≤ s + t - 1) ∧
      ((∃ i : ℕ, (2 * i + 1 : ℝ) ≤ oddRootBound s t ∧ oddRootBound s t < (2 * (i + 1) + 1 : ℝ) ∧
          stochasticRootExponents A = {c : ℕ | Odd c ∧ c ≤ 2 * i + 1}) ↔
        -1 < s + t - 1 ∧ s + t - 1 < 0 ∧ s ≠ t) ∧
      (stochasticRootExponents A = arithProgNat 2 1 ↔ s = t ∧ 2 * s < 1) :=
  ⟨twoByTwoStochastic_mem_rowStochastic_of_mem_Ico hs ht,
    isRoot_charpoly_twoByTwoStochastic_iff s t,
    stochasticRootExponents_twoByTwoStochastic_eq_posNat_iff hs ht,
    exists_stochasticRootExponents_eq_odd_le_iff hs ht,
    stochasticRootExponents_twoByTwoStochastic_eq_odd_iff hs ht⟩

/-- Boundary witness demonstrating why `i = 0` must be included in Proposition 5.1(2):
for `s = 0`, `t = 1 / 2`, we have `s, t ∈ [0, 1)`, `-1 < s + t - 1 < 0`, `s ≠ t`,
`oddRootBound 0 (1 / 2) = 1`, and `P_+(twoByTwoStochastic 0 (1 / 2)) = {1}`, so no `i ≥ 1`
satisfies `P_+(A) = {1, 3, ..., 2 * i + 1}`. -/
theorem twoByTwoStochastic_zero_half_counterexample :
    let s : ℝ := 0
    let t : ℝ := 1 / 2
    let A := twoByTwoStochastic s t
    A ∈ rowStochastic ℝ (Fin 2) ∧
      -1 < s + t - 1 ∧ s + t - 1 < 0 ∧ s ≠ t ∧
      oddRootBound s t = 1 ∧
      stochasticRootExponents A = {1} ∧
      ¬ ∃ i : ℕ, 1 ≤ i ∧ stochasticRootExponents A = {c : ℕ | Odd c ∧ c ≤ 2 * i + 1} := by
  intro s t A
  have hs : s ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have ht : t ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hgt : -1 < s + t - 1 := by norm_num [s, t]
  have hlt : s + t - 1 < 0 := by norm_num [s, t]
  have hne : s ≠ t := by norm_num [s, t]
  have hb : oddRootBound s t = 1 := by
    rw [oddRootBound_def]
    have h1 : |s + t - 1| = (1 / 2 : ℝ) := by norm_num [s, t]
    have h2 : 1 - s = 1 := by norm_num [s]
    have h3 : 1 - t = 1 / 2 := by norm_num [t]
    rw [h1, h2, h3, Real.log_one, zero_sub, abs_neg]
    have hlog_ne : |Real.log (1 / 2 : ℝ)| ≠ 0 :=
      abs_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))
    exact div_self hlog_ne
  have hP : stochasticRootExponents A = {1} := by
    have heq := (stochasticRootExponents_twoByTwoStochastic_eq_odd_le_iff hs ht 0).mpr
      ⟨hgt, hlt, hne, by rw [hb]; norm_num, by rw [hb]; norm_num⟩
    rw [heq]
    ext c
    simp only [Set.mem_ofPred_eq, mul_zero, zero_add, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hodd, hc1⟩
      have hpos := hodd.pos
      omega
    · rintro rfl
      exact ⟨odd_one, le_rfl⟩
  have hno : ¬ ∃ i : ℕ, 1 ≤ i ∧
      stochasticRootExponents A = {c : ℕ | Odd c ∧ c ≤ 2 * i + 1} := by
    rintro ⟨i, hi, heq⟩
    have h3_in : 3 ∈ {c : ℕ | Odd c ∧ c ≤ 2 * i + 1} := ⟨⟨1, rfl⟩, by omega⟩
    rw [← heq, hP, Set.mem_singleton_iff] at h3_in
    omega
  exact ⟨twoByTwoStochastic_mem_rowStochastic_of_mem_Ico hs ht, hgt, hlt, hne, hb, hP, hno⟩

/-- Remark 5.2: singular 2 × 2 stochastic matrices (`s + t = 1`) have the form
`![![t, 1 - t], ![t, 1 - t]]`, satisfy `A ^ 2 = A`, `P_+(A) = posNat`, and `L_+(A) = {A}`. -/
theorem twoByTwoStochastic_singular_properties {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let A := twoByTwoStochastic (1 - t) t
    A = Matrix.of ![![t, 1 - t], ![t, 1 - t]] ∧
      A ∈ rowStochastic ℝ (Fin 2) ∧
      A.det = 0 ∧
      A ^ 2 = A ∧
      stochasticRootExponents A = posNat ∧
      stochasticRootLimits A = {A} := by
  intro A
  have hmat : A = Matrix.of ![![t, 1 - t], ![t, 1 - t]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hs : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsto : A ∈ rowStochastic ℝ (Fin 2) :=
    (twoByTwoStochastic_mem_rowStochastic_iff (1 - t) t).mpr ⟨hs, ht⟩
  have hdet : A.det = 0 := by simp [A]
  have hsq : A ^ 2 = A := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hpow_idem : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M ^ 2 = M → ∀ c : ℕ, 1 ≤ c → M ^ c = M := by
    intro M hM c hc
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hc
    clear hc
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ, ih, ← pow_two, hM]
  have hpow_self : ∀ c : ℕ, 1 ≤ c → A ^ c = A := hpow_idem A hsq
  have hP : stochasticRootExponents A = posNat :=
    Set.Subset.antisymm (rootExponents_subset_posNat _ _) fun c hc ↦
      ⟨hc, A, hsto, hpow_self c hc⟩
  have hsing_idem : ∀ B ∈ rowStochastic ℝ (Fin 2), B.det = 0 → ∀ c : ℕ, 1 ≤ c → B ^ c = B := by
    intro B hB hBdet c hc
    obtain ⟨u, _, v, _, rfl⟩ := eq_twoByTwoStochastic_of_mem_rowStochastic hB
    rw [det_twoByTwoStochastic] at hBdet
    have hu_eq : u = 1 - v := by linarith
    have hBsq : twoByTwoStochastic u v ^ 2 = twoByTwoStochastic u v := by
      rw [pow_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hu_eq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    exact hpow_idem (twoByTwoStochastic u v) hBsq c hc
  have hL : stochasticRootLimits A = {A} := by
    ext L
    rw [Set.mem_singleton_iff]
    constructor
    · intro hLmem
      obtain ⟨c, B, _, hc1, hBS, hpow, hlim⟩ := mem_stochasticRootLimits.mp hLmem
      have hconst : ∀ i : ℕ, B i = A := fun i ↦ by
        have hdet_pow : (B i).det ^ c i = 0 := by
          rw [← det_pow, hpow i, hdet]
        have hBi_det : (B i).det = 0 := (pow_eq_zero_iff (by have := hc1 i; omega)).mp hdet_pow
        rw [← hsing_idem (B i) (hBS i) hBi_det (c i) (hc1 i), hpow i]
      have hconst_lim : Tendsto B atTop (𝓝 A) :=
        tendsto_const_nhds.congr fun i ↦ (hconst i).symm
      exact tendsto_nhds_unique hlim hconst_lim
    · rintro rfl
      exact mem_stochasticRootLimits.mpr
        ⟨fun i ↦ i + 1, fun _ ↦ A, fun _ _ h ↦ Nat.succ_lt_succ h, fun _ ↦ Nat.le_add_left 1 _,
          fun _ ↦ hsto, fun i ↦ hpow_self (i + 1) (Nat.le_add_left 1 i), tendsto_const_nhds⟩
  exact ⟨hmat, hsto, hdet, hsq, hP, hL⟩

end PropHegunn

/-! ### 5. Classification of `L_+(A)` and finiteness of `P_+(A)` (Corollary 5.3) -/

section CorLimits

private lemma tendsto_abs_rpow_inv_sq {lam : ℝ} (hlam : lam ≠ 0) :
    Tendsto (fun n : ℕ ↦ (|lam| ^ ((n : ℝ)⁻¹)) ^ 2) atTop (𝓝 1) := by
  have hexp : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hrpow : Tendsto (fun n : ℕ ↦ |lam| ^ ((n : ℝ)⁻¹)) atTop (𝓝 (|lam| ^ (0 : ℝ))) :=
    tendsto_const_nhds.rpow hexp (Or.inl (abs_ne_zero.mpr hlam))
  rw [Real.rpow_zero] at hrpow
  simpa using hrpow.pow 2

private lemma det_mem_pair_of_mem_stochasticRootLimits {s t : ℝ} (hs : s ∈ Set.Ico 0 1)
    (ht : t ∈ Set.Ico 0 1) (hlam_ne : s + t - 1 ≠ 0) {L : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : L ∈ stochasticRootLimits (twoByTwoStochastic s t)) :
    (L.det = 1 ∨ L.det = -1) ∧ L = twoByTwoRoot s t L.det := by
  obtain ⟨c, B, hc_mono, hc1, hBS, hpow, hlim⟩ := mem_stochasticRootLimits.mp hL
  have hdet_lim : Tendsto (fun i ↦ (B i).det) atTop (𝓝 L.det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hlim
  have hsq_lim : Tendsto (fun i ↦ (B i).det ^ 2) atTop (𝓝 (L.det ^ 2)) := hdet_lim.pow 2
  have h_eq : ∀ i, (B i).det ^ 2 = (|s + t - 1| ^ ((c i : ℝ)⁻¹)) ^ 2 := fun i ↦ by
    obtain ⟨_, hdet⟩ := twoByTwoRoot_eq_of_mem_rowStochastic_pow_eq hs ht (hBS i) (hc1 i) (hpow i)
    have hci_pos : (0 : ℝ) < c i := Nat.cast_pos.mpr (hc1 i)
    have habs : |(B i).det| ^ c i = |s + t - 1| := by rw [← abs_pow, hdet]
    have hdet_abs : |(B i).det| = |s + t - 1| ^ ((c i : ℝ)⁻¹) := by
      rw [← habs, ← Real.rpow_natCast |(B i).det| (c i), ← Real.rpow_mul (abs_nonneg _),
        mul_inv_cancel₀ hci_pos.ne', Real.rpow_one]
    rw [← sq_abs (B i).det, hdet_abs]
  have hsq_lim2 : Tendsto (fun i ↦ (B i).det ^ 2) atTop (𝓝 1) := by
    have hcomp : Tendsto ((fun n : ℕ ↦ (|s + t - 1| ^ ((n : ℝ)⁻¹)) ^ 2) ∘ c) atTop (𝓝 1) :=
      (tendsto_abs_rpow_inv_sq hlam_ne).comp hc_mono.tendsto_atTop
    exact hcomp.congr fun i ↦ (h_eq i).symm
  have hLsq : L.det ^ 2 = 1 := tendsto_nhds_unique hsq_lim hsq_lim2
  have hdet_cases : L.det = 1 ∨ L.det = -1 := sq_eq_one_iff.mp hLsq
  have hBeq : ∀ i, B i = twoByTwoRoot s t (B i).det := fun i ↦
    (twoByTwoRoot_eq_of_mem_rowStochastic_pow_eq hs ht (hBS i) (hc1 i) (hpow i)).1
  have hroot_lim : Tendsto B atTop (𝓝 (twoByTwoRoot s t L.det)) := by
    have h2 : Tendsto (fun i ↦ twoByTwoRoot s t (B i).det) atTop (𝓝 (twoByTwoRoot s t L.det)) :=
      (continuous_twoByTwoRoot s t).continuousAt.tendsto.comp hdet_lim
    simpa only [← hBeq] using h2
  exact ⟨hdet_cases, tendsto_nhds_unique hlim hroot_lim⟩

private lemma one_mem_stochasticRootLimits_of_pos {s t : ℝ} (hs : s ∈ Set.Ico 0 1)
    (ht : t ∈ Set.Ico 0 1) (hlam : 0 < s + t - 1) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ stochasticRootLimits (twoByTwoStochastic s t) := by
  have hst_ne : s + t ≠ 2 := by linarith [hs.2, ht.2]
  have hlam_le1 : s + t - 1 ≤ 1 := by linarith [hs.2, ht.2]
  let c : ℕ → ℕ := fun i ↦ i + 1
  let μ : ℕ → ℝ := fun i ↦ (s + t - 1) ^ ((c i : ℝ)⁻¹)
  let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ twoByTwoRoot s t (μ i)
  have hc_mono : StrictMono c := fun _ _ h ↦ Nat.succ_lt_succ h
  have hc1 : ∀ i, 1 ≤ c i := fun i ↦ Nat.succ_pos i
  have hBS : ∀ i, B i ∈ rowStochastic ℝ (Fin 2) := fun i ↦
    twoByTwoRoot_mem_rowStochastic_of_nonneg_of_le_one hs ht
      (Real.rpow_nonneg hlam.le _)
      (Real.rpow_le_one hlam.le hlam_le1 (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have hpow : ∀ i, B i ^ c i = twoByTwoStochastic s t := fun i ↦ by
    have hci_pos : (0 : ℝ) < c i := Nat.cast_pos.mpr (hc1 i)
    have hμ_pow : μ i ^ c i = s + t - 1 := by
      have h := Real.rpow_natCast (μ i) (c i)
      rw [← Real.rpow_mul hlam.le, inv_mul_cancel₀ hci_pos.ne', Real.rpow_one] at h
      exact h.symm
    rw [show B i = twoByTwoRoot s t (μ i) from rfl, twoByTwoRoot_pow hst_ne, hμ_pow,
      twoByTwoRoot_self_det hst_ne]
  have hμ_lim : Tendsto μ atTop (𝓝 1) := by
    have hexp : Tendsto (fun i : ℕ ↦ (c i : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
    simpa [μ, Real.rpow_zero] using tendsto_const_nhds.rpow hexp (Or.inl hlam.ne')
  have hlim : Tendsto B atTop (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [← twoByTwoRoot_one hst_ne]
    exact (continuous_twoByTwoRoot s t).continuousAt.tendsto.comp hμ_lim
  exact mem_stochasticRootLimits.mpr ⟨c, B, hc_mono, hc1, hBS, hpow, hlim⟩

private lemma directedCycle_mem_stochasticRootLimits_of_seq {s : ℝ} (hs : s ∈ Set.Ico 0 1)
    (hlam_ne : s + s - 1 ≠ 0) {c : ℕ → ℕ} (hc_mono : StrictMono c) (hc1 : ∀ i, 1 ≤ c i)
    (hpow_sign : ∀ i, (-(|s + s - 1| ^ ((c i : ℝ)⁻¹))) ^ c i = s + s - 1) :
    directedCycle ℝ 2 ∈ stochasticRootLimits (twoByTwoStochastic s s) := by
  have hst_ne : s + s ≠ 2 := by linarith [hs.2]
  let μ : ℕ → ℝ := fun i ↦ -(|s + s - 1| ^ ((c i : ℝ)⁻¹))
  let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ twoByTwoRoot s s (μ i)
  have hBS : ∀ i, B i ∈ rowStochastic ℝ (Fin 2) := fun i ↦ by
    have hle1 : |s + s - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    have hr1 : |s + s - 1| ^ ((c i : ℝ)⁻¹) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) hle1 (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hr0 : 0 ≤ |s + s - 1| ^ ((c i : ℝ)⁻¹) := Real.rpow_nonneg (abs_nonneg _) _
    have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
    rw [show B i = twoByTwoRoot s s (μ i) from rfl, twoByTwoRoot_mem_rowStochastic_iff hs hs]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h : (1 - s) + (1 - s) * μ i = (1 - s) * (1 - |s + s - 1| ^ ((c i : ℝ)⁻¹)) := by
        dsimp [μ]; ring
      rw [h]; exact mul_nonneg hs1 (by linarith)
    · exact mul_nonneg hs1 (by dsimp [μ]; linarith)
    · exact mul_nonneg hs1 (by dsimp [μ]; linarith)
    · have h : (1 - s) + (1 - s) * μ i = (1 - s) * (1 - |s + s - 1| ^ ((c i : ℝ)⁻¹)) := by
        dsimp [μ]; ring
      rw [h]; exact mul_nonneg hs1 (by linarith)
  have hpow : ∀ i, B i ^ c i = twoByTwoStochastic s s := fun i ↦ by
    rw [show B i = twoByTwoRoot s s (μ i) from rfl, twoByTwoRoot_pow hst_ne, hpow_sign i,
      twoByTwoRoot_self_det hst_ne]
  have hμ_lim : Tendsto μ atTop (𝓝 (-1)) := by
    have hexp : Tendsto (fun i : ℕ ↦ (c i : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hc_mono.tendsto_atTop)
    have hr_lim : Tendsto (fun i : ℕ ↦ |s + s - 1| ^ ((c i : ℝ)⁻¹)) atTop
        (𝓝 (|s + s - 1| ^ (0 : ℝ))) :=
      tendsto_const_nhds.rpow hexp (Or.inl (abs_ne_zero.mpr hlam_ne))
    rw [Real.rpow_zero] at hr_lim
    simpa [μ] using hr_lim.neg
  have hlim : Tendsto B atTop (𝓝 (directedCycle ℝ 2)) := by
    rw [← twoByTwoRoot_neg_one_self hs.2.ne]
    exact (continuous_twoByTwoRoot s s).continuousAt.tendsto.comp hμ_lim
  exact mem_stochasticRootLimits.mpr ⟨c, B, hc_mono, hc1, hBS, hpow, hlim⟩

private lemma directedCycle_mem_stochasticRootLimits_of_self {s : ℝ} (hs : s ∈ Set.Ico 0 1)
    (hlam_ne : s + s - 1 ≠ 0) :
    directedCycle ℝ 2 ∈ stochasticRootLimits (twoByTwoStochastic s s) := by
  rcases lt_or_gt_of_ne hlam_ne with hneg | hpos
  · refine directedCycle_mem_stochasticRootLimits_of_seq hs hlam_ne
      (c := fun i ↦ 2 * i + 1) (fun a b h ↦ by change 2 * a + 1 < 2 * b + 1; omega)
      (fun i ↦ by omega) fun i ↦ ?_
    have hci_pos : (0 : ℝ) < (2 * i + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hr_pow : (|s + s - 1| ^ (((2 * i + 1 : ℕ) : ℝ)⁻¹)) ^ (2 * i + 1) = |s + s - 1| := by
      have h := Real.rpow_natCast (|s + s - 1| ^ (((2 * i + 1 : ℕ) : ℝ)⁻¹)) (2 * i + 1)
      rw [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ hci_pos.ne', Real.rpow_one] at h
      exact h.symm
    have hodd : Odd (2 * i + 1) := ⟨i, rfl⟩
    rw [hodd.neg_pow, hr_pow, abs_of_neg hneg]
    ring
  · refine directedCycle_mem_stochasticRootLimits_of_seq hs hlam_ne
      (c := fun i ↦ 2 * (i + 1)) (fun a b h ↦ by change 2 * (a + 1) < 2 * (b + 1); omega)
      (fun i ↦ by omega) fun i ↦ ?_
    have hci_pos : (0 : ℝ) < (2 * (i + 1) : ℕ) := Nat.cast_pos.mpr (by omega)
    have hr_pow : (|s + s - 1| ^ (((2 * (i + 1) : ℕ) : ℝ)⁻¹)) ^ (2 * (i + 1)) = |s + s - 1| := by
      have h := Real.rpow_natCast (|s + s - 1| ^ (((2 * (i + 1) : ℕ) : ℝ)⁻¹)) (2 * (i + 1))
      rw [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ hci_pos.ne', Real.rpow_one] at h
      exact h.symm
    have heven : Even (2 * (i + 1)) := ⟨i + 1, by omega⟩
    rw [heven.neg_pow, hr_pow, abs_of_pos hpos]

/-- Exact limit set when `s + t > 1` and `s ≠ t`: `L_+(A) = {1}`. -/
theorem stochasticRootLimits_twoByTwoStochastic_of_one_lt_add_ne {s t : ℝ}
    (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1) (hgt : 1 < s + t) (hne : s ≠ t) :
    stochasticRootLimits (twoByTwoStochastic s t) = {1} := by
  have hst_ne : s + t ≠ 2 := by linarith [hs.2, ht.2]
  have hlam_ne : s + t - 1 ≠ 0 := by linarith
  ext L
  rw [Set.mem_singleton_iff]
  constructor
  · intro hL
    obtain ⟨hdet | hdet, hLeq⟩ := det_mem_pair_of_mem_stochasticRootLimits hs ht hlam_ne hL
    · rw [hLeq, hdet, twoByTwoRoot_one hst_ne]
    · have hLsto := mem_rowStochastic_of_mem_stochasticRootLimits hL
      rw [hLeq, hdet, twoByTwoRoot_mem_rowStochastic_iff hs ht] at hLsto
      exfalso
      apply hne
      linarith [hLsto.1, hLsto.2.2.2]
  · rintro rfl
    exact one_mem_stochasticRootLimits_of_pos hs ht (by linarith)

/-- Exact limit set when `s + t > 1` and `s = t`: `L_+(A) = {1, directedCycle ℝ 2}`. -/
theorem stochasticRootLimits_twoByTwoStochastic_of_one_lt_add_eq {s : ℝ}
    (hs : s ∈ Set.Ico 0 1) (h2s : 1 < 2 * s) :
    stochasticRootLimits (twoByTwoStochastic s s) = {1, directedCycle ℝ 2} := by
  have hst_ne : s + s ≠ 2 := by linarith [hs.2]
  have hlam_ne : s + s - 1 ≠ 0 := by linarith
  ext L
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hL
    obtain ⟨hdet | hdet, hLeq⟩ := det_mem_pair_of_mem_stochasticRootLimits hs hs hlam_ne hL
    · left; rw [hLeq, hdet, twoByTwoRoot_one hst_ne]
    · right; rw [hLeq, hdet, twoByTwoRoot_neg_one_self hs.2.ne]
  · rintro (rfl | rfl)
    · exact one_mem_stochasticRootLimits_of_pos hs hs (by linarith)
    · exact directedCycle_mem_stochasticRootLimits_of_self hs hlam_ne

/-- Exact limit set when `s + t = 1`: `L_+(A) = {A}`. -/
theorem stochasticRootLimits_twoByTwoStochastic_of_add_eq_one {s t : ℝ}
    (ht : t ∈ Set.Ico 0 1) (heq : s + t = 1) :
    stochasticRootLimits (twoByTwoStochastic s t) = {twoByTwoStochastic s t} := by
  have hs_eq : s = 1 - t := by linarith
  rw [hs_eq]
  exact (twoByTwoStochastic_singular_properties ⟨ht.1, ht.2.le⟩).2.2.2.2.2

/-- Exact limit set when `s + t < 1` and `s = t`: `L_+(A) = {directedCycle ℝ 2}`. -/
theorem stochasticRootLimits_twoByTwoStochastic_of_add_lt_one_eq {s : ℝ}
    (hs : s ∈ Set.Ico 0 1) (h2s : 2 * s < 1) :
    stochasticRootLimits (twoByTwoStochastic s s) = {directedCycle ℝ 2} := by
  have hlam_neg : s + s - 1 < 0 := by linarith
  ext L
  rw [Set.mem_singleton_iff]
  constructor
  · intro hL
    obtain ⟨c, B, _, hc1, hBS, hpow, hlim⟩ := mem_stochasticRootLimits.mp hL
    have hdet_neg : ∀ i, (B i).det < 0 := fun i ↦ by
      obtain ⟨_, hdet⟩ := twoByTwoRoot_eq_of_mem_rowStochastic_pow_eq hs hs (hBS i) (hc1 i) (hpow i)
      by_contra! hnn
      exact hlam_neg.not_ge (hdet ▸ pow_nonneg hnn (c i))
    have hdet_lim : Tendsto (fun i ↦ (B i).det) atTop (𝓝 L.det) :=
      continuous_id.matrix_det.continuousAt.tendsto.comp hlim
    have hL_le : L.det ≤ 0 := le_of_tendsto hdet_lim (Eventually.of_forall fun i ↦ (hdet_neg i).le)
    obtain ⟨hdet | hdet, hLeq⟩ := det_mem_pair_of_mem_stochasticRootLimits hs hs hlam_neg.ne hL
    · exfalso; linarith
    · rw [hLeq, hdet, twoByTwoRoot_neg_one_self hs.2.ne]
  · rintro rfl
    exact directedCycle_mem_stochasticRootLimits_of_self hs hlam_neg.ne

/-- Exact limit set when `s + t < 1` and `s ≠ t`: `L_+(A) = ∅`. -/
theorem stochasticRootLimits_twoByTwoStochastic_of_add_lt_one_ne {s t : ℝ}
    (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1) (hlt : s + t < 1) (hne : s ≠ t) :
    stochasticRootLimits (twoByTwoStochastic s t) = ∅ := by
  have hgt : -1 < s + t - 1 := by rcases lt_or_gt_of_ne hne with h | h <;> linarith [hs.1, ht.1]
  obtain ⟨i, _, _, hP⟩ := (exists_stochasticRootExponents_eq_odd_le_iff hs ht).mpr
    ⟨hgt, by linarith, hne⟩
  ext L
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hL
  obtain ⟨c, B, hc_mono, hc1, hBS, hpow, _⟩ := mem_stochasticRootLimits.mp hL
  have hc_mem : ∀ k : ℕ, c k ≤ 2 * i + 1 := fun k ↦ by
    have hk : c k ∈ stochasticRootExponents (twoByTwoStochastic s t) := ⟨hc1 k, B k, hBS k, hpow k⟩
    rw [hP] at hk
    exact hk.2
  have hle := hc_mem (2 * i + 2)
  have hgt_k : 2 * i + 2 ≤ c (2 * i + 2) := hc_mono.id_le (2 * i + 2)
  omega

private lemma one_ne_directedCycle_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ directedCycle ℝ 2 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.one_apply_eq, directedCycle_apply, Fin.val_zero, zero_add] at h00
  norm_num [Nat.ModEq] at h00

private lemma twoByTwoStochastic_ne_one_of_mem_Ico {s t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    twoByTwoStochastic s t ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00
  linarith [ht.2]

private lemma twoByTwoStochastic_ne_directedCycle_of_add_eq_one {s t : ℝ} (hst : s + t = 1) :
    twoByTwoStochastic s t ≠ directedCycle ℝ 2 := by
  intro h
  have hdet := congrArg Matrix.det h
  rw [det_twoByTwoStochastic, det_directedCycle ℝ (by decide : 0 < 2)] at hdet
  norm_num at hdet
  linarith

/-- Corollary 5.3(1) (`cor:2x2limits`): `L_+(twoByTwoStochastic s t) = {1}` iff
`1 < s + t ∧ s ≠ t`. -/
theorem stochasticRootLimits_twoByTwoStochastic_eq_singleton_one_iff {s t : ℝ}
    (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1) :
    stochasticRootLimits (twoByTwoStochastic s t) = {1} ↔ 1 < s + t ∧ s ≠ t := by
  constructor
  · intro heq
    rcases lt_trichotomy (s + t) 1 with hlt | heq1 | hgt
    · by_cases hst : s = t
      · subst hst
        rw [stochasticRootLimits_twoByTwoStochastic_of_add_lt_one_eq hs (by linarith)] at heq
        have hmem : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ ({directedCycle ℝ 2} : Set _) :=
          heq ▸ Set.mem_singleton 1
        exact absurd (Set.mem_singleton_iff.mp hmem) one_ne_directedCycle_two
      · rw [stochasticRootLimits_twoByTwoStochastic_of_add_lt_one_ne hs ht hlt hst] at heq
        have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ (∅ : Set _) := heq ▸ Set.mem_singleton 1
        exact False.elim h1
    · rw [stochasticRootLimits_twoByTwoStochastic_of_add_eq_one ht heq1] at heq
      have hmem : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ ({twoByTwoStochastic s t} : Set _) :=
        heq ▸ Set.mem_singleton 1
      exact absurd (Set.mem_singleton_iff.mp hmem).symm (twoByTwoStochastic_ne_one_of_mem_Ico ht)
    · by_cases hst : s = t
      · subst hst
        rw [stochasticRootLimits_twoByTwoStochastic_of_one_lt_add_eq hs (by linarith)] at heq
        have hmem : directedCycle ℝ 2 ∈ ({1} : Set (Matrix (Fin 2) (Fin 2) ℝ)) :=
          heq ▸ Set.mem_insert_of_mem 1 (Set.mem_singleton _)
        exact absurd (Set.mem_singleton_iff.mp hmem).symm one_ne_directedCycle_two
      · exact ⟨hgt, hst⟩
  · rintro ⟨hgt, hne⟩
    exact stochasticRootLimits_twoByTwoStochastic_of_one_lt_add_ne hs ht hgt hne

/-- Corollary 5.3(2) (`cor:2x2limits`): `L_+(twoByTwoStochastic s t) = {1, C₂}` iff
`s = t ∧ 1 < 2 * s`. -/
theorem stochasticRootLimits_twoByTwoStochastic_eq_pair_iff {s t : ℝ}
    (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1) :
    stochasticRootLimits (twoByTwoStochastic s t) = {1, directedCycle ℝ 2} ↔
      s = t ∧ 1 < 2 * s := by
  constructor
  · intro heq
    have h1_in : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ stochasticRootLimits (twoByTwoStochastic s t) :=
      heq ▸ Set.mem_insert 1 _
    have hC_in : directedCycle ℝ 2 ∈ stochasticRootLimits (twoByTwoStochastic s t) :=
      heq ▸ Set.mem_insert_of_mem 1 (Set.mem_singleton _)
    rcases lt_trichotomy (s + t) 1 with hlt | heq1 | hgt
    · by_cases hst : s = t
      · subst hst
        rw [stochasticRootLimits_twoByTwoStochastic_of_add_lt_one_eq hs (by linarith)] at h1_in
        exact absurd (Set.mem_singleton_iff.mp h1_in) one_ne_directedCycle_two
      · rw [stochasticRootLimits_twoByTwoStochastic_of_add_lt_one_ne hs ht hlt hst] at h1_in
        exact False.elim h1_in
    · rw [stochasticRootLimits_twoByTwoStochastic_of_add_eq_one ht heq1] at h1_in
      exact absurd (Set.mem_singleton_iff.mp h1_in).symm (twoByTwoStochastic_ne_one_of_mem_Ico ht)
    · by_cases hst : s = t
      · exact ⟨hst, by linarith⟩
      · rw [stochasticRootLimits_twoByTwoStochastic_of_one_lt_add_ne hs ht hgt hst] at hC_in
        exact absurd (Set.mem_singleton_iff.mp hC_in).symm one_ne_directedCycle_two
  · rintro ⟨rfl, h2s⟩
    exact stochasticRootLimits_twoByTwoStochastic_of_one_lt_add_eq hs h2s

/-- Corollary 5.3(3) (`cor:2x2limits`): `L_+(twoByTwoStochastic s t) = {C₂}` iff
`s = t ∧ s + t < 1`. -/
theorem stochasticRootLimits_twoByTwoStochastic_eq_singleton_cycle_iff {s t : ℝ}
    (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1) :
    stochasticRootLimits (twoByTwoStochastic s t) = {directedCycle ℝ 2} ↔
      s = t ∧ s + t < 1 := by
  constructor
  · intro heq
    have hC_in : directedCycle ℝ 2 ∈ stochasticRootLimits (twoByTwoStochastic s t) :=
      heq ▸ Set.mem_singleton _
    rcases lt_trichotomy (s + t) 1 with hlt | heq1 | hgt
    · by_cases hst : s = t
      · exact ⟨hst, hlt⟩
      · rw [stochasticRootLimits_twoByTwoStochastic_of_add_lt_one_ne hs ht hlt hst] at hC_in
        exact False.elim hC_in
    · rw [stochasticRootLimits_twoByTwoStochastic_of_add_eq_one ht heq1] at hC_in
      exact absurd (Set.mem_singleton_iff.mp hC_in).symm
        (twoByTwoStochastic_ne_directedCycle_of_add_eq_one heq1)
    · by_cases hst : s = t
      · subst hst
        rw [stochasticRootLimits_twoByTwoStochastic_of_one_lt_add_eq hs (by linarith)] at heq
        have h1_in : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ ({directedCycle ℝ 2} : Set _) :=
          heq ▸ Set.mem_insert 1 _
        exact absurd (Set.mem_singleton_iff.mp h1_in) one_ne_directedCycle_two
      · rw [stochasticRootLimits_twoByTwoStochastic_of_one_lt_add_ne hs ht hgt hst] at hC_in
        exact absurd (Set.mem_singleton_iff.mp hC_in).symm one_ne_directedCycle_two
  · rintro ⟨rfl, hlt⟩
    exact stochasticRootLimits_twoByTwoStochastic_of_add_lt_one_eq hs (by linarith)

/-- Corollary 5.3(4) (`cor:2x2limits`): `P_+(twoByTwoStochastic s t)` is finite iff
`s + t < 1 ∧ s ≠ t`. -/
theorem finite_stochasticRootExponents_twoByTwoStochastic_iff {s t : ℝ}
    (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1) :
    (stochasticRootExponents (twoByTwoStochastic s t)).Finite ↔ s + t < 1 ∧ s ≠ t := by
  constructor
  · intro hfin
    by_contra! hnot
    by_cases hge : 1 ≤ s + t
    · have hP := (stochasticRootExponents_twoByTwoStochastic_eq_posNat_iff hs ht).mpr (by linarith)
      exact infinite_posNat (hP ▸ hfin)
    · have hst : s = t := hnot (by linarith)
      subst hst
      have hP := (stochasticRootExponents_twoByTwoStochastic_eq_odd_iff hs ht).mpr
        ⟨rfl, by linarith⟩
      rw [arithProgNat_two_one_eq_odd] at hP
      have hinf_odd : ({c : ℕ | Odd c} : Set ℕ).Infinite :=
        Set.infinite_iff_exists_gt.mpr fun n ↦ ⟨2 * n + 1, ⟨n, rfl⟩, by omega⟩
      exact hinf_odd (hP ▸ hfin)
  · rintro ⟨hlt, hne⟩
    have hgt : -1 < s + t - 1 := by rcases lt_or_gt_of_ne hne with h | h <;> linarith [hs.1, ht.1]
    obtain ⟨i, _, _, hP⟩ := (exists_stochasticRootExponents_eq_odd_le_iff hs ht).mpr
      ⟨hgt, by linarith, hne⟩
    rw [hP]
    exact (Set.finite_Iic (2 * i + 1)).subset fun _ hc ↦ hc.2

/-- Bundled Corollary 5.3 (`cor:2x2limits`) for `A = twoByTwoStochastic s t` (`s, t ∈ [0, 1)`). -/
theorem twoByTwoStochastic_cor_limits {s t : ℝ} (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1) :
    let A := twoByTwoStochastic s t
    (stochasticRootLimits A = {1} ↔ 1 < s + t ∧ s ≠ t) ∧
      (stochasticRootLimits A = {1, directedCycle ℝ 2} ↔ s = t ∧ 1 < 2 * s) ∧
      (stochasticRootLimits A = {directedCycle ℝ 2} ↔ s = t ∧ s + t < 1) ∧
      ((stochasticRootExponents A).Finite ↔ s + t < 1 ∧ s ≠ t) :=
  ⟨stochasticRootLimits_twoByTwoStochastic_eq_singleton_one_iff hs ht,
    stochasticRootLimits_twoByTwoStochastic_eq_pair_iff hs ht,
    stochasticRootLimits_twoByTwoStochastic_eq_singleton_cycle_iff hs ht,
    finite_stochasticRootExponents_twoByTwoStochastic_iff hs ht⟩

end CorLimits

end Papers.arxiv_2409_11125

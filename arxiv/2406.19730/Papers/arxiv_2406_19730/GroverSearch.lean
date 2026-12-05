module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saiyam Sakhuja, S. Balakrishnan,
   "Quantum-Enhanced Secure Approval Voting Protocol", arXiv:2406.19730,
   https://arxiv.org/abs/2406.19730. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.LinearAlgebra.Matrix.Permutative.Grover

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grover's Search Algorithm for Voting Database Verification

This module formalizes Grover's quantum search operator used by the scrutineer `Charlie_i` to
locate Alice's hash ID in the voting database during the Tally Phase of Saiyam Sakhuja and
S. Balakrishnan, *"Quantum-Enhanced Secure Approval Voting Protocol"* (`arXiv:2406.19730`,
`main.tex:138`), building directly on `Matrix.groverMatrix` from
`PaperLib.LinearAlgebra.Matrix.Permutative.Grover`.

## Main definitions

* `groverDiffusion`, `groverOracle`, `groverIterate`: the Grover diffusion operator
  (`Matrix.groverMatrix M ℂ`), target phase oracle `I - 2 |w⟩⟨w|`, and Grover iterate `D · O_w`.
* `groverAngle`, `groverUniform`, `groverTarget`, `groverPerp`: rotation angle
  `θ = arcsin (1 / √M)` and the invariant two-dimensional Grover subspace basis.

## Main results

* `groverOracle_mem_unitaryGroup`, `groverDiffusion_mem_unitaryGroup`,
  `groverIterate_mem_unitaryGroup`: unitarity of the oracle, diffusion, and Grover iterate.
* `groverIterate_pow_uniform`: exact `k`-step rotation identity
  `G^k |s⟩ = sin((2k + 1) θ) |w⟩ + cos((2k + 1) θ) |s_⊥⟩`.
* `grover_success_prob`: Born measurement probability `sin²((2k + 1) θ)` of locating the target
  hash ID after `k` iterations.
* `grover_four_exact_one_iteration`: for a `4`-entry (`2`-qubit) database, `1` Grover iteration
  locates the target hash ID with exact probability `1`.
* `grover_database_query_prob`, `grover_database_search_success`: `CslibFrontier` query-complexity
  guarantees (`1 - 1 / M` success probability in `≤ π √M / 4` queries).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_19730

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Grover oracle, diffusion operator, and iterate -/

/-- Grover diffusion matrix `D = (2 / M) J - I` on a database of size `M`, reusing
`Matrix.groverMatrix` from `PaperLib.LinearAlgebra.Matrix.Permutative.Grover`. -/
noncomputable def groverDiffusion (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.groverMatrix M ℂ

/-- Phase-flip oracle `O_w = I - 2 |w⟩⟨w|` marking target database index `w : Fin M`. -/
def groverOracle (M : ℕ) (w : Fin M) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal fun x ↦ if x = w then (-1 : ℂ) else 1

/-- Single Grover search iteration `G_w = D · O_w` (`main.tex:138`). -/
noncomputable def groverIterate (M : ℕ) (w : Fin M) : Matrix (Fin M) (Fin M) ℂ :=
  groverDiffusion M * groverOracle M w

/-- Grover rotation half-angle `θ = arcsin (1 / √M)` for database size `M`. -/
noncomputable def groverAngle (M : ℕ) : ℝ :=
  Real.arcsin (1 / Real.sqrt M)

/-- Uniform superposition state `|s⟩ = (1 / √M) ∑_x |x⟩` over a database of size `M`. -/
noncomputable def groverUniform (M : ℕ) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun _ ↦ ((1 / Real.sqrt M : ℝ) : ℂ)

/-- Target basis state `|w⟩` in `EuclideanSpace ℂ (Fin M)`. -/
noncomputable def groverTarget (M : ℕ) (w : Fin M) : EuclideanSpace ℂ (Fin M) :=
  EuclideanSpace.basisFun (Fin M) ℂ w

/-- Normalized uniform superposition `|s_⊥⟩` over all non-target database entries `x ≠ w`. -/
noncomputable def groverPerp (M : ℕ) (w : Fin M) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun x ↦ if x = w then 0 else ((1 / Real.sqrt ((M - 1 : ℕ) : ℝ) : ℝ) : ℂ)

/-- Coordinate evaluation of `groverUniform`. -/
@[simp]
theorem groverUniform_apply (M : ℕ) (x : Fin M) :
    groverUniform M x = ((1 / Real.sqrt M : ℝ) : ℂ) := by rfl

/-- Coordinate evaluation of `groverTarget`. -/
@[simp]
theorem groverTarget_apply (M : ℕ) (w x : Fin M) :
    groverTarget M w x = if x = w then 1 else 0 := by
  simp [groverTarget, EuclideanSpace.basisFun_apply]

/-- Coordinate evaluation of `groverPerp`. -/
@[simp]
theorem groverPerp_apply (M : ℕ) (w x : Fin M) :
    groverPerp M w x = if x = w then 0 else ((1 / Real.sqrt ((M - 1 : ℕ) : ℝ) : ℝ) : ℂ) := by rfl

/-- The phase-flip oracle `groverOracle M w` is Hermitian. -/
@[simp]
theorem groverOracle_conjTranspose (M : ℕ) (w : Fin M) :
    (groverOracle M w)ᴴ = groverOracle M w := by
  ext i j
  simp only [groverOracle, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; split_ifs <;> simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

/-- The phase-flip oracle `groverOracle M w` is unitary. -/
theorem groverOracle_mem_unitaryGroup (M : ℕ) (w : Fin M) :
    groverOracle M w ∈ Matrix.unitaryGroup (Fin M) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, groverOracle_conjTranspose]
  ext i j
  simp only [groverOracle, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> norm_num

/-- The Grover diffusion matrix `groverDiffusion M` is Hermitian. -/
@[simp]
theorem groverDiffusion_conjTranspose (M : ℕ) :
    (groverDiffusion M)ᴴ = groverDiffusion M := by
  ext i j
  simp only [groverDiffusion, Matrix.conjTranspose_apply, Matrix.groverMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

/-- The Grover diffusion matrix `groverDiffusion M` is unitary for every `M ≥ 1`. -/
theorem groverDiffusion_mem_unitaryGroup {M : ℕ} (hM : 0 < M) :
    groverDiffusion M ∈ Matrix.unitaryGroup (Fin M) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, groverDiffusion_conjTranspose,
    groverDiffusion]
  exact Matrix.groverMatrix_mul_self (Nat.cast_ne_zero.mpr hM.ne')

/-- The Grover iterate `groverIterate M w` is unitary for every `M ≥ 1`. -/
theorem groverIterate_mem_unitaryGroup {M : ℕ} (hM : 0 < M) (w : Fin M) :
    groverIterate M w ∈ Matrix.unitaryGroup (Fin M) ℂ :=
  Submonoid.mul_mem _ (groverDiffusion_mem_unitaryGroup hM) (groverOracle_mem_unitaryGroup M w)

/-! ### 2. Exact two-dimensional rotation analysis -/

private lemma sin_groverAngle {M : ℕ} (hM : 2 ≤ M) :
    Real.sin (groverAngle M) = 1 / Real.sqrt M := by
  have h1le : (1 : ℝ) ≤ Real.sqrt M := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ M by omega))
  have hle : 1 / Real.sqrt M ≤ 1 := div_le_one_of_le₀ h1le (Real.sqrt_nonneg _)
  have hge : -1 ≤ 1 / Real.sqrt M := by linarith [div_nonneg zero_le_one (Real.sqrt_nonneg M)]
  exact Real.sin_arcsin hge hle

private lemma cos_groverAngle {M : ℕ} (hM : 2 ≤ M) :
    Real.cos (groverAngle M) = Real.sqrt ((M - 1 : ℕ) : ℝ) / Real.sqrt M := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ M by omega)
  rw [groverAngle, Real.cos_arcsin, div_pow, one_pow, Real.sq_sqrt hMpos.le]
  have hsub : 1 - 1 / (M : ℝ) = ((M - 1 : ℕ) : ℝ) / (M : ℝ) := by
    rw [hM1]
    field_simp [hMpos.ne']
  rw [hsub, Real.sqrt_div (Nat.cast_nonneg _)]

private lemma cos_two_groverAngle {M : ℕ} (hM : 2 ≤ M) :
    Real.cos (2 * groverAngle M) = 1 - 2 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := by positivity
  rw [Real.cos_two_mul', Real.cos_sq', sin_groverAngle hM, div_pow, one_pow,
    Real.sq_sqrt hMpos.le]
  ring

private lemma sin_two_groverAngle {M : ℕ} (hM : 2 ≤ M) :
    Real.sin (2 * groverAngle M) = 2 * Real.sqrt ((M - 1 : ℕ) : ℝ) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := by positivity
  rw [Real.sin_two_mul, sin_groverAngle hM, cos_groverAngle hM]
  have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hMpos.le
  calc 2 * (1 / Real.sqrt M) * (Real.sqrt ((M - 1 : ℕ) : ℝ) / Real.sqrt M)
      = 2 * Real.sqrt ((M - 1 : ℕ) : ℝ) / (Real.sqrt M * Real.sqrt M) := by ring
    _ = 2 * Real.sqrt ((M - 1 : ℕ) : ℝ) / (M : ℝ) := by rw [hsq]

private lemma toEuclideanLin_apply_entry {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (ψ : EuclideanSpace ℂ (Fin M)) (i : Fin M) :
    (Matrix.toEuclideanLin A ψ) i = ∑ j : Fin M, A i j * ψ j := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply]
  simp [EuclideanSpace.basisFun_apply, Pi.single_apply, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_mul_vec {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℂ)
    (ψ : EuclideanSpace ℂ (Fin M)) :
    Matrix.toEuclideanLin (A * B) ψ =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B ψ) := by
  ext i
  simp only [toEuclideanLin_apply_entry, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma groverIterate_apply_vec {M : ℕ} (w : Fin M) (ψ : EuclideanSpace ℂ (Fin M))
    (i : Fin M) :
    (Matrix.toEuclideanLin (groverIterate M w) ψ) i =
      (2 : ℂ) / (M : ℂ) * (∑ j : Fin M, (if j = w then (-1 : ℂ) else 1) * ψ j) -
        (if i = w then (-1 : ℂ) else 1) * ψ i := by
  rw [toEuclideanLin_apply_entry]
  have hentry : ∀ j : Fin M,
      groverIterate M w i j =
        ((2 : ℂ) / (M : ℂ) - if i = j then 1 else 0) * (if j = w then (-1 : ℂ) else 1) := by
    intro j
    rw [groverIterate, groverDiffusion, groverOracle, Matrix.mul_diagonal,
      Matrix.groverMatrix_apply]
  simp_rw [hentry, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hm; exact (hm (Finset.mem_univ i)).elim

/-- Decomposition of the uniform superposition in the `{|w⟩, |s_⊥⟩}` basis. -/
theorem groverUniform_eq_sin_cos {M : ℕ} (hM : 2 ≤ M) (w : Fin M) :
    groverUniform M =
      (Real.sin (groverAngle M) : ℂ) • groverTarget M w +
        (Real.cos (groverAngle M) : ℂ) • groverPerp M w := by
  have hsin := sin_groverAngle hM
  have hcos := cos_groverAngle hM
  have hM1pos : (0 : ℝ) < Real.sqrt ((M - 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  ext i
  simp only [groverUniform_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    groverTarget_apply, groverPerp_apply, hsin, hcos]
  by_cases hi : i = w
  · simp [hi]
  · simp only [hi, ↓reduceIte, mul_zero, zero_add]
    norm_cast
    field_simp [hM1pos.ne']

/-- Action of one Grover iteration on the target state `|w⟩`. -/
theorem groverIterate_target {M : ℕ} (hM : 2 ≤ M) (w : Fin M) :
    Matrix.toEuclideanLin (groverIterate M w) (groverTarget M w) =
      (Real.cos (2 * groverAngle M) : ℂ) • groverTarget M w -
        (Real.sin (2 * groverAngle M) : ℂ) • groverPerp M w := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hM1pos : (0 : ℝ) < Real.sqrt ((M - 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  ext i
  rw [groverIterate_apply_vec]
  have hsum : (∑ j : Fin M, (if j = w then (-1 : ℂ) else 1) * groverTarget M w j) = -1 := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro j _ hjw; simp [hjw]
    · intro hm; exact (hm (Finset.mem_univ w)).elim
  rw [hsum]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, groverTarget_apply, groverPerp_apply,
    cos_two_groverAngle hM, sin_two_groverAngle hM]
  by_cases hi : i = w
  · simp only [hi, ↓reduceIte, mul_one, mul_zero, sub_zero]
    push_cast
    ring
  · simp only [hi, ↓reduceIte, mul_zero, sub_zero, zero_sub]
    have hM1ne : (Real.sqrt ((M - 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hM1pos.ne'
    have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hM1ne, hMne]

/-- Action of one Grover iteration on the orthogonal complement state `|s_⊥⟩`. -/
theorem groverIterate_perp {M : ℕ} (hM : 2 ≤ M) (w : Fin M) :
    Matrix.toEuclideanLin (groverIterate M w) (groverPerp M w) =
      (Real.sin (2 * groverAngle M) : ℂ) • groverTarget M w +
        (Real.cos (2 * groverAngle M) : ℂ) • groverPerp M w := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hM1nat : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1pos : (0 : ℝ) < Real.sqrt ((M - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hM1nat
  have hM1cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ M by omega)
  ext i
  rw [groverIterate_apply_vec]
  have hsum :
      (∑ j : Fin M, (if j = w then (-1 : ℂ) else 1) * groverPerp M w j) =
        ((Real.sqrt ((M - 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w)]
    have hrest :
        (∑ j ∈ Finset.univ.erase w, (if j = w then (-1 : ℂ) else 1) * groverPerp M w j) =
          ∑ _j ∈ Finset.univ.erase w, ((1 / Real.sqrt ((M - 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjw : j ≠ w := (Finset.mem_erase.mp hj).1
      simp [hjw]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ w),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [↓reduceIte, groverPerp_apply, mul_zero, zero_add]
    norm_cast
    have hsq : Real.sqrt ((M - 1 : ℕ) : ℝ) * Real.sqrt ((M - 1 : ℕ) : ℝ) = ((M - 1 : ℕ) : ℝ) :=
      Real.mul_self_sqrt hM1nat.le
    field_simp [hM1pos.ne']
    linarith [hsq]
  rw [hsum]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, groverTarget_apply, groverPerp_apply,
    cos_two_groverAngle hM, sin_two_groverAngle hM]
  by_cases hi : i = w
  · simp only [hi, ↓reduceIte, mul_one, mul_zero, add_zero, sub_zero]
    push_cast
    ring
  · simp only [hi, ↓reduceIte, mul_zero, zero_add, one_mul]
    have hM1ne : (Real.sqrt ((M - 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hM1pos.ne'
    have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsq : (Real.sqrt ((M - 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt ((M - 1 : ℕ) : ℝ) : ℂ) =
        (M : ℂ) - 1 := by
      have hr : Real.sqrt ((M - 1 : ℕ) : ℝ) * Real.sqrt ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Real.mul_self_sqrt hM1nat.le, hM1cast]
      exact_mod_cast hr
    push_cast
    field_simp [hM1ne, hMne]
    linear_combination 2 * hsq

/-- Exact `k`-iteration Grover state formula (`main.tex:138`):
`G_w^k |s⟩ = sin((2k + 1) θ) |w⟩ + cos((2k + 1) θ) |s_⊥⟩`. -/
theorem groverIterate_pow_uniform {M : ℕ} (hM : 2 ≤ M) (w : Fin M) (k : ℕ) :
    Matrix.toEuclideanLin ((groverIterate M w) ^ k) (groverUniform M) =
      (Real.sin ((2 * k + 1 : ℝ) * groverAngle M) : ℂ) • groverTarget M w +
        (Real.cos ((2 * k + 1 : ℝ) * groverAngle M) : ℂ) • groverPerp M w := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, one_mul]
    have hone : Matrix.toEuclideanLin (1 : Matrix (Fin M) (Fin M) ℂ) (groverUniform M) =
        groverUniform M := by
      ext i
      rw [toEuclideanLin_apply_entry]
      simp [Matrix.one_apply]
    rw [hone]
    exact groverUniform_eq_sin_cos hM w
  | succ k ih =>
    rw [pow_succ', toEuclideanLin_mul_vec, ih, map_add, map_smul, map_smul,
      groverIterate_target hM w, groverIterate_perp hM w]
    set α : ℝ := (2 * k + 1 : ℝ) * groverAngle M
    set β : ℝ := 2 * groverAngle M
    have hαβ : (2 * ((k + 1 : ℕ) : ℝ) + 1) * groverAngle M = α + β := by
      simp only [α, β, Nat.cast_add, Nat.cast_one]
      ring
    rw [hαβ, Real.sin_add, Real.cos_add]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- Born measurement probability of locating Alice's target hash ID `w` after `k` Grover
iterations in a database of size `M ≥ 2` (`main.tex:138`). -/
theorem grover_success_prob {M : ℕ} (hM : 2 ≤ M) (w : Fin M) (k : ℕ) :
    ‖(Matrix.toEuclideanLin ((groverIterate M w) ^ k) (groverUniform M)) w‖ ^ 2 =
      Real.sin ((2 * k + 1 : ℝ) * groverAngle M) ^ 2 := by
  rw [groverIterate_pow_uniform hM w k]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, groverTarget_apply, groverPerp_apply,
    ↓reduceIte, mul_one, mul_zero, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Exact one-iteration search for a `4`-entry (`2`-qubit) database: `groverAngle 4 = π / 6`,
so a single Grover iteration finds Alice's hash ID with probability `1` (`main.tex:138, 164`). -/
theorem grover_four_exact_one_iteration (w : Fin 4) :
    ‖(Matrix.toEuclideanLin ((groverIterate 4 w) ^ 1) (groverUniform 4)) w‖ ^ 2 = 1 := by
  rw [grover_success_prob (by omega : 2 ≤ 4) w 1]
  have hang : groverAngle 4 = Real.pi / 6 := by
    rw [groverAngle]
    have hval : (1 : ℝ) / Real.sqrt (4 : ℕ) = 1 / 2 := by
      have h4 : Real.sqrt (4 : ℕ) = 2 := by
        rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    rw [hval, ← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  rw [hang]
  have harg : (2 * ((1 : ℕ) : ℝ) + 1) * (Real.pi / 6) = Real.pi / 2 := by
    norm_num
    ring
  rw [harg, Real.sin_pi_div_two, one_pow]

/-- Exact `k`-query success probability in the `CslibFrontier` quantum query-complexity model of
Grover's search (`main.tex:138`), recalling `Cslib.Quantum.regProb_run_grover`. -/
theorem grover_database_query_prob {M : ℕ} (hM : 2 ≤ M) (w : Fin M) (k : ℕ) :
    Cslib.Quantum.regProb
        (Cslib.Quantum.run (Cslib.Quantum.grover M) (Cslib.Quantum.uniform M)
          (Cslib.Quantum.marked w) k) w =
      Real.sin ((2 * k + 1) * Cslib.Quantum.groverAngle M) ^ 2 :=
  Cslib.Quantum.regProb_run_grover hM w k

/-- `O(√M)` quantum database search guarantee for `Charlie_i`'s hash-ID lookup (`main.tex:138`):
in `T = ⌊π / (4 θ)⌋ ≤ π √M / 4` queries, Grover's algorithm locates Alice's target hash ID with
probability at least `1 - 1 / M`, recalling `Cslib.Quantum.grover_success`. -/
theorem grover_database_search_success {M : ℕ} (hM : 2 ≤ M) (w : Fin M) :
    1 - (M : ℝ)⁻¹ ≤
        Cslib.Quantum.regProb
          (Cslib.Quantum.run (Cslib.Quantum.grover M) (Cslib.Quantum.uniform M)
            (Cslib.Quantum.marked w) ⌊Real.pi / (4 * Cslib.Quantum.groverAngle M)⌋₊) w ∧
      (⌊Real.pi / (4 * Cslib.Quantum.groverAngle M)⌋₊ : ℝ) ≤ Real.pi * Real.sqrt M / 4 :=
  Cslib.Quantum.grover_success hM w

end Papers.arxiv_2406_19730

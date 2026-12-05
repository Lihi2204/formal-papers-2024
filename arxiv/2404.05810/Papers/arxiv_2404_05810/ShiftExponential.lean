module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Motlagh, Modjtaba Shokrian Zini,
   Juan Miguel Arrazola, Nathan Wiebe, "Ground State Preparation via Dynamical Cooling",
   arXiv:2404.05810, https://arxiv.org/abs/2404.05810. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05810.Defs
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Spectral Threshold Projectors and Exponential of the Coherent Shift Hamiltonian

This module establishes the properties of the threshold projector `Π_{< E}(H)` (Eq. (3)) and
proves Lemma 4 (`lem:Shift_exponential`, `main.tex:200-216`) of *Ground State Preparation via
Dynamical Cooling* (`arXiv:2404.05810`):

`exp(i SHIFT_n(H)) = (⨂_{m=0}^{n-1} Phase(2^m · 2π / 2^n)) ⊗ exp(i H)`.

## Main results

* `isStarProjection_thresholdProjector` — `Π_{< E}(H)` is a Hermitian orthogonal projector.
* `thresholdProjector_eq_sum_outer` — `Π_{< E}(H) = ∑_{λ_j < E} |λ_j⟩⟨λ_j|`.
* `reflection_thresholdProjector_eq_cfc` — `REF(Π_{< E}(H))` acts as `-1` on energies `< E` and
  `+1` on energies `≥ E`.
* `shift_exponential` — Lemma 4 (`lem:Shift_exponential`), implementing `e^{i SHIFT_n(H)}` with
  one call to `e^{i H}` and `n` single-qubit phase gates.
-/

public section

noncomputable section

open Matrix Complex
open scoped Kronecker

namespace Papers.arxiv_2404_05810

/-! ### Properties of `thresholdProjector` (Eq. (3)) -/

/-- `Π_{< E}(H)` is a star projection (`P² = P` and `Pᴴ = P`). -/
theorem isStarProjection_thresholdProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E : ℝ) :
    IsStarProjection (thresholdProjector hH E) := by
  rw [isStarProjection_iff', thresholdProjector_eq_cfc]
  have hcfc_mul :
      hH.cfc (fun lam => if lam < E then (1 : ℝ) else 0) *
        hH.cfc (fun lam => if lam < E then (1 : ℝ) else 0) =
      hH.cfc (fun lam => (if lam < E then (1 : ℝ) else 0) *
        (if lam < E then (1 : ℝ) else 0)) := by
    simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, mul_assoc]
    have hu : (star hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
    calc
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
          (diagonal (RCLike.ofReal ∘ (fun lam => if lam < E then (1 : ℝ) else 0) ∘
            hH.eigenvalues) *
          ((star hH.eigenvectorUnitary : Matrix ι ι ℂ) *
            ((hH.eigenvectorUnitary : Matrix ι ι ℂ) *
              (diagonal (RCLike.ofReal ∘ (fun lam => if lam < E then (1 : ℝ) else 0) ∘
                hH.eigenvalues) *
              (star hH.eigenvectorUnitary : Matrix ι ι ℂ)))))
        = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
          (diagonal (RCLike.ofReal ∘ (fun lam => if lam < E then (1 : ℝ) else 0) ∘
            hH.eigenvalues) *
          (((star hH.eigenvectorUnitary : Matrix ι ι ℂ) *
            (hH.eigenvectorUnitary : Matrix ι ι ℂ)) *
            (diagonal (RCLike.ofReal ∘ (fun lam => if lam < E then (1 : ℝ) else 0) ∘
              hH.eigenvalues) *
            (star hH.eigenvectorUnitary : Matrix ι ι ℂ)))) := by
          simp only [mul_assoc]
      _ = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
          ((diagonal (RCLike.ofReal ∘ (fun lam => if lam < E then (1 : ℝ) else 0) ∘
              hH.eigenvalues) *
            diagonal (RCLike.ofReal ∘ (fun lam => if lam < E then (1 : ℝ) else 0) ∘
              hH.eigenvalues)) *
          (star hH.eigenvectorUnitary : Matrix ι ι ℂ)) := by
          rw [hu, one_mul, mul_assoc]
      _ = _ := by
          rw [diagonal_mul_diagonal]
          congr 2
          ext i j
          simp only [diagonal_apply, Function.comp_apply]
          by_cases hij : i = j
          · subst hij; split_ifs <;> simp
          · simp [hij]
  constructor
  · rw [hcfc_mul]
    congr 1; ext lam; split_ifs <;> norm_num
  · simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_mul,
      Matrix.star_eq_conjTranspose, diagonal_conjTranspose, conjTranspose_conjTranspose, mul_assoc]
    congr 2
    ext i j
    simp only [diagonal_apply, Pi.star_apply, Function.comp_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> simp
    · simp [hij]

/-- `Π_{< E}(H)` is Hermitian. -/
theorem thresholdProjector_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E : ℝ) :
    (thresholdProjector hH E).IsHermitian :=
  (isStarProjection_thresholdProjector hH E).isSelfAdjoint

/-- Outer-product spectral decomposition `Π_{< E}(H) = ∑_{λ_j < E} |λ_j⟩⟨λ_j|` matching
Eq. (3) (`def:proj_threshold`). -/
theorem thresholdProjector_eq_sum_outer {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E : ℝ) :
    thresholdProjector hH E =
      ∑ j ∈ Finset.univ.filter (fun j => hH.eigenvalues j < E),
        Matrix.of fun r c =>
          (hH.eigenvectorBasis j : EuclideanSpace ℂ ι) r *
            star ((hH.eigenvectorBasis j : EuclideanSpace ℂ ι) c) := by
  rw [thresholdProjector_eq_cfc]
  ext r c
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.of_apply, Function.comp_apply,
    Finset.sum_filter]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol : ∀ x, (hH.eigenvectorUnitary : Matrix ι ι ℂ) x j =
      (hH.eigenvectorBasis j : EuclideanSpace ℂ ι) x := fun _ => rfl
  rw [hcol r, hcol c]
  split_ifs <;> simp

/-- `REF(Π_{< E}(H))` equals the spectral functional calculus of the sign function `λ ↦ -1` for
`λ < E` and `+1` for `λ ≥ E`. -/
theorem reflection_thresholdProjector_eq_cfc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E : ℝ) :
    reflection (thresholdProjector hH E) =
      hH.cfc (fun lam => if lam < E then (-1 : ℝ) else 1) := by
  have hone : (1 : Matrix ι ι ℂ) = hH.cfc (fun _ => (1 : ℝ)) := by
    simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    have hdiag : diagonal (RCLike.ofReal ∘ (fun _ : ℝ => (1 : ℝ)) ∘ hH.eigenvalues) =
        (1 : Matrix ι ι ℂ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag, mul_one]
    exact (Unitary.coe_mul_star_self hH.eigenvectorUnitary).symm
  rw [reflection_eq_one_sub, thresholdProjector_eq_cfc, hone]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have h2 : (2 : Matrix ι ι ℂ) * ((hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (RCLike.ofReal ∘ (fun lam => if lam < E then (1 : ℝ) else 0) ∘ hH.eigenvalues) *
      (star hH.eigenvectorUnitary : Matrix ι ι ℂ)) =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      ((2 : ℂ) • diagonal (RCLike.ofReal ∘ (fun lam => if lam < E then (1 : ℝ) else 0) ∘
        hH.eigenvalues)) *
      (star hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [show (2 : Matrix ι ι ℂ) = (2 : ℂ) • (1 : Matrix ι ι ℂ) by
      rw [two_smul, show (2 : Matrix ι ι ℂ) = 1 + 1 by norm_num]]
    simp only [smul_mul_assoc, one_mul, mul_smul_comm]
  rw [h2, ← sub_mul, ← mul_sub]
  congr 2
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Function.comp_apply,
    smul_eq_mul]
  split_ifs <;> norm_num

/-! ### Lemma 4: Exponential of the Coherent Shift Hamiltonian (`lem:Shift_exponential`) -/

/-- Upper bound `bitstringNat b < 2 ^ n` for any `n`-qubit bitstring `b`. -/
theorem bitstringNat_lt {n : ℕ} (b : Fin n → Fin 2) : bitstringNat b < 2 ^ n := by
  induction n with
  | zero => simp [bitstringNat_eq_sum]
  | succ n ih =>
    rw [bitstringNat_eq_sum, Fin.sum_univ_castSucc]
    have hprev : bitstringNat (fun m : Fin n => b m.castSucc) < 2 ^ n := ih _
    rw [bitstringNat_eq_sum] at hprev
    have hlast : (b (Fin.last n)).val ≤ 1 := Nat.lt_succ_iff.mp (b (Fin.last n)).isLt
    have hmul : (b (Fin.last n)).val * 2 ^ n ≤ 2 ^ n :=
      calc
        (b (Fin.last n)).val * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ hlast
        _ = 2 ^ n := one_mul _
    change (∑ m : Fin n, (b m.castSucc).val * 2 ^ (m : ℕ)) +
        (b (Fin.last n)).val * 2 ^ n < 2 ^ (n + 1)
    rw [pow_succ']
    omega

/-- Entrywise formula for the `n`-qubit tensor product of phase gates. -/
theorem nQubitTensor_phaseGate_apply {n : ℕ} (θ : Fin n → ℝ) (a b : Fin n → Fin 2) :
    nQubitTensor (fun m => phaseGate (θ m)) a b =
      if a = b then
        Complex.exp (-Complex.I * ∑ m : Fin n, ((a m).val : ℂ) * (θ m : ℂ))
      else 0 := by
  rw [nQubitTensor_entry]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun m _ => ?_
    match ha : a m with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
  · rw [ite_eq_right (fun h => absurd h hab)]
    have hne : ∃ m : Fin n, a m ≠ b m := by
      by_contra h
      push Not at h
      exact hab (funext h)
    obtain ⟨m, hm⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
    match ha : a m, hb : b m with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (ha.trans hb.symm) hm
    | ⟨0, _⟩, ⟨1, _⟩ => simp
    | ⟨1, _⟩, ⟨0, _⟩ => simp
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (ha.trans hb.symm) hm

/-- Sum of binary-weighted phase angles equals `bitstringNat a * 2π / 2^n`. -/
theorem sum_bitstring_phase_angles {n : ℕ} (a : Fin n → Fin 2) :
    ∑ m : Fin n, ((a m).val : ℂ) *
        (((2 ^ (m : ℕ) : ℝ) * (2 * Real.pi) / (2 ^ n : ℝ) : ℝ) : ℂ) =
      (((bitstringNat a : ℝ) * (2 * Real.pi) / (2 ^ n : ℝ) : ℝ) : ℂ) := by
  rw [bitstringNat_eq_sum]
  push_cast
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

private def blockDiagFirst {κ ι : Type*} [DecidableEq κ] (v : κ → Matrix ι ι ℂ) :
    Matrix (κ × ι) (κ × ι) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then v p.1 p.2 q.2 else 0

private theorem blockDiagFirst_one {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] :
    blockDiagFirst (fun _ : κ => (1 : Matrix ι ι ℂ)) = (1 : Matrix (κ × ι) (κ × ι) ℂ) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [blockDiagFirst, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hab : a = b <;> simp [hab]

private theorem blockDiagFirst_mul {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (v w : κ → Matrix ι ι ℂ) :
    blockDiagFirst v * blockDiagFirst w = blockDiagFirst (fun k => v k * w k) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagFirst, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka
      simp [hka.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hak : a = k
    · subst hak; simp [hab]
    · simp [hak]

private theorem blockDiagFirst_pow {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (v : κ → Matrix ι ι ℂ) (k : ℕ) :
    blockDiagFirst v ^ k = blockDiagFirst (fun c => v c ^ k) := by
  induction k with
  | zero => simp [blockDiagFirst_one]
  | succ k ih => rw [pow_succ, ih, blockDiagFirst_mul]; rfl

open scoped Matrix.Norms.L2Operator in
private theorem exp_blockDiagFirst {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (v : κ → Matrix ι ι ℂ) :
    NormedSpace.exp (blockDiagFirst v) = blockDiagFirst (fun c => NormedSpace.exp (v c)) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  have htsum_big : NormedSpace.exp (blockDiagFirst v) =
      ∑' k : ℕ, (k.factorial : ℂ)⁻¹ • blockDiagFirst v ^ k := by
    rw [NormedSpace.exp_eq_tsum ℂ]
  have htsum_small : ∀ c, NormedSpace.exp (v c) = ∑' k : ℕ, (k.factorial : ℂ)⁻¹ • v c ^ k := by
    intro c
    rw [NormedSpace.exp_eq_tsum ℂ]
  have hsum_mat : Summable (fun k : ℕ => (k.factorial : ℂ)⁻¹ • blockDiagFirst v ^ k) := by
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial ‖blockDiagFirst v‖).mul_left
        (max 1 ‖(1 : Matrix (κ × ι) (κ × ι) ℂ)‖)) fun k => ?_
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    cases k with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, div_one, mul_one]
      exact le_max_right 1 _
    | succ k =>
      calc
        ((k + 1).factorial : ℝ)⁻¹ * ‖blockDiagFirst v ^ (k + 1)‖
          ≤ ((k + 1).factorial : ℝ)⁻¹ * ‖blockDiagFirst v‖ ^ (k + 1) :=
            mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.succ_pos k)) (by positivity)
        _ = 1 * (‖blockDiagFirst v‖ ^ (k + 1) / ((k + 1).factorial : ℝ)) := by ring
        _ ≤ max 1 ‖(1 : Matrix (κ × ι) (κ × ι) ℂ)‖ *
              (‖blockDiagFirst v‖ ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
            gcongr; exact le_max_left 1 _
  have heval_tsum :
      (∑' k : ℕ, (k.factorial : ℂ)⁻¹ • blockDiagFirst v ^ k) (a, i) (b, j) =
        ∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • blockDiagFirst v ^ k) (a, i) (b, j) := by
    let f : Matrix (κ × ι) (κ × ι) ℂ →L[ℂ] ℂ :=
      { toFun := fun M => M (a, i) (b, j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := (continuous_apply (b, j)).comp (continuous_apply (a, i)) }
    exact f.map_tsum hsum_mat
  rw [htsum_big, heval_tsum]
  change (∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • blockDiagFirst v ^ k) (a, i) (b, j)) =
    if a = b then NormedSpace.exp (v a) i j else 0
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [htsum_small a]
    have hsum_blk : Summable (fun k : ℕ => (k.factorial : ℂ)⁻¹ • v a ^ k) := by
      refine Summable.of_norm_bounded
        ((Real.summable_pow_div_factorial ‖v a‖).mul_left (max 1 ‖(1 : Matrix ι ι ℂ)‖)) fun k => ?_
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      cases k with
      | zero =>
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, div_one, mul_one]
        exact le_max_right 1 _
      | succ k =>
        calc
          ((k + 1).factorial : ℝ)⁻¹ * ‖v a ^ (k + 1)‖
            ≤ ((k + 1).factorial : ℝ)⁻¹ * ‖v a‖ ^ (k + 1) :=
              mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.succ_pos k)) (by positivity)
          _ = 1 * (‖v a‖ ^ (k + 1) / ((k + 1).factorial : ℝ)) := by ring
          _ ≤ max 1 ‖(1 : Matrix ι ι ℂ)‖ * (‖v a‖ ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
              gcongr; exact le_max_left 1 _
    let g : Matrix ι ι ℂ →L[ℂ] ℂ :=
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := (continuous_apply j).comp (continuous_apply i) }
    have hg : (∑' k : ℕ, (k.factorial : ℂ)⁻¹ • v a ^ k) i j =
        ∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • v a ^ k) i j :=
      g.map_tsum hsum_blk
    rw [hg]
    refine tsum_congr fun k => ?_
    rw [blockDiagFirst_pow]
    simp [blockDiagFirst]
  · simp only [hab, ↓reduceIte]
    convert tsum_zero with k
    rw [blockDiagFirst_pow]
    simp [blockDiagFirst, hab]

open scoped Matrix.Norms.L2Operator in
/-- **Lemma 4 (`lem:Shift_exponential`, `main.tex:200-216`)**:
For any Hamiltonian `H` and `n : ℕ` (in particular `n > 0`), the time-evolution operator
`exp(i SHIFT_n(H))` factors as the tensor product of `n` single-qubit phase gates
`Phase(2^m · 2π / 2^n)` (`m = 0, ..., n - 1`) with a single application of `exp(i H)`. -/
theorem shift_exponential {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (H : Matrix ι ι ℂ) :
    NormedSpace.exp (Complex.I • shiftHamiltonian n H) =
      (nQubitTensor (fun m : Fin n =>
          phaseGate ((2 ^ (m : ℕ) : ℝ) * (2 * Real.pi) / (2 ^ n : ℝ)))) ⊗ₖ
        NormedSpace.exp (Complex.I • H) := by
  let c : (Fin n → Fin 2) → ℝ := fun a => (bitstringNat a : ℝ) * (2 * Real.pi) / (2 ^ n : ℝ)
  have hshift : Complex.I • shiftHamiltonian n H =
      blockDiagFirst (fun a => Complex.I • (H - ((c a : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.smul_apply, shiftHamiltonian_entry, blockDiagFirst, Matrix.of_apply, c]
    by_cases hab : a = b <;> simp [hab]
  rw [hshift, exp_blockDiagFirst]
  have hblock : ∀ a : Fin n → Fin 2,
      NormedSpace.exp (Complex.I • (H - ((c a : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))) =
        Complex.exp (-Complex.I * (c a : ℂ)) • NormedSpace.exp (Complex.I • H) := by
    intro a
    have hsplit : Complex.I • (H - ((c a : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) =
        (-Complex.I * (c a : ℂ)) • (1 : Matrix ι ι ℂ) + Complex.I • H := by
      rw [smul_sub, smul_smul, sub_eq_add_neg, add_comm, ← neg_smul]
      congr 2; ring
    have hcomm : Commute ((-Complex.I * (c a : ℂ)) • (1 : Matrix ι ι ℂ)) (Complex.I • H) :=
      (Commute.one_left (Complex.I • H)).smul_left _
    have hadd : NormedSpace.exp ((-Complex.I * (c a : ℂ)) • (1 : Matrix ι ι ℂ) + Complex.I • H) =
        NormedSpace.exp ((-Complex.I * (c a : ℂ)) • (1 : Matrix ι ι ℂ)) *
          NormedSpace.exp (Complex.I • H) := by
      let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
      exact NormedSpace.exp_add_of_commute hcomm
    rw [hsplit, hadd]
    have hexp_one : NormedSpace.exp ((-Complex.I * (c a : ℂ)) • (1 : Matrix ι ι ℂ)) =
        Complex.exp (-Complex.I * (c a : ℂ)) • (1 : Matrix ι ι ℂ) := by
      rw [NormedSpace.exp_eq_tsum ℂ, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
      have hsum_C : Summable (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (-Complex.I * (c a : ℂ)) ^ k) := by
        refine Summable.of_norm_bounded
          (Real.summable_pow_div_factorial ‖-Complex.I * (c a : ℂ)‖) fun k => ?_
        simp [norm_inv, norm_pow, div_eq_inv_mul]
      have hsmul := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
        (1 : Matrix ι ι ℂ)).map_tsum hsum_C
      dsimp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at hsmul
      rw [hsmul]
      refine tsum_congr fun k => ?_
      rw [smul_pow, one_pow, smul_smul, smul_eq_mul]
    rw [hexp_one, smul_mul_assoc, one_mul]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [blockDiagFirst, Matrix.of_apply, Matrix.kroneckerMap_apply,
    nQubitTensor_phaseGate_apply, sum_bitstring_phase_angles]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [hblock a]
    simp [c]
  · simp [hab]

end Papers.arxiv_2404_05810

end

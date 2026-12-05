module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christiane Quesne,
"Dynamical and invariance algebras of the d-dimensional Dunkl-Coulomb problem",
arXiv:2410.07862 (v2; Rep. Math. Phys. 96 (2025) 147-158), https://arxiv.org/abs/2410.07862v2.
Original paper copyright (c) 2024-2025 Christiane Quesne, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2410_07862/README.md.
-/

public import Papers.arxiv_2410_07862.DynamicalAlgebra

/-!
# Invariance Algebra of the Dunkl-Coulomb Problem in Sturm Representation

Complete formalization of Section 4 of `arXiv:2410.07862v2` in
`Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)` under standard Lean axioms: commutation of
`J_{ij}` and `B_i` with the Sturm operator `K` together with Sturm eigenspace invariance; the
reflection-deformed Sturm invariance algebra commutation relations and
reflection parity relations; the Pauli/Plücker cyclic identity
`J_{ij} B_k + J_{jk} B_i + J_{ki} B_j = 0`; the component square `B_i²`, summed
expansion `B²`, squared Sturm operator `K²`, and Sturm
quadratic identity `B² = K² + 2 E (J² + ((d - 1) / 2 + S_μ)²)`; and the
classical `μ = 0` and `d = 3, μ = 0` specializations.

## Main declarations

- Sturm integrals of motion:
  `Papers.arxiv_2410_07862.commutatorOp_reflOp_sturmOperator`,
  `Papers.arxiv_2410_07862.commutatorOp_dunklAngular_sturmOperator`,
  `Papers.arxiv_2410_07862.commutatorOp_sturmB_sturmOperator`,
  `Papers.arxiv_2410_07862.sturmOperator_reflOp_of_apply_eq`,
  `Papers.arxiv_2410_07862.sturmOperator_dunklAngular_of_apply_eq`,
  `Papers.arxiv_2410_07862.sturmOperator_sturmB_of_apply_eq`.
- `\label{eq:com-B}`, reflection parity, and `\label{eq:J-B}`:
  `Papers.arxiv_2410_07862.commutatorOp_dunklAngular_sturmB`,
  `Papers.arxiv_2410_07862.commutatorOp_sturmB_sturmB`,
  `Papers.arxiv_2410_07862.commutatorOp_reflOp_sturmB_of_ne`,
  `Papers.arxiv_2410_07862.anticommutatorOp_reflOp_sturmB_self`,
  `Papers.arxiv_2410_07862.anticommutatorOp_reflOp_sturmB_of_eq`,
  `Papers.arxiv_2410_07862.cyclic_dunklAngular_mul_sturmB`.
- Quadratic identities (`B_i²`) &
  classical specializations:
  `Papers.arxiv_2410_07862.reflSum_sub_two_smul_reflOp`,
  `Papers.arxiv_2410_07862.sturmB_sq_eq`,
  `Papers.arxiv_2410_07862.sturmBSq_eq_expanded`,
  `Papers.arxiv_2410_07862.sturmBSq_eq_expanded_of_neZero`,
  `Papers.arxiv_2410_07862.sturmOperator_sq_eq`,
  `Papers.arxiv_2410_07862.sturmBSq_eq`,
  `Papers.arxiv_2410_07862.sturmB_zero_param`,
  `Papers.arxiv_2410_07862.sturmB_three_zero_param`,
  `Papers.arxiv_2410_07862.sturmB_three_zero_param_momentum`,
  `Papers.arxiv_2410_07862.sturmBSq_zero_param`,
  `Papers.arxiv_2410_07862.sturmBSq_three_zero_param`.

## Source correspondence

- `arXiv:2410.07862v2` (`Dunkl-Coulomb-d-2---copie.tex`, Section 4, lines 298–416):
  - `[J_{ij}, K] = [B_i, K] = 0` and Sturm eigenspace invariance (lines 302–330):
    `Papers.arxiv_2410_07862.sturmOperator_eq_linear_comb`,
    `Papers.arxiv_2410_07862.commutatorOp_dunklAngular_sturmOperator`,
    `Papers.arxiv_2410_07862.commutatorOp_sturmB_sturmOperator`,
    `Papers.arxiv_2410_07862.sturmOperator_dunklAngular_of_apply_eq`,
    `Papers.arxiv_2410_07862.sturmOperator_sturmB_of_apply_eq`.
  - `\label{eq:com-B}` and reflection parity relations (lines 333–354):
    `DunklCalculus.commutatorOp_dunklAngular_dunklAngular`,
    `Papers.arxiv_2410_07862.commutatorOp_dunklAngular_sturmB`,
    `Papers.arxiv_2410_07862.commutatorOp_sturmB_sturmB`,
    `DunklCalculus.commutatorOp_reflOp_dunklAngular_of_ne`,
    `DunklCalculus.anticommutatorOp_reflOp_dunklAngular_of_eq`,
    `Papers.arxiv_2410_07862.commutatorOp_reflOp_sturmB_of_ne`,
    `Papers.arxiv_2410_07862.anticommutatorOp_reflOp_sturmB_self`,
    `Papers.arxiv_2410_07862.anticommutatorOp_reflOp_sturmB_of_eq`.
  - `\label{eq:J-B}` (line 362): `Papers.arxiv_2410_07862.cyclic_dunklAngular_mul_sturmB`.
  - `B_i²`, and `μ = 0` / `d = 3`
    specializations (lines 367–416): declarations listed under `Main declarations` above.

## Formalization notes

- In `\label{eq:B}` (Section 4), the coordinate-Dunkl expansions of `B_i` print `\sum_j \mu_j D_j`
  in place of `\sum_j \mu_j R_j` (`DunklCalculus.reflSum μ`); see
  `Papers/arxiv_2410_07862/Defs.lean` (`sturmB_eq_left_dunklOp`, `sturmB_eq_right_dunklOp`), from
  which all subsequent formulas in Section 4 (`B_i²`, and `\label{eq:B-2}`)
  follow with `reflSum μ` (documented in `Papers/arxiv_2410_07862/README.md`).
-/

public section
noncomputable section

namespace Papers.arxiv_2410_07862

open DunklCalculus QuantumInformation

private theorem apply_eq_of_commutatorOp_eq_zero {d : ℕ}
    {T K : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    (hTK : commutatorOp T K = 0) {c : ℂ}
    {Ψ : SmoothMap (regularLocusOpens d) ℂ} (hΨ : K Ψ = c • Ψ) : K (T Ψ) = c • T Ψ := by
  have hcomm : K * T = T * K := ((commutatorOp_eq_zero_iff_mul _ _).mp hTK).symm
  calc K (T Ψ) = (K * T) Ψ := rfl
    _ = (T * K) Ψ := by rw [hcomm]
    _ = T (K Ψ) := rfl
    _ = c • T Ψ := by rw [hΨ, map_smul]

/-! ### Integrals of Motion in Sturm Representation -/

section SturmIntegralsOfMotion

variable {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (E : ℝ)

/-- Reflection `R_k` commutes with the Sturm operator `K`: `[R_k, K] = 0` (`d ≥ 1`). -/
@[simp] theorem commutatorOp_reflOp_sturmOperator (k : Fin d) :
    commutatorOp (reflOp d k) (sturmOperator μ E) = 0 := by
  rw [sturmOperator_eq_linear_comb, commutatorOp_add_right, commutatorOp_smul_right,
    commutatorOp_smul_right, commutatorOp_reflOp_radialGammaZero,
    commutatorOp_reflOp_radialGammaLast]
  simp

/-- Sturm eigenspace invariance under `R_k`: if `K Ψ = α Ψ`, then `K (R_k Ψ) = α (R_k Ψ)`
(`d ≥ 1`). -/
theorem sturmOperator_reflOp_of_apply_eq (α : ℝ) (k : Fin d)
    {Ψ : SmoothMap (regularLocusOpens d) ℂ} (hΨ : sturmOperator μ E Ψ = (α : ℂ) • Ψ) :
    sturmOperator μ E (reflOp d k Ψ) = (α : ℂ) • reflOp d k Ψ :=
  apply_eq_of_commutatorOp_eq_zero (commutatorOp_reflOp_sturmOperator μ E k) hΨ

/-- Deformed angular momentum `J_{ij}` commutes with the Sturm operator `K`:
`[J_{ij}, K] = 0` (`d ≥ 1`). -/
@[simp] theorem commutatorOp_dunklAngular_sturmOperator (i j : Fin d) :
    commutatorOp (dunklAngular μ i j) (sturmOperator μ E) = 0 := by
  rw [sturmOperator_eq_linear_comb, commutatorOp_add_right, commutatorOp_smul_right,
    commutatorOp_smul_right, commutatorOp_skew (dunklAngular μ i j) (radialGammaZero μ),
    commutatorOp_radialGammaZero_dunklAngular,
    commutatorOp_skew (dunklAngular μ i j) (radialGammaLast μ),
    commutatorOp_radialGammaLast_dunklAngular]
  simp

/-- The Sturm invariance vector `B_i` commutes with the Sturm operator `K`:
`[B_i, K] = 0` (`d ≥ 1`). -/
@[simp] theorem commutatorOp_sturmB_sturmOperator (i : Fin d) :
    commutatorOp (sturmB μ E i) (sturmOperator μ E) = 0 := by
  rw [sturmB_def, sturmOperator_eq_linear_comb, commutatorOp_smul_left, commutatorOp_add_left,
    commutatorOp_smul_left, commutatorOp_smul_left, commutatorOp_add_right, commutatorOp_add_right]
  simp only [commutatorOp_smul_right, commutatorOp_skew (dynA μ i) (radialGammaZero μ),
    commutatorOp_radialGammaZero_dynA, commutatorOp_skew (dynA μ i) (radialGammaLast μ),
    commutatorOp_radialGammaLast_dynA, commutatorOp_skew (dynM μ i) (radialGammaZero μ),
    commutatorOp_radialGammaZero_dynM, commutatorOp_skew (dynM μ i) (radialGammaLast μ),
    commutatorOp_radialGammaLast_dynM, neg_zero, smul_zero, zero_add, add_zero, smul_neg, neg_smul,
    neg_neg, smul_smul]
  rw [← neg_smul, ← add_smul,
    show -(((1 - 2 * E : ℝ) : ℂ) * ((2 : ℂ)⁻¹ * ((1 + 2 * E : ℝ) : ℂ) * Complex.I)) +
      ((1 + 2 * E : ℝ) : ℂ) * ((2 : ℂ)⁻¹ * ((1 - 2 * E : ℝ) : ℂ) * Complex.I) = 0 by ring,
    zero_smul, smul_zero]

/-- Sturm eigenspace invariance under `J_{ij}`: if `K Ψ = α Ψ`, then
`K (J_{ij} Ψ) = α (J_{ij} Ψ)` (`d ≥ 1`). -/
theorem sturmOperator_dunklAngular_of_apply_eq (α : ℝ) (i j : Fin d)
    {Ψ : SmoothMap (regularLocusOpens d) ℂ} (hΨ : sturmOperator μ E Ψ = (α : ℂ) • Ψ) :
    sturmOperator μ E (dunklAngular μ i j Ψ) = (α : ℂ) • dunklAngular μ i j Ψ :=
  apply_eq_of_commutatorOp_eq_zero (commutatorOp_dunklAngular_sturmOperator μ E i j) hΨ

/-- Sturm eigenspace invariance under `B_i`: if `K Ψ = α Ψ`, then
`K (B_i Ψ) = α (B_i Ψ)` (`d ≥ 1`). -/
theorem sturmOperator_sturmB_of_apply_eq (α : ℝ) (i : Fin d)
    {Ψ : SmoothMap (regularLocusOpens d) ℂ} (hΨ : sturmOperator μ E Ψ = (α : ℂ) • Ψ) :
    sturmOperator μ E (sturmB μ E i Ψ) = (α : ℂ) • sturmB μ E i Ψ :=
  apply_eq_of_commutatorOp_eq_zero (commutatorOp_sturmB_sturmOperator μ E i) hΨ

end SturmIntegralsOfMotion

/-! ### Sturm Invariance Algebra Commutation and Reflection Parity Relations -/

section SturmCommutationAndParity

variable {d : ℕ} (μ : Fin d → ℝ) (E : ℝ)

/-- Reflection-deformed angular-vector commutator in Sturm representation:
`[J_{ij}, B_k] = i (δ_{i,k} B_j - δ_{j,k} B_i) (1 + 2 μ_k R_k)`. -/
theorem commutatorOp_dunklAngular_sturmB (i j k : Fin d) :
    commutatorOp (dunklAngular μ i j) (sturmB μ E k) =
      Complex.I • ((if i = k then sturmB μ E j else 0) - (if j = k then sturmB μ E i else 0)) *
        (1 + (2 * (μ k : ℂ)) • reflOp d k) := by
  have hite : ∀ (P : Prop) [Decidable P] (b : Fin d),
      (if P then sturmB μ E b else 0) =
        ((2 : ℂ)⁻¹) • (((1 - 2 * E : ℝ) : ℂ) • (if P then dynA μ b else 0) +
          ((1 + 2 * E : ℝ) : ℂ) • (if P then dynM μ b else 0)) := fun P _ b ↦ by
    split_ifs
    · exact sturmB_def μ E b
    · simp
  have hlin : ∀ (c₁ c₂ : ℂ)
      (Aj Ai Mj Mi G : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)),
      ((2 : ℂ)⁻¹) • (c₁ • ((Complex.I • (Aj - Ai)) * G) + c₂ • ((Complex.I • (Mj - Mi)) * G)) =
        (Complex.I • (((2 : ℂ)⁻¹) • (c₁ • Aj + c₂ • Mj) -
          ((2 : ℂ)⁻¹) • (c₁ • Ai + c₂ • Mi))) * G := fun c₁ c₂ Aj Ai Mj Mi G ↦ by
    rw [← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc, ← add_mul, ← Algebra.smul_mul_assoc]
    congr 1
    simp only [smul_add, smul_sub, smul_smul]
    rw [show Complex.I * ((2 : ℂ)⁻¹ * c₁) = (2 : ℂ)⁻¹ * (c₁ * Complex.I) by ring,
      show Complex.I * ((2 : ℂ)⁻¹ * c₂) = (2 : ℂ)⁻¹ * (c₂ * Complex.I) by ring]
    abel
  rw [sturmB_def μ E k, commutatorOp_smul_right, commutatorOp_add_right, commutatorOp_smul_right,
    commutatorOp_smul_right, commutatorOp_dunklAngular_dynA, commutatorOp_dunklAngular_dynM,
    hite (i = k) j, hite (j = k) i, hlin]

private theorem commutatorOp_dynA_dynM_add_swap (i j : Fin d) :
    commutatorOp (dynA μ i) (dynM μ j) + commutatorOp (dynM μ i) (dynA μ j) = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [commutatorOp_skew (dynM μ i) (dynA μ i), add_neg_cancel]
  · rw [commutatorOp_dynA_dynM, commutatorOp_skew (dynM μ i) (dynA μ j), commutatorOp_dynA_dynM]
    simp [hij, Ne.symm hij]

/-- Undeformed boost/LRL-type commutator in Sturm representation:
`[B_i, B_j] = -2 i E J_{ij}`. -/
theorem commutatorOp_sturmB_sturmB (i j : Fin d) :
    commutatorOp (sturmB μ E i) (sturmB μ E j) =
      (-(2 * Complex.I * (E : ℂ))) • dunklAngular μ i j := by
  rw [sturmB_def, sturmB_def]
  set c₁ : ℂ := ((1 - 2 * E : ℝ) : ℂ)
  set c₂ : ℂ := ((1 + 2 * E : ℝ) : ℂ)
  rw [commutatorOp_smul_left, commutatorOp_smul_right, commutatorOp_add_left,
    commutatorOp_add_right, commutatorOp_add_right]
  simp only [commutatorOp_smul_left, commutatorOp_smul_right, commutatorOp_dynA_dynA,
    commutatorOp_dynM_dynM, smul_smul]
  have hcross : (c₂ * c₁) • commutatorOp (dynA μ i) (dynM μ j) +
      (c₁ * c₂) • commutatorOp (dynM μ i) (dynA μ j) = 0 := by
    rw [mul_comm c₂ c₁, ← smul_add, commutatorOp_dynA_dynM_add_swap, smul_zero]
  have rearrange : (c₁ * (c₁ * Complex.I)) • dunklAngular μ i j +
      (c₂ * c₁) • commutatorOp (dynA μ i) (dynM μ j) +
      ((c₁ * c₂) • commutatorOp (dynM μ i) (dynA μ j) +
        (c₂ * (c₂ * -Complex.I)) • dunklAngular μ i j) =
      ((c₁ * (c₁ * Complex.I) + c₂ * (c₂ * -Complex.I)) • dunklAngular μ i j) +
        ((c₂ * c₁) • commutatorOp (dynA μ i) (dynM μ j) +
          (c₁ * c₂) • commutatorOp (dynM μ i) (dynA μ j)) := by
    rw [add_smul]; abel
  rw [rearrange, hcross, add_zero, smul_smul]
  congr 1
  dsimp only [c₁, c₂]
  push_cast
  ring

/-- Reflection `R_i` commutes with `B_j` for `i ≠ j`. -/
theorem commutatorOp_reflOp_sturmB_of_ne {i j : Fin d} (h : i ≠ j) :
    commutatorOp (reflOp d i) (sturmB μ E j) = 0 := by
  rw [sturmB_def, commutatorOp_smul_right, commutatorOp_add_right, commutatorOp_smul_right,
    commutatorOp_smul_right, commutatorOp_reflOp_dynA_of_ne μ h,
    commutatorOp_reflOp_dynM_of_ne μ h]
  simp

/-- Reflection `R_i` anticommutes with `B_i`. -/
@[simp] theorem anticommutatorOp_reflOp_sturmB_self (i : Fin d) :
    anticommutatorOp (reflOp d i) (sturmB μ E i) = 0 := by
  rw [sturmB_def, anticommutatorOp_smul_right, anticommutatorOp_add_right,
    anticommutatorOp_smul_right, anticommutatorOp_smul_right, anticommutatorOp_reflOp_dynA_self,
    anticommutatorOp_reflOp_dynM_self]
  simp

/-- Reflection `R_i` anticommutes with `B_j` when `i = j`. -/
theorem anticommutatorOp_reflOp_sturmB_of_eq {i j : Fin d} (h : i = j) :
    anticommutatorOp (reflOp d i) (sturmB μ E j) = 0 := by
  subst h; exact anticommutatorOp_reflOp_sturmB_self μ E i

end SturmCommutationAndParity

/-! ### Pauli/Plücker Cyclic Identity -/

section CyclicIdentity

variable {d : ℕ} (μ : Fin d → ℝ) (E : ℝ)

private theorem dunklAngular_mul_dunklEuler_shift_add_reflSum (a b : Fin d) (c : ℂ) :
    dunklAngular μ a b * (dunklEuler μ + c • 1 + reflSum μ) =
      (dunklEuler μ + c • 1 + reflSum μ) * dunklAngular μ a b := by
  apply (commutatorOp_eq_zero_iff_mul _ _).mp
  rw [add_right_comm (dunklEuler μ), commutatorOp_add_right,
    commutatorOp_skew (dunklAngular μ a b) (dunklEuler μ + reflSum μ),
    commutatorOp_dunklEuler_add_reflSum_dunklAngular, neg_zero, zero_add,
    commutatorOp_smul_right, commutatorOp_one_right, smul_zero]

private theorem cyclic_dunklAngular_mul_dunklOp (i j k : Fin d) :
    dunklAngular μ i j * dunklOp μ k + dunklAngular μ j k * dunklOp μ i +
      dunklAngular μ k i * dunklOp μ j = 0 := by
  simp only [dunklAngular_def, Algebra.smul_mul_assoc, ← smul_add, sub_mul, mul_assoc]
  rw [dunklOp_comm μ k i, dunklOp_comm μ j i, dunklOp_comm μ k j]
  have h0 : coordOp d i * (dunklOp μ j * dunklOp μ k) -
      coordOp d j * (dunklOp μ i * dunklOp μ k) +
      (coordOp d j * (dunklOp μ i * dunklOp μ k) -
        coordOp d k * (dunklOp μ i * dunklOp μ j)) +
      (coordOp d k * (dunklOp μ i * dunklOp μ j) -
        coordOp d i * (dunklOp μ j * dunklOp μ k)) = 0 := by abel
  rw [h0, smul_zero]

private theorem cyclic_dunklAngular_mul_coordOp_of_ne {i j k : Fin d}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    dunklAngular μ i j * coordOp d k + dunklAngular μ j k * coordOp d i +
      dunklAngular μ k i * coordOp d j = 0 := by
  have hmul : ∀ {a b c : Fin d}, a ≠ c → b ≠ c →
      dunklAngular μ a b * coordOp d c =
        (-Complex.I) • ((coordOp d a * coordOp d c) * dunklOp μ b -
          (coordOp d b * coordOp d c) * dunklOp μ a) := fun {a b c} hac hbc ↦ by
    rw [dunklAngular_def, Algebra.smul_mul_assoc, sub_mul, mul_assoc, mul_assoc,
      dunklOp_mul_coordOp μ b c, dunklOp_mul_coordOp μ a c]
    simp only [hbc, hac, ↓reduceIte, add_zero, ← mul_assoc]
  rw [hmul hki.symm hjk, hmul hij.symm hki, hmul hjk.symm hij, ← smul_add, ← smul_add,
    coordOp_comm d k i, coordOp_comm d j i, coordOp_comm d k j]
  have h0 : (coordOp d i * coordOp d k) * dunklOp μ j -
      (coordOp d j * coordOp d k) * dunklOp μ i +
      ((coordOp d i * coordOp d j) * dunklOp μ k -
        (coordOp d i * coordOp d k) * dunklOp μ j) +
      ((coordOp d j * coordOp d k) * dunklOp μ i -
        (coordOp d i * coordOp d j) * dunklOp μ k) = 0 := by abel
  rw [h0, smul_zero]

/-- Pauli/Plücker cyclic orthogonality identity `J_{ij} B_k + J_{jk} B_i + J_{ki} B_j = 0`,
holding unconditionally for all `i, j, k : Fin d`. -/
theorem cyclic_dunklAngular_mul_sturmB (i j k : Fin d) :
    dunklAngular μ i j * sturmB μ E k + dunklAngular μ j k * sturmB μ E i +
      dunklAngular μ k i * sturmB μ E j = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [dunklAngular_self, zero_mul, zero_add, dunklAngular_swap μ k i, neg_mul, add_neg_cancel]
  · by_cases hjk : j = k
    · subst hjk
      rw [dunklAngular_self, zero_mul, add_zero, dunklAngular_swap μ j i, neg_mul, add_neg_cancel]
    · by_cases hki : k = i
      · subst hki
        rw [dunklAngular_self, zero_mul, add_zero, dunklAngular_swap μ j k, neg_mul, add_neg_cancel]
      · set H₁ : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
          dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ
        have hterm : ∀ a b c : Fin d,
            dunklAngular μ a b * sturmB μ E c =
              ((2 : ℂ)⁻¹) • (-((dunklAngular μ a b * coordOp d c) * dunklLaplacian μ) +
                (2 : ℂ) • (H₁ * (dunklAngular μ a b * dunklOp μ c)) +
                (2 * (E : ℂ)) • (dunklAngular μ a b * coordOp d c)) := fun a b c ↦ by
          rw [sturmB_eq_right_dunklOp, mul_smul_comm, mul_add, mul_add, mul_neg, ← mul_assoc,
            mul_smul_comm, ← mul_assoc (dunklAngular μ a b) H₁,
            dunklAngular_mul_dunklEuler_shift_add_reflSum, mul_assoc H₁, mul_smul_comm]
        rw [hterm i j k, hterm j k i, hterm k i j, ← smul_add, ← smul_add]
        have hlin : ∀ A₁ A₂ A₃ B₁ B₂ B₃ : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ),
            (-(A₁ * dunklLaplacian μ) + (2 : ℂ) • (H₁ * B₁) + (2 * (E : ℂ)) • A₁) +
            (-(A₂ * dunklLaplacian μ) + (2 : ℂ) • (H₁ * B₂) + (2 * (E : ℂ)) • A₂) +
            (-(A₃ * dunklLaplacian μ) + (2 : ℂ) • (H₁ * B₃) + (2 * (E : ℂ)) • A₃) =
            -((A₁ + A₂ + A₃) * dunklLaplacian μ) + (2 : ℂ) • (H₁ * (B₁ + B₂ + B₃)) +
              (2 * (E : ℂ)) • (A₁ + A₂ + A₃) := fun A₁ A₂ A₃ B₁ B₂ B₃ ↦ by
          simp only [add_mul, mul_add, smul_add]; abel
        rw [hlin, cyclic_dunklAngular_mul_coordOp_of_ne μ hij hjk hki,
          cyclic_dunklAngular_mul_dunklOp μ i j k, zero_mul, mul_zero, smul_zero]
        simp

end CyclicIdentity

/-! ### Component Square `B_i²`, Summed Square `B²`, and Sturm Quadratic Identity -/

section QuadraticIdentities

/-- Decomposition `S_μ - 2 μ_i R_i = -μ_i R_i + ∑ j ∈ univ.erase i, μ_j R_j` matching the
modified reflection sum appearing in the component-square expansion of `B_i²`. -/
theorem reflSum_sub_two_smul_reflOp {d : ℕ} (μ : Fin d → ℝ) (i : Fin d) :
    reflSum μ - (2 * (μ i : ℂ)) • reflOp d i =
      -((μ i : ℂ) • reflOp d i) + ∑ j ∈ Finset.univ.erase i, (μ j : ℂ) • reflOp d j := by
  have hs : reflSum μ =
      (μ i : ℂ) • reflOp d i + ∑ j ∈ Finset.univ.erase i, (μ j : ℂ) • reflOp d j := by
    rw [reflSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h2 : (2 * (μ i : ℂ)) • reflOp d i =
      (μ i : ℂ) • reflOp d i + (μ i : ℂ) • reflOp d i := by
    rw [two_mul, add_smul]
  rw [hs, h2]
  abel

private theorem reflSum_mul_dunklOp_eq {d : ℕ} (μ : Fin d → ℝ) (i : Fin d) :
    reflSum μ * dunklOp μ i = dunklOp μ i * (reflSum μ - (2 * (μ i : ℂ)) • reflOp d i) := by
  rw [mul_eq_swap_add_commutatorOp, commutatorOp_reflSum_dunklOp, reflOp_mul_dunklOp_self,
    smul_neg, mul_sub, mul_smul_comm]
  abel

private theorem reflSum_mul_dunklOp_sq {d : ℕ} (μ : Fin d → ℝ) (i : Fin d) :
    reflSum μ * dunklOp μ i ^ 2 = dunklOp μ i ^ 2 * reflSum μ := by
  apply (commutatorOp_eq_zero_iff_mul _ _).mp
  rw [reflSum_def, commutatorOp_sum_left]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [commutatorOp_smul_left]
  by_cases hji : j = i
  · subst hji
    rw [commutatorOp_sq_of_anticommutatorOp_eq_zero (anticommutatorOp_reflOp_dunklOp μ j),
      smul_zero]
  · rw [commutatorOp_sq_right, commutatorOp_reflOp_dunklOp_of_ne μ hji, zero_mul, mul_zero,
      add_zero, smul_zero]

private theorem dunklEuler_shift_add_reflSum_mul_coordOp {d : ℕ} (μ : Fin d → ℝ) (c : ℂ)
    (i : Fin d) :
    (dunklEuler μ + c • 1 + reflSum μ) * coordOp d i =
      coordOp d i * (dunklEuler μ + (c + 1) • 1 + reflSum μ) := by
  have hES : (dunklEuler μ + reflSum μ) * coordOp d i =
      coordOp d i * (dunklEuler μ + reflSum μ) + coordOp d i := by
    rw [mul_eq_swap_add_commutatorOp, commutatorOp_dunklEuler_add_reflSum_coordOp]
  rw [add_right_comm (dunklEuler μ) (c • 1), add_right_comm (dunklEuler μ) ((c + 1) • 1),
    add_smul, one_smul, add_mul, hES, mul_add (coordOp d i) (dunklEuler μ + reflSum μ),
    mul_add (coordOp d i) (c • 1), Algebra.smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

private theorem dunklLaplacian_mul_dunklEuler_shift_add_reflSum {d : ℕ} (μ : Fin d → ℝ) (c : ℂ) :
    dunklLaplacian μ * (dunklEuler μ + c • 1 + reflSum μ) =
      (dunklEuler μ + (c + 2) • 1 + reflSum μ) * dunklLaplacian μ := by
  have hES : dunklLaplacian μ * (dunklEuler μ + reflSum μ) =
      (dunklEuler μ + reflSum μ) * dunklLaplacian μ + (2 : ℂ) • dunklLaplacian μ := by
    rw [mul_eq_swap_add_commutatorOp, commutatorOp_skew,
      commutatorOp_dunklEuler_add_reflSum_dunklLaplacian, neg_smul, neg_neg]
  rw [add_right_comm (dunklEuler μ) (c • 1), add_right_comm (dunklEuler μ) ((c + 2) • 1),
    add_smul, add_mul (dunklEuler μ + reflSum μ), add_mul (c • 1), mul_add, hES, mul_smul_comm,
    Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, mul_one, one_mul]
  abel

private theorem sturmB_sq_high_part {d : ℕ} (μ : Fin d → ℝ) (i : Fin d) :
    (-(coordOp d i * dunklLaplacian μ)) ^ 2 +
      ((-(coordOp d i * dunklLaplacian μ)) *
          ((2 : ℂ) • ((dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ) * dunklOp μ i)) +
        ((2 : ℂ) • ((dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ) * dunklOp μ i)) *
          (-(coordOp d i * dunklLaplacian μ))) =
      coordOp d i ^ 2 * dunklLaplacian μ ^ 2 -
        (4 : ℂ) • (coordOp d i * (dunklEuler μ + (((d : ℂ) + 1) / 2) • 1) * dunklOp μ i *
          dunklLaplacian μ) -
        (2 : ℂ) • ((dunklEuler μ + (((d : ℂ) - 1) / 2) • 1) * dunklLaplacian μ) -
        (4 : ℂ) • (coordOp d i * dunklOp μ i * dunklLaplacian μ *
          (reflSum μ - (2 * (μ i : ℂ)) • reflOp d i)) -
        (4 : ℂ) • ((dunklEuler μ + (((d : ℂ) - 1) / 2) • 1) * dunklLaplacian μ *
          ((μ i : ℂ) • reflOp d i)) -
        (2 : ℂ) • (dunklLaplacian μ * reflSum μ * (1 + (2 * (μ i : ℂ)) • reflOp d i)) := by
  set Pm : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ + (((d : ℂ) - 1) / 2) • 1
  set Pp : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ + (((d : ℂ) + 1) / 2) • 1
  set S' : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    reflSum μ - (2 * (μ i : ℂ)) • reflOp d i
  set G : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    1 + (2 * (μ i : ℂ)) • reflOp d i
  have hdcomm : dunklLaplacian μ * dunklOp μ i = dunklOp μ i * dunklLaplacian μ :=
    (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_dunklLaplacian_dunklOp μ i)
  have hs'comm : S' * dunklLaplacian μ = dunklLaplacian μ * S' := by
    dsimp only [S']
    rw [sub_mul, mul_sub, reflSum_mul_dunklLaplacian, Algebra.smul_mul_assoc, mul_smul_comm,
      reflOp_mul_dunklLaplacian]
  have hgcomm : G * dunklLaplacian μ = dunklLaplacian μ * G := by
    dsimp only [G]
    rw [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc, mul_smul_comm,
      reflOp_mul_dunklLaplacian]
  have hu2 : (-(coordOp d i * dunklLaplacian μ)) ^ 2 =
      coordOp d i ^ 2 * dunklLaplacian μ ^ 2 +
        (2 : ℂ) • (coordOp d i * dunklOp μ i * dunklLaplacian μ) := by
    have hdx : dunklLaplacian μ * coordOp d i =
        coordOp d i * dunklLaplacian μ + (2 : ℂ) • dunklOp μ i := by
      rw [mul_eq_swap_add_commutatorOp, commutatorOp_dunklLaplacian_coordOp]
    calc (-(coordOp d i * dunklLaplacian μ)) ^ 2
        = coordOp d i * (dunklLaplacian μ * coordOp d i) * dunklLaplacian μ := by
          simp only [sq, neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = coordOp d i ^ 2 * dunklLaplacian μ ^ 2 +
            (2 : ℂ) • (coordOp d i * dunklOp μ i * dunklLaplacian μ) := by
          rw [hdx, mul_add, add_mul, mul_smul_comm, Algebra.smul_mul_assoc, sq, sq]
          simp only [mul_assoc]
  have huv1 : (coordOp d i * dunklLaplacian μ) * ((Pm + reflSum μ) * dunklOp μ i) =
      coordOp d i * Pp * dunklOp μ i * dunklLaplacian μ +
        coordOp d i * dunklOp μ i * dunklLaplacian μ +
        coordOp d i * dunklOp μ i * dunklLaplacian μ * S' := by
    have hshift : dunklLaplacian μ * (Pm + reflSum μ) = (Pp + 1 + reflSum μ) * dunklLaplacian μ :=
      by
      dsimp only [Pm, Pp]
      rw [dunklLaplacian_mul_dunklEuler_shift_add_reflSum]
      have hc : (((d : ℂ) - 1) / 2 + 2) •
          (1 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)) =
          (((d : ℂ) + 1) / 2) • 1 + 1 := by
        rw [show ((d : ℂ) - 1) / 2 + 2 = ((d : ℂ) + 1) / 2 + 1 by ring, add_smul, one_smul]
      rw [hc]
      simp only [add_assoc]
    calc (coordOp d i * dunklLaplacian μ) * ((Pm + reflSum μ) * dunklOp μ i)
        = coordOp d i * (dunklLaplacian μ * (Pm + reflSum μ)) * dunklOp μ i := by
          simp only [mul_assoc]
      _ = coordOp d i * ((Pp + 1 + reflSum μ) * dunklOp μ i) * dunklLaplacian μ := by
          rw [hshift]; simp only [mul_assoc]; rw [hdcomm]
      _ = _ := by
          rw [add_mul, add_mul, one_mul, reflSum_mul_dunklOp_eq μ i, mul_add, mul_add, add_mul,
            add_mul]
          simp only [mul_assoc]
          rw [hs'comm]
  have huv2 : ((Pm + reflSum μ) * dunklOp μ i) * (coordOp d i * dunklLaplacian μ) =
      coordOp d i * Pp * dunklOp μ i * dunklLaplacian μ +
        coordOp d i * dunklOp μ i * dunklLaplacian μ * S' +
        Pm * dunklLaplacian μ +
        (2 : ℂ) • (Pm * dunklLaplacian μ * ((μ i : ℂ) • reflOp d i)) +
        dunklLaplacian μ * reflSum μ * G := by
    have hdx : dunklOp μ i * coordOp d i = coordOp d i * dunklOp μ i + G := by
      simpa [G] using dunklOp_mul_coordOp μ i i
    have hxshift : (Pm + reflSum μ) * coordOp d i = coordOp d i * (Pp + reflSum μ) := by
      dsimp only [Pm, Pp]
      rw [dunklEuler_shift_add_reflSum_mul_coordOp,
        show ((d : ℂ) - 1) / 2 + 1 = ((d : ℂ) + 1) / 2 by ring]
    have hGterm : (Pm + reflSum μ) * (G * dunklLaplacian μ) =
        Pm * dunklLaplacian μ + (2 : ℂ) • (Pm * dunklLaplacian μ * ((μ i : ℂ) • reflOp d i)) +
          dunklLaplacian μ * reflSum μ * G := by
      rw [hgcomm, add_mul, ← mul_assoc Pm, ← mul_assoc (reflSum μ), reflSum_mul_dunklLaplacian]
      dsimp only [G]
      rw [mul_add (Pm * dunklLaplacian μ), mul_one, mul_smul_comm, mul_smul_comm, smul_smul]
    calc ((Pm + reflSum μ) * dunklOp μ i) * (coordOp d i * dunklLaplacian μ)
        = (Pm + reflSum μ) * (dunklOp μ i * coordOp d i) * dunklLaplacian μ := by
          simp only [mul_assoc]
      _ = ((Pm + reflSum μ) * coordOp d i) * dunklOp μ i * dunklLaplacian μ +
            (Pm + reflSum μ) * (G * dunklLaplacian μ) := by
          rw [hdx, mul_add, add_mul]; simp only [mul_assoc]
      _ = _ := by
          dsimp only [S'] at hs'comm ⊢
          rw [hxshift, mul_add (coordOp d i), add_mul, mul_assoc (coordOp d i) (reflSum μ),
            reflSum_mul_dunklOp_eq μ i, add_mul, hGterm]
          simp only [mul_assoc]
          rw [hs'comm]
          abel_nf
  rw [hu2, neg_mul, mul_neg, mul_smul_comm, Algebra.smul_mul_assoc, huv1, huv2]
  simp only [two_smul, show (4 : ℂ) = 2 + 2 by norm_num, add_smul]
  abel

private theorem sturmB_sq_mid_part {d : ℕ} (μ : Fin d → ℝ) (i : Fin d) :
    ((2 : ℂ) • ((dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ) * dunklOp μ i)) ^ 2 =
      (4 : ℂ) • ((dunklEuler μ + (((d : ℂ) - 1) / 2) • 1) *
          (dunklEuler μ + (((d : ℂ) + 1) / 2) • 1) * dunklOp μ i ^ 2 +
        ((2 : ℂ) • dunklEuler μ + (d : ℂ) • 1) * dunklOp μ i ^ 2 * reflSum μ +
        dunklOp μ i ^ 2 * reflSum μ ^ 2) := by
  set Pm : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ + (((d : ℂ) - 1) / 2) • 1
  set Pp : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ + (((d : ℂ) + 1) / 2) • 1
  have hdshift : dunklOp μ i * (Pm + reflSum μ) = (Pp + reflSum μ) * dunklOp μ i := by
    dsimp only [Pm, Pp]
    rw [dunklOp_mul_dunklEuler_add_reflSum,
      show ((d : ℂ) - 1) / 2 + 1 = ((d : ℂ) + 1) / 2 by ring]
  have hscomm : reflSum μ * Pp = Pp * reflSum μ := by
    dsimp only [Pp]
    rw [mul_add, add_mul, reflSum_mul_dunklEuler, mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
      one_mul]
  have hsum : Pm + Pp = (2 : ℂ) • dunklEuler μ + (d : ℂ) • 1 := by
    dsimp only [Pm, Pp]
    have hd : (((d : ℂ) - 1) / 2) • (1 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)) +
        (((d : ℂ) + 1) / 2) • 1 = (d : ℂ) • 1 := by
      rw [← add_smul, show ((d : ℂ) - 1) / 2 + ((d : ℂ) + 1) / 2 = (d : ℂ) by ring]
    rw [two_smul, ← hd]
    abel_nf
  have hs2 : reflSum μ ^ 2 * dunklOp μ i ^ 2 = dunklOp μ i ^ 2 * reflSum μ ^ 2 := by
    rw [sq (reflSum μ), mul_assoc, reflSum_mul_dunklOp_sq, ← mul_assoc, reflSum_mul_dunklOp_sq,
      mul_assoc, ← sq (reflSum μ)]
  rw [sq ((2 : ℂ) • _), Algebra.smul_mul_assoc, mul_smul_comm, smul_smul,
    show (2 : ℂ) * 2 = 4 by norm_num]
  congr 1
  calc ((Pm + reflSum μ) * dunklOp μ i) * ((Pm + reflSum μ) * dunklOp μ i)
      = (Pm + reflSum μ) * (dunklOp μ i * (Pm + reflSum μ)) * dunklOp μ i := by
        simp only [mul_assoc]
    _ = ((Pm + reflSum μ) * (Pp + reflSum μ)) * dunklOp μ i ^ 2 := by
        rw [hdshift, sq]; simp only [mul_assoc]
    _ = (Pm * Pp + (Pm + Pp) * reflSum μ + reflSum μ ^ 2) * dunklOp μ i ^ 2 := by
        rw [add_mul Pm (reflSum μ), mul_add Pm Pp (reflSum μ),
          mul_add (reflSum μ) Pp (reflSum μ), hscomm, add_mul Pm Pp, ← sq]
        abel_nf
    _ = _ := by
        rw [hsum, add_mul, add_mul, mul_assoc ((2 : ℂ) • dunklEuler μ + (d : ℂ) • 1),
          reflSum_mul_dunklOp_sq, ← mul_assoc ((2 : ℂ) • dunklEuler μ + (d : ℂ) • 1), hs2]

private theorem sturmB_sq_low_part {d : ℕ} (μ : Fin d → ℝ) (E : ℝ) (i : Fin d) :
    ((-(coordOp d i * dunklLaplacian μ)) * ((2 * (E : ℂ)) • coordOp d i) +
      ((2 * (E : ℂ)) • coordOp d i) * (-(coordOp d i * dunklLaplacian μ))) +
    (((2 : ℂ) • ((dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ) * dunklOp μ i)) *
        ((2 * (E : ℂ)) • coordOp d i) +
      ((2 * (E : ℂ)) • coordOp d i) *
        ((2 : ℂ) • ((dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ) * dunklOp μ i))) +
    ((2 * (E : ℂ)) • coordOp d i) ^ 2 =
      -(4 * (E : ℂ)) • (coordOp d i ^ 2 * dunklLaplacian μ) +
        (8 * (E : ℂ)) • (coordOp d i * (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1) * dunklOp μ i) +
        (8 * (E : ℂ)) • (coordOp d i * dunklOp μ i *
          (reflSum μ - (2 * (μ i : ℂ)) • reflOp d i)) +
        (4 * (E : ℂ)) • ((dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ) *
          (1 + (2 * (μ i : ℂ)) • reflOp d i)) +
        (4 * ((E ^ 2 : ℝ) : ℂ)) • coordOp d i ^ 2 := by
  set Pm : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ + (((d : ℂ) - 1) / 2) • 1
  set S' : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    reflSum μ - (2 * (μ i : ℂ)) • reflOp d i
  set G : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    1 + (2 * (μ i : ℂ)) • reflOp d i
  have huw : (-(coordOp d i * dunklLaplacian μ)) * ((2 * (E : ℂ)) • coordOp d i) +
      ((2 * (E : ℂ)) • coordOp d i) * (-(coordOp d i * dunklLaplacian μ)) =
      -(4 * (E : ℂ)) • (coordOp d i ^ 2 * dunklLaplacian μ) -
        (4 * (E : ℂ)) • (coordOp d i * dunklOp μ i) := by
    have hdx : dunklLaplacian μ * coordOp d i =
        coordOp d i * dunklLaplacian μ + (2 : ℂ) • dunklOp μ i := by
      rw [mul_eq_swap_add_commutatorOp, commutatorOp_dunklLaplacian_coordOp]
    have hsub : -((2 * (E : ℂ)) • (coordOp d i ^ 2 * dunklLaplacian μ) +
          (4 * (E : ℂ)) • (coordOp d i * dunklOp μ i)) +
        -((2 * (E : ℂ)) • (coordOp d i ^ 2 * dunklLaplacian μ)) =
        -(4 * (E : ℂ)) • (coordOp d i ^ 2 * dunklLaplacian μ) -
          (4 * (E : ℂ)) • (coordOp d i * dunklOp μ i) := by
      rw [neg_smul, show (4 * (E : ℂ)) • (coordOp d i ^ 2 * dunklLaplacian μ) =
        (2 * (E : ℂ)) • (coordOp d i ^ 2 * dunklLaplacian μ) +
          (2 * (E : ℂ)) • (coordOp d i ^ 2 * dunklLaplacian μ) by rw [← add_smul]; congr 1; ring]
      abel
    rw [neg_mul, mul_neg, mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc (coordOp d i), hdx,
      mul_add, mul_smul_comm, ← mul_assoc (coordOp d i) (coordOp d i), ← sq, smul_add, smul_smul,
      show 2 * (E : ℂ) * 2 = 4 * (E : ℂ) by ring, hsub]
  have hvw : (((2 : ℂ) • ((Pm + reflSum μ) * dunklOp μ i)) * ((2 * (E : ℂ)) • coordOp d i) +
      ((2 * (E : ℂ)) • coordOp d i) * ((2 : ℂ) • ((Pm + reflSum μ) * dunklOp μ i))) =
      (8 * (E : ℂ)) • (coordOp d i * Pm * dunklOp μ i) +
        (4 * (E : ℂ)) • (coordOp d i * dunklOp μ i) +
        (8 * (E : ℂ)) • (coordOp d i * dunklOp μ i * S') +
        (4 * (E : ℂ)) • ((Pm + reflSum μ) * G) := by
    have hdx : dunklOp μ i * coordOp d i = coordOp d i * dunklOp μ i + G := by
      simpa [G] using dunklOp_mul_coordOp μ i i
    have hxshift : (Pm + reflSum μ) * coordOp d i = coordOp d i * (Pm + 1 + reflSum μ) := by
      dsimp only [Pm]
      rw [dunklEuler_shift_add_reflSum_mul_coordOp, add_smul, one_smul]
      simp only [add_assoc]
    have hmid : ((Pm + reflSum μ) * dunklOp μ i) * coordOp d i +
        coordOp d i * ((Pm + reflSum μ) * dunklOp μ i) =
        (2 : ℂ) • (coordOp d i * Pm * dunklOp μ i) + coordOp d i * dunklOp μ i +
          (2 : ℂ) • (coordOp d i * dunklOp μ i * S') + (Pm + reflSum μ) * G := by
      calc ((Pm + reflSum μ) * dunklOp μ i) * coordOp d i +
            coordOp d i * ((Pm + reflSum μ) * dunklOp μ i)
          = (Pm + reflSum μ) * (dunklOp μ i * coordOp d i) +
              coordOp d i * ((Pm + reflSum μ) * dunklOp μ i) := by simp only [mul_assoc]
        _ = ((Pm + reflSum μ) * coordOp d i) * dunklOp μ i + (Pm + reflSum μ) * G +
              coordOp d i * ((Pm + reflSum μ) * dunklOp μ i) := by
            rw [hdx, mul_add, ← mul_assoc]
        _ = _ := by
            rw [hxshift]
            simp only [add_mul, mul_add, mul_one, mul_assoc, two_smul]
            rw [reflSum_mul_dunklOp_eq μ i]
            dsimp only [S']
            abel_nf
    rw [Algebra.smul_mul_assoc, mul_smul_comm, smul_smul, Algebra.smul_mul_assoc, mul_smul_comm,
      smul_smul, show (2 : ℂ) * (2 * (E : ℂ)) = 4 * (E : ℂ) by ring,
      show 2 * (E : ℂ) * 2 = 4 * (E : ℂ) by ring, ← smul_add, hmid]
    simp only [smul_add, smul_smul, show 4 * (E : ℂ) * 2 = 8 * (E : ℂ) by ring]
  have hw2 : ((2 * (E : ℂ)) • coordOp d i) ^ 2 =
      (4 * ((E ^ 2 : ℝ) : ℂ)) • coordOp d i ^ 2 := by
    rw [sq, Algebra.smul_mul_assoc, mul_smul_comm, smul_smul, ← sq]
    congr 1; push_cast; ring
  rw [huw, hvw, hw2]
  abel

/-- Component-square identity for `B_i²` (lines 374–389 of `arXiv:2410.07862v2`). -/
theorem sturmB_sq_eq {d : ℕ} (μ : Fin d → ℝ) (E : ℝ) (i : Fin d) :
    sturmB μ E i ^ 2 =
      ((4 : ℂ)⁻¹) • (coordOp d i ^ 2 * dunklLaplacian μ ^ 2) -
        (coordOp d i * (dunklEuler μ + (((d : ℂ) + 1) / 2) • 1) * dunklOp μ i +
          ((2 : ℂ)⁻¹) • (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1) +
          (E : ℂ) • coordOp d i ^ 2) * dunklLaplacian μ -
        coordOp d i * dunklOp μ i * dunklLaplacian μ *
          (reflSum μ - (2 * (μ i : ℂ)) • reflOp d i) -
        (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1) * dunklLaplacian μ *
          ((μ i : ℂ) • reflOp d i) -
        ((2 : ℂ)⁻¹) • (dunklLaplacian μ * reflSum μ * (1 + (2 * (μ i : ℂ)) • reflOp d i)) +
        (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1) *
          (dunklEuler μ + (((d : ℂ) + 1) / 2) • 1) * dunklOp μ i ^ 2 +
        ((2 : ℂ) • dunklEuler μ + (d : ℂ) • 1) * dunklOp μ i ^ 2 * reflSum μ +
        dunklOp μ i ^ 2 * reflSum μ ^ 2 +
        (2 * (E : ℂ)) • (coordOp d i * (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1) * dunklOp μ i) +
        (2 * (E : ℂ)) • (coordOp d i * dunklOp μ i *
          (reflSum μ - (2 * (μ i : ℂ)) • reflOp d i)) +
        (E : ℂ) • ((dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ) *
          (1 + (2 * (μ i : ℂ)) • reflOp d i)) +
        ((E ^ 2 : ℝ) : ℂ) • coordOp d i ^ 2 := by
  have hsq3 : ∀ U V W : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ),
      (((2 : ℂ)⁻¹) • (U + V + W)) ^ 2 =
        ((4 : ℂ)⁻¹) • ((U ^ 2 + (U * V + V * U)) + V ^ 2 +
          ((U * W + W * U) + (V * W + W * V) + W ^ 2)) := fun U V W ↦ by
    rw [sq (((2 : ℂ)⁻¹) • _), Algebra.smul_mul_assoc, mul_smul_comm, smul_smul,
      show (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ by norm_num]
    congr 1
    simp only [sq, add_mul, mul_add]
    abel
  rw [sturmB_eq_right_dunklOp, hsq3, sturmB_sq_high_part μ i, sturmB_sq_mid_part μ i,
    sturmB_sq_low_part μ E i]
  rw [add_mul _ ((E : ℂ) • coordOp d i ^ 2) (dunklLaplacian μ),
    add_mul _ (((2 : ℂ)⁻¹) • (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1)) (dunklLaplacian μ),
    Algebra.smul_mul_assoc ((2 : ℂ)⁻¹), Algebra.smul_mul_assoc (E : ℂ)]
  simp only [smul_add, smul_sub, smul_smul]
  rw [show (4 : ℂ)⁻¹ * 4 = 1 by norm_num, show (4 : ℂ)⁻¹ * 2 = (2 : ℂ)⁻¹ by norm_num,
    show (4 : ℂ)⁻¹ * -(4 * (E : ℂ)) = -(E : ℂ) by ring,
    show (4 : ℂ)⁻¹ * (8 * (E : ℂ)) = 2 * (E : ℂ) by ring,
    show (4 : ℂ)⁻¹ * (4 * (E : ℂ)) = (E : ℂ) by ring,
    show (4 : ℂ)⁻¹ * (4 * ((E ^ 2 : ℝ) : ℂ)) = ((E ^ 2 : ℝ) : ℂ) by ring]
  simp only [one_smul, neg_smul]
  abel

private theorem sum_coordOp_dunklEuler_shift_dunklOp_add_reflSum {d : ℕ} (μ : Fin d → ℝ) (c : ℂ) :
    (∑ i : Fin d, coordOp d i * (dunklEuler μ + c • 1) * dunklOp μ i) +
      (∑ i : Fin d, coordOp d i * dunklOp μ i * (reflSum μ - (2 * (μ i : ℂ)) • reflOp d i)) =
      (dunklEuler μ + (c - 1) • 1 + reflSum μ) * dunklEuler μ := by
  have hterm : ∀ i : Fin d,
      coordOp d i * (dunklEuler μ + c • 1) * dunklOp μ i +
        coordOp d i * dunklOp μ i * (reflSum μ - (2 * (μ i : ℂ)) • reflOp d i) =
        (dunklEuler μ + (c - 1) • 1 + reflSum μ) * (coordOp d i * dunklOp μ i) := fun i ↦ by
    calc coordOp d i * (dunklEuler μ + c • 1) * dunklOp μ i +
          coordOp d i * dunklOp μ i * (reflSum μ - (2 * (μ i : ℂ)) • reflOp d i)
        = coordOp d i * (dunklEuler μ + c • 1) * dunklOp μ i +
            coordOp d i * (reflSum μ * dunklOp μ i) := by
          rw [mul_assoc (coordOp d i) (dunklOp μ i), ← reflSum_mul_dunklOp_eq]
      _ = (coordOp d i * (dunklEuler μ + c • 1 + reflSum μ)) * dunklOp μ i := by
          rw [mul_add (coordOp d i) (dunklEuler μ + c • 1) (reflSum μ), add_mul]
          simp only [mul_assoc]
      _ = (dunklEuler μ + (c - 1) • 1 + reflSum μ) * (coordOp d i * dunklOp μ i) := by
          have hc : c = (c - 1) + 1 := by ring
          nth_rw 1 [hc]
          rw [← dunklEuler_shift_add_reflSum_mul_coordOp, mul_assoc]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum,
    ← dunklEuler_def]

private theorem commuting_euler_reflSum_laplacian_cancel {d : ℕ}
    (X Y : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)) (hXY : Y * X = X * Y) :
    -((X + (((d : ℂ) - 1) / 2) • 1 + Y) * X) -
      ((2 : ℂ)⁻¹) • ((d : ℂ) • (X + (((d : ℂ) - 1) / 2) • 1)) -
      (X + (((d : ℂ) - 1) / 2) • 1) * Y -
      ((2 : ℂ)⁻¹) • (Y * ((d : ℂ) • 1 + (2 : ℂ) • Y)) +
      (X + (((d : ℂ) - 1) / 2) • 1) * (X + (((d : ℂ) + 1) / 2) • 1) +
      ((2 : ℂ) • X + (d : ℂ) • 1) * Y + Y ^ 2 =
      ((4 : ℂ)⁻¹) • ((2 : ℂ) • X + ((d : ℂ) - 1) • 1 + (2 : ℂ) • Y) := by
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hXY, ← sq,
    smul_add, smul_smul]
  have hX : -(((d : ℂ) - 1) / 2) - (2 : ℂ)⁻¹ * (d : ℂ) + (((d : ℂ) + 1) / 2) +
      (((d : ℂ) - 1) / 2) = (4 : ℂ)⁻¹ * 2 := by ring
  have h1 : -((2 : ℂ)⁻¹ * ((d : ℂ) * (((d : ℂ) - 1) / 2))) +
      (((d : ℂ) - 1) / 2) * (((d : ℂ) + 1) / 2) = (4 : ℂ)⁻¹ * ((d : ℂ) - 1) := by ring
  have hY : -(((d : ℂ) - 1) / 2) - (2 : ℂ)⁻¹ * (d : ℂ) + (d : ℂ) = (4 : ℂ)⁻¹ * 2 := by ring
  have hY2 : (2 : ℂ)⁻¹ * 2 = 1 := by norm_num
  rw [hY2, one_smul]
  have hsubX : -((((d : ℂ) - 1) / 2) • X) + -(((2 : ℂ)⁻¹ * (d : ℂ)) • X) +
      (((d : ℂ) + 1) / 2) • X + (((d : ℂ) - 1) / 2) • X = ((4 : ℂ)⁻¹ * 2) • X := by
    rw [← neg_smul, ← neg_smul, ← add_smul, ← add_smul, ← add_smul, ← sub_eq_add_neg, hX]
  have hsub1 : -(((2 : ℂ)⁻¹ * ((d : ℂ) * (((d : ℂ) - 1) / 2))) •
        (1 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ))) +
      ((((d : ℂ) - 1) / 2) * (((d : ℂ) + 1) / 2)) • 1 = ((4 : ℂ)⁻¹ * ((d : ℂ) - 1)) • 1 := by
    rw [← neg_smul, ← add_smul, h1]
  have hsubY : -((((d : ℂ) - 1) / 2) • Y) + -(((2 : ℂ)⁻¹ * (d : ℂ)) • Y) + (d : ℂ) • Y =
      ((4 : ℂ)⁻¹ * 2) • Y := by
    rw [← neg_smul, ← neg_smul, ← add_smul, ← add_smul, ← sub_eq_add_neg, hY]
  rw [← hsubX, ← hsub1, ← hsubY, two_smul ℂ (X * Y),
    mul_comm (((d : ℂ) + 1) / 2) (((d : ℂ) - 1) / 2)]
  abel

private theorem commuting_euler_reflSum_energy_poly {d : ℕ} (E : ℝ)
    (X Y : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)) (hXY : Y * X = X * Y) :
    (2 * (E : ℂ)) • ((X + (((d : ℂ) - 3) / 2) • 1 + Y) * X) +
      (E : ℂ) • ((X + (((d : ℂ) - 1) / 2) • 1 + Y) * ((d : ℂ) • 1 + (2 : ℂ) • Y)) =
      ((4 : ℂ)⁻¹) • ((4 * (E : ℂ)) • ((2 : ℂ) • X ^ 2 + (2 * (d : ℂ) - 3) • X +
          (((d : ℂ) * ((d : ℂ) - 1) / 2)) • 1) +
        (4 * (E : ℂ)) • (((4 : ℂ) • X + (2 * (d : ℂ) - 1) • 1) * Y) +
        (8 * (E : ℂ)) • Y ^ 2) := by
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hXY, ← sq,
    smul_add, smul_smul]
  have hc1 : (4 : ℂ)⁻¹ * (4 * (E : ℂ) * 2) = 2 * (E : ℂ) := by ring
  have hc2 : 2 * (E : ℂ) * (((d : ℂ) - 3) / 2) + (E : ℂ) * (d : ℂ) =
      (4 : ℂ)⁻¹ * (4 * (E : ℂ) * (2 * (d : ℂ) - 3)) := by ring
  have hc3 : (E : ℂ) * ((d : ℂ) * (((d : ℂ) - 1) / 2)) =
      (4 : ℂ)⁻¹ * (4 * (E : ℂ) * ((d : ℂ) * ((d : ℂ) - 1) / 2)) := by ring
  have hc4 : 2 * (E : ℂ) + (E : ℂ) * 2 = (4 : ℂ)⁻¹ * (4 * (E : ℂ) * 4) := by ring
  have hc5 : (E : ℂ) * (2 * (((d : ℂ) - 1) / 2)) + (E : ℂ) * (d : ℂ) =
      (4 : ℂ)⁻¹ * (4 * (E : ℂ) * (2 * (d : ℂ) - 1)) := by ring
  have hc6 : (4 : ℂ)⁻¹ * (8 * (E : ℂ)) = (E : ℂ) * 2 := by ring
  rw [hc1, hc6, ← hc2, ← hc3, ← hc4, ← hc5]
  simp only [add_smul]
  abel

/-- Summed component-square expansion of `B²` (`\label{eq:B-2-bis}`, lines 393–399) in terms of
`radialSqOp d`. -/
theorem sturmBSq_eq_expanded {d : ℕ} (μ : Fin d → ℝ) (E : ℝ) :
    sturmBSq μ E = ((4 : ℂ)⁻¹) • (radialSqOp d * dunklLaplacian μ ^ 2 +
      ((2 : ℂ) • dunklEuler μ + ((d : ℂ) - 1) • 1 - (4 * (E : ℂ)) • radialSqOp d) *
        dunklLaplacian μ +
      (2 : ℂ) • (dunklLaplacian μ * reflSum μ) +
      (4 * (E : ℂ)) • ((2 : ℂ) • dunklEuler μ ^ 2 + (2 * (d : ℂ) - 3) • dunklEuler μ +
        (((d : ℂ) * ((d : ℂ) - 1) / 2)) • 1) +
      (4 * (E : ℂ)) • (((4 : ℂ) • dunklEuler μ + (2 * (d : ℂ) - 1) • 1) * reflSum μ) +
      (8 * (E : ℂ)) • reflSum μ ^ 2 +
      (4 * ((E ^ 2 : ℝ) : ℂ)) • radialSqOp d) := by
  set Pm : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ + (((d : ℂ) - 1) / 2) • 1
  set Pp : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ + (((d : ℂ) + 1) / 2) • 1
  have hs'_comm : ∀ i : Fin d,
      dunklLaplacian μ * (reflSum μ - (2 * (μ i : ℂ)) • reflOp d i) =
        (reflSum μ - (2 * (μ i : ℂ)) • reflOp d i) * dunklLaplacian μ := fun i ↦ by
    rw [mul_sub, sub_mul, ← reflSum_mul_dunklLaplacian, mul_smul_comm, Algebra.smul_mul_assoc,
      reflOp_mul_dunklLaplacian]
  have hr_comm : ∀ i : Fin d,
      dunklLaplacian μ * ((μ i : ℂ) • reflOp d i) =
        ((μ i : ℂ) • reflOp d i) * dunklLaplacian μ := fun i ↦ by
    rw [mul_smul_comm, Algebra.smul_mul_assoc, reflOp_mul_dunklLaplacian]
  have hitem0 : ∀ i : Fin d,
      (coordOp d i * Pp * dunklOp μ i + ((2 : ℂ)⁻¹) • Pm + (E : ℂ) • coordOp d i ^ 2) *
        dunklLaplacian μ =
        (coordOp d i * Pp * dunklOp μ i) * dunklLaplacian μ +
          ((2 : ℂ)⁻¹) • (Pm * dunklLaplacian μ) +
          (E : ℂ) • (coordOp d i ^ 2 * dunklLaplacian μ) := fun i ↦ by
    rw [add_mul, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
  have hitem : ∀ i : Fin d,
      coordOp d i * dunklOp μ i * dunklLaplacian μ *
        (reflSum μ - (2 * (μ i : ℂ)) • reflOp d i) =
        (coordOp d i * dunklOp μ i * (reflSum μ - (2 * (μ i : ℂ)) • reflOp d i)) *
          dunklLaplacian μ := fun i ↦ by
    rw [mul_assoc (coordOp d i * dunklOp μ i), hs'_comm, ← mul_assoc]
  have hitem2 : ∀ i : Fin d,
      Pm * dunklLaplacian μ * ((μ i : ℂ) • reflOp d i) =
        (Pm * ((μ i : ℂ) • reflOp d i)) * dunklLaplacian μ := fun i ↦ by
    rw [mul_assoc Pm, hr_comm, ← mul_assoc]
  have hitem3 : ∀ i : Fin d,
      ((2 : ℂ) • dunklEuler μ + (d : ℂ) • 1) * dunklOp μ i ^ 2 * reflSum μ =
        (((2 : ℂ) • dunklEuler μ + (d : ℂ) • 1) * reflSum μ) * dunklOp μ i ^ 2 := fun i ↦ by
    rw [mul_assoc, ← reflSum_mul_dunklOp_sq, ← mul_assoc]
  have hitem4 : ∀ i : Fin d,
      dunklOp μ i ^ 2 * reflSum μ ^ 2 = reflSum μ ^ 2 * dunklOp μ i ^ 2 := fun i ↦ by
    rw [sq (reflSum μ), ← mul_assoc, ← reflSum_mul_dunklOp_sq, mul_assoc,
      ← reflSum_mul_dunklOp_sq, ← mul_assoc, ← sq (reflSum μ)]
  have h2refl : ∀ i : Fin d, (2 * (μ i : ℂ)) • reflOp d i = (2 : ℂ) • ((μ i : ℂ) • reflOp d i) :=
    fun i ↦ (smul_smul 2 (μ i : ℂ) _).symm
  rw [sturmBSq_def]
  simp only [sturmB_sq_eq, show dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 = Pm from rfl,
    show dunklEuler μ + (((d : ℂ) + 1) / 2) • 1 = Pp from rfl, hitem0, hitem, hitem2, hitem3,
    hitem4]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, h2refl, ← Finset.smul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum, ← radialSqOp_def, ← dunklLaplacian_def, ← reflSum_def,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  have hsum_plus : (∑ i : Fin d, coordOp d i * Pp * dunklOp μ i) +
      (∑ i : Fin d, coordOp d i * dunklOp μ i * (reflSum μ - (2 * (μ i : ℂ)) • reflOp d i)) =
      (Pm + reflSum μ) * dunklEuler μ := by
    dsimp only [Pm, Pp]
    have hc : ((d : ℂ) + 1) / 2 - 1 = ((d : ℂ) - 1) / 2 := by ring
    simpa [hc] using sum_coordOp_dunklEuler_shift_dunklOp_add_reflSum μ (((d : ℂ) + 1) / 2)
  have hsum_minus : (∑ i : Fin d, coordOp d i * Pm * dunklOp μ i) +
      (∑ i : Fin d, coordOp d i * dunklOp μ i * (reflSum μ - (2 * (μ i : ℂ)) • reflOp d i)) =
      (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ) * dunklEuler μ := by
    dsimp only [Pm]
    have hc : ((d : ℂ) - 1) / 2 - 1 = ((d : ℂ) - 3) / 2 := by ring
    simpa [hc] using sum_coordOp_dunklEuler_shift_dunklOp_add_reflSum μ (((d : ℂ) - 1) / 2)
  have hds_comm : dunklLaplacian μ * reflSum μ * ((d : ℂ) • 1 + (2 : ℂ) • reflSum μ) =
      (reflSum μ * ((d : ℂ) • 1 + (2 : ℂ) • reflSum μ)) * dunklLaplacian μ := by
    simp only [mul_add, add_mul, mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
      ← reflSum_mul_dunklLaplacian, mul_assoc]
  rw [hds_comm, Algebra.smul_mul_assoc (d : ℂ) Pm (dunklLaplacian μ)]
  set CΔ : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    -((Pm + reflSum μ) * dunklEuler μ) - ((2 : ℂ)⁻¹) • ((d : ℂ) • Pm) - Pm * reflSum μ -
      ((2 : ℂ)⁻¹) • (reflSum μ * ((d : ℂ) • 1 + (2 : ℂ) • reflSum μ)) +
      Pm * Pp + ((2 : ℂ) • dunklEuler μ + (d : ℂ) • 1) * reflSum μ + reflSum μ ^ 2
  have hCΔ : CΔ = ((4 : ℂ)⁻¹) • ((2 : ℂ) • dunklEuler μ + ((d : ℂ) - 1) • 1 +
      (2 : ℂ) • reflSum μ) :=
    commuting_euler_reflSum_laplacian_cancel (dunklEuler μ) (reflSum μ) (reflSum_mul_dunklEuler μ)
  have hEpoly := commuting_euler_reflSum_energy_poly (d := d) E (dunklEuler μ) (reflSum μ)
    (reflSum_mul_dunklEuler μ)
  have hgroup :
      ((4 : ℂ)⁻¹) • (radialSqOp d * dunklLaplacian μ ^ 2) -
        ((∑ x : Fin d, coordOp d x * Pp * dunklOp μ x) * dunklLaplacian μ +
          ((2 : ℂ)⁻¹) • ((d : ℂ) • (Pm * dunklLaplacian μ)) +
          (E : ℂ) • (radialSqOp d * dunklLaplacian μ)) -
        (∑ x : Fin d, coordOp d x * dunklOp μ x *
          (reflSum μ - (2 * (μ x : ℂ)) • reflOp d x)) * dunklLaplacian μ -
        Pm * reflSum μ * dunklLaplacian μ -
        ((2 : ℂ)⁻¹) • (reflSum μ * ((d : ℂ) • 1 + (2 : ℂ) • reflSum μ) * dunklLaplacian μ) +
        Pm * Pp * dunklLaplacian μ +
        ((2 : ℂ) • dunklEuler μ + (d : ℂ) • 1) * reflSum μ * dunklLaplacian μ +
        reflSum μ ^ 2 * dunklLaplacian μ +
        (2 * (E : ℂ)) • ∑ x : Fin d, coordOp d x * Pm * dunklOp μ x +
        (2 * (E : ℂ)) • ∑ x : Fin d, coordOp d x * dunklOp μ x *
          (reflSum μ - (2 * (μ x : ℂ)) • reflOp d x) +
        (E : ℂ) • ((Pm + reflSum μ) * ((d : ℂ) • 1 + (2 : ℂ) • reflSum μ)) +
        ((E ^ 2 : ℝ) : ℂ) • radialSqOp d =
      ((4 : ℂ)⁻¹) • (radialSqOp d * dunklLaplacian μ ^ 2) +
        CΔ * dunklLaplacian μ -
        (E : ℂ) • (radialSqOp d * dunklLaplacian μ) +
        ((2 * (E : ℂ)) • ((dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ) * dunklEuler μ) +
          (E : ℂ) • ((Pm + reflSum μ) * ((d : ℂ) • 1 + (2 : ℂ) • reflSum μ))) +
        ((E ^ 2 : ℝ) : ℂ) • radialSqOp d := by
    rw [← hsum_minus, smul_add (2 * (E : ℂ))]
    dsimp only [CΔ]
    rw [← hsum_plus]
    simp only [add_mul, sub_mul, neg_mul, Algebra.smul_mul_assoc]
    abel
  simp only [← h2refl] at hsum_plus hsum_minus hgroup ⊢
  rw [hgroup, hCΔ, show Pm + reflSum μ = dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ from
    rfl, hEpoly]
  simp only [Algebra.smul_mul_assoc, sub_mul, add_mul, smul_add, smul_sub, smul_smul,
    reflSum_mul_dunklLaplacian]
  rw [show (4 : ℂ)⁻¹ * (4 * (E : ℂ)) = (E : ℂ) by ring,
    show (4 : ℂ)⁻¹ * (4 * ((E ^ 2 : ℝ) : ℂ)) = ((E ^ 2 : ℝ) : ℂ) by ring]
  abel

/-- Positive-dimension (`d ≥ 1`) form of `sturmBSq_eq_expanded` written in
terms of `radialOp d ^ 2`. -/
theorem sturmBSq_eq_expanded_of_neZero {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (E : ℝ) :
    sturmBSq μ E = ((4 : ℂ)⁻¹) • (radialOp d ^ 2 * dunklLaplacian μ ^ 2 +
      ((2 : ℂ) • dunklEuler μ + ((d : ℂ) - 1) • 1 - (4 * (E : ℂ)) • radialOp d ^ 2) *
        dunklLaplacian μ +
      (2 : ℂ) • (dunklLaplacian μ * reflSum μ) +
      (4 * (E : ℂ)) • ((2 : ℂ) • dunklEuler μ ^ 2 + (2 * (d : ℂ) - 3) • dunklEuler μ +
        (((d : ℂ) * ((d : ℂ) - 1) / 2)) • 1) +
      (4 * (E : ℂ)) • (((4 : ℂ) • dunklEuler μ + (2 * (d : ℂ) - 1) • 1) * reflSum μ) +
      (8 * (E : ℂ)) • reflSum μ ^ 2 +
      (4 * ((E ^ 2 : ℝ) : ℂ)) • radialOp d ^ 2) := by
  rw [radialOp_sq_eq_radialSqOp, sturmBSq_eq_expanded]

/-- Squared Sturm operator expansion (`\label{eq:K-2}`, lines 404–409) (`d ≥ 1`). -/
theorem sturmOperator_sq_eq {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (E : ℝ) :
    sturmOperator μ E ^ 2 = ((4 : ℂ)⁻¹) • (radialOp d ^ 2 * dunklLaplacian μ ^ 2 +
      (2 : ℂ) • ((dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ +
        (2 * (E : ℂ)) • radialOp d ^ 2) * dunklLaplacian μ) +
      (4 * (E : ℂ)) • (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ) +
      (4 * ((E ^ 2 : ℝ) : ℂ)) • radialOp d ^ 2) := by
  set H₁ : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ
  have hk : sturmOperator μ E =
      -((2 : ℂ)⁻¹) • (radialOp d * (dunklLaplacian μ + (2 * (E : ℂ)) • 1)) := by
    rw [sturmOperator_def, mul_add, mul_smul_comm, mul_one, neg_smul, neg_smul, smul_add, neg_add,
      smul_smul, show (2 : ℂ)⁻¹ * (2 * (E : ℂ)) = (E : ℂ) by ring, sub_eq_add_neg]
  have hrΔr : radialOp d * (dunklLaplacian μ * radialOp d) =
      radialOp d ^ 2 * dunklLaplacian μ + (2 : ℂ) • H₁ := by
    have hDR : dunklLaplacian μ * radialOp d =
        radialOp d * dunklLaplacian μ + (2 : ℂ) • (radialInvOp d * H₁) := by
      rw [mul_eq_swap_add_commutatorOp, commutatorOp_dunklLaplacian_radialOp]
    rw [hDR, mul_add, mul_smul_comm, ← mul_assoc (radialOp d) (radialInvOp d),
      radialOp_mul_radialInvOp, one_mul, ← mul_assoc (radialOp d) (radialOp d), ← sq]
  rw [hk, sq (-((2 : ℂ)⁻¹) • _), Algebra.smul_mul_assoc, mul_smul_comm, smul_smul,
    show -((2 : ℂ)⁻¹) * -((2 : ℂ)⁻¹) = (4 : ℂ)⁻¹ by norm_num]
  congr 1
  calc (radialOp d * (dunklLaplacian μ + (2 * (E : ℂ)) • 1)) *
        (radialOp d * (dunklLaplacian μ + (2 * (E : ℂ)) • 1))
      = (radialOp d * (dunklLaplacian μ * radialOp d) + (2 * (E : ℂ)) • radialOp d ^ 2) *
          (dunklLaplacian μ + (2 * (E : ℂ)) • 1) := by
        simp only [mul_add, add_mul, mul_smul_comm, Algebra.smul_mul_assoc, mul_one, sq,
          mul_assoc]
    _ = _ := by
        rw [hrΔr]
        simp only [add_mul, mul_add, mul_smul_comm, Algebra.smul_mul_assoc, mul_one, smul_add,
          smul_smul, sq (dunklLaplacian μ), mul_assoc]
        rw [show (2 : ℂ) * ((E : ℂ) * 2) = 4 * (E : ℂ) by ring,
          show (2 : ℂ) * ((E : ℂ) * (2 * (E : ℂ))) = 4 * ((E ^ 2 : ℝ) : ℂ) by push_cast; ring,
          show (2 : ℂ) * (2 * (E : ℂ)) = 2 * (E : ℂ) + 2 * (E : ℂ) by ring, add_smul]
        abel

/-- Sturm quadratic Casimir-like identity (`\label{eq:B-2}`, lines 367–370 & 411):
`B² = K² + 2 E (J² + ((d - 1) / 2 + S_μ)²)` (`d ≥ 1`). -/
theorem sturmBSq_eq {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (E : ℝ) :
    sturmBSq μ E = sturmOperator μ E ^ 2 +
      (2 * (E : ℂ)) • (dunklAngularSq μ + ((((d : ℂ) - 1) / 2) • 1 + reflSum μ) ^ 2) := by
  have hpoly : ∀ X Y : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ),
      ((4 : ℂ)⁻¹) • ((4 * (E : ℂ)) • ((2 : ℂ) • X ^ 2 + (2 * (d : ℂ) - 3) • X +
          (((d : ℂ) * ((d : ℂ) - 1) / 2)) • 1) +
        (4 * (E : ℂ)) • (((4 : ℂ) • X + (2 * (d : ℂ) - 1) • 1) * Y) +
        (8 * (E : ℂ)) • Y ^ 2) =
      ((4 : ℂ)⁻¹) • ((4 * (E : ℂ)) • (X + (((d : ℂ) - 1) / 2) • 1 + Y)) +
        (2 * (E : ℂ)) • (X ^ 2 + X * (((d : ℂ) - 2) • 1 + (2 : ℂ) • Y) +
          ((((d : ℂ) - 1) / 2) • 1 + Y) ^ 2) := fun X Y ↦ by
    simp only [sq ((((d : ℂ) - 1) / 2) • 1 + Y), add_mul, mul_add, Algebra.smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, ← sq Y, smul_add, smul_smul]
    have hc1 : (4 : ℂ)⁻¹ * (4 * (E : ℂ) * 2) = 2 * (E : ℂ) := by ring
    have hc2 : (4 : ℂ)⁻¹ * (4 * (E : ℂ) * (2 * (d : ℂ) - 3)) =
        (4 : ℂ)⁻¹ * (4 * (E : ℂ)) + 2 * (E : ℂ) * ((d : ℂ) - 2) := by ring
    have hc3 : (4 : ℂ)⁻¹ * (4 * (E : ℂ) * ((d : ℂ) * ((d : ℂ) - 1) / 2)) =
        (4 : ℂ)⁻¹ * (4 * (E : ℂ) * (((d : ℂ) - 1) / 2)) +
          2 * (E : ℂ) * ((((d : ℂ) - 1) / 2) * (((d : ℂ) - 1) / 2)) := by ring
    have hc4 : (4 : ℂ)⁻¹ * (4 * (E : ℂ) * 4) = 2 * (E : ℂ) * 2 := by ring
    have hc5 : (4 : ℂ)⁻¹ * (4 * (E : ℂ) * (2 * (d : ℂ) - 1)) =
        (4 : ℂ)⁻¹ * (4 * (E : ℂ)) +
          (2 * (E : ℂ) * (((d : ℂ) - 1) / 2) + 2 * (E : ℂ) * (((d : ℂ) - 1) / 2)) := by ring
    have hc6 : (4 : ℂ)⁻¹ * (8 * (E : ℂ)) = 2 * (E : ℂ) := by ring
    rw [hc1, hc2, hc3, hc4, hc5, hc6]
    simp only [add_smul]
    abel
  rw [sturmBSq_eq_expanded_of_neZero, sturmOperator_sq_eq, dunklAngularSq_eq_of_neZero]
  have hlin_Δ : ((2 : ℂ) • ((dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ +
        (2 * (E : ℂ)) • radialOp d ^ 2) * dunklLaplacian μ)) =
      ((2 : ℂ) • dunklEuler μ + ((d : ℂ) - 1) • 1) * dunklLaplacian μ +
        (2 : ℂ) • (dunklLaplacian μ * reflSum μ) +
        (4 * (E : ℂ)) • (radialOp d ^ 2 * dunklLaplacian μ) := by
    simp only [add_mul, smul_add, Algebra.smul_mul_assoc, smul_smul, reflSum_mul_dunklLaplacian]
    rw [show (2 : ℂ) * (((d : ℂ) - 1) / 2) = (d : ℂ) - 1 by ring,
      show (2 : ℂ) * (2 * (E : ℂ)) = 4 * (E : ℂ) by ring]
  rw [hlin_Δ, sub_mul]
  have h := hpoly (dunklEuler μ) (reflSum μ)
  simp only [smul_add, smul_sub] at h ⊢
  rw [Algebra.smul_mul_assoc (4 * (E : ℂ)), smul_smul ((4 : ℂ)⁻¹) (4 * (E : ℂ)),
    show (4 : ℂ)⁻¹ * (4 * (E : ℂ)) = (E : ℂ) by ring, smul_neg (2 * (E : ℂ))]
  have h8 : (E : ℂ) • (radialOp d ^ 2 * dunklLaplacian μ) +
      -((2 * (E : ℂ)) • (radialOp d ^ 2 * dunklLaplacian μ)) =
      -((E : ℂ) • (radialOp d ^ 2 * dunklLaplacian μ)) := by
    rw [show (2 * (E : ℂ)) = (E : ℂ) + (E : ℂ) by ring, add_smul]; abel
  calc ((4 : ℂ)⁻¹) • (radialOp d ^ 2 * dunklLaplacian μ ^ 2) +
        (((4 : ℂ)⁻¹) • (((2 : ℂ) • dunklEuler μ + ((d : ℂ) - 1) • 1) * dunklLaplacian μ) -
          (E : ℂ) • (radialOp d ^ 2 * dunklLaplacian μ)) +
        ((4 : ℂ)⁻¹) • ((2 : ℂ) • (dunklLaplacian μ * reflSum μ)) +
        (((4 : ℂ)⁻¹) • ((4 * (E : ℂ)) • ((2 : ℂ) • dunklEuler μ ^ 2)) +
          ((4 : ℂ)⁻¹) • ((4 * (E : ℂ)) • ((2 * (d : ℂ) - 3) • dunklEuler μ)) +
          ((4 : ℂ)⁻¹) • ((4 * (E : ℂ)) • ((((d : ℂ) * ((d : ℂ) - 1) / 2)) • 1))) +
        ((4 : ℂ)⁻¹) • ((4 * (E : ℂ)) •
          (((4 : ℂ) • dunklEuler μ + (2 * (d : ℂ) - 1) • 1) * reflSum μ)) +
        ((4 : ℂ)⁻¹) • ((8 * (E : ℂ)) • reflSum μ ^ 2) +
        ((4 : ℂ)⁻¹) • ((4 * ((E ^ 2 : ℝ) : ℂ)) • radialOp d ^ 2)
      = ((4 : ℂ)⁻¹) • (radialOp d ^ 2 * dunklLaplacian μ ^ 2) +
        (((4 : ℂ)⁻¹) • (((2 : ℂ) • dunklEuler μ + ((d : ℂ) - 1) • 1) * dunklLaplacian μ) +
          ((4 : ℂ)⁻¹) • ((2 : ℂ) • (dunklLaplacian μ * reflSum μ)) +
          ((E : ℂ) • (radialOp d ^ 2 * dunklLaplacian μ) +
            -((2 * (E : ℂ)) • (radialOp d ^ 2 * dunklLaplacian μ)))) +
        ((((4 : ℂ)⁻¹) • ((4 * (E : ℂ)) • ((2 : ℂ) • dunklEuler μ ^ 2)) +
          ((4 : ℂ)⁻¹) • ((4 * (E : ℂ)) • ((2 * (d : ℂ) - 3) • dunklEuler μ)) +
          ((4 : ℂ)⁻¹) • ((4 * (E : ℂ)) • ((((d : ℂ) * ((d : ℂ) - 1) / 2)) • 1))) +
          ((4 : ℂ)⁻¹) • ((4 * (E : ℂ)) •
            (((4 : ℂ) • dunklEuler μ + (2 * (d : ℂ) - 1) • 1) * reflSum μ)) +
          ((4 : ℂ)⁻¹) • ((8 * (E : ℂ)) • reflSum μ ^ 2)) +
        ((4 : ℂ)⁻¹) • ((4 * ((E ^ 2 : ℝ) : ℂ)) • radialOp d ^ 2) := by
        rw [h8]; abel
    _ = _ := by
        rw [h]
        abel

end QuadraticIdentities

/-! ### Classical `μ = 0` and Three-Dimensional `d = 3, μ = 0` Specializations -/

section ClassicalSpecializations

/-- Classical `μ = 0` specialization of `sturmB`, recovering the standard `d`-dimensional Coulomb
Sturm invariance vector `(1 / 2) (-X_i ∑ j, ∂_j² + 2 ∂_i (E_0 + (d - 3) / 2) + 2 E X_i)`. -/
theorem sturmB_zero_param {d : ℕ} (E : ℝ) (i : Fin d) :
    sturmB (0 : Fin d → ℝ) E i =
      ((2 : ℂ)⁻¹) • (-(coordOp d i * ∑ j : Fin d, partialOp d j ^ 2) +
        (2 : ℂ) • (partialOp d i * (classicalEuler d + (((d : ℂ) - 3) / 2) • 1)) +
        (2 * (E : ℂ)) • coordOp d i) := by
  simp [sturmB_eq_left_dunklOp]

/-- Three-dimensional classical `d = 3, μ = 0` specialization of `sturmB` (lines 415–416): the
`(d - 3) / 2` ordering shift vanishes, giving
`B_i = (1 / 2) (-X_i ∑ j, ∂_j² + 2 ∂_i (∑ j, X_j ∂_j) + 2 E X_i)`. -/
theorem sturmB_three_zero_param (E : ℝ) (i : Fin 3) :
    sturmB (0 : Fin 3 → ℝ) E i =
      ((2 : ℂ)⁻¹) • (-(coordOp 3 i * ∑ j : Fin 3, partialOp 3 j ^ 2) +
        (2 : ℂ) • (partialOp 3 i * ∑ j : Fin 3, coordOp 3 j * partialOp 3 j) +
        (2 * (E : ℂ)) • coordOp 3 i) := by
  rw [sturmB_zero_param, classicalEuler_def]
  have h3 : (((3 : ℕ) : ℂ) - 3) / 2 = 0 := by norm_num
  rw [h3, zero_smul, add_zero]

/-- Three-dimensional classical `d = 3, μ = 0` Sturm vector in momentum operator form
(`p_j = -i ∂_j`): `B_i = (1 / 2) [X_i ∑ j, p_j² - 2 p_i ∑ j, X_j p_j + 2 E X_i]`
(line 415 of `arXiv:2410.07862v2`). -/
theorem sturmB_three_zero_param_momentum (E : ℝ) (i : Fin 3) :
    let p : Fin 3 → Module.End ℂ (SmoothMap (regularLocusOpens 3) ℂ) :=
      fun k ↦ (-Complex.I) • partialOp 3 k
    sturmB (0 : Fin 3 → ℝ) E i =
      ((2 : ℂ)⁻¹) • (coordOp 3 i * (∑ j : Fin 3, p j ^ 2) -
        (2 : ℂ) • (p i * (∑ j : Fin 3, coordOp 3 j * p j)) +
        (2 * (E : ℂ)) • coordOp 3 i) := by
  intro p
  have hp2 : ∀ j : Fin 3, p j ^ 2 = -(partialOp 3 j ^ 2) := fun j ↦ by
    dsimp only [p]
    rw [sq, Algebra.smul_mul_assoc, mul_smul_comm, smul_smul,
      show (-Complex.I) * (-Complex.I) = -1 by simp, neg_one_smul, ← sq]
  have hpe : p i * (∑ j : Fin 3, coordOp 3 j * p j) =
      -(partialOp 3 i * ∑ j : Fin 3, coordOp 3 j * partialOp 3 j) := by
    dsimp only [p]
    simp only [mul_smul_comm, ← Finset.smul_sum, Algebra.smul_mul_assoc, smul_smul,
      show (-Complex.I) * (-Complex.I) = -1 by simp, neg_one_smul]
  rw [sturmB_three_zero_param, hpe]
  simp only [hp2, Finset.sum_neg_distrib, mul_neg, smul_neg, sub_neg_eq_add]

/-- Classical `μ = 0` specialization of `sturmBSq_eq`:
`B² = K² + 2 E (J² + ((d - 1)² / 4) · 1)` (`d ≥ 1`). -/
theorem sturmBSq_zero_param {d : ℕ} [NeZero d] (E : ℝ) :
    sturmBSq (0 : Fin d → ℝ) E =
      sturmOperator (0 : Fin d → ℝ) E ^ 2 +
        (2 * (E : ℂ)) • (dunklAngularSq (0 : Fin d → ℝ) +
          ((((d : ℂ) - 1) ^ 2 / 4)) • 1) := by
  rw [sturmBSq_eq, reflSum_zero_param, add_zero,
    sq ((((d : ℂ) - 1) / 2) • (1 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ))),
    Algebra.smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
    show (((d : ℂ) - 1) / 2) * (((d : ℂ) - 1) / 2) = ((d : ℂ) - 1) ^ 2 / 4 by ring]

/-- Three-dimensional classical `d = 3, μ = 0` specialization of `sturmBSq_eq` (line 415),
recovering `B² = K² + 2 E (J² + 1)`. -/
theorem sturmBSq_three_zero_param (E : ℝ) :
    sturmBSq (0 : Fin 3 → ℝ) E =
      sturmOperator (0 : Fin 3 → ℝ) E ^ 2 +
        (2 * (E : ℂ)) • (dunklAngularSq (0 : Fin 3 → ℝ) + 1) := by
  rw [sturmBSq_zero_param]
  have h3 : (((3 : ℕ) : ℂ) - 1) ^ 2 / 4 = 1 := by norm_num
  rw [h3, one_smul]

end ClassicalSpecializations

end Papers.arxiv_2410_07862

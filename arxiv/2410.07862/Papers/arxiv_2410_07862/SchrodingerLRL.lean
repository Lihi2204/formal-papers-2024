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

public import Papers.arxiv_2410_07862.SturmInvariance

/-!
# Invariance Algebra of the Dunkl-Coulomb Problem in Schrödinger Representation

Integrals of motion, commutation relations, reflection parity, cyclic Plücker identity, and
three-dimensional Pauli cross-product form from Section 5 of `arXiv:2410.07862v2` in
`Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)` under standard Lean axioms (the quadratic LRL
Casimir expansions and `\label{eq:rel-2}` appear in
`Papers/arxiv_2410_07862/SchrodingerLRLQuadratic.lean`):

- Commutation of `R_k`, `J_{ij}`, and the deformed Laplace-Runge-Lenz (LRL) vector `Ã_i` with
  the Schrödinger Dunkl-Coulomb Hamiltonian `H` (`\label{eq:x-H}`, and Schrödinger eigenspace
  invariance);
- Deformed invariance algebra commutation relations `\label{eq:com-A}` together with `[B_i, X_j]`
  and the shifted-Hamiltonian bracket identities;
- Reflection parity relations of `Ã_j`, the cyclic Plücker identity `\label{eq:rel-1}`, and the
  classical `μ = 0` and three-dimensional `d = 3, μ = 0` Pauli cross-product specializations.

## Main declarations

- Integrals of motion (`[R_k, H] = [J_{ij}, H] = [Ã_i, H] = 0`):
  `Papers.arxiv_2410_07862.commutatorOp_reflOp_coulombHamiltonian`,
  `Papers.arxiv_2410_07862.commutatorOp_reflSum_coulombHamiltonian`,
  `Papers.arxiv_2410_07862.commutatorOp_dunklAngular_coulombHamiltonian`,
  `Papers.arxiv_2410_07862.coulombHamiltonian_reflOp_of_apply_eq`,
  `Papers.arxiv_2410_07862.coulombHamiltonian_dunklAngular_of_apply_eq`,
  `Papers.arxiv_2410_07862.commutatorOp_coordOp_coulombHamiltonian`,
  `Papers.arxiv_2410_07862.commutatorOp_sturmB_radialInvOp`,
  `Papers.arxiv_2410_07862.commutatorOp_sturmB_radialInvOp_mul_radialOp`,
  `Papers.arxiv_2410_07862.commutatorOp_sturmB_coulombHamiltonian_eq_radialInvOp`,
  `Papers.arxiv_2410_07862.commutatorOp_sturmB_coulombHamiltonian_eq`,
  `Papers.arxiv_2410_07862.commutatorOp_sturmB_add_commutatorOp_coordOp_coulombHamiltonian`,
  `Papers.arxiv_2410_07862.commutatorOp_lrlVector_coulombHamiltonian`,
  `Papers.arxiv_2410_07862.coulombHamiltonian_lrlVector_of_apply_eq`.
- `\label{eq:com-A}` and reflection parity:
  `Papers.arxiv_2410_07862.commutatorOp_dunklAngular_coordOp`,
  `Papers.arxiv_2410_07862.commutatorOp_dunklAngular_lrlVector`,
  `Papers.arxiv_2410_07862.commutatorOp_sturmB_coordOp`,
  `Papers.arxiv_2410_07862.commutatorOp_coordOp_shiftedH_mul`,
  `Papers.arxiv_2410_07862.commutatorOp_sturmB_coordOp_shiftedH_add_swap`,
  `Papers.arxiv_2410_07862.commutatorOp_lrlVector_lrlVector`,
  `Papers.arxiv_2410_07862.commutatorOp_reflOp_lrlVector_of_ne`,
  `Papers.arxiv_2410_07862.anticommutatorOp_reflOp_lrlVector_self`,
  `Papers.arxiv_2410_07862.anticommutatorOp_reflOp_lrlVector_of_eq`.
- `\label{eq:rel-1}` and classical `μ = 0` / `d = 3` specializations:
  `Papers.arxiv_2410_07862.cyclic_dunklAngular_mul_coordOp`,
  `Papers.arxiv_2410_07862.cyclic_dunklAngular_mul_lrlVector`,
  `Papers.arxiv_2410_07862.lrlVector_zero_param`,
  `Papers.arxiv_2410_07862.lrlVector_three_zero_param`,
  `Papers.arxiv_2410_07862.lrlVector_three_zero_param_momentum`,
  `Papers.arxiv_2410_07862.lrlVector_three_zero_param_cross`,
  `Papers.arxiv_2410_07862.commutatorOp_lrlVector_lrlVector_zero_param`.

## Source correspondence

- `arXiv:2410.07862v2` (`Dunkl-Coulomb-d-2---copie.tex`, Section 5, lines 419–567, 625):
  - `[J_{ij}, H] = [Ã_i, H] = 0`, `\label{eq:B-H-bis}` (lines 426–504): integrals of motion above.
  - `\label{eq:com-A}` and reflection parity relations (lines 512–560): commutation and
    anticommutation relations above.
  - `\label{eq:rel-1}` (line 565) and `d = 3, μ = 0` Pauli form (lines 506, 625): cyclic and
    classical specialization declarations above.

## Formalization notes

- Line 497 has a minor spelling slip `vectoir` and line 506 omits a closing parenthesis.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_07862

open DunklCalculus QuantumInformation

private theorem apply_eq_of_commutatorOp_eq_zero {d : ℕ}
    {T H : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    (hTH : commutatorOp T H = 0) {c : ℂ}
    {Ψ : SmoothMap (regularLocusOpens d) ℂ} (hΨ : H Ψ = c • Ψ) : H (T Ψ) = c • T Ψ := by
  have hcomm : H * T = T * H := ((commutatorOp_eq_zero_iff_mul _ _).mp hTH).symm
  calc H (T Ψ) = (H * T) Ψ := rfl
    _ = (T * H) Ψ := by rw [hcomm]
    _ = T (H Ψ) := rfl
    _ = c • T Ψ := by rw [hΨ, map_smul]

/-! ### Integrals of Motion in Schrödinger Representation -/

section SchrodingerIntegralsOfMotion

variable {d : ℕ} [NeZero d] (μ : Fin d → ℝ)

/-- Reflection `R_k` commutes with `coulombHamiltonian μ α`: `[R_k, H] = 0` (`d ≥ 1`). -/
@[simp] theorem commutatorOp_reflOp_coulombHamiltonian (α : ℝ) (k : Fin d) :
    commutatorOp (reflOp d k) (coulombHamiltonian μ α) = 0 := by
  rw [coulombHamiltonian_def, commutatorOp_sub_right, commutatorOp_smul_right,
    commutatorOp_smul_right, commutatorOp_reflOp_dunklLaplacian, commutatorOp_reflOp_radialInvOp]
  simp

/-- Reflection sum `S_μ` commutes with `coulombHamiltonian μ α`: `[S_μ, H] = 0` (`d ≥ 1`). -/
@[simp] theorem commutatorOp_reflSum_coulombHamiltonian (α : ℝ) :
    commutatorOp (reflSum μ) (coulombHamiltonian μ α) = 0 := by
  rw [reflSum_def, commutatorOp_sum_left]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [commutatorOp_smul_left, commutatorOp_reflOp_coulombHamiltonian, smul_zero]

/-- Deformed angular momentum `J_{ij}` commutes with `coulombHamiltonian μ α`:
`[J_{ij}, H] = 0` (`d ≥ 1`). -/
@[simp] theorem commutatorOp_dunklAngular_coulombHamiltonian (α : ℝ) (i j : Fin d) :
    commutatorOp (dunklAngular μ i j) (coulombHamiltonian μ α) = 0 := by
  rw [coulombHamiltonian_eq_from_sturmOperator μ α 0, commutatorOp_add_right,
    commutatorOp_smul_right, commutatorOp_one_right, smul_zero, add_zero, commutatorOp_mul_right,
    commutatorOp_skew (dunklAngular μ i j) (radialInvOp d), commutatorOp_radialInvOp_dunklAngular,
    commutatorOp_sub_right, commutatorOp_dunklAngular_sturmOperator, commutatorOp_smul_right,
    commutatorOp_one_right]
  simp

/-- Schrödinger eigenspace invariance under `R_k`: if `H Ψ = E Ψ`, then
`H (R_k Ψ) = E (R_k Ψ)` (`d ≥ 1`). -/
theorem coulombHamiltonian_reflOp_of_apply_eq (α E : ℝ) (k : Fin d)
    {Ψ : SmoothMap (regularLocusOpens d) ℂ} (hΨ : coulombHamiltonian μ α Ψ = (E : ℂ) • Ψ) :
    coulombHamiltonian μ α (reflOp d k Ψ) = (E : ℂ) • reflOp d k Ψ :=
  apply_eq_of_commutatorOp_eq_zero (commutatorOp_reflOp_coulombHamiltonian μ α k) hΨ

/-- Schrödinger eigenspace invariance under `J_{ij}`: if `H Ψ = E Ψ`, then
`H (J_{ij} Ψ) = E (J_{ij} Ψ)` (`d ≥ 1`). -/
theorem coulombHamiltonian_dunklAngular_of_apply_eq (α E : ℝ) (i j : Fin d)
    {Ψ : SmoothMap (regularLocusOpens d) ℂ} (hΨ : coulombHamiltonian μ α Ψ = (E : ℂ) • Ψ) :
    coulombHamiltonian μ α (dunklAngular μ i j Ψ) = (E : ℂ) • dunklAngular μ i j Ψ :=
  apply_eq_of_commutatorOp_eq_zero (commutatorOp_dunklAngular_coulombHamiltonian μ α i j) hΨ

/-- Coordinate-Hamiltonian commutator `[X_i, H] = D_i` (`\label{eq:x-H}`, `d ≥ 1`). -/
theorem commutatorOp_coordOp_coulombHamiltonian (α : ℝ) (i : Fin d) :
    commutatorOp (coordOp d i) (coulombHamiltonian μ α) = dunklOp μ i := by
  rw [coulombHamiltonian_def, commutatorOp_sub_right, commutatorOp_smul_right,
    commutatorOp_smul_right, commutatorOp_skew (coordOp d i) (dunklLaplacian μ),
    commutatorOp_dunklLaplacian_coordOp, commutatorOp_coordOp_radialInvOp, smul_zero, sub_zero,
    smul_neg, neg_smul, neg_neg, smul_smul, show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul]

/-- Sturm vector commutator with `r⁻¹`: `[B_i, r⁻¹] = -D_i r⁻¹` (`d ≥ 1`). -/
theorem commutatorOp_sturmB_radialInvOp (E : ℝ) (i : Fin d) :
    commutatorOp (sturmB μ E i) (radialInvOp d) = -(dunklOp μ i * radialInvOp d) := by
  set H3 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ
  have h1 : commutatorOp (coordOp d i * dunklLaplacian μ) (radialInvOp d) =
      -(2 : ℂ) • (coordOp d i * radialInvOp d ^ 3 * H3) := by
    dsimp only [H3]
    rw [commutatorOp_mul_left, commutatorOp_coordOp_radialInvOp, zero_mul, add_zero,
      commutatorOp_dunklLaplacian_radialInvOp, mul_smul_comm, ← mul_assoc]
  have hH3 : commutatorOp H3 (radialInvOp d) = -radialInvOp d := by
    dsimp only [H3]
    rw [add_right_comm (dunklEuler μ), commutatorOp_add_left,
      commutatorOp_dunklEuler_add_reflSum_radialInvOp, commutatorOp_smul_left,
      commutatorOp_one_left, smul_zero, add_zero]
  have h2 : commutatorOp (dunklOp μ i * H3) (radialInvOp d) =
      -(dunklOp μ i * radialInvOp d) - coordOp d i * radialInvOp d ^ 3 * H3 := by
    rw [commutatorOp_mul_left, hH3, commutatorOp_dunklOp_radialInvOp, mul_neg, neg_mul]; abel
  have hlin : (2 : ℂ)⁻¹ • ((2 : ℂ) • (coordOp d i * radialInvOp d ^ 3 * H3) +
      (2 : ℂ) • (-(dunklOp μ i * radialInvOp d) - coordOp d i * radialInvOp d ^ 3 * H3)) =
      -(dunklOp μ i * radialInvOp d) := by
    rw [← smul_add, smul_smul, show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul]
    abel
  rw [sturmB_eq_left_dunklOp, commutatorOp_smul_left, commutatorOp_add_left,
    commutatorOp_add_left, commutatorOp_neg_left, commutatorOp_smul_left, commutatorOp_smul_left,
    commutatorOp_coordOp_radialInvOp, smul_zero, add_zero, h1, h2, neg_smul, neg_neg]
  exact hlin

/-- Key radial-cancellation identity `[B_i, r⁻¹] r = -D_i` (`\label{eq:B-H-bis}`, `d ≥ 1`). -/
theorem commutatorOp_sturmB_radialInvOp_mul_radialOp (E : ℝ) (i : Fin d) :
    commutatorOp (sturmB μ E i) (radialInvOp d) * radialOp d = -dunklOp μ i := by
  rw [commutatorOp_sturmB_radialInvOp, neg_mul, mul_assoc, radialInvOp_mul_radialOp, mul_one]

/-- Intermediate radial-factorization identities `[B_i, H] = [B_i, r⁻¹] (K - α · 1)` and
`[B_i, H] = ([B_i, r⁻¹] r) (H - E · 1)` (lines 456–457 of `arXiv:2410.07862v2`, `d ≥ 1`). -/
theorem commutatorOp_sturmB_coulombHamiltonian_eq_radialInvOp (α E : ℝ) (i : Fin d) :
    commutatorOp (sturmB μ E i) (coulombHamiltonian μ α) =
        commutatorOp (sturmB μ E i) (radialInvOp d) * (sturmOperator μ E - (α : ℂ) • 1) ∧
      commutatorOp (sturmB μ E i) (coulombHamiltonian μ α) =
        (commutatorOp (sturmB μ E i) (radialInvOp d) * radialOp d) *
          (coulombHamiltonian μ α - (E : ℂ) • 1) := by
  have hK : commutatorOp (sturmB μ E i) (sturmOperator μ E - (α : ℂ) • 1) = 0 := by
    rw [commutatorOp_sub_right, commutatorOp_sturmB_sturmOperator, commutatorOp_smul_right,
      commutatorOp_one_right, smul_zero, sub_zero]
  have h1 : commutatorOp (sturmB μ E i) (coulombHamiltonian μ α) =
      commutatorOp (sturmB μ E i) (radialInvOp d) * (sturmOperator μ E - (α : ℂ) • 1) := by
    nth_rw 1 [coulombHamiltonian_eq_from_sturmOperator μ α E]
    rw [commutatorOp_add_right, commutatorOp_smul_right, commutatorOp_one_right, smul_zero,
      add_zero, commutatorOp_mul_right, hK, mul_zero, add_zero]
  refine ⟨h1, ?_⟩
  rw [h1, sturmOperator_sub_eq_radialOp_mul μ α E, mul_assoc]

/-- Commutator identity `[B_i, H] = -D_i (H - E · 1)` (`d ≥ 1`). -/
theorem commutatorOp_sturmB_coulombHamiltonian_eq (α E : ℝ) (i : Fin d) :
    commutatorOp (sturmB μ E i) (coulombHamiltonian μ α) =
      -(dunklOp μ i * (coulombHamiltonian μ α - (E : ℂ) • 1)) := by
  rw [(commutatorOp_sturmB_coulombHamiltonian_eq_radialInvOp μ α E i).2,
    commutatorOp_sturmB_radialInvOp_mul_radialOp, neg_mul]

/-- Cancellation identity `[B_i, H] + [X_i, H] (H - E · 1) = 0` (`\label{eq:B-H}`, `d ≥ 1`). -/
theorem commutatorOp_sturmB_add_commutatorOp_coordOp_coulombHamiltonian (α E : ℝ) (i : Fin d) :
    commutatorOp (sturmB μ E i) (coulombHamiltonian μ α) +
      commutatorOp (coordOp d i) (coulombHamiltonian μ α) *
        (coulombHamiltonian μ α - (E : ℂ) • 1) = 0 := by
  rw [commutatorOp_sturmB_coulombHamiltonian_eq, commutatorOp_coordOp_coulombHamiltonian,
    neg_add_cancel]

/-- The deformed LRL vector `Ã_i` commutes with `coulombHamiltonian μ α`:
`[Ã_i, H] = 0` (`d ≥ 1`). -/
@[simp] theorem commutatorOp_lrlVector_coulombHamiltonian (α : ℝ) (i : Fin d) :
    commutatorOp (lrlVector μ α i) (coulombHamiltonian μ α) = 0 := by
  rw [← lrlVector_eq_sturmB_add μ α 0 i, commutatorOp_add_left, commutatorOp_mul_left,
    commutatorOp_sub_left, commutatorOp_self, commutatorOp_smul_left, commutatorOp_one_left,
    smul_zero, sub_zero, mul_zero, zero_add,
    commutatorOp_sturmB_add_commutatorOp_coordOp_coulombHamiltonian]

/-- Schrödinger eigenspace invariance under the deformed LRL vector `Ã_i`: if `H Ψ = E Ψ`, then
`H (Ã_i Ψ) = E (Ã_i Ψ)` (`d ≥ 1`). -/
theorem coulombHamiltonian_lrlVector_of_apply_eq (α E : ℝ) (i : Fin d)
    {Ψ : SmoothMap (regularLocusOpens d) ℂ} (hΨ : coulombHamiltonian μ α Ψ = (E : ℂ) • Ψ) :
    coulombHamiltonian μ α (lrlVector μ α i Ψ) = (E : ℂ) • lrlVector μ α i Ψ :=
  apply_eq_of_commutatorOp_eq_zero (commutatorOp_lrlVector_coulombHamiltonian μ α i) hΨ

end SchrodingerIntegralsOfMotion

/-! ### Invariance Algebra Commutation and Reflection Parity Relations -/

section LRLCommutationAndParity

/-- Reflection-deformed angular-coordinate commutator
`[J_{ij}, X_k] = i (δ_{i,k} X_j - δ_{j,k} X_i) (1 + 2 μ_k R_k)`. -/
theorem commutatorOp_dunklAngular_coordOp {d : ℕ} (μ : Fin d → ℝ) (i j k : Fin d) :
    commutatorOp (dunklAngular μ i j) (coordOp d k) =
      Complex.I • ((if i = k then coordOp d j else 0) - (if j = k then coordOp d i else 0)) *
        (1 + (2 * (μ k : ℂ)) • reflOp d k) := by
  have h1 : ∀ a b : Fin d, commutatorOp (coordOp d a * dunklOp μ b) (coordOp d k) =
      if b = k then coordOp d a * (1 + (2 * (μ k : ℂ)) • reflOp d k) else 0 := fun a b ↦ by
    rw [commutatorOp_mul_left, commutatorOp_coordOp_coordOp, zero_mul, add_zero,
      commutatorOp_dunklOp_coordOp]
    split_ifs with hbk
    · subst hbk; rfl
    · rw [mul_zero]
  have h2 : (-Complex.I) • (if j = k then coordOp d i * (1 + (2 * (μ k : ℂ)) • reflOp d k)
        else 0) -
      (-Complex.I) • (if i = k then coordOp d j * (1 + (2 * (μ k : ℂ)) • reflOp d k) else 0) =
      Complex.I • ((if i = k then coordOp d j else 0) - (if j = k then coordOp d i else 0)) *
        (1 + (2 * (μ k : ℂ)) • reflOp d k) := by
    by_cases hik : i = k <;> by_cases hjk : j = k <;>
      simp [hik, hjk, Algebra.smul_mul_assoc, neg_smul, sub_eq_add_neg, add_comm]
  rw [dunklAngular_def, commutatorOp_smul_left, commutatorOp_sub_left, h1 i j, h1 j i, smul_sub,
    h2]

/-- Reflection-deformed angular-LRL commutator:
`[J_{ij}, Ã_k] = i (δ_{i,k} Ã_j - δ_{j,k} Ã_i) (1 + 2 μ_k R_k)` (`d ≥ 1`). -/
theorem commutatorOp_dunklAngular_lrlVector {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α : ℝ)
    (i j k : Fin d) :
    commutatorOp (dunklAngular μ i j) (lrlVector μ α k) =
      Complex.I • ((if i = k then lrlVector μ α j else 0) -
        (if j = k then lrlVector μ α i else 0)) * (1 + (2 * (μ k : ℂ)) • reflOp d k) := by
  set H : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) := coulombHamiltonian μ α
  set G : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    1 + (2 * (μ k : ℂ)) • reflOp d k
  have hGH : G * H = H * G := by
    have hr := (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_reflOp_coulombHamiltonian μ α k)
    dsimp only [G, H]
    rw [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc, mul_smul_comm, hr]
  have hite : ∀ (P : Prop) [Decidable P] (X Y : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)),
      (if P then X else 0) * G * H + (if P then Y else 0) * G =
        (if P then X * H + Y else 0) * G := fun P _ X Y ↦ by
    split_ifs
    · rw [mul_assoc X G H, hGH, ← mul_assoc X H G, add_mul]
    · simp
  have hXY : ∀ a : Fin d, coordOp d a * coulombHamiltonian μ α + sturmB μ 0 a =
      lrlVector μ α a := fun a ↦ by
    rw [add_comm, ← lrlVector_eq_sturmB_add μ α 0 a, Complex.ofReal_zero, zero_smul, sub_zero]
  rw [← lrlVector_eq_sturmB_add μ α 0 k, Complex.ofReal_zero, zero_smul, sub_zero,
    commutatorOp_add_right, commutatorOp_mul_right, commutatorOp_dunklAngular_coulombHamiltonian,
    mul_zero, add_zero, commutatorOp_dunklAngular_sturmB, commutatorOp_dunklAngular_coordOp]
  dsimp only [H, G]
  rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
    sub_mul, sub_mul, sub_mul, ← smul_add,
    add_comm ((if i = k then sturmB μ 0 j else 0) * G - (if j = k then sturmB μ 0 i else 0) * G),
    sub_add_sub_comm, hite (i = k), hite (j = k), hXY j, hXY i, ← sub_mul,
    ← Algebra.smul_mul_assoc]

/-- Auxiliary commutator `[B_i, X_j] = i δ_{i,j} T_μ (1 + 2 μ_i R_i) - i J_{ij}`
(lines 542–545 of `arXiv:2410.07862v2`). -/
theorem commutatorOp_sturmB_coordOp {d : ℕ} (μ : Fin d → ℝ) (E : ℝ) (i j : Fin d) :
    commutatorOp (sturmB μ E i) (coordOp d j) =
      (if i = j then Complex.I • (radialDilation μ * (1 + (2 * (μ i : ℂ)) • reflOp d i)) else 0) -
        Complex.I • dunklAngular μ i j := by
  have hcross : ((1 - 2 * E : ℝ) : ℂ) • commutatorOp (dynA μ i) (dynM μ j) -
      ((1 + 2 * E : ℝ) : ℂ) • commutatorOp (dynM μ i) (dynA μ j) =
      (2 : ℂ) • (if i = j then
        Complex.I • (radialDilation μ * (1 + (2 * (μ i : ℂ)) • reflOp d i)) else 0) := by
    rw [commutatorOp_dynA_dynM, commutatorOp_skew (dynM μ i) (dynA μ j), commutatorOp_dynA_dynM,
      smul_neg, sub_neg_eq_add]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← add_smul]
      congr 1; push_cast; ring
    · simp [hij, Ne.symm hij]
  have hdiag : -(((1 - 2 * E : ℝ) : ℂ) • commutatorOp (dynA μ i) (dynA μ j)) +
      ((1 + 2 * E : ℝ) : ℂ) • commutatorOp (dynM μ i) (dynM μ j) =
      -((2 : ℂ) • (Complex.I • dunklAngular μ i j)) := by
    rw [commutatorOp_dynA_dynA, commutatorOp_dynM_dynM, neg_smul Complex.I, smul_neg, ← neg_smul,
      ← neg_smul, ← add_smul,
      show -((1 - 2 * E : ℝ) : ℂ) + -((1 + 2 * E : ℝ) : ℂ) = -2 by push_cast; ring, neg_smul]
  have hrearr : ∀ P Q R S : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ),
      (P - Q) + (R - S) = (P - S) + (-Q + R) := fun P Q R S ↦ by abel
  rw [sturmB_def, ← dynM_sub_dynA μ j, commutatorOp_smul_left, commutatorOp_add_left,
    commutatorOp_smul_left, commutatorOp_smul_left, commutatorOp_sub_right, commutatorOp_sub_right,
    smul_sub, smul_sub, hrearr, hcross, hdiag, smul_add, smul_neg, smul_smul, smul_smul,
    show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul, one_smul, sub_eq_add_neg]

/-- Auxiliary shifted-Hamiltonian coordinate commutator
`[X_i (H - E), X_j (H - E)] = -i J_{ij} (H - E)` (line 531 of `arXiv:2410.07862v2`, `d ≥ 1`). -/
theorem commutatorOp_coordOp_shiftedH_mul {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α E : ℝ)
    (i j : Fin d) :
    commutatorOp (coordOp d i * (coulombHamiltonian μ α - (E : ℂ) • 1))
        (coordOp d j * (coulombHamiltonian μ α - (E : ℂ) • 1)) =
      (-Complex.I) • (dunklAngular μ i j * (coulombHamiltonian μ α - (E : ℂ) • 1)) := by
  set H' : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    coulombHamiltonian μ α - (E : ℂ) • 1
  have hXH : ∀ k, commutatorOp (coordOp d k) H' = dunklOp μ k := fun k ↦ by
    dsimp only [H']
    rw [commutatorOp_sub_right, commutatorOp_coordOp_coulombHamiltonian, commutatorOp_smul_right,
      commutatorOp_one_right, smul_zero, sub_zero]
  rw [commutatorOp_mul_left, commutatorOp_mul_right, commutatorOp_mul_right,
    commutatorOp_coordOp_coordOp, commutatorOp_self, mul_zero, add_zero, zero_mul, zero_add,
    commutatorOp_skew H' (coordOp d j), hXH j, hXH i, neg_mul, mul_neg, ← mul_assoc,
    dunklAngular_def, Algebra.smul_mul_assoc, smul_smul,
    show (-Complex.I) * (-Complex.I) = -1 by simp, neg_one_smul, sub_mul]; abel

/-- Combined Sturm-coordinate cross commutator
`[B_i, X_j (H - E)] + [X_i (H - E), B_j] = -i J_{ij} (H - E)` (line 537, `d ≥ 1`). -/
theorem commutatorOp_sturmB_coordOp_shiftedH_add_swap {d : ℕ} [NeZero d] (μ : Fin d → ℝ)
    (α E : ℝ) (i j : Fin d) :
    commutatorOp (sturmB μ E i) (coordOp d j * (coulombHamiltonian μ α - (E : ℂ) • 1)) +
      commutatorOp (coordOp d i * (coulombHamiltonian μ α - (E : ℂ) • 1)) (sturmB μ E j) =
      (-Complex.I) • (dunklAngular μ i j * (coulombHamiltonian μ α - (E : ℂ) • 1)) := by
  set H' : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    coulombHamiltonian μ α - (E : ℂ) • 1
  have hBH : ∀ k, commutatorOp (sturmB μ E k) H' = -(dunklOp μ k * H') := fun k ↦ by
    dsimp only [H']
    rw [commutatorOp_sub_right, commutatorOp_sturmB_coulombHamiltonian_eq, commutatorOp_smul_right,
      commutatorOp_one_right, smul_zero, sub_zero]
  have hBXdiff : commutatorOp (sturmB μ E i) (coordOp d j) -
      commutatorOp (sturmB μ E j) (coordOp d i) = -(2 * Complex.I) • dunklAngular μ i j := by
    rw [commutatorOp_sturmB_coordOp, commutatorOp_sturmB_coordOp, dunklAngular_swap μ j i,
      smul_neg, sub_neg_eq_add]
    by_cases hij : i = j
    · subst hij; simp [dunklAngular_self]
    · simp only [hij, Ne.symm hij, ↓reduceIte, zero_sub, zero_add]
      rw [sub_eq_add_neg, ← neg_smul, ← add_smul]; congr 1; ring
  have hrearr : commutatorOp (sturmB μ E i) (coordOp d j) * H' +
      -(coordOp d j * dunklOp μ i * H') +
      -(commutatorOp (sturmB μ E j) (coordOp d i) * H' + -(coordOp d i * dunklOp μ j * H')) =
      ((coordOp d i * dunklOp μ j - coordOp d j * dunklOp μ i) +
        (commutatorOp (sturmB μ E i) (coordOp d j) -
          commutatorOp (sturmB μ E j) (coordOp d i))) * H' := by
    simp only [add_mul, sub_mul]; abel
  rw [commutatorOp_skew (coordOp d i * H') (sturmB μ E j), commutatorOp_mul_right,
    commutatorOp_mul_right, hBH i, hBH j, mul_neg, mul_neg, ← mul_assoc (coordOp d j),
    ← mul_assoc (coordOp d i), hrearr, hBXdiff,
    show coordOp d i * dunklOp μ j - coordOp d j * dunklOp μ i =
      Complex.I • dunklAngular μ i j by
    rw [dunklAngular_def, smul_smul, show Complex.I * -Complex.I = 1 by simp, one_smul],
    ← add_smul, show Complex.I + -(2 * Complex.I) = -Complex.I by ring,
    Algebra.smul_mul_assoc]

/-- Deformed LRL commutator `[Ã_i, Ã_j] = -2 i H J_{ij}` (`\label{eq:com-A}`, `d ≥ 1`). -/
theorem commutatorOp_lrlVector_lrlVector {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α : ℝ) (i j : Fin d) :
    commutatorOp (lrlVector μ α i) (lrlVector μ α j) =
      (-(2 * Complex.I)) • (coulombHamiltonian μ α * dunklAngular μ i j) := by
  have hJH : dunklAngular μ i j * coulombHamiltonian μ α =
      coulombHamiltonian μ α * dunklAngular μ i j :=
    (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_dunklAngular_coulombHamiltonian μ α i j)
  rw [← lrlVector_eq_sturmB_add μ α 0 i, ← lrlVector_eq_sturmB_add μ α 0 j,
    commutatorOp_add_left, commutatorOp_add_right, commutatorOp_add_right,
    show ∀ A B C D : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ),
        (A + B) + (C + D) = A + D + (B + C) by
      intro A B C D; abel,
    commutatorOp_sturmB_sturmB, commutatorOp_coordOp_shiftedH_mul,
    commutatorOp_sturmB_coordOp_shiftedH_add_swap]
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, zero_smul, sub_zero, zero_add]
  rw [hJH, ← add_smul]; congr 1; ring

/-- Reflection `R_i` commutes with `Ã_j` for `i ≠ j` (`d ≥ 1`). -/
theorem commutatorOp_reflOp_lrlVector_of_ne {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α : ℝ)
    {i j : Fin d} (h : i ≠ j) : commutatorOp (reflOp d i) (lrlVector μ α j) = 0 := by
  rw [← lrlVector_eq_sturmB_add μ α 0 j, commutatorOp_add_right,
    commutatorOp_reflOp_sturmB_of_ne μ 0 h, commutatorOp_mul_right,
    commutatorOp_reflOp_coordOp_of_ne h, commutatorOp_sub_right,
    commutatorOp_reflOp_coulombHamiltonian, commutatorOp_smul_right, commutatorOp_one_right]
  simp

/-- Reflection `R_i` anticommutes with `Ã_i` (`d ≥ 1`). -/
@[simp] theorem anticommutatorOp_reflOp_lrlVector_self {d : ℕ} [NeZero d] (μ : Fin d → ℝ)
    (α : ℝ) (i : Fin d) : anticommutatorOp (reflOp d i) (lrlVector μ α i) = 0 := by
  have hHc : commutatorOp (reflOp d i) (coulombHamiltonian μ α - ((0 : ℝ) : ℂ) • 1) = 0 := by
    rw [commutatorOp_sub_right, commutatorOp_reflOp_coulombHamiltonian, commutatorOp_smul_right,
      commutatorOp_one_right]; simp
  rw [← lrlVector_eq_sturmB_add μ α 0 i, anticommutatorOp_add_right,
    anticommutatorOp_reflOp_sturmB_self,
    anticommutatorOp_mul_of_anticomm_of_comm (anticommutatorOp_reflOp_coordOp d i) hHc, add_zero]

/-- Reflection `R_i` anticommutes with `Ã_j` when `i = j` (`d ≥ 1`). -/
theorem anticommutatorOp_reflOp_lrlVector_of_eq {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α : ℝ)
    {i j : Fin d} (h : i = j) : anticommutatorOp (reflOp d i) (lrlVector μ α j) = 0 := by
  subst h; exact anticommutatorOp_reflOp_lrlVector_self μ α i

end LRLCommutationAndParity

/-! ### Cyclic Identity -/

section CyclicIdentity

/-- Unconditional coordinate cyclic identity `J_{ij} X_k + J_{jk} X_i + J_{ki} X_j = 0`. -/
theorem cyclic_dunklAngular_mul_coordOp {d : ℕ} (μ : Fin d → ℝ) (i j k : Fin d) :
    dunklAngular μ i j * coordOp d k + dunklAngular μ j k * coordOp d i +
      dunklAngular μ k i * coordOp d j = 0 := by
  have hmul : ∀ a b c : Fin d, a ≠ c → b ≠ c →
      dunklAngular μ a b * coordOp d c =
        (-Complex.I) • ((coordOp d a * coordOp d c) * dunklOp μ b -
          (coordOp d b * coordOp d c) * dunklOp μ a) := fun a b c hac hbc ↦ by
    rw [dunklAngular_def, Algebra.smul_mul_assoc, sub_mul, mul_assoc, mul_assoc,
      dunklOp_mul_coordOp μ b c, dunklOp_mul_coordOp μ a c]
    simp only [hbc, hac, ↓reduceIte, add_zero, ← mul_assoc]
  by_cases hij : i = j
  · subst hij
    rw [dunklAngular_self, zero_mul, zero_add, dunklAngular_swap μ k i, neg_mul, add_neg_cancel]
  · by_cases hjk : j = k
    · subst hjk
      rw [dunklAngular_self, zero_mul, add_zero, dunklAngular_swap μ j i, neg_mul, add_neg_cancel]
    · by_cases hki : k = i
      · subst hki
        rw [dunklAngular_self, zero_mul, add_zero, dunklAngular_swap μ j k, neg_mul, add_neg_cancel]
      · rw [hmul i j k (Ne.symm hki) hjk, hmul j k i (Ne.symm hij) hki,
          hmul k i j (Ne.symm hjk) hij, ← smul_add, ← smul_add, coordOp_comm d k i,
          coordOp_comm d j i, coordOp_comm d k j]
        have h0 : (coordOp d i * coordOp d k) * dunklOp μ j -
            (coordOp d j * coordOp d k) * dunklOp μ i +
            ((coordOp d i * coordOp d j) * dunklOp μ k -
              (coordOp d i * coordOp d k) * dunklOp μ j) +
            ((coordOp d j * coordOp d k) * dunklOp μ i -
              (coordOp d i * coordOp d j) * dunklOp μ k) = 0 := by abel
        rw [h0, smul_zero]

/-- Pauli/Plücker cyclic orthogonality identity `J_{ij} Ã_k + J_{jk} Ã_i + J_{ki} Ã_j = 0`
(`\label{eq:rel-1}`, `d ≥ 1`). -/
theorem cyclic_dunklAngular_mul_lrlVector {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α : ℝ)
    (i j k : Fin d) :
    dunklAngular μ i j * lrlVector μ α k + dunklAngular μ j k * lrlVector μ α i +
      dunklAngular μ k i * lrlVector μ α j = 0 := by
  have hcycB := cyclic_dunklAngular_mul_sturmB μ 0 i j k
  have hcycX := cyclic_dunklAngular_mul_coordOp μ i j k
  simp only [← lrlVector_eq_sturmB_add μ α 0]
  have hrearr : ∀ B₁ B₂ B₃ X₁ X₂ X₃ H : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ),
      (B₁ + X₁ * H) + (B₂ + X₂ * H) + (B₃ + X₃ * H) =
        (B₁ + B₂ + B₃) + (X₁ + X₂ + X₃) * H := fun B₁ B₂ B₃ X₁ X₂ X₃ H ↦ by
    simp only [add_mul]; abel
  rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hrearr, hcycB, hcycX,
    zero_mul, add_zero]

end CyclicIdentity

/-! ### Classical `μ = 0` and Three-Dimensional `d = 3, μ = 0` Pauli Cross-Product Form -/

section ClassicalSpecializations

/-- Classical `μ = 0` specialization of `lrlVector`, recovering the standard `d`-dimensional
LRL vector `-X_i ∑ j, ∂_j² + ∂_i (E_0 + (d - 3) / 2) - α X_i r⁻¹` (`d ≥ 1`). -/
theorem lrlVector_zero_param {d : ℕ} [NeZero d] (α : ℝ) (i : Fin d) :
    lrlVector (0 : Fin d → ℝ) α i =
      -(coordOp d i * ∑ j : Fin d, partialOp d j ^ 2) +
        partialOp d i * (classicalEuler d + (((d : ℂ) - 3) / 2) • 1) -
        (α : ℂ) • (coordOp d i * radialInvOp d) := by
  simp [lrlVector_def]

/-- Three-dimensional classical `d = 3, μ = 0` specialization of `lrlVector` in derivative form:
`Ã_i = -X_i ∑ j, ∂_j² + ∂_i ∑ j, X_j ∂_j - α X_i r⁻¹`. -/
theorem lrlVector_three_zero_param (α : ℝ) (i : Fin 3) :
    lrlVector (0 : Fin 3 → ℝ) α i =
      -(coordOp 3 i * ∑ j : Fin 3, partialOp 3 j ^ 2) +
        partialOp 3 i * ∑ j : Fin 3, coordOp 3 j * partialOp 3 j -
        (α : ℂ) • (coordOp 3 i * radialInvOp 3) := by
  rw [lrlVector_zero_param, classicalEuler_def]
  have h3 : (((3 : ℕ) : ℂ) - 3) / 2 = 0 := by norm_num
  rw [h3, zero_smul, add_zero]

/-- Three-dimensional classical `d = 3, μ = 0` LRL vector in momentum operator form
(`p_j = -i ∂_j`): `Ã_i = X_i ∑ j, p_j² - p_i ∑ j, X_j p_j - α X_i r⁻¹`
(line 506 of `arXiv:2410.07862v2`). -/
theorem lrlVector_three_zero_param_momentum (α : ℝ) (i : Fin 3) :
    let p : Fin 3 → Module.End ℂ (SmoothMap (regularLocusOpens 3) ℂ) :=
      fun k ↦ (-Complex.I) • partialOp 3 k
    lrlVector (0 : Fin 3 → ℝ) α i =
      coordOp 3 i * (∑ j : Fin 3, p j ^ 2) -
        p i * (∑ j : Fin 3, coordOp 3 j * p j) -
        (α : ℂ) • (coordOp 3 i * radialInvOp 3) := by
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
  rw [lrlVector_three_zero_param, hpe]
  simp only [hp2, Finset.sum_neg_distrib, mul_neg, sub_neg_eq_add]

private theorem pauli_anticomm_pair (i j : Fin 3) (hij : i ≠ j) :
    ((-Complex.I) • partialOp 3 j) * dunklAngular (0 : Fin 3 → ℝ) i j +
      dunklAngular (0 : Fin 3 → ℝ) i j * ((-Complex.I) • partialOp 3 j) =
      -(2 : ℂ) • (coordOp 3 i * partialOp 3 j ^ 2) +
        (2 : ℂ) • (coordOp 3 j * partialOp 3 j * partialOp 3 i) + partialOp 3 i := by
  have h1 : ((-Complex.I) • partialOp 3 j) * dunklAngular (0 : Fin 3 → ℝ) i j =
      -(coordOp 3 i * partialOp 3 j ^ 2) + coordOp 3 j * partialOp 3 j * partialOp 3 i +
        partialOp 3 i := by
    have hpx : partialOp 3 j * coordOp 3 i = coordOp 3 i * partialOp 3 j := by
      rw [mul_eq_swap_add_commutatorOp, commutatorOp_partialOp_coordOp]
      simp [hij.symm]
    have hpx_self : partialOp 3 j * coordOp 3 j = coordOp 3 j * partialOp 3 j + 1 := by
      rw [mul_eq_swap_add_commutatorOp, commutatorOp_partialOp_coordOp]
      simp
    rw [dunklAngular_def, dunklOp_zero_param, dunklOp_zero_param, Algebra.smul_mul_assoc,
      mul_smul_comm, smul_smul, show (-Complex.I) * (-Complex.I) = -1 by simp, neg_one_smul,
      mul_sub, ← mul_assoc, hpx, mul_assoc (coordOp 3 i), ← sq, ← mul_assoc, hpx_self, add_mul,
      one_mul, neg_sub]
    abel
  have h2 : dunklAngular (0 : Fin 3 → ℝ) i j * ((-Complex.I) • partialOp 3 j) =
      -(coordOp 3 i * partialOp 3 j ^ 2) + coordOp 3 j * partialOp 3 j * partialOp 3 i := by
    rw [dunklAngular_def, dunklOp_zero_param, dunklOp_zero_param, Algebra.smul_mul_assoc,
      mul_smul_comm, smul_smul, show (-Complex.I) * (-Complex.I) = -1 by simp, neg_one_smul,
      sub_mul, mul_assoc (coordOp 3 i), ← sq, mul_assoc (coordOp 3 j), partialOp_comm 3 i j,
      ← mul_assoc (coordOp 3 j), neg_sub]
    abel
  rw [h1, h2, neg_smul, two_smul ℂ, two_smul ℂ]; abel

/-- Three-dimensional Pauli cross-product form of the classical LRL vector
`Ã_i = (1 / 2) [(p × J)_i - (J × p)_i] - α X_i r⁻¹` with `p_k = -i ∂_k` and
`J_k = (x × p)_k = J_{k+1, k+2}` (line 506 of `arXiv:2410.07862v2`). -/
theorem lrlVector_three_zero_param_cross (α : ℝ) (i : Fin 3) :
    let p : Fin 3 → Module.End ℂ (SmoothMap (regularLocusOpens 3) ℂ) :=
      fun k ↦ (-Complex.I) • partialOp 3 k
    let J : Fin 3 → Module.End ℂ (SmoothMap (regularLocusOpens 3) ℂ) :=
      fun k ↦ dunklAngular (0 : Fin 3 → ℝ) (k + 1) (k + 2)
    lrlVector (0 : Fin 3 → ℝ) α i =
      ((2 : ℂ)⁻¹) • ((p (i + 1) * J (i + 2) - p (i + 2) * J (i + 1)) -
        (J (i + 1) * p (i + 2) - J (i + 2) * p (i + 1))) -
      (α : ℂ) • (coordOp 3 i * radialInvOp 3) := by
  intro p J
  have hne1 : i ≠ i + 1 := by fin_cases i <;> decide
  have hne2 : i ≠ i + 2 := by fin_cases i <;> decide
  have hc1 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
  have hc2 : i + 1 + 2 = i := by fin_cases i <;> decide
  have hc3 : i + 2 + 1 = i := by fin_cases i <;> decide
  have hc4 : i + 2 + 2 = i + 1 := by fin_cases i <;> decide
  have hsum3 : ∀ f : Fin 3 → Module.End ℂ (SmoothMap (regularLocusOpens 3) ℂ),
      ∑ j : Fin 3, f j = f i + f (i + 1) + f (i + 2) := fun f ↦ by
    fin_cases i <;> simp [Fin.sum_univ_three] <;> abel
  have hJ1 : J (i + 1) = -dunklAngular (0 : Fin 3 → ℝ) i (i + 2) := by
    dsimp only [J]; rw [hc1, hc2, dunklAngular_swap]
  have hJ2 : J (i + 2) = dunklAngular (0 : Fin 3 → ℝ) i (i + 1) := by
    dsimp only [J]; rw [hc3, hc4]
  have hrearr : (p (i + 1) * J (i + 2) - p (i + 2) * J (i + 1)) -
      (J (i + 1) * p (i + 2) - J (i + 2) * p (i + 1)) =
      (p (i + 1) * dunklAngular (0 : Fin 3 → ℝ) i (i + 1) +
        dunklAngular (0 : Fin 3 → ℝ) i (i + 1) * p (i + 1)) +
      (p (i + 2) * dunklAngular (0 : Fin 3 → ℝ) i (i + 2) +
        dunklAngular (0 : Fin 3 → ℝ) i (i + 2) * p (i + 2)) := by
    rw [hJ1, hJ2, mul_neg, neg_mul]; abel
  have hself : coordOp 3 i * partialOp 3 i * partialOp 3 i + partialOp 3 i =
      partialOp 3 i * (coordOp 3 i * partialOp 3 i) := by
    have hpx : partialOp 3 i * coordOp 3 i = coordOp 3 i * partialOp 3 i + 1 := by
      rw [mul_eq_swap_add_commutatorOp, commutatorOp_partialOp_coordOp]
      simp
    rw [← mul_assoc, hpx, add_mul, one_mul]
  have hcomm_e : ∀ j : Fin 3, i ≠ j →
      coordOp 3 j * partialOp 3 j * partialOp 3 i =
        partialOp 3 i * (coordOp 3 j * partialOp 3 j) := fun j hij ↦ by
    have hpx : partialOp 3 i * coordOp 3 j = coordOp 3 j * partialOp 3 i := by
      rw [mul_eq_swap_add_commutatorOp, commutatorOp_partialOp_coordOp]
      simp [hij]
    rw [mul_assoc (coordOp 3 j), partialOp_comm 3 j i, ← mul_assoc, ← hpx, mul_assoc]
  rw [hrearr]
  dsimp only [p]
  rw [pauli_anticomm_pair i (i + 1) hne1, pauli_anticomm_pair i (i + 2) hne2]
  have hlin : (-(2 : ℂ) • (coordOp 3 i * partialOp 3 (i + 1) ^ 2) +
        (2 : ℂ) • (coordOp 3 (i + 1) * partialOp 3 (i + 1) * partialOp 3 i) + partialOp 3 i) +
      (-(2 : ℂ) • (coordOp 3 i * partialOp 3 (i + 2) ^ 2) +
        (2 : ℂ) • (coordOp 3 (i + 2) * partialOp 3 (i + 2) * partialOp 3 i) + partialOp 3 i) =
      (2 : ℂ) • (-(coordOp 3 i * ∑ j : Fin 3, partialOp 3 j ^ 2) +
        partialOp 3 i * ∑ j : Fin 3, coordOp 3 j * partialOp 3 j) := by
    have hdiag0 : coordOp 3 i * partialOp 3 i ^ 2 =
        coordOp 3 i * partialOp 3 i * partialOp 3 i := by rw [sq, mul_assoc]
    rw [hsum3 (fun j ↦ partialOp 3 j ^ 2), hsum3 (fun j ↦ coordOp 3 j * partialOp 3 j),
      mul_add (coordOp 3 i), mul_add (coordOp 3 i), mul_add (partialOp 3 i),
      mul_add (partialOp 3 i), hdiag0, ← hself, ← hcomm_e (i + 1) hne1, ← hcomm_e (i + 2) hne2,
      neg_smul, neg_smul, two_smul ℂ, two_smul ℂ, two_smul ℂ, two_smul ℂ, two_smul ℂ]
    abel
  rw [hlin, smul_smul, show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul, lrlVector_three_zero_param]

/-- Classical `μ = 0` specialization of the LRL commutator `[Ã_i, Ã_j] = -2 i H_0 J_{ij}`
(`d ≥ 1`). -/
theorem commutatorOp_lrlVector_lrlVector_zero_param {d : ℕ} [NeZero d] (α : ℝ) (i j : Fin d) :
    commutatorOp (lrlVector (0 : Fin d → ℝ) α i) (lrlVector (0 : Fin d → ℝ) α j) =
      (-(2 * Complex.I)) • (coulombHamiltonian (0 : Fin d → ℝ) α *
        dunklAngular (0 : Fin d → ℝ) i j) :=
  commutatorOp_lrlVector_lrlVector (0 : Fin d → ℝ) α i j

end ClassicalSpecializations

end Papers.arxiv_2410_07862

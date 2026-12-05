module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Feng Kung, Kao-Yueh Kuo, Ching-Yi
   Lai, "Efficient Approximate Degenerate Ordered Statistics Decoding for Quantum Codes via
   Reliable Subset Reduction", arXiv:2412.21118 (v4), https://arxiv.org/abs/2412.21118v4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumCode.Stabilizer
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent Depolarizing Channel, Logical Errors, and δ-Approximate Degenerate Decoding

This module formalizes the quantum stabilizer error channel, logical error classification,
`δ`-approximate degenerate decoding (`δ`-ADD), generator-sum weight enumerator approximation,
and half-distance error-correction threshold of Kung, Kuo, and Lai (`arXiv:2412.21118v4`) on
canonical `QuantumCode.StabilizerCode` carriers under standard Lean axioms.

## Main declarations

- `depolarizingProb`, `depolarizingProb_eq_prod`, `sum_depolarizingProb_eq_one`,
  `depolarizingProb_lt_iff_symplecticWeight_lt`, `depolarizingProb_le_iff_symplecticWeight_le`,
  `depolarizingProb_three_quarters`: independent per-qubit depolarizing error distribution,
  normalization, strict antitonicity in Pauli weight for `0 < ε < 3 / 4`, and uniform-threshold
  sharpness at `ε = 3 / 4`.
- `IsValidEstimate`, `IsLogicalError`, `isLogicalError_of_not_isValidEstimate`,
  `isValidEstimate_of_not_isLogicalError`, `isLogicalError_iff_not_isValidEstimate_or`,
  `isLogicalError_iff_not_mem_stabilizerSpace`, `isLogicalError_congr_degenerate`,
  `not_isLogicalError_of_isDegenerate`: syndrome-valid estimates, logical error predicate,
  residual-coset characterization, and degeneracy invariance.
- `IsMinWeightOptimal`, `stabilizerBall`, `deltaADDScore`, `IsDeltaADDOptimal`,
  `isDeltaADDOptimal_zero_iff_isMinWeightOptimal`, `deltaADDScore_full_eq_coset_sum`,
  `deltaADDScore_full_eq_of_isDegenerate`, `exists_isDeltaADDOptimal`: `δ`-ADD objective,
  equivalence of `0`-ADD with minimum Pauli-weight decoding for `0 < ε < 3 / 4`, full-coset
  coincidence for `δ ≥ |ι|`, and existence on finite candidate sets.
- `generatorADDScore`, `cosetGeneratorWeightEnum`, `generatorADDScore_depolarizing_eq`,
  `generatorADDScore_le_deltaADDScore`, `generatorADDScore_eq_deltaADDScore`: generator-sum
  approximation, coset generator weight enumerator factorization, and comparison with
  `deltaADDScore`.
- `isMinWeightOptimal_isDegenerate_of_symplecticWeight_le_half`,
  `not_isLogicalError_of_isMinWeightOptimal_half`,
  `isDeltaADDOptimal_zero_corrects_half_minDist`,
  `exists_uncorrectable_of_symplecticWeight_succ_half_minDist`: guaranteed correction up to weight
  `(Q.minDist - 1) / 2` and sharpness at weight `(Q.minDist - 1) / 2 + 1`.

## Source correspondence

Source: `arXiv:2412.21118v4` (`BPOSD_TIT_v4.4.tex`):

-  (L395–437): independent depolarizing channel of rate `ε` (L410) and syndrome
  decoding and logical error setup (L430–437).
- Definition 1 (`δ`-ADD, L442–448): `stabilizerBall`, `deltaADDScore`, `IsDeltaADDOptimal`,
  `0`-ADD reduction to `IsMinWeightOptimal`, and `n`-ADD coincidence with degenerate maximum
  likelihood decoding.
-  (L495–505) and logical error classification (L517–524):
  `IsValidEstimate` and `IsLogicalError`.
-  and coset weight enumerator `W(x)` (L1202–1208): `generatorADDScore` and
  `cosetGeneratorWeightEnum`.
-  (L1347): correctable error weight `t = ⌊(d - 1) / 2⌋` and uncorrectable
  errors at weight `t + 1`.

## Implementation notes

Two modeling refinements relative to `BPOSD_TIT_v4.4.tex`
L1202–1208 are documented in `Papers/arxiv_2412_21118/README.md`
(`## Formalization Notes`):

1. For rotated surface codes, stabilizer generators have Pauli weight `2` or `4`, so products
   of two generators produce non-generator stabilizers of Pauli weight `4` (rather than the
   next stabilizer weight being `6`); consequently `generatorADDScore` is bounded above by
   `deltaADDScore Q 4` in general (`generatorADDScore_le_deltaADDScore`) and equals
   `deltaADDScore Q δ` under the explicit generator-coverage hypothesis of
   `generatorADDScore_eq_deltaADDScore`.
2. Under the independent depolarizing channel of rate `ε` (per-Pauli rate `ε / 3`), the
   generator-sum objective factors via `cosetGeneratorWeightEnum` evaluated at
   `ε / (3 * (1 - ε))` (`generatorADDScore_depolarizing_eq`) rather than `ε / (1 - ε)`.
-/

public section

namespace Papers.arxiv_2412_21118

open Matrix

/-! ### Private `ZMod 2` Utilities -/

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private theorem zmod2_vec_add_self {α : Type*} (u : α → ZMod 2) : u + u = 0 := by
  ext i
  exact zmod2_add_self (u i)

private theorem zmod2_vec_add_eq_zero_iff {α : Type*} (u v : α → ZMod 2) :
    u + v = 0 ↔ v = u := by
  constructor
  · intro h
    calc
      v = 0 + v := (zero_add v).symm
      _ = u + u + v := by rw [zmod2_vec_add_self]
      _ = u + (u + v) := add_assoc u u v
      _ = u + 0 := by rw [h]
      _ = u := add_zero u
  · rintro rfl
    exact zmod2_vec_add_self v

private theorem zmod2_vec_add_cancel_right {α : Type*} (u v : α → ZMod 2) :
    u + v + v = u := by
  rw [add_assoc, zmod2_vec_add_self, add_zero]

/-! ### Section 1: Independent Depolarizing Error Channel -/

section DepolarizingChannel

variable {ι : Type*} [Fintype ι]

/-- Probability of a binary Pauli error vector `e` under an independent depolarizing channel
with per-qubit error rate `ε`: each of the `symplecticWeight e` non-identity qubits incurs `X`, `Y`,
or `Z` with probability `ε / 3`, and each remaining qubit incurs `I` with probability `1 - ε`. -/
noncomputable def depolarizingProb (ε : ℝ) (e : ι ⊕ ι → ZMod 2) : ℝ :=
  (1 - ε) ^ (Fintype.card ι - QuantumCode.symplecticWeight e) *
    (ε / 3) ^ QuantumCode.symplecticWeight e

/-- Definitional formula for `depolarizingProb`. -/
theorem depolarizingProb_def (ε : ℝ) (e : ι ⊕ ι → ZMod 2) :
    depolarizingProb ε e =
      (1 - ε) ^ (Fintype.card ι - QuantumCode.symplecticWeight e) *
        (ε / 3) ^ QuantumCode.symplecticWeight e := by
  rfl

/-- The identity Pauli error `0` has depolarizing probability `(1 - ε) ^ |ι|`. -/
@[simp]
theorem depolarizingProb_zero (ε : ℝ) :
    depolarizingProb ε (0 : ι ⊕ ι → ZMod 2) = (1 - ε) ^ Fintype.card ι := by
  simp [depolarizingProb_def, QuantumCode.symplecticWeight_zero]

/-- Coordinate-wise product factorization of `depolarizingProb` over independent qubits. -/
theorem depolarizingProb_eq_prod (ε : ℝ) (e : ι ⊕ ι → ZMod 2) :
    depolarizingProb ε e =
      ∏ i : ι, if e (Sum.inl i) = 0 ∧ e (Sum.inr i) = 0 then 1 - ε else ε / 3 := by
  classical
  let S : Finset ι := Finset.univ.filter fun i : ι ↦ e (Sum.inl i) ≠ 0 ∨ e (Sum.inr i) ≠ 0
  have hcard : QuantumCode.symplecticWeight e = S.card := QuantumCode.symplecticWeight_def e
  have hcompl : (Finset.univ.filter fun i : ι ↦ e (Sum.inl i) = 0 ∧ e (Sum.inr i) = 0) = Sᶜ := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    tauto
  have hnot : (Finset.univ.filter fun i : ι ↦ ¬(e (Sum.inl i) = 0 ∧ e (Sum.inr i) = 0)) = S := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hprod :
      (∏ i : ι, if e (Sum.inl i) = 0 ∧ e (Sum.inr i) = 0 then 1 - ε else ε / 3) =
        (∏ _i ∈ Sᶜ, (1 - ε)) * (∏ _i ∈ S, (ε / 3)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : ι ↦ e (Sum.inl i) = 0 ∧ e (Sum.inr i) = 0)]
    congr 1
    · rw [hcompl]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [← hcompl, Finset.mem_filter] at hi
      exact ite_eq_left_iff.mpr fun h ↦ absurd hi.2 h
    · rw [hnot]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [← hnot, Finset.mem_filter] at hi
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hi.2
  rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_compl, depolarizingProb_def, hcard]

/-- Depolarizing error probabilities are nonnegative for `0 ≤ ε ≤ 1`. -/
theorem depolarizingProb_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (e : ι ⊕ ι → ZMod 2) :
    0 ≤ depolarizingProb ε e := by
  rw [depolarizingProb_def]
  have hsub : 0 ≤ 1 - ε := sub_nonneg.mpr h1
  positivity

/-- Depolarizing error probabilities are strictly positive for `0 < ε < 1`. -/
theorem depolarizingProb_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (e : ι ⊕ ι → ZMod 2) :
    0 < depolarizingProb ε e := by
  rw [depolarizingProb_def]
  have hsub : 0 < 1 - ε := sub_pos.mpr h1
  positivity

/-- Ratio factorization of `depolarizingProb` for `ε ≠ 1`: pulling out `(1 - ε) ^ |ι|` leaves
`(ε / (3 * (1 - ε))) ^ symplecticWeight e`. -/
theorem depolarizingProb_eq_mul_ratio {ε : ℝ} (h1 : ε ≠ 1) (e : ι ⊕ ι → ZMod 2) :
    depolarizingProb ε e =
      (1 - ε) ^ Fintype.card ι * (ε / (3 * (1 - ε))) ^ QuantumCode.symplecticWeight e := by
  rw [depolarizingProb_def]
  have hsub : 1 - ε ≠ 0 := sub_ne_zero.mpr h1.symm
  have hle : QuantumCode.symplecticWeight e ≤ Fintype.card ι :=
    QuantumCode.symplecticWeight_le_card e
  have hsplit : (1 - ε) ^ Fintype.card ι =
      (1 - ε) ^ (Fintype.card ι - QuantumCode.symplecticWeight e) *
        (1 - ε) ^ QuantumCode.symplecticWeight e := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hrat : ε / (3 * (1 - ε)) = (ε / 3) / (1 - ε) := by rw [div_div]
  rw [hsplit, mul_assoc, ← mul_pow, hrat, mul_div_cancel₀ _ hsub]

/-- Below the uniform-noise threshold `ε < 3 / 4`, a binary Pauli error has strictly higher
depolarizing probability if and only if it has strictly smaller Pauli weight. -/
theorem depolarizingProb_lt_iff_symplecticWeight_lt {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 3 / 4) (e₁ e₂ : ι ⊕ ι → ZMod 2) :
    depolarizingProb ε e₂ < depolarizingProb ε e₁ ↔
      QuantumCode.symplecticWeight e₁ < QuantumCode.symplecticWeight e₂ := by
  have hlt1 : ε < 1 := by linarith
  have hne1 : ε ≠ 1 := ne_of_lt hlt1
  have hsub : 0 < 1 - ε := sub_pos.mpr hlt1
  have hbase_pos : 0 < (1 - ε) ^ Fintype.card ι := pow_pos hsub _
  have hr_pos : 0 < ε / (3 * (1 - ε)) := by positivity
  have hr_lt1 : ε / (3 * (1 - ε)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  rw [depolarizingProb_eq_mul_ratio hne1 e₂, depolarizingProb_eq_mul_ratio hne1 e₁,
    mul_lt_mul_iff_right₀ hbase_pos, pow_lt_pow_iff_right_of_lt_one₀ hr_pos hr_lt1]

/-- Below the uniform-noise threshold `ε < 3 / 4`, depolarizing probability reverses the Pauli
weight order. -/
theorem depolarizingProb_le_iff_symplecticWeight_le {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 3 / 4) (e₁ e₂ : ι ⊕ ι → ZMod 2) :
    depolarizingProb ε e₂ ≤ depolarizingProb ε e₁ ↔
      QuantumCode.symplecticWeight e₁ ≤ QuantumCode.symplecticWeight e₂ := by
  rw [← not_lt, depolarizingProb_lt_iff_symplecticWeight_lt h0 h1, not_lt]

/-- At the uniform-noise threshold `ε = 3 / 4`, every binary Pauli error vector has the same
depolarizing probability `(1 / 4) ^ |ι|`, showing that `ε < 3 / 4` is sharp for strict
monotonicity in Pauli weight. -/
theorem depolarizingProb_three_quarters (e : ι ⊕ ι → ZMod 2) :
    depolarizingProb (3 / 4) e = (1 / 4 : ℝ) ^ Fintype.card ι := by
  rw [depolarizingProb_eq_mul_ratio (by linarith)]
  have hsub : (1 : ℝ) - 3 / 4 = 1 / 4 := by ring
  have hrat : (3 / 4 : ℝ) / (3 * (1 - 3 / 4)) = 1 :=
    (div_eq_one_iff_eq (by linarith)).mpr (by ring)
  rw [hrat, hsub, one_pow, mul_one]

/-- The depolarizing probabilities sum to `1` over all binary Pauli error vectors. -/
theorem sum_depolarizingProb_eq_one [DecidableEq ι] (ε : ℝ) :
    ∑ e : ι ⊕ ι → ZMod 2, depolarizingProb ε e = 1 := by
  let f : ZMod 2 × ZMod 2 → ℝ := fun p ↦ if p = (0, 0) then 1 - ε else ε / 3
  let φ : (ι ⊕ ι → ZMod 2) ≃ (ι → ZMod 2 × ZMod 2) :=
    { toFun := fun e i ↦ (e (Sum.inl i), e (Sum.inr i))
      invFun := fun g ↦ Sum.elim (fun i ↦ (g i).1) (fun i ↦ (g i).2)
      left_inv := fun e ↦ by ext x; cases x <;> rfl
      right_inv := fun g ↦ by ext i <;> rfl }
  have hrewrite :
      ∀ e : ι ⊕ ι → ZMod 2, depolarizingProb ε e = ∏ i : ι, f (φ e i) := by
    intro e
    rw [depolarizingProb_eq_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [f, φ, Prod.ext_iff]
  have hsingle : ∑ p : ZMod 2 × ZMod 2, f p = 1 := by
    rw [Fintype.sum_prod_type]
    have hsum2 : ∀ g : ZMod 2 → ℝ, ∑ x : ZMod 2, g x = g 0 + g 1 := fun g ↦ Fin.sum_univ_two g
    simp only [hsum2, f, Prod.mk.injEq, true_and, and_true, one_ne_zero, and_self, ite_true,
      ite_false]
    ring
  calc
    ∑ e : ι ⊕ ι → ZMod 2, depolarizingProb ε e
        = ∑ e : ι ⊕ ι → ZMod 2, ∏ i : ι, f (φ e i) :=
          Finset.sum_congr rfl fun e _ ↦ hrewrite e
    _ = ∑ g : ι → ZMod 2 × ZMod 2, ∏ i : ι, f (g i) :=
          Equiv.sum_comp φ (fun g ↦ ∏ i : ι, f (g i))
    _ = ∏ _i : ι, ∑ p : ZMod 2 × ZMod 2, f p := (Fintype.prod_sum (fun _ p ↦ f p)).symm
    _ = ∏ _i : ι, (1 : ℝ) := Finset.prod_congr rfl fun _ _ ↦ hsingle
    _ = 1 := Finset.prod_const_one

end DepolarizingChannel

/-! ### Section 2: Valid Error Estimates and Logical Errors -/

section ValidAndLogical

variable {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

/-- An error estimate `eHat` is valid for a syndrome `s` if it reproduces `s`. -/
def IsValidEstimate (Q : QuantumCode.StabilizerCode ι ρ)
    (s : ρ → ZMod 2) (eHat : ι ⊕ ι → ZMod 2) : Prop :=
  Q.syndrome eHat = s

/-- Characterization of `IsValidEstimate`. -/
@[simp]
theorem isValidEstimate_iff (Q : QuantumCode.StabilizerCode ι ρ)
    (s : ρ → ZMod 2) (eHat : ι ⊕ ι → ZMod 2) :
    IsValidEstimate Q s eHat ↔ Q.syndrome eHat = s := by
  rfl

/-- An estimate `eHat` matches the syndrome of `e` if and only if `e + eHat` lies in the
normalizer space of `Q`. -/
theorem isValidEstimate_syndrome_iff (Q : QuantumCode.StabilizerCode ι ρ)
    (e eHat : ι ⊕ ι → ZMod 2) :
    IsValidEstimate Q (Q.syndrome e) eHat ↔ e + eHat ∈ Q.normalizerSpace := by
  rw [isValidEstimate_iff, Q.mem_normalizerSpace_iff, Q.syndrome_add, zmod2_vec_add_eq_zero_iff]

/-- Adding a stabilizer preserves syndrome validity of an error estimate. -/
theorem isValidEstimate_add_stabilizer (Q : QuantumCode.StabilizerCode ι ρ)
    (s : ρ → ZMod 2) (eHat : ι ⊕ ι → ZMod 2) {g : ι ⊕ ι → ZMod 2}
    (hg : g ∈ Q.stabilizerSpace) :
    IsValidEstimate Q s (eHat + g) ↔ IsValidEstimate Q s eHat := by
  rw [isValidEstimate_iff, isValidEstimate_iff, Q.syndrome_add_of_mem_stabilizerSpace eHat hg]

/-- Degenerate error estimates have identical syndrome validity. -/
theorem isValidEstimate_congr_degenerate {Q : QuantumCode.StabilizerCode ι ρ}
    (s : ρ → ZMod 2) {e₁ e₂ : ι ⊕ ι → ZMod 2} (hdeg : Q.IsDegenerate e₁ e₂) :
    IsValidEstimate Q s e₁ ↔ IsValidEstimate Q s e₂ := by
  rw [isValidEstimate_iff, isValidEstimate_iff, hdeg.syndrome_eq]

/-- An error estimate `eHat` for a true error `e` causes a logical error relative to a logical
matrix `L` when either `eHat` fails to reproduce the syndrome of `e`
(`Q.syndrome (e + eHat) ≠ 0`) or `e + eHat` has trivial syndrome yet anticommutes with at least
one logical operator row of `L` (`(L * Matrix.J ι (ZMod 2)) *ᵥ (e + eHat) ≠ 0`). -/
def IsLogicalError (Q : QuantumCode.StabilizerCode ι ρ)
    (L : Matrix κ (ι ⊕ ι) (ZMod 2)) (e eHat : ι ⊕ ι → ZMod 2) : Prop :=
  Q.syndrome (e + eHat) ≠ 0 ∨ (L * Matrix.J ι (ZMod 2)) *ᵥ (e + eHat) ≠ 0

/-- Characterization of `IsLogicalError`. -/
theorem isLogicalError_iff (Q : QuantumCode.StabilizerCode ι ρ)
    (L : Matrix κ (ι ⊕ ι) (ZMod 2)) (e eHat : ι ⊕ ι → ZMod 2) :
    IsLogicalError Q L e eHat ↔
      Q.syndrome (e + eHat) ≠ 0 ∨ (L * Matrix.J ι (ZMod 2)) *ᵥ (e + eHat) ≠ 0 := by
  rfl

/-- Any error estimate failing to reproduce the syndrome of `e` causes a logical error. -/
theorem isLogicalError_of_not_isValidEstimate {Q : QuantumCode.StabilizerCode ι ρ}
    (L : Matrix κ (ι ⊕ ι) (ZMod 2)) {e eHat : ι ⊕ ι → ZMod 2}
    (h : ¬ IsValidEstimate Q (Q.syndrome e) eHat) :
    IsLogicalError Q L e eHat := by
  rw [isLogicalError_iff]
  refine Or.inl fun hsyn ↦ h ?_
  rw [isValidEstimate_iff]
  exact (zmod2_vec_add_eq_zero_iff (Q.syndrome e) (Q.syndrome eHat)).mp
    (by rw [← Q.syndrome_add]; exact hsyn)

/-- If no logical error occurs, then `eHat` reproduces the syndrome of `e`. -/
theorem isValidEstimate_of_not_isLogicalError {Q : QuantumCode.StabilizerCode ι ρ}
    {L : Matrix κ (ι ⊕ ι) (ZMod 2)} {e eHat : ι ⊕ ι → ZMod 2}
    (h : ¬ IsLogicalError Q L e eHat) :
    IsValidEstimate Q (Q.syndrome e) eHat :=
  Classical.byContradiction fun hinvalid ↦ h (isLogicalError_of_not_isValidEstimate L hinvalid)

/-- Logical error classification: an error estimate `eHat` causes a logical error if and only if
either it is not a valid syndrome estimate for `e`, or it is valid while `e + eHat` anticommutes
with at least one logical operator row of `L`. -/
theorem isLogicalError_iff_not_isValidEstimate_or (Q : QuantumCode.StabilizerCode ι ρ)
    (L : Matrix κ (ι ⊕ ι) (ZMod 2)) (e eHat : ι ⊕ ι → ZMod 2) :
    IsLogicalError Q L e eHat ↔
      ¬ IsValidEstimate Q (Q.syndrome e) eHat ∨
        (IsValidEstimate Q (Q.syndrome e) eHat ∧
          (L * Matrix.J ι (ZMod 2)) *ᵥ (e + eHat) ≠ 0) := by
  have hsyn : Q.syndrome (e + eHat) = 0 ↔ IsValidEstimate Q (Q.syndrome e) eHat := by
    rw [isValidEstimate_iff, Q.syndrome_add, zmod2_vec_add_eq_zero_iff]
  rw [isLogicalError_iff, ne_eq, hsyn]
  tauto

/-- For a valid logical matrix `L`, a logical error occurs if and only if the residual error
`e + eHat` does not belong to the stabilizer space. -/
theorem isLogicalError_iff_not_mem_stabilizerSpace [Fintype κ]
    {Q : QuantumCode.StabilizerCode ι ρ} {L : Matrix κ (ι ⊕ ι) (ZMod 2)}
    (hL : Q.IsLogicalMatrix L) {e eHat : ι ⊕ ι → ZMod 2} :
    IsLogicalError Q L e eHat ↔ e + eHat ∉ Q.stabilizerSpace := by
  by_cases hsyn : Q.syndrome (e + eHat) = 0
  · have hnorm : e + eHat ∈ Q.normalizerSpace := Q.mem_normalizerSpace_iff.mpr hsyn
    rw [isLogicalError_iff, or_iff_right (not_ne_iff.mpr hsyn), not_iff_not]
    exact (hL.mem_stabilizerSpace_iff hnorm).symm
  · constructor
    · intro _ hmem
      exact hsyn (Q.syndrome_eq_zero_of_mem_stabilizerSpace hmem)
    · intro _
      rw [isLogicalError_iff]
      exact Or.inl hsyn

/-- Degenerate error estimates always yield identical logical error outcomes. -/
theorem isLogicalError_congr_degenerate [Fintype κ]
    {Q : QuantumCode.StabilizerCode ι ρ} {L : Matrix κ (ι ⊕ ι) (ZMod 2)}
    (hL : Q.IsLogicalMatrix L) (e : ι ⊕ ι → ZMod 2) {e₁ e₂ : ι ⊕ ι → ZMod 2}
    (hdeg : Q.IsDegenerate e₁ e₂) :
    IsLogicalError Q L e e₁ ↔ IsLogicalError Q L e e₂ := by
  have hsyn : Q.syndrome (e + e₁) = Q.syndrome (e + e₂) := by
    rw [Q.syndrome_add, Q.syndrome_add, hdeg.syndrome_eq]
  have hlog :
      (L * Matrix.J ι (ZMod 2)) *ᵥ (e + e₁) = (L * Matrix.J ι (ZMod 2)) *ᵥ (e + e₂) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hdeg.logicalSyndrome_eq hL]
  rw [isLogicalError_iff, isLogicalError_iff, hsyn, hlog]

/-- If an error estimate `eHat` is degenerate to the true error `e`, no logical error occurs. -/
theorem not_isLogicalError_of_isDegenerate [Fintype κ]
    {Q : QuantumCode.StabilizerCode ι ρ} {L : Matrix κ (ι ⊕ ι) (ZMod 2)}
    (hL : Q.IsLogicalMatrix L) {e eHat : ι ⊕ ι → ZMod 2} (hdeg : Q.IsDegenerate e eHat) :
    ¬ IsLogicalError Q L e eHat := by
  rw [isLogicalError_iff_not_mem_stabilizerSpace hL, not_not]
  exact (Q.isDegenerate_def e eHat).mp hdeg

end ValidAndLogical

/-! ### Section 3: δ-Approximate Degenerate Decoding (δ-ADD) -/

section MinWeight

variable {ι : Type*} [Fintype ι]

/-- An error estimate `eHat` is minimum Pauli-weight optimal over a finite candidate set `C` if
it belongs to `C` and minimizes `QuantumCode.symplecticWeight` over `C`. -/
def IsMinWeightOptimal (C : Finset (ι ⊕ ι → ZMod 2)) (eHat : ι ⊕ ι → ZMod 2) : Prop :=
  eHat ∈ C ∧ ∀ e' ∈ C, QuantumCode.symplecticWeight eHat ≤ QuantumCode.symplecticWeight e'

/-- Characterization of `IsMinWeightOptimal`. -/
@[simp]
theorem isMinWeightOptimal_iff (C : Finset (ι ⊕ ι → ZMod 2)) (eHat : ι ⊕ ι → ZMod 2) :
    IsMinWeightOptimal C eHat ↔
      eHat ∈ C ∧ ∀ e' ∈ C, QuantumCode.symplecticWeight eHat ≤ QuantumCode.symplecticWeight e' := by
  rfl

/-- Every nonempty finite candidate set `C` admits a minimum Pauli-weight optimal estimate. -/
theorem exists_isMinWeightOptimal {C : Finset (ι ⊕ ι → ZMod 2)} (hC : C.Nonempty) :
    ∃ eHat, IsMinWeightOptimal C eHat := by
  obtain ⟨eHat, heHat, hmin⟩ := Finset.exists_min_image C QuantumCode.symplecticWeight hC
  exact ⟨eHat, heHat, hmin⟩

end MinWeight

section DeltaADD

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

/-- The finite set of binary stabilizers of `Q` of Pauli weight at most `δ`. -/
noncomputable def stabilizerBall (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ) :
    Finset (ι ⊕ ι → ZMod 2) := by
  classical
  exact Finset.univ.filter fun g ↦ g ∈ Q.stabilizerSpace ∧ QuantumCode.symplecticWeight g ≤ δ

/-- Membership characterization of `stabilizerBall`. -/
@[simp]
theorem mem_stabilizerBall_iff (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    {g : ι ⊕ ι → ZMod 2} :
    g ∈ stabilizerBall Q δ ↔ g ∈ Q.stabilizerSpace ∧ QuantumCode.symplecticWeight g ≤ δ := by
  classical
  simp [stabilizerBall]

/-- Filter description of `stabilizerBall` for any decidability instance. -/
theorem stabilizerBall_def (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    [DecidablePred fun g : ι ⊕ ι → ZMod 2 ↦
      g ∈ Q.stabilizerSpace ∧ QuantumCode.symplecticWeight g ≤ δ] :
    stabilizerBall Q δ =
      Finset.univ.filter fun g ↦ g ∈ Q.stabilizerSpace ∧ QuantumCode.symplecticWeight g ≤ δ := by
  ext g
  simp [mem_stabilizerBall_iff]

/-- The identity stabilizer `0` belongs to `stabilizerBall Q δ` for every `δ`. -/
theorem zero_mem_stabilizerBall (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ) :
    (0 : ι ⊕ ι → ZMod 2) ∈ stabilizerBall Q δ := by
  rw [mem_stabilizerBall_iff, QuantumCode.symplecticWeight_zero]
  exact ⟨Q.stabilizerSpace.zero_mem, Nat.zero_le δ⟩

/-- Every `stabilizerBall Q δ` is nonempty (it contains `0`). -/
theorem stabilizerBall_nonempty (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ) :
    (stabilizerBall Q δ).Nonempty :=
  ⟨0, zero_mem_stabilizerBall Q δ⟩

/-- At radius `δ = 0`, `stabilizerBall Q 0` consists solely of the identity stabilizer `0`. -/
@[simp]
theorem stabilizerBall_zero (Q : QuantumCode.StabilizerCode ι ρ) :
    stabilizerBall Q 0 = {0} := by
  ext g
  simp only [mem_stabilizerBall_iff, Finset.mem_singleton, Nat.le_zero,
    QuantumCode.symplecticWeight_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Q.stabilizerSpace.zero_mem, h⟩⟩

/-- At radius `δ = |ι|`, `stabilizerBall` contains every element of `Q.stabilizerSpace`. -/
theorem stabilizerBall_full (Q : QuantumCode.StabilizerCode ι ρ)
    [DecidablePred fun g : ι ⊕ ι → ZMod 2 ↦ g ∈ Q.stabilizerSpace] :
    stabilizerBall Q (Fintype.card ι) = Finset.univ.filter (· ∈ Q.stabilizerSpace) := by
  ext g
  simp only [mem_stabilizerBall_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    and_iff_left_iff_imp]
  intro _
  exact QuantumCode.symplecticWeight_le_card g

/-- For every radius `δ ≥ |ι|`, `stabilizerBall Q δ` coincides with the full stabilizer ball
`stabilizerBall Q (Fintype.card ι)`. -/
theorem stabilizerBall_eq_full_of_card_le (Q : QuantumCode.StabilizerCode ι ρ)
    {δ : ℕ} (hδ : Fintype.card ι ≤ δ) :
    stabilizerBall Q δ = stabilizerBall Q (Fintype.card ι) := by
  ext g
  simp only [mem_stabilizerBall_iff]
  exact ⟨fun h ↦ ⟨h.1, QuantumCode.symplecticWeight_le_card g⟩,
    fun h ↦ ⟨h.1, (QuantumCode.symplecticWeight_le_card g).trans hδ⟩⟩

/-- `stabilizerBall Q` is monotone in the weight cutoff `δ`. -/
theorem stabilizerBall_mono (Q : QuantumCode.StabilizerCode ι ρ)
    {δ₁ δ₂ : ℕ} (h : δ₁ ≤ δ₂) :
    stabilizerBall Q δ₁ ⊆ stabilizerBall Q δ₂ := by
  intro g hg
  rw [mem_stabilizerBall_iff] at hg ⊢
  exact ⟨hg.1, hg.2.trans h⟩

/-- The `δ`-approximate degenerate decoding (`δ`-ADD) objective score of an error estimate
`eHat`, summing `prob (eHat + g)` over all stabilizers `g` of Pauli weight at most `δ`. -/
noncomputable def deltaADDScore (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (eHat : ι ⊕ ι → ZMod 2) : ℝ :=
  ∑ g ∈ stabilizerBall Q δ, prob (eHat + g)

/-- Definitional formula for `deltaADDScore`. -/
theorem deltaADDScore_def (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (eHat : ι ⊕ ι → ZMod 2) :
    deltaADDScore Q δ prob eHat = ∑ g ∈ stabilizerBall Q δ, prob (eHat + g) := by
  rfl

/-- At `δ = 0`, the `δ`-ADD score reduces to the single-error probability `prob eHat`. -/
@[simp]
theorem deltaADDScore_zero (Q : QuantumCode.StabilizerCode ι ρ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (eHat : ι ⊕ ι → ZMod 2) :
    deltaADDScore Q 0 prob eHat = prob eHat := by
  rw [deltaADDScore_def, stabilizerBall_zero, Finset.sum_singleton, add_zero]

/-- For a nonnegative probability function, `deltaADDScore` is nonnegative. -/
theorem deltaADDScore_nonneg (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    {prob : (ι ⊕ ι → ZMod 2) → ℝ} (hprob : ∀ e, 0 ≤ prob e) (eHat : ι ⊕ ι → ZMod 2) :
    0 ≤ deltaADDScore Q δ prob eHat := by
  rw [deltaADDScore_def]
  exact Finset.sum_nonneg fun g _ ↦ hprob _

/-- For a nonnegative probability function, `deltaADDScore` is monotone in the cutoff `δ`. -/
theorem deltaADDScore_mono_delta (Q : QuantumCode.StabilizerCode ι ρ)
    {prob : (ι ⊕ ι → ZMod 2) → ℝ} (hprob : ∀ e, 0 ≤ prob e) {δ₁ δ₂ : ℕ} (hδ : δ₁ ≤ δ₂)
    (eHat : ι ⊕ ι → ZMod 2) :
    deltaADDScore Q δ₁ prob eHat ≤ deltaADDScore Q δ₂ prob eHat := by
  rw [deltaADDScore_def, deltaADDScore_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (stabilizerBall_mono Q hδ) fun g _ _ ↦ hprob _

/-- For a nonnegative probability function, `prob eHat` lower-bounds `deltaADDScore Q δ prob eHat`
for every `δ`. -/
theorem prob_le_deltaADDScore (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    {prob : (ι ⊕ ι → ZMod 2) → ℝ} (hprob : ∀ e, 0 ≤ prob e) (eHat : ι ⊕ ι → ZMod 2) :
    prob eHat ≤ deltaADDScore Q δ prob eHat := by
  simpa [deltaADDScore_zero] using deltaADDScore_mono_delta Q hprob (Nat.zero_le δ) eHat

/-- For any cutoff `δ ≥ |ι|`, `deltaADDScore` equals the exact full coset probability sum
over `stabilizerBall Q (Fintype.card ι)` (exact degenerate maximum-likelihood decoding). -/
theorem deltaADDScore_full_eq_coset_sum (Q : QuantumCode.StabilizerCode ι ρ)
    {δ : ℕ} (hδ : Fintype.card ι ≤ δ) (prob : (ι ⊕ ι → ZMod 2) → ℝ)
    (eHat : ι ⊕ ι → ZMod 2) :
    deltaADDScore Q δ prob eHat =
      ∑ g ∈ stabilizerBall Q (Fintype.card ι), prob (eHat + g) := by
  rw [deltaADDScore_def, stabilizerBall_eq_full_of_card_le Q hδ]

/-- For `δ ≥ |ι|`, degenerate error estimates have identical full coset `δ`-ADD scores. -/
theorem deltaADDScore_full_eq_of_isDegenerate {Q : QuantumCode.StabilizerCode ι ρ}
    {δ : ℕ} (hδ : Fintype.card ι ≤ δ) (prob : (ι ⊕ ι → ZMod 2) → ℝ)
    {e₁ e₂ : ι ⊕ ι → ZMod 2} (hdeg : Q.IsDegenerate e₁ e₂) :
    deltaADDScore Q δ prob e₁ = deltaADDScore Q δ prob e₂ := by
  have hs : e₁ + e₂ ∈ Q.stabilizerSpace := (Q.isDegenerate_def e₁ e₂).mp hdeg
  rw [deltaADDScore_def, deltaADDScore_def]
  refine Finset.sum_bij (fun g _ ↦ g + (e₁ + e₂)) ?_ ?_ ?_ ?_
  · intro g hg
    rw [mem_stabilizerBall_iff] at hg ⊢
    exact ⟨Q.stabilizerSpace.add_mem hg.1 hs, (QuantumCode.symplecticWeight_le_card _).trans hδ⟩
  · intro g₁ _ g₂ _ hEq
    exact add_right_cancel hEq
  · intro g' hg'
    refine ⟨g' + (e₁ + e₂), ?_, zmod2_vec_add_cancel_right g' (e₁ + e₂)⟩
    rw [mem_stabilizerBall_iff] at hg' ⊢
    exact ⟨Q.stabilizerSpace.add_mem hg'.1 hs, (QuantumCode.symplecticWeight_le_card _).trans hδ⟩
  · intro g _
    congr 1
    calc
      e₁ + g = e₁ + g + (e₂ + e₂) := by rw [zmod2_vec_add_self, add_zero]
      _ = e₂ + (g + (e₁ + e₂)) := by abel

/-- Depolarizing ratio factorization of `deltaADDScore` for `ε ≠ 1`. -/
theorem deltaADDScore_depolarizing_eq (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    {ε : ℝ} (h1 : ε ≠ 1) (eHat : ι ⊕ ι → ZMod 2) :
    deltaADDScore Q δ (depolarizingProb ε) eHat =
      (1 - ε) ^ Fintype.card ι *
        ∑ g ∈ stabilizerBall Q δ,
          (ε / (3 * (1 - ε))) ^ QuantumCode.symplecticWeight (eHat + g) := by
  rw [deltaADDScore_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ depolarizingProb_eq_mul_ratio h1 (eHat + g)

/-- An error estimate `eHat` is `δ`-ADD optimal over a finite candidate set `C` if it belongs
to `C` and maximizes `deltaADDScore Q δ prob` among all candidates in `C`. -/
def IsDeltaADDOptimal (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (C : Finset (ι ⊕ ι → ZMod 2))
    (eHat : ι ⊕ ι → ZMod 2) : Prop :=
  eHat ∈ C ∧ ∀ e' ∈ C, deltaADDScore Q δ prob e' ≤ deltaADDScore Q δ prob eHat

/-- Characterization of `IsDeltaADDOptimal`. -/
@[simp]
theorem isDeltaADDOptimal_iff (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (C : Finset (ι ⊕ ι → ZMod 2))
    (eHat : ι ⊕ ι → ZMod 2) :
    IsDeltaADDOptimal Q δ prob C eHat ↔
      eHat ∈ C ∧ ∀ e' ∈ C, deltaADDScore Q δ prob e' ≤ deltaADDScore Q δ prob eHat := by
  rfl

/-- For an independent depolarizing channel with `0 < ε < 3 / 4`, `0`-ADD optimality over any
candidate set `C` is equivalent to minimum Pauli-weight optimality over `C`. -/
theorem isDeltaADDOptimal_zero_iff_isMinWeightOptimal (Q : QuantumCode.StabilizerCode ι ρ)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 3 / 4)
    (C : Finset (ι ⊕ ι → ZMod 2)) (eHat : ι ⊕ ι → ZMod 2) :
    IsDeltaADDOptimal Q 0 (depolarizingProb ε) C eHat ↔ IsMinWeightOptimal C eHat := by
  simp only [isDeltaADDOptimal_iff, isMinWeightOptimal_iff, deltaADDScore_zero,
    depolarizingProb_le_iff_symplecticWeight_le h0 h1]

/-- At full coset radius `δ ≥ |ι|`, any candidate in `C` that is degenerate to a `δ`-ADD
optimal candidate is itself `δ`-ADD optimal. -/
theorem isDeltaADDOptimal_full_of_isDegenerate {Q : QuantumCode.StabilizerCode ι ρ}
    {δ : ℕ} (hδ : Fintype.card ι ≤ δ) {prob : (ι ⊕ ι → ZMod 2) → ℝ}
    {C : Finset (ι ⊕ ι → ZMod 2)} {e₁ e₂ : ι ⊕ ι → ZMod 2}
    (hopt : IsDeltaADDOptimal Q δ prob C e₁) (he₂ : e₂ ∈ C) (hdeg : Q.IsDegenerate e₁ e₂) :
    IsDeltaADDOptimal Q δ prob C e₂ := by
  refine ⟨he₂, fun e' he' ↦ ?_⟩
  rw [← deltaADDScore_full_eq_of_isDegenerate hδ prob hdeg]
  exact hopt.2 e' he'

/-- Every nonempty finite candidate set `C` admits a `δ`-ADD optimal error estimate. -/
theorem exists_isDeltaADDOptimal (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) {C : Finset (ι ⊕ ι → ZMod 2)} (hC : C.Nonempty) :
    ∃ eHat, IsDeltaADDOptimal Q δ prob C eHat := by
  obtain ⟨eHat, heHat, hmax⟩ := Finset.exists_max_image C (deltaADDScore Q δ prob) hC
  exact ⟨eHat, heHat, hmax⟩

end DeltaADD

/-! ### Section 4: Generator-Sum Approximation and Weight Enumerator -/

section GeneratorADD

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

/-- Every row of the check matrix `Q.checkMatrix` lies in the stabilizer space of `Q`. -/
theorem row_mem_stabilizerSpace (Q : QuantumCode.StabilizerCode ι ρ) (r : ρ) :
    Q.checkMatrix.row r ∈ Q.stabilizerSpace := by
  classical
  rw [Q.mem_stabilizerSpace_iff]
  refine ⟨Pi.single r (1 : ZMod 2), ?_⟩
  ext j
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- Generator-sum approximation to `δ`-ADD, summing `prob (eHat + g)` over the identity
stabilizer `0` and the individual generator rows `Q.checkMatrix.row r`. -/
def generatorADDScore (Q : QuantumCode.StabilizerCode ι ρ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (eHat : ι ⊕ ι → ZMod 2) : ℝ :=
  prob eHat + ∑ r : ρ, prob (eHat + Q.checkMatrix.row r)

/-- Definitional formula for `generatorADDScore`. -/
theorem generatorADDScore_def (Q : QuantumCode.StabilizerCode ι ρ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (eHat : ι ⊕ ι → ZMod 2) :
    generatorADDScore Q prob eHat =
      prob eHat + ∑ r : ρ, prob (eHat + Q.checkMatrix.row r) := by
  rfl

/-- Pauli weight enumerator `W(x)` of the generator-shifted coset slice consisting of `eHat`
and `eHat + Q.checkMatrix.row r` for each check-matrix row `r`. -/
def cosetGeneratorWeightEnum (Q : QuantumCode.StabilizerCode ι ρ)
    (eHat : ι ⊕ ι → ZMod 2) (x : ℝ) : ℝ :=
  x ^ QuantumCode.symplecticWeight eHat +
    ∑ r : ρ, x ^ QuantumCode.symplecticWeight (eHat + Q.checkMatrix.row r)

/-- Definitional formula for `cosetGeneratorWeightEnum`. -/
theorem cosetGeneratorWeightEnum_def (Q : QuantumCode.StabilizerCode ι ρ)
    (eHat : ι ⊕ ι → ZMod 2) (x : ℝ) :
    cosetGeneratorWeightEnum Q eHat x =
      x ^ QuantumCode.symplecticWeight eHat +
        ∑ r : ρ, x ^ QuantumCode.symplecticWeight (eHat + Q.checkMatrix.row r) := by
  rfl

/-- Under an independent depolarizing channel with `ε ≠ 1`, the generator-sum score factors as
`(1 - ε) ^ |ι|` times the generator coset weight enumerator at `ε / (3 * (1 - ε))`. -/
theorem generatorADDScore_depolarizing_eq (Q : QuantumCode.StabilizerCode ι ρ)
    {ε : ℝ} (h1 : ε ≠ 1) (eHat : ι ⊕ ι → ZMod 2) :
    generatorADDScore Q (depolarizingProb ε) eHat =
      (1 - ε) ^ Fintype.card ι *
        cosetGeneratorWeightEnum Q eHat (ε / (3 * (1 - ε))) := by
  rw [generatorADDScore_def, cosetGeneratorWeightEnum_def, mul_add, Finset.mul_sum]
  simp only [depolarizingProb_eq_mul_ratio h1]

/-- When the check-matrix rows are pairwise distinct, nonzero, and each of Pauli weight at most
`δ`, the generator-sum score lower-bounds `deltaADDScore Q δ` for any nonnegative probability
distribution. -/
theorem generatorADDScore_le_deltaADDScore {Q : QuantumCode.StabilizerCode ι ρ}
    {δ : ℕ} {prob : (ι ⊕ ι → ZMod 2) → ℝ}
    (hinj : Function.Injective Q.checkMatrix.row)
    (hnz : ∀ r : ρ, Q.checkMatrix.row r ≠ 0)
    (hwt : ∀ r : ρ, QuantumCode.symplecticWeight (Q.checkMatrix.row r) ≤ δ)
    (hprob : ∀ e, 0 ≤ prob e) (eHat : ι ⊕ ι → ZMod 2) :
    generatorADDScore Q prob eHat ≤ deltaADDScore Q δ prob eHat := by
  classical
  let G : Finset (ι ⊕ ι → ZMod 2) := insert 0 (Finset.univ.image Q.checkMatrix.row)
  have h0not : (0 : ι ⊕ ι → ZMod 2) ∉ Finset.univ.image Q.checkMatrix.row := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact hnz
  have hsumG : ∑ g ∈ G, prob (eHat + g) = generatorADDScore Q prob eHat := by
    rw [generatorADDScore_def, Finset.sum_insert h0not, add_zero,
      Finset.sum_image (fun r₁ _ r₂ _ h ↦ hinj h)]
  have hsub : G ⊆ stabilizerBall Q δ := by
    intro g hg
    simp only [G, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hg with rfl | ⟨r, rfl⟩
    · exact zero_mem_stabilizerBall Q δ
    · rw [mem_stabilizerBall_iff]
      exact ⟨row_mem_stabilizerSpace Q r, hwt r⟩
  rw [← hsumG, deltaADDScore_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ ↦ hprob _

/-- If the identity `0` and the pairwise distinct nonzero check-matrix rows exhaust all
stabilizers of Pauli weight at most `δ`, then `generatorADDScore` coincides identically with
`deltaADDScore Q δ`. -/
theorem generatorADDScore_eq_deltaADDScore {Q : QuantumCode.StabilizerCode ι ρ}
    {δ : ℕ} (prob : (ι ⊕ ι → ZMod 2) → ℝ)
    (hinj : Function.Injective Q.checkMatrix.row)
    (hnz : ∀ r : ρ, Q.checkMatrix.row r ≠ 0)
    (hwt : ∀ r : ρ, QuantumCode.symplecticWeight (Q.checkMatrix.row r) ≤ δ)
    (hcov : ∀ g ∈ Q.stabilizerSpace, QuantumCode.symplecticWeight g ≤ δ →
      g = 0 ∨ ∃ r : ρ, Q.checkMatrix.row r = g)
    (eHat : ι ⊕ ι → ZMod 2) :
    generatorADDScore Q prob eHat = deltaADDScore Q δ prob eHat := by
  classical
  let G : Finset (ι ⊕ ι → ZMod 2) := insert 0 (Finset.univ.image Q.checkMatrix.row)
  have h0not : (0 : ι ⊕ ι → ZMod 2) ∉ Finset.univ.image Q.checkMatrix.row := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact hnz
  have hEq : G = stabilizerBall Q δ := by
    ext g
    simp only [G, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      mem_stabilizerBall_iff]
    constructor
    · rintro (rfl | ⟨r, rfl⟩)
      · exact ⟨Q.stabilizerSpace.zero_mem,
          by rw [QuantumCode.symplecticWeight_zero]; exact Nat.zero_le _⟩
      · exact ⟨row_mem_stabilizerSpace Q r, hwt r⟩
    · intro ⟨hgS, hgW⟩
      exact hcov g hgS hgW
  rw [deltaADDScore_def, ← hEq, generatorADDScore_def, Finset.sum_insert h0not, add_zero,
    Finset.sum_image (fun r₁ _ r₂ _ h ↦ hinj h)]

end GeneratorADD

/-! ### Section 5: Half-Distance Quantum Error Correction and Sharpness -/

section HalfDistanceCorrection

variable {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

/-- For a stabilizer code encoding at least one logical qubit, if the true error `e` has Pauli
weight at most `(Q.minDist - 1) / 2` and belongs to a finite set `C` of syndrome-valid
candidates, then every minimum Pauli-weight optimal estimate in `C` is degenerate to `e`. -/
theorem isMinWeightOptimal_isDegenerate_of_symplecticWeight_le_half
    {Q : QuantumCode.StabilizerCode ι ρ} (hk : 0 < Q.logicalQubits)
    {e : ι ⊕ ι → ZMod 2} (he : QuantumCode.symplecticWeight e ≤ (Q.minDist - 1) / 2)
    {C : Finset (ι ⊕ ι → ZMod 2)} (heC : e ∈ C)
    (hvalid : ∀ c ∈ C, IsValidEstimate Q (Q.syndrome e) c)
    {eHat : ι ⊕ ι → ZMod 2} (hopt : IsMinWeightOptimal C eHat) :
    Q.IsDegenerate e eHat := by
  have hd_pos : 0 < Q.minDist := Q.minDist_pos hk
  have hw_hat : QuantumCode.symplecticWeight eHat ≤ QuantumCode.symplecticWeight e := hopt.2 e heC
  have hw_add : QuantumCode.symplecticWeight (e + eHat) ≤
      QuantumCode.symplecticWeight e + QuantumCode.symplecticWeight eHat :=
    QuantumCode.symplecticWeight_add_le e eHat
  have hlt : QuantumCode.symplecticWeight (e + eHat) < Q.minDist := by omega
  have hnorm : e + eHat ∈ Q.normalizerSpace :=
    (isValidEstimate_syndrome_iff Q e eHat).mp (hvalid eHat hopt.1)
  exact (Q.isDegenerate_def e eHat).mpr
    (Q.mem_stabilizerSpace_of_symplecticWeight_lt_minDist hnorm hlt)

/-- Under minimum Pauli-weight decoding over a syndrome-valid candidate set `C` containing a
true error `e` of Pauli weight at most `(Q.minDist - 1) / 2`, no optimal estimate causes a
logical error. -/
theorem not_isLogicalError_of_isMinWeightOptimal_half [Fintype κ]
    {Q : QuantumCode.StabilizerCode ι ρ} {L : Matrix κ (ι ⊕ ι) (ZMod 2)}
    (hL : Q.IsLogicalMatrix L) (hk : 0 < Q.logicalQubits)
    {e : ι ⊕ ι → ZMod 2} (he : QuantumCode.symplecticWeight e ≤ (Q.minDist - 1) / 2)
    {C : Finset (ι ⊕ ι → ZMod 2)} (heC : e ∈ C)
    (hvalid : ∀ c ∈ C, IsValidEstimate Q (Q.syndrome e) c)
    {eHat : ι ⊕ ι → ZMod 2} (hopt : IsMinWeightOptimal C eHat) :
    ¬ IsLogicalError Q L e eHat :=
  not_isLogicalError_of_isDegenerate hL
    (isMinWeightOptimal_isDegenerate_of_symplecticWeight_le_half hk he heC hvalid hopt)

/-- Under an independent depolarizing channel with `0 < ε < 3 / 4`, `0`-ADD over any
syndrome-valid candidate set `C` containing a true error `e` of Pauli weight at most
`(Q.minDist - 1) / 2` outputs an estimate degenerate to `e` with no logical error. -/
theorem isDeltaADDOptimal_zero_corrects_half_minDist [Fintype κ]
    {Q : QuantumCode.StabilizerCode ι ρ} {L : Matrix κ (ι ⊕ ι) (ZMod 2)}
    (hL : Q.IsLogicalMatrix L) (hk : 0 < Q.logicalQubits)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 3 / 4)
    {e : ι ⊕ ι → ZMod 2} (he : QuantumCode.symplecticWeight e ≤ (Q.minDist - 1) / 2)
    {C : Finset (ι ⊕ ι → ZMod 2)} (heC : e ∈ C)
    (hvalid : ∀ c ∈ C, IsValidEstimate Q (Q.syndrome e) c)
    {eHat : ι ⊕ ι → ZMod 2}
    (hopt : IsDeltaADDOptimal Q 0 (depolarizingProb ε) C eHat) :
    Q.IsDegenerate e eHat ∧ ¬ IsLogicalError Q L e eHat := by
  have hmin : IsMinWeightOptimal C eHat :=
    (isDeltaADDOptimal_zero_iff_isMinWeightOptimal Q h0 h1 C eHat).mp hopt
  have hdeg : Q.IsDegenerate e eHat :=
    isMinWeightOptimal_isDegenerate_of_symplecticWeight_le_half hk he heC hvalid hmin
  exact ⟨hdeg, not_isLogicalError_of_isDegenerate hL hdeg⟩

/-- Sharpness of the half-distance bound: every stabilizer code encoding at least one logical
qubit admits a Pauli error `e₁` of weight `(Q.minDist - 1) / 2 + 1` and a non-degenerate
error `e₂` with the same syndrome and Pauli weight at most `symplecticWeight e₁`. -/
theorem exists_uncorrectable_of_symplecticWeight_succ_half_minDist
    (Q : QuantumCode.StabilizerCode ι ρ) (hk : 0 < Q.logicalQubits) :
    ∃ e₁ e₂ : ι ⊕ ι → ZMod 2,
      QuantumCode.symplecticWeight e₁ = (Q.minDist - 1) / 2 + 1 ∧
      Q.syndrome e₂ = Q.syndrome e₁ ∧
      QuantumCode.symplecticWeight e₂ ≤ QuantumCode.symplecticWeight e₁ ∧
      ¬ Q.IsDegenerate e₁ e₂ := by
  obtain ⟨v, hvN, hvS, hvW⟩ := Q.exists_nontrivialLogical_symplecticWeight_eq_minDist hk
  have hd_pos : 0 < Q.minDist := Q.minDist_pos hk
  let S : Finset ι := Finset.univ.filter fun i : ι ↦ v (Sum.inl i) ≠ 0 ∨ v (Sum.inr i) ≠ 0
  have hScard : S.card = Q.minDist := by
    rw [← QuantumCode.symplecticWeight_def, hvW]
  have hle_card : (Q.minDist - 1) / 2 + 1 ≤ S.card := by omega
  obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq hle_card
  let e₁ : ι ⊕ ι → ZMod 2 :=
    Sum.elim (fun i ↦ if i ∈ S₁ then v (Sum.inl i) else 0)
      (fun i ↦ if i ∈ S₁ then v (Sum.inr i) else 0)
  let e₂ : ι ⊕ ι → ZMod 2 := v + e₁
  have he₁_supp :
      (Finset.univ.filter fun i : ι ↦ e₁ (Sum.inl i) ≠ 0 ∨ e₁ (Sum.inr i) ≠ 0) = S₁ := by
    ext i
    rw [Finset.mem_filter]
    simp only [e₁, Sum.elim_inl, Sum.elim_inr, Finset.mem_univ, true_and]
    by_cases hi : i ∈ S₁
    · have hiS : i ∈ S := hS₁_sub hi
      rw [Finset.mem_filter] at hiS
      simp [hi, hiS.2]
    · simp [hi]
  have he₁_wt : QuantumCode.symplecticWeight e₁ = (Q.minDist - 1) / 2 + 1 := by
    rw [QuantumCode.symplecticWeight_def, he₁_supp, hS₁_card]
  have he₂_sub :
      (Finset.univ.filter fun i : ι ↦ e₂ (Sum.inl i) ≠ 0 ∨ e₂ (Sum.inr i) ≠ 0) ⊆ S \ S₁ := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rcases hi with ⟨_, hi⟩
    simp only [e₂, e₁, Pi.add_apply, Sum.elim_inl, Sum.elim_inr] at hi
    rw [Finset.mem_sdiff]
    by_cases hi₁ : i ∈ S₁
    · simp only [hi₁, ite_true, zmod2_add_self, ne_eq, not_true_eq_false, or_self] at hi
    · simp only [hi₁, ite_false, add_zero] at hi
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, hi₁⟩
  have he₂_wt : QuantumCode.symplecticWeight e₂ ≤ QuantumCode.symplecticWeight e₁ := by
    have hcard₂ : QuantumCode.symplecticWeight e₂ ≤ (S \ S₁).card := by
      rw [QuantumCode.symplecticWeight_def]
      exact Finset.card_le_card he₂_sub
    have hsdiff : (S \ S₁).card = S.card - S₁.card := Finset.card_sdiff_of_subset hS₁_sub
    omega
  have hv_syn : Q.syndrome v = 0 := Q.mem_normalizerSpace_iff.mp hvN
  have hsyn : Q.syndrome e₂ = Q.syndrome e₁ := by
    rw [show e₂ = v + e₁ from rfl, Q.syndrome_add, hv_syn, zero_add]
  have hsum_eq : e₁ + e₂ = v := by
    calc
      e₁ + (v + e₁) = v + (e₁ + e₁) := by abel
      _ = v := by rw [zmod2_vec_add_self, add_zero]
  have hndeg : ¬ Q.IsDegenerate e₁ e₂ := by
    rw [Q.isDegenerate_def, hsum_eq]
    exact hvS
  exact ⟨e₁, e₂, he₁_wt, hsyn, he₂_wt, hndeg⟩

end HalfDistanceCorrection

end Papers.arxiv_2412_21118

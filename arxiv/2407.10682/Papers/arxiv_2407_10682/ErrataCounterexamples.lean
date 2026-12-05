module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yohei Oshida, "Ghost-OSD Method on
   Numerical Max-Plus Algebra", arXiv:2407.10682, https://arxiv.org/abs/2407.10682. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10682.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Discrepancy Counterexamples and Non-Vacuity Witnesses

This module constructs explicit, compiling counterexamples on genuine mathematical carriers
(honest max-plus matrices, quotient rings of $\mathbb{F}_2[X]$, and finite-state cellular
automata) for the compiled-source discrepancies in Yohei Oshida's *"Ghost-OSD Method on
Numerical Max-Plus Algebra"*, together with joint intended-domain non-vacuity witnesses,
all verified under standard Lean axioms.

## Main declarations

* **Genuine Honest Matrix Witnesses and Non-Vacuity**:
  * `witnessMat2`, `isHonestMatrix_witnessMat2`: explicit `5 × 5` (`m = 2`) honest matrix with
    varying positive first-subdiagonal weights `w₁ j = j + 1` and negative second-subdiagonal
    weights `w₂ j = -1`.
  * `witnessMat3`, `isHonestMatrix_witnessMat3`: explicit `7 × 7` (`m = 3`) honest matrix with
    varying positive first-subdiagonal weights `w₁ j = j + 1` and negative second-subdiagonal
    weights `w₂ j = -1`.
  * `unitHonestMat2`, `isHonestMatrix_unitHonestMat2`, `apexProperty_unitHonestMat2`: explicit
    `5 × 5` honest matrix satisfying the apex inequality `[X(2m)]_{i,j} ≤ L`.
  * `nonApexHonestMat2`, `isHonestMatrix_nonApexHonestMat2`, `not_apexProperty_nonApexHonestMat2`:
    explicit `5 × 5` honest matrix violating the apex inequality.
  * `isPerfect_witnessMat2`: proof that `witnessMat2` is `4`-perfect (`2 * m = 4`).
  * `diagScalarMat2`, `diagScalarMat2_comm_witnessMat2`: explicit `5 × 5` scalar diagonal
    matrix commuting with `witnessMat2` as a joint witness for the diagonal-plus-honest
    decomposition.
* **Erratum 1 (Index Transposition in Matrix Power Recurrences)**:
  * `erratum_transposed_recurrence_false`: disproves both `[X(k)]_{i,j} = max([X(k-1)]_{j+1,j} +
    [A]_{j+1,j}, [X(k-1)]_{j+2,j} + [A]_{j+2,j})` and `[X(k)]_{i,j} = max([X(k-1)]_{i+1,i} +
    [u₁]_{i+1}, [X(k-1)]_{i+2,i} + [u₁]_{i+2})` on `witnessMat2` at `k = 1, i = 0, j = 3`.
* **Erratum 2 (Missing Modular Wrap-Around and Subtraction Sign in Band Bounds)**:
  * `literalBandCond`, `literalProofWrappedCond`, `erratum_unwrap_band_false`: disproves both
    the un-wrapped band condition `β₁(k) + i ≤ j ≤ β₂(k) + i - 2` and the proof's inverted
    wrap formula `(2m + 1) - (β + i)` on `witnessMat2` at `k = 1, i = 4, j = 2`.
  * `erratum_wrap_interval_empty_m3`: exhibits a wrapped band on `witnessMat3` (`m = 3, k = 1,
    i = 3`) where entries `(3, 6)` and `(3, 0)` (1-based columns `7` and `1`) are finite while
    the linear integer interval `[7, 2]` is empty.
* **Erratum 3 (Quotient Polynomial Period and Non-Well-Defined Arc Endpoints)**:
  * `LiteralPolyRing`, `polyArcRule`, `literalPolyRing_pow_period`,
    `erratum_literal_quotient_period`: shows that the relation `x^(2m + i) = x^i` (`i ≥ 2`)
    defines a quotient of period `2m` (`x^6 = x^2 ≠ x` for `m = 2`), so two applications of
    `polyArcRule` to `x^2 + x` yield `x^5 + x^4 + x^3 + x^2 ≠ ∑_{i=1}^5 x^i`.
  * `CyclicPolyRing`, `polyOfRow`, `erratum_arc_endpoints_ambiguous_m3`,
    `witnessMat3_poly_step3_and_step4`: shows in `F₂[X] / ⟨X^7 - 1⟩` that after three
    iterations (`x^7 + x^6 + x^5 + x^4 + x`), naive integer endpoints `(min, max) = (1, 7)`
    produce `x^7 + x^6 + x^5 + x^4 + x^2 + x` instead of the true `x^7 + x^6 + x^5 + x^3 +
    x^2 + x` from cyclic arc endpoints `(4, 8)` (and bridges both to `witnessMat3 ^ 4` and
    `witnessMat3 ^ 5`).
* **Erratum 4 (Cellular Automaton Rules `S` and `L` and Initial-Value Conjecture)**:
  * `literalS`, `literalL`, `literalH245`, `eVec`, `caOfRow`, `erratum_literal_ca_fails_m2`,
    `erratum_literal_ca_witnessMat2`: disproves the cellular automaton evolution on `m = 2`
    and on `witnessMat2` after `2m - 1 = 3` steps.
  * `swappedS`, `swappedL`, `swappedH245`, `erratum_swapped_ca_holds_m2`,
    `erratum_swapped_ca_fails_m3`: shows that swapping `min` and `max` repairs `m = 2` but
    still fails at `m = 3` after `2m - 1 = 5` steps (entry `2` equals `0 ≠ 1`).
  * `uAlt`, `erratum_conjecture1_false`: refutes the uniqueness conjecture by exhibiting
    `uAlt ≠ e` on `witnessMat2` with identical `(u ⊗ A^k)` finite support for all `k` and
    matching repaired cellular automaton state at step `2m - 1 = 3`.

## Source correspondence

* Section 1:
  `witnessMat2`, `witnessMat3`, `unitHonestMat2`, `nonApexHonestMat2`, `diagScalarMat2`,
  `diagScalarMat2_comm_witnessMat2`, `erratum_transposed_recurrence_false`,
  `erratum_unwrap_band_false`, `erratum_wrap_interval_empty_m3`.
* Section 2: `erratum_transposed_recurrence_false`,
  `erratum_unwrap_band_false`.
* Section 4: `isPerfect_witnessMat2`, `erratum_literal_quotient_period`,
  `erratum_arc_endpoints_ambiguous_m3`, `witnessMat3_poly_step3_and_step4`,
  `erratum_literal_ca_fails_m2`, `erratum_literal_ca_witnessMat2`,
  `erratum_swapped_ca_holds_m2`, `erratum_swapped_ca_fails_m3`, `erratum_conjecture1_false`.

## Formalization Notes

All four compiled-source mathematical discrepancies and the false initial-value conjecture
are formalized and proved in this module.
-/

@[expose] public section

open Finset TauCeti

namespace Papers.arxiv_2407_10682

/-! ### Helper lemmas on `MaxPlus` and honest matrix squares -/

private theorem maxPlus_add_eq_max (a b : MaxPlus) : a + b = max a b :=
  rfl

private theorem maxPlus_ofReal_add_ofReal (r s : ℝ) :
    maxPlusOfReal r + maxPlusOfReal s = maxPlusOfReal (max r s) := by
  rw [maxPlus_add_eq_max]
  rcases le_total r s with h | h
  · rw [max_eq_right h, max_eq_right (maxPlusOfReal_le_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (maxPlusOfReal_le_iff.mpr h)]

private theorem maxPlus_eq_zero_or_ofReal (a : MaxPlus) :
    a = 0 ∨ ∃ r : ℝ, a = maxPlusOfReal r := by
  cases h : MaxTropical.untrop a with
  | bot =>
    left
    have h0 : MaxTropical.untrop (0 : MaxPlus) = ⊥ := rfl
    exact MaxTropical.untrop_injective (h.trans h0.symm)
  | coe r =>
    right
    exact ⟨r, MaxTropical.untrop_injective h⟩

private theorem maxPlus_mul_ne_zero_iff (a b : MaxPlus) :
    a * b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 := by
  rcases maxPlus_eq_zero_or_ofReal a with rfl | ⟨r, rfl⟩
  · simp
  · rcases maxPlus_eq_zero_or_ofReal b with rfl | ⟨s, rfl⟩
    · simp
    · rw [← maxPlusOfReal_add]
      simp [maxPlusOfReal_ne_zero]

private theorem maxPlus_sum_le {ι : Type*} (s : Finset ι) (f : ι → MaxPlus) (c : MaxPlus)
    (hf : ∀ i ∈ s, f i ≤ c) : (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, maxPlus_add_eq_max]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem maxPlus_sum_ne_zero_iff {ι : Type*} (s : Finset ι) (f : ι → MaxPlus) :
    (∑ i ∈ s, f i) ≠ 0 ↔ ∃ i ∈ s, f i ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    constructor
    · intro h
      by_cases hfa : f a = 0
      · rw [hfa, zero_add] at h
        obtain ⟨i, hi, hfi⟩ := ih.mp h
        exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩
      · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · rw [maxPlus_add_eq_max]
      rintro ⟨i, hi, hfi⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · intro hmax
        exact hfi (le_antisymm (le_trans (le_max_left _ _) (le_of_eq hmax)) bot_le)
      · intro hmax
        have hsum0 : (∑ j ∈ s, f j) = 0 :=
          le_antisymm (le_trans (le_max_right _ _) (le_of_eq hmax)) bot_le
        exact ih.mpr ⟨i, his, hfi⟩ hsum0

private theorem honestMatrixOfWeights_sq_apply {m : ℕ} (hm : 2 ≤ m)
    (w₁ w₂ : Fin (2 * m + 1) → ℝ) (i j : Fin (2 * m + 1)) :
    (honestMatrixOfWeights m w₁ w₂ ^ 2) i j =
      honestMatrixOfWeights m w₁ w₂ i (j + 1) * maxPlusOfReal (w₁ j) +
      honestMatrixOfWeights m w₁ w₂ i (j + 2) * maxPlusOfReal (w₂ j) := by
  rw [sq, Matrix.mul_apply]
  have hne : j + 1 ≠ j + 2 := fin_add_one_ne_add_two hm j
  have hterm : ∀ l : Fin (2 * m + 1),
      honestMatrixOfWeights m w₁ w₂ i l * honestMatrixOfWeights m w₁ w₂ l j =
        (if l = j + 1 then
          honestMatrixOfWeights m w₁ w₂ i (j + 1) * maxPlusOfReal (w₁ j) else 0) +
        (if l = j + 2 then
          honestMatrixOfWeights m w₁ w₂ i (j + 2) * maxPlusOfReal (w₂ j) else 0) := by
    intro l
    by_cases h1 : l = j + 1
    · subst h1
      simp only [honestMatrixOfWeights_apply, ↓reduceIte, hne]
      ring
    · by_cases h2 : l = j + 2
      · subst h2
        simp only [honestMatrixOfWeights_apply, ↓reduceIte, Ne.symm hne]
        ring
      · simp only [honestMatrixOfWeights_apply, h1, ↓reduceIte, h2, mul_zero, add_zero]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### Explicit Honest Matrix Witnesses and Joint Non-Vacuity -/

/-- Explicit `5 × 5` (`m = 2`) honest matrix with strictly positive first-subdiagonal weights
`w₁ j = j + 1` and strictly negative second-subdiagonal weights `w₂ j = -1`. -/
noncomputable def witnessMat2 : Matrix (Fin (2 * 2 + 1)) (Fin (2 * 2 + 1)) MaxPlus :=
  honestMatrixOfWeights 2 (fun j ↦ (j.val : ℝ) + 1) (fun _ ↦ -1)

/-- `witnessMat2` satisfies `IsHonestMatrix`. -/
theorem isHonestMatrix_witnessMat2 : IsHonestMatrix witnessMat2 :=
  isHonestMatrix_ofWeights (by decide) (fun j ↦ by positivity) (fun _ ↦ neg_one_lt_zero)

/-- Explicit `7 × 7` (`m = 3`) honest matrix with strictly positive first-subdiagonal weights
`w₁ j = j + 1` and strictly negative second-subdiagonal weights `w₂ j = -1`. -/
noncomputable def witnessMat3 : Matrix (Fin (2 * 3 + 1)) (Fin (2 * 3 + 1)) MaxPlus :=
  honestMatrixOfWeights 3 (fun j ↦ (j.val : ℝ) + 1) (fun _ ↦ -1)

/-- `witnessMat3` satisfies `IsHonestMatrix`. -/
theorem isHonestMatrix_witnessMat3 : IsHonestMatrix witnessMat3 :=
  isHonestMatrix_ofWeights (by decide) (fun j ↦ by positivity) (fun _ ↦ neg_one_lt_zero)

/-- Explicit `5 × 5` (`m = 2`) honest matrix with constant weights `w₁ = 1` and `w₂ = -1`. -/
noncomputable def unitHonestMat2 : Matrix (Fin (2 * 2 + 1)) (Fin (2 * 2 + 1)) MaxPlus :=
  honestMatrixOfWeights 2 (fun _ ↦ 1) (fun _ ↦ -1)

/-- `unitHonestMat2` satisfies `IsHonestMatrix`. -/
theorem isHonestMatrix_unitHonestMat2 : IsHonestMatrix unitHonestMat2 :=
  isHonestMatrix_ofWeights (by decide) (fun _ ↦ zero_lt_one) (fun _ ↦ neg_one_lt_zero)

private theorem seqTropicalWeight_unitHonestMat2_le :
    ∀ (k : ℕ) (s : Fin (2 * 2 + 1)) (f : Fin k → Bool),
      seqTropicalWeight unitHonestMat2 s f ≤ (maxPlusOfReal 1) ^ k
  | 0, s, f => by
    rw [seqTropicalWeight_zero, pow_zero]
  | k + 1, s, f => by
    conv_lhs => rw [← Fin.snoc_init_self f, seqTropicalWeight_snoc]
    rw [pow_succ]
    refine mul_le_mul' (seqTropicalWeight_unitHonestMat2_le k s (Fin.init f)) ?_
    cases f (Fin.last k)
    · simp only [Bool.false_eq_true, ↓reduceIte, unitHonestMat2, honestMatrixOfWeights_apply]
      exact le_rfl
    · have hne : seqEndpoint s (Fin.init f) + 2 ≠ seqEndpoint s (Fin.init f) + 1 :=
        (fin_add_one_ne_add_two (by decide : 2 ≤ 2) _).symm
      simp only [↓reduceIte, unitHonestMat2, honestMatrixOfWeights_apply, hne]
      exact maxPlusOfReal_le_iff.mpr (by norm_num)

/-- `unitHonestMat2` satisfies the apex inequality `[X(2m)]_{i,j} ≤ L`. -/
theorem apexProperty_unitHonestMat2 (i j : Fin (2 * 2 + 1)) :
    ghostPower unitHonestMat2 4 i j ≤ cycleWeightMaxPlus unitHonestMat2 := by
  have hcyc : cycleWeightMaxPlus unitHonestMat2 = (maxPlusOfReal 1) ^ 5 := by
    rw [cycleWeightMaxPlus_eq_prod isHonestMatrix_unitHonestMat2]
    have hconst : ∀ x : Fin (2 * 2 + 1), unitHonestMat2 (x + 1) x = maxPlusOfReal 1 := fun x ↦ by
      simp only [unitHonestMat2, honestMatrixOfWeights_apply, ↓reduceIte]
    simp_rw [hconst, Finset.prod_const, Finset.card_fin]
  rw [hcyc, ghostPower_def, pow_entry_eq_sum_seq (by decide) isHonestMatrix_unitHonestMat2 5 i j]
  exact maxPlus_sum_le _ _ _ fun f _ ↦ seqTropicalWeight_unitHonestMat2_le 5 j f

/-- Explicit `5 × 5` (`m = 2`) honest matrix with spiked weight `w₁ 4 = 10` violating the apex
inequality at power `2m + 1 = 5`. -/
noncomputable def nonApexHonestMat2 : Matrix (Fin (2 * 2 + 1)) (Fin (2 * 2 + 1)) MaxPlus :=
  honestMatrixOfWeights 2 (fun j ↦ if j = 4 then 10 else 1) (fun _ ↦ -1)

/-- `nonApexHonestMat2` satisfies `IsHonestMatrix`. -/
theorem isHonestMatrix_nonApexHonestMat2 : IsHonestMatrix nonApexHonestMat2 :=
  isHonestMatrix_ofWeights (by decide) (fun j ↦ by split_ifs <;> norm_num)
    (fun _ ↦ neg_one_lt_zero)

private theorem honestMatrixOfWeights_add_one {m : ℕ} (w₁ w₂ : Fin (2 * m + 1) → ℝ)
    (i j : Fin (2 * m + 1)) (h : i = j + 1) :
    honestMatrixOfWeights m w₁ w₂ i j = maxPlusOfReal (w₁ j) := by
  rw [honestMatrixOfWeights_apply]
  split_ifs
  rfl

private theorem honestMatrixOfWeights_add_two {m : ℕ} (hm : 2 ≤ m)
    (w₁ w₂ : Fin (2 * m + 1) → ℝ) (i j : Fin (2 * m + 1)) (h : i = j + 2) :
    honestMatrixOfWeights m w₁ w₂ i j = maxPlusOfReal (w₂ j) := by
  rw [honestMatrixOfWeights_apply]
  split_ifs with h1
  · exact absurd (h.symm.trans h1) (fin_add_one_ne_add_two hm j).symm
  · rfl

private theorem honestMatrixOfWeights_zero {m : ℕ} (w₁ w₂ : Fin (2 * m + 1) → ℝ)
    (i j : Fin (2 * m + 1)) (h1 : i ≠ j + 1) (h2 : i ≠ j + 2) :
    honestMatrixOfWeights m w₁ w₂ i j = 0 := by
  rw [honestMatrixOfWeights_apply]
  split_ifs with ha
  · exact absurd ha h1
  · rfl

/-- `nonApexHonestMat2` violates the apex inequality `[X(4)]_{1,4} ≤ L` (`19 > 14`). -/
theorem not_apexProperty_nonApexHonestMat2 :
    ¬ (ghostPower nonApexHonestMat2 4 1 4 ≤ cycleWeightMaxPlus nonApexHonestMat2) := by
  have hcyc : cycleWeightMaxPlus nonApexHonestMat2 = maxPlusOfReal 14 := by
    rw [cycleWeightMaxPlus_eq_prod isHonestMatrix_nonApexHonestMat2]
    have hterm : ∀ x : Fin (2 * 2 + 1),
        nonApexHonestMat2 (x + 1) x = maxPlusOfReal (if x = 4 then 10 else 1) := fun x ↦ by
      simp only [nonApexHonestMat2, honestMatrixOfWeights_apply, ↓reduceIte]
    simp_rw [hterm]
    have huniv : (Finset.univ : Finset (Fin (2 * 2 + 1))) = {0, 1, 2, 3, 4} := by
      ext x
      fin_cases x <;> simp
    rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [← maxPlusOfReal_add]
    norm_num
  let f : Fin 5 → Bool := ![false, true, true, false, false]
  have hf : f = Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 false)
      true) true) false) false := by
    ext t
    fin_cases t <;> rfl
  have hend : seqEndpoint (4 : Fin (2 * 2 + 1)) f = 1 := by
    rw [hf]
    repeat rw [seqEndpoint_snoc]
    rw [seqEndpoint_zero]
    decide
  have hwt : seqTropicalWeight nonApexHonestMat2 4 f = maxPlusOfReal 19 := by
    rw [hf]
    repeat rw [seqTropicalWeight_snoc]
    rw [seqTropicalWeight_zero]
    repeat rw [seqEndpoint_snoc]
    rw [seqEndpoint_zero]
    have h0 : (4 : Fin (2 * 2 + 1)) + 1 = 0 := rfl
    have h1 : (0 : Fin (2 * 2 + 1)) + 1 = 1 := rfl
    have h2 : (0 : Fin (2 * 2 + 1)) + 2 = 2 := rfl
    have h4 : (2 : Fin (2 * 2 + 1)) + 2 = 4 := rfl
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, h0, h1, h2, h4, nonApexHonestMat2]
    rw [honestMatrixOfWeights_add_one _ _ 0 4 (by decide),
      honestMatrixOfWeights_add_two (by decide) _ _ 2 0 (by decide),
      honestMatrixOfWeights_add_two (by decide) _ _ 4 2 (by decide),
      honestMatrixOfWeights_add_one _ _ 1 0 (by decide)]
    simp only [← maxPlusOfReal_add]
    norm_num
  intro hle
  rw [hcyc, ghostPower_def,
    pow_entry_eq_sum_seq (by decide) isHonestMatrix_nonApexHonestMat2 5 1 4] at hle
  have hmem : f ∈ (Finset.univ : Finset (Fin 5 → Bool)).filter
      (fun g ↦ seqEndpoint (4 : Fin (2 * 2 + 1)) g = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ f, hend⟩
  have hle_sum : seqTropicalWeight nonApexHonestMat2 4 f ≤
      ∑ g ∈ (Finset.univ : Finset (Fin 5 → Bool)).filter
        (fun g ↦ seqEndpoint (4 : Fin (2 * 2 + 1)) g = 1),
        seqTropicalWeight nonApexHonestMat2 4 g := by
    have hsplit := Finset.add_sum_erase
      ((Finset.univ : Finset (Fin 5 → Bool)).filter
        (fun g ↦ seqEndpoint (4 : Fin (2 * 2 + 1)) g = 1))
      (seqTropicalWeight nonApexHonestMat2 4) hmem
    rw [← hsplit]
    exact le_add_of_nonneg_right bot_le
  have h19 : maxPlusOfReal 19 ≤ maxPlusOfReal 14 := hwt ▸ le_trans hle_sum hle
  linarith [maxPlusOfReal_le_iff.mp h19]

/-- `witnessMat2` is `4`-perfect (`2 * m = 4`). -/
theorem isPerfect_witnessMat2 : IsPerfect witnessMat2 4 := by
  rw [isPerfect_def]
  refine ⟨by decide, fun i j ↦ ?_, fun q hq1 hq4 hall ↦ ?_⟩
  · rw [pow_entry_ne_zero_iff_exists_count (by decide) isHonestMatrix_witnessMat2 4 i j]
    fin_cases i <;> fin_cases j
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  · interval_cases q
    · have h0 := hall 0 0
      rw [pow_entry_ne_zero_iff_exists_count (by decide) isHonestMatrix_witnessMat2 2 0 0] at h0
      obtain ⟨c, hc, hEq⟩ := h0
      interval_cases c <;> revert hEq <;> decide
    · have h0 := hall 0 3
      rw [pow_entry_ne_zero_iff_exists_count (by decide) isHonestMatrix_witnessMat2 3 0 3] at h0
      obtain ⟨c, hc, hEq⟩ := h0
      interval_cases c <;> revert hEq <;> decide

/-- Explicit `5 × 5` scalar diagonal matrix over `MaxPlus` with diagonal entry `maxPlusOfReal 2`. -/
noncomputable def diagScalarMat2 : Matrix (Fin (2 * 2 + 1)) (Fin (2 * 2 + 1)) MaxPlus :=
  Matrix.of fun i j ↦ if i = j then maxPlusOfReal 2 else 0

/-- Joint non-vacuity witness for the diagonal-plus-honest decomposition: `diagScalarMat2` has
equal diagonal entries, zero off-diagonal entries, and commutes with `witnessMat2`, so
`(diagScalarMat2 + witnessMat2) ^ 2 = diagScalarMat2 ^ 2 + (diagScalarMat2 * witnessMat2 +
witnessMat2 ^ 2)`. -/
theorem diagScalarMat2_comm_witnessMat2 :
    (∀ i j : Fin (2 * 2 + 1), diagScalarMat2 i i = diagScalarMat2 j j) ∧
    (∀ i j : Fin (2 * 2 + 1), i ≠ j → diagScalarMat2 i j = 0) ∧
    diagScalarMat2 * witnessMat2 = witnessMat2 * diagScalarMat2 ∧
    (diagScalarMat2 + witnessMat2) ^ 2 =
      diagScalarMat2 ^ 2 + (diagScalarMat2 * witnessMat2 + witnessMat2 ^ 2) := by
  have hdiag : ∀ i j : Fin (2 * 2 + 1), diagScalarMat2 i i = diagScalarMat2 j j := fun i j ↦ by
    simp [diagScalarMat2]
  have hoff : ∀ i j : Fin (2 * 2 + 1), i ≠ j → diagScalarMat2 i j = 0 := fun i j hij ↦ by
    simp [diagScalarMat2, hij]
  have hcomm : diagScalarMat2 * witnessMat2 = witnessMat2 * diagScalarMat2 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hlhs : (∑ k : Fin (2 * 2 + 1), diagScalarMat2 i k * witnessMat2 k j) =
        maxPlusOfReal 2 * witnessMat2 i j := by
      have hterm : ∀ k : Fin (2 * 2 + 1),
          diagScalarMat2 i k * witnessMat2 k j =
            if k = i then maxPlusOfReal 2 * witnessMat2 i j else 0 := fun k ↦ by
        by_cases hik : i = k
        · subst hik
          simp [diagScalarMat2]
        · simp only [diagScalarMat2, Matrix.of_apply, hik, Ne.symm hik, ↓reduceIte, zero_mul]
      simp_rw [hterm]
      simp
    have hrhs : (∑ k : Fin (2 * 2 + 1), witnessMat2 i k * diagScalarMat2 k j) =
        witnessMat2 i j * maxPlusOfReal 2 := by
      have hterm : ∀ k : Fin (2 * 2 + 1),
          witnessMat2 i k * diagScalarMat2 k j =
            if k = j then witnessMat2 i j * maxPlusOfReal 2 else 0 := fun k ↦ by
        by_cases hkj : k = j
        · subst hkj
          simp [diagScalarMat2]
        · simp only [diagScalarMat2, Matrix.of_apply, hkj, ↓reduceIte, mul_zero]
      simp_rw [hterm]
      simp
    rw [hlhs, hrhs, mul_comm]
  refine ⟨hdiag, hoff, hcomm, ?_⟩
  rw [sq, sq, sq, add_mul, mul_add, mul_add, hcomm]
  have hidem : witnessMat2 * diagScalarMat2 + witnessMat2 * diagScalarMat2 =
      witnessMat2 * diagScalarMat2 := by
    ext i j
    simp
  rw [add_assoc (diagScalarMat2 * diagScalarMat2), ← add_assoc (witnessMat2 * diagScalarMat2),
    hidem]

/-! ### Erratum 1: Index Transposition in `HelpCal` and `Main` -/

private theorem witnessMat2_sq_apply (i j : Fin (2 * 2 + 1)) :
    ghostPower witnessMat2 1 i j =
      witnessMat2 i (j + 1) * maxPlusOfReal ((j.val : ℝ) + 1) +
      witnessMat2 i (j + 2) * maxPlusOfReal (-1) := by
  rw [ghostPower_def]
  exact honestMatrixOfWeights_sq_apply (by decide) (fun x ↦ (x.val : ℝ) + 1) (fun _ ↦ -1) i j

private theorem witnessMat3_sq_apply (i j : Fin (2 * 3 + 1)) :
    ghostPower witnessMat3 1 i j =
      witnessMat3 i (j + 1) * maxPlusOfReal ((j.val : ℝ) + 1) +
      witnessMat3 i (j + 2) * maxPlusOfReal (-1) := by
  rw [ghostPower_def]
  exact honestMatrixOfWeights_sq_apply (by decide) (fun x ↦ (x.val : ℝ) + 1) (fun _ ↦ -1) i j

/-- Counterexample to both the transposed recurrence `[X(k)]_{i,j} = max([X(k-1)]_{j+1,j} +
[A]_{j+1,j}, [X(k-1)]_{j+2,j} + [A]_{j+2,j})` and the `HelpCal` recurrence `[X(k)]_{i,j} =
max([X(k-1)]_{i+1,i} + [u₁]_{i+1}, [X(k-1)]_{i+2,i} + [u₁]_{i+2})` on `witnessMat2` at
`k = 1`, `i = 0`, `j = 3` (`maxPlusOfReal 9 ≠ maxPlusOfReal 8` and `≠ maxPlusOfReal 2`). -/
theorem erratum_transposed_recurrence_false :
    ghostPower witnessMat2 1 0 3 ≠
      ghostPower witnessMat2 0 4 3 * witnessMat2 4 3 +
        ghostPower witnessMat2 0 0 3 * witnessMat2 0 3 ∧
    ghostPower witnessMat2 1 0 3 ≠
      ghostPower witnessMat2 0 1 0 * witnessMat2 1 0 +
        ghostPower witnessMat2 0 2 0 * witnessMat2 2 0 := by
  have hlhs : ghostPower witnessMat2 1 0 3 = maxPlusOfReal 9 := by
    rw [witnessMat2_sq_apply]
    have h31 : (3 : Fin (2 * 2 + 1)) + 1 = 4 := rfl
    have h32 : (3 : Fin (2 * 2 + 1)) + 2 = 0 := rfl
    rw [h31, h32]
    rw [witnessMat2, honestMatrixOfWeights_add_one _ _ 0 4 (by decide),
      honestMatrixOfWeights_zero _ _ 0 0 (by decide) (by decide),
      zero_mul, add_zero, ← maxPlusOfReal_add]
    norm_num
  have hrhs1 :
      ghostPower witnessMat2 0 4 3 * witnessMat2 4 3 +
        ghostPower witnessMat2 0 0 3 * witnessMat2 0 3 = maxPlusOfReal 8 := by
    rw [ghostPower_zero, witnessMat2,
      honestMatrixOfWeights_add_one _ _ 4 3 (by decide),
      honestMatrixOfWeights_add_two (by decide) _ _ 0 3 (by decide),
      ← maxPlusOfReal_add, ← maxPlusOfReal_add, maxPlus_ofReal_add_ofReal]
    norm_num
  have hrhs2 :
      ghostPower witnessMat2 0 1 0 * witnessMat2 1 0 +
        ghostPower witnessMat2 0 2 0 * witnessMat2 2 0 = maxPlusOfReal 2 := by
    rw [ghostPower_zero, witnessMat2,
      honestMatrixOfWeights_add_one _ _ 1 0 (by decide),
      honestMatrixOfWeights_add_two (by decide) _ _ 2 0 (by decide),
      ← maxPlusOfReal_add, ← maxPlusOfReal_add, maxPlus_ofReal_add_ofReal]
    norm_num
  rw [hlhs, hrhs1, hrhs2]
  refine ⟨?_, ?_⟩
  · intro h
    linarith [maxPlusOfReal_inj.mp h]
  · intro h
    linarith [maxPlusOfReal_inj.mp h]

/-! ### Erratum 2: Missing Modular Wrap-Around and Subtraction Sign in Band Bounds -/

/-- Literal un-wrapped 1-based band condition `β₁(k) + i₁ ≤ j₁ ∧ j₁ ≤ β₂(k) + i₁ - 2`. -/
def literalBandCond (m k : ℕ) (i₁ j₁ : ℤ) : Prop :=
  bandLower m k + i₁ ≤ j₁ ∧ j₁ ≤ bandUpper m k + i₁ - 2

/-- Literal proof wrap condition using `(2m + 1) - (β + i₁)` when `β + i₁ > 2m + 1`. -/
def literalProofWrappedCond (m k : ℕ) (i₁ j₁ : ℤ) : Prop :=
  (if bandLower m k + i₁ > 2 * m + 1 then (2 * m + 1 : ℤ) - (bandLower m k + i₁)
   else bandLower m k + i₁) ≤ j₁ ∧
  j₁ ≤
    (if bandUpper m k + i₁ - 2 > 2 * m + 1 then (2 * m + 1 : ℤ) - (bandUpper m k + i₁ - 2)
     else bandUpper m k + i₁ - 2)

/-- Counterexample showing that for `witnessMat2` (`m = 2`), `k = 1`, row `i = 4` (1-based `5`),
and column `j = 2` (1-based `3`), the entry `ghostPower witnessMat2 1 4 2` is finite while both
`literalBandCond 2 1 5 3` and `literalProofWrappedCond 2 1 5 3` fail. -/
theorem erratum_unwrap_band_false :
    ghostPower witnessMat2 1 4 2 ≠ 0 ∧
    ¬ literalBandCond 2 1 5 3 ∧
    ¬ literalProofWrappedCond 2 1 5 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [witnessMat2_sq_apply]
    have h21 : (2 : Fin (2 * 2 + 1)) + 1 = 3 := rfl
    have h22 : (2 : Fin (2 * 2 + 1)) + 2 = 4 := rfl
    rw [h21, h22]
    rw [witnessMat2, honestMatrixOfWeights_add_one _ _ 4 3 (by decide),
      honestMatrixOfWeights_zero _ _ 4 4 (by decide) (by decide),
      zero_mul, add_zero, ← maxPlusOfReal_add]
    exact maxPlusOfReal_ne_zero _
  · simp [literalBandCond, bandLower_def, bandUpper_def]
  · simp [literalProofWrappedCond, bandLower_def, bandUpper_def]

/-- Counterexample on `witnessMat3` (`m = 3`, `k = 1`, row `i = 3`, 1-based `i₁ = 4`) showing
that both column `6` (1-based `7`) and column `0` (1-based `1`) have finite entries in
`ghostPower witnessMat3 1`, whereas the linear integer interval `[7, 2]` is empty and both
literal band formulas fail at `(4, 1)`. -/
theorem erratum_wrap_interval_empty_m3 :
    ghostPower witnessMat3 1 3 6 ≠ 0 ∧
    ghostPower witnessMat3 1 3 0 ≠ 0 ∧
    (∀ j₁ : ℤ, ¬ (7 ≤ j₁ ∧ j₁ ≤ 2)) ∧
    ¬ literalBandCond 3 1 4 1 ∧
    ¬ literalProofWrappedCond 3 1 4 1 := by
  refine ⟨?_, ?_, fun j₁ ⟨h1, h2⟩ ↦ by omega, ?_, ?_⟩
  · rw [witnessMat3_sq_apply]
    have h61 : (6 : Fin (2 * 3 + 1)) + 1 = 0 := rfl
    have h62 : (6 : Fin (2 * 3 + 1)) + 2 = 1 := rfl
    rw [h61, h62]
    rw [witnessMat3, honestMatrixOfWeights_zero _ _ 3 0 (by decide) (by decide),
      honestMatrixOfWeights_add_two (by decide) _ _ 3 1 (by decide),
      zero_mul, zero_add, ← maxPlusOfReal_add]
    exact maxPlusOfReal_ne_zero _
  · rw [witnessMat3_sq_apply]
    have h01 : (0 : Fin (2 * 3 + 1)) + 1 = 1 := rfl
    have h02 : (0 : Fin (2 * 3 + 1)) + 2 = 2 := rfl
    rw [h01, h02]
    rw [witnessMat3, honestMatrixOfWeights_add_two (by decide) _ _ 3 1 (by decide),
      honestMatrixOfWeights_add_one _ _ 3 2 (by decide),
      ← maxPlusOfReal_add, ← maxPlusOfReal_add, maxPlus_ofReal_add_ofReal]
    exact maxPlusOfReal_ne_zero _
  · simp [literalBandCond, bandLower_def, bandUpper_def]
  · simp [literalProofWrappedCond, bandLower_def, bandUpper_def]

/-! ### Erratum 3: Quotient Period `2m` vs `2m + 1` and Ambiguous Arc Endpoints -/

/-- Literal quotient polynomial ring `F₂[X] / ⟨X^(2m + 2) - X^2⟩` induced by `x^(2m + i) = x^i`
for `i ≥ 2`. -/
abbrev LiteralPolyRing (m : ℕ) : Type :=
  Polynomial (ZMod 2) ⧸
    Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ (2 * m + 2) - Polynomial.X ^ 2}

/-- Corrected cyclic quotient polynomial ring `F₂[X] / ⟨X^(2m + 1) - 1⟩`. -/
abbrev CyclicPolyRing (m : ℕ) : Type :=
  Polynomial (ZMod 2) ⧸
    Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ (2 * m + 1) - 1}

/-- One step of the arc-update polynomial rule `g(p) = (x^(m₁ + 2) + x^(m₁ + 1)) + p + x^m₂`. -/
noncomputable def polyArcRule (m₂ m₁ : ℕ) (p : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  (Polynomial.X ^ (m₁ + 2) + Polynomial.X ^ (m₁ + 1)) + p + Polynomial.X ^ m₂

private theorem quotient_mk_ne_of_natDegree_lt {d : Polynomial (ZMod 2)}
    {p q : Polynomial (ZMod 2)} (hpq : p - q ≠ 0) (hdeg : (p - q).natDegree < d.natDegree) :
    Ideal.Quotient.mk (Ideal.span {d}) p ≠ Ideal.Quotient.mk (Ideal.span {d}) q := by
  intro h
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  have hle := Polynomial.natDegree_le_of_dvd h hpq
  omega

private theorem poly_zmod2_two_eq_zero : (2 : Polynomial (ZMod 2)) = 0 := by
  rw [← map_ofNat Polynomial.C 2]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, map_zero]

/-- For any `i ≥ 2`, `X^(2m + i)` equals `X^i` in `LiteralPolyRing m`, showing period `2m`. -/
theorem literalPolyRing_pow_period (m i : ℕ) (hi : 2 ≤ i) :
    Ideal.Quotient.mk
        (Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ (2 * m + 2) - Polynomial.X ^ 2})
        (Polynomial.X ^ (2 * m + i)) =
      Ideal.Quotient.mk
        (Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ (2 * m + 2) - Polynomial.X ^ 2})
        (Polynomial.X ^ i) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨Polynomial.X ^ (i - 2), ?_⟩
  have hexp1 : 2 * m + i = (2 * m + 2) + (i - 2) := by omega
  have hexp2 : i = 2 + (i - 2) := by omega
  rw [sub_mul, ← pow_add, ← pow_add, ← hexp1, ← hexp2]

/-- In `LiteralPolyRing 2`, `X^6 = X^2 ≠ X`, so applying the arc-update rule twice to
`X^2 + X` yields `X^5 + X^4 + X^3 + X^2` rather than `∑_{i=1}^5 X^i`. -/
theorem erratum_literal_quotient_period :
    let mk : Polynomial (ZMod 2) →+* LiteralPolyRing 2 :=
      Ideal.Quotient.mk
        (Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 6 - Polynomial.X ^ 2})
    let step2 := polyArcRule 2 4 (polyArcRule 1 2 (Polynomial.X ^ 2 + Polynomial.X))
    mk (Polynomial.X ^ 6) = mk (Polynomial.X ^ 2) ∧
    mk (Polynomial.X ^ 6) ≠ mk Polynomial.X ∧
    mk step2 = mk (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2) ∧
    mk step2 ≠
      mk (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 +
        Polynomial.X) := by
  let I : Ideal (Polynomial (ZMod 2)) :=
    Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 6 - Polynomial.X ^ 2}
  let mk : Polynomial (ZMod 2) →+* LiteralPolyRing 2 := Ideal.Quotient.mk I
  have hd_deg : (Polynomial.X ^ 6 - Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree = 6 := by
    have hlt : (Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree <
        (Polynomial.X ^ 6 : Polynomial (ZMod 2)).natDegree := by simp
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt]
    simp
  have h62 : mk (Polynomial.X ^ 6) = mk (Polynomial.X ^ 2) :=
    literalPolyRing_pow_period 2 2 le_rfl
  have h21 : mk (Polynomial.X ^ 2) ≠ mk Polynomial.X := by
    refine quotient_mk_ne_of_natDegree_lt ?_ ?_
    · intro h
      have hcoeff := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 2) h
      simp [Polynomial.coeff_X] at hcoeff
    · have hlt : (Polynomial.X : Polynomial (ZMod 2)).natDegree <
          (Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree := by simp
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hd_deg]
      simp
  have hstep :
      mk (polyArcRule 2 4 (polyArcRule 1 2 (Polynomial.X ^ 2 + Polynomial.X))) =
        mk (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2) := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨1, ?_⟩
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := poly_zmod2_two_eq_zero
    calc
      polyArcRule 2 4 (polyArcRule 1 2 (Polynomial.X ^ 2 + Polynomial.X)) -
          (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2)
      _ = (Polynomial.X ^ 6 - Polynomial.X ^ 2) +
            2 * (Polynomial.X ^ 2 + Polynomial.X) := by
        simp only [polyArcRule]
        ring
      _ = (Polynomial.X ^ 6 - Polynomial.X ^ 2) * 1 := by
        rw [h2, zero_mul, add_zero, mul_one]
  refine ⟨h62, fun h ↦ h21 (h62.symm.trans h), hstep, ?_⟩
  rw [hstep]
  refine quotient_mk_ne_of_natDegree_lt ?_ ?_
  · have hsub :
        (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 :
            Polynomial (ZMod 2)) -
          (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 +
            Polynomial.X) = -Polynomial.X := by ring
    rw [hsub, neg_ne_zero]
    exact Polynomial.X_ne_zero
  · have hsub :
        (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 :
            Polynomial (ZMod 2)) -
          (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 +
            Polynomial.X) = -Polynomial.X := by ring
    rw [hsub, Polynomial.natDegree_neg, Polynomial.natDegree_X, hd_deg]
    decide

/-- In `CyclicPolyRing 3` (`F₂[X] / ⟨X^7 - 1⟩`), after three iterations (`X^7 + X^6 + X^5 +
X^4 + X`), applying `polyArcRule` with integer `(min, max) = (1, 7)` yields
`X^7 + X^6 + X^5 + X^4 + X^2 + X`, whereas cyclic arc endpoints `(4, 8)` yield
`X^7 + X^6 + X^5 + X^3 + X^2 + X`. -/
theorem erratum_arc_endpoints_ambiguous_m3 :
    let mk : Polynomial (ZMod 2) →+* CyclicPolyRing 3 :=
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 7 - 1})
    let step3 : Polynomial (ZMod 2) :=
      Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X
    mk (polyArcRule 1 7 step3) =
      mk (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
        Polynomial.X ^ 2 + Polynomial.X) ∧
    mk (polyArcRule 4 8 step3) =
      mk (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 3 +
        Polynomial.X ^ 2 + Polynomial.X) ∧
    mk (polyArcRule 1 7 step3) ≠ mk (polyArcRule 4 8 step3) := by
  let I : Ideal (Polynomial (ZMod 2)) :=
    Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 7 - 1}
  let mk : Polynomial (ZMod 2) →+* CyclicPolyRing 3 := Ideal.Quotient.mk I
  let step3 : Polynomial (ZMod 2) :=
    Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := poly_zmod2_two_eq_zero
  have h_naive :
      mk (polyArcRule 1 7 step3) =
        mk (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
          Polynomial.X ^ 2 + Polynomial.X) := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨Polynomial.X ^ 2 + Polynomial.X, ?_⟩
    calc
      polyArcRule 1 7 step3 -
          (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
            Polynomial.X ^ 2 + Polynomial.X)
      _ = (Polynomial.X ^ 7 - 1) * (Polynomial.X ^ 2 + Polynomial.X) +
            2 * Polynomial.X := by
        simp only [polyArcRule, step3]
        ring
      _ = (Polynomial.X ^ 7 - 1) * (Polynomial.X ^ 2 + Polynomial.X) := by
        rw [h2, zero_mul, add_zero]
  have h_cyclic :
      mk (polyArcRule 4 8 step3) =
        mk (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 3 +
          Polynomial.X ^ 2 + Polynomial.X) := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨Polynomial.X ^ 3 + Polynomial.X ^ 2, ?_⟩
    calc
      polyArcRule 4 8 step3 -
          (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 3 +
            Polynomial.X ^ 2 + Polynomial.X)
      _ = (Polynomial.X ^ 7 - 1) * (Polynomial.X ^ 3 + Polynomial.X ^ 2) +
            2 * Polynomial.X ^ 4 := by
        simp only [polyArcRule, step3]
        ring
      _ = (Polynomial.X ^ 7 - 1) * (Polynomial.X ^ 3 + Polynomial.X ^ 2) := by
        rw [h2, zero_mul, add_zero]
  refine ⟨h_naive, h_cyclic, ?_⟩
  rw [h_naive, h_cyclic]
  have hd_deg : (Polynomial.X ^ 7 - 1 : Polynomial (ZMod 2)).natDegree = 7 := by
    have hlt : (1 : Polynomial (ZMod 2)).natDegree <
        (Polynomial.X ^ 7 : Polynomial (ZMod 2)).natDegree := by simp
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt]
    simp
  refine quotient_mk_ne_of_natDegree_lt ?_ ?_
  · have hsub :
        (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
            Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) -
          (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 3 +
            Polynomial.X ^ 2 + Polynomial.X) = Polynomial.X ^ 4 - Polynomial.X ^ 3 := by ring
    rw [hsub]
    intro h
    have hcoeff := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 4) h
    simp [Polynomial.coeff_X_pow] at hcoeff
  · have hsub :
        (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
            Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) -
          (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 3 +
            Polynomial.X ^ 2 + Polynomial.X) = Polynomial.X ^ 4 - Polynomial.X ^ 3 := by ring
    rw [hsub]
    have hlt : (Polynomial.X ^ 3 : Polynomial (ZMod 2)).natDegree <
        (Polynomial.X ^ 4 : Polynomial (ZMod 2)).natDegree := by simp
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hd_deg]
    simp

/-- Polynomial support encoding `h` sending a row vector `u : Fin (2 * m + 1) → MaxPlus`
to `CyclicPolyRing m`. -/
noncomputable def polyOfRow (m : ℕ) (u : Fin (2 * m + 1) → MaxPlus) : CyclicPolyRing m :=
  by
    classical
    exact Ideal.Quotient.mk
      (Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ (2 * m + 1) - 1})
      (∑ j : Fin (2 * m + 1),
        if u j ≠ 0 then (Polynomial.X : Polynomial (ZMod 2)) ^ (2 * m + 1 - j.val) else 0)

/-- Bridge to `witnessMat3`: the first rows of `witnessMat3 ^ 4` and `witnessMat3 ^ 5` encode
to `X^7 + X^6 + X^5 + X^4 + X` and `X^7 + X^6 + X^5 + X^3 + X^2 + X` in `CyclicPolyRing 3`,
matching the cyclic arc update rather than the naive `(1, 7)` update. -/
theorem witnessMat3_poly_step3_and_step4 :
    let mk : Polynomial (ZMod 2) →+* CyclicPolyRing 3 :=
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 7 - 1})
    let step3 : Polynomial (ZMod 2) :=
      Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X
    polyOfRow 3 (fun j ↦ (witnessMat3 ^ 4) 0 j) = mk step3 ∧
    polyOfRow 3 (fun j ↦ (witnessMat3 ^ 5) 0 j) = mk (polyArcRule 4 8 step3) ∧
    polyOfRow 3 (fun j ↦ (witnessMat3 ^ 5) 0 j) ≠ mk (polyArcRule 1 7 step3) := by
  classical
  have h4 : ∀ j : Fin (2 * 3 + 1),
      (witnessMat3 ^ 4) 0 j ≠ 0 ↔ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 6 := by
    intro j
    rw [pow_entry_ne_zero_iff_exists_count (by decide) isHonestMatrix_witnessMat3 4 0 j]
    fin_cases j
    · simp only [Fin.isValue, Fin.zero_eta, true_or, iff_true]
      exact ⟨3, by decide, by decide⟩
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, true_or, or_true, iff_true]
      exact ⟨2, by decide, by decide⟩
    · simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, true_or, or_true, iff_true]
      exact ⟨1, by decide, by decide⟩
    · simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, true_or, or_true, iff_true]
      exact ⟨0, by decide, by decide⟩
    · simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, or_self, iff_false, not_exists,
        not_and]
      intro c hc hEq
      interval_cases c <;> revert hEq <;> decide
    · simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, or_self, iff_false, not_exists,
        not_and]
      intro c hc hEq
      interval_cases c <;> revert hEq <;> decide
    · simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, or_true, iff_true]
      exact ⟨4, by decide, by decide⟩
  have h5 : ∀ j : Fin (2 * 3 + 1),
      (witnessMat3 ^ 5) 0 j ≠ 0 ↔ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
    intro j
    rw [pow_entry_ne_zero_iff_exists_count (by decide) isHonestMatrix_witnessMat3 5 0 j]
    fin_cases j
    · simp only [Fin.isValue, Fin.zero_eta, true_or, iff_true]
      exact ⟨2, by decide, by decide⟩
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, true_or, or_true, iff_true]
      exact ⟨1, by decide, by decide⟩
    · simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, true_or, or_true, iff_true]
      exact ⟨0, by decide, by decide⟩
    · simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, or_self, iff_false, not_exists,
        not_and]
      intro c hc hEq
      interval_cases c <;> revert hEq <;> decide
    · simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, true_or, or_true, iff_true]
      exact ⟨5, by decide, by decide⟩
    · simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, true_or, or_true, iff_true]
      exact ⟨4, by decide, by decide⟩
    · simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, or_true, iff_true]
      exact ⟨3, by decide, by decide⟩
  have hp4 :
      polyOfRow 3 (fun j ↦ (witnessMat3 ^ 4) 0 j) =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 7 - 1})
          (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
            Polynomial.X) := by
    simp only [polyOfRow]
    congr 1
    have hterm : ∀ j : Fin (2 * 3 + 1),
        (if (witnessMat3 ^ 4) 0 j ≠ 0 then
          (Polynomial.X : Polynomial (ZMod 2)) ^ (2 * 3 + 1 - j.val) else 0) =
          if j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 6 then
            (Polynomial.X : Polynomial (ZMod 2)) ^ (7 - j.val) else 0 := fun j ↦ by
      simp only [h4 j]
    simp_rw [hterm]
    rw [Fin.sum_univ_seven]
    simp
  have hp5 :
      polyOfRow 3 (fun j ↦ (witnessMat3 ^ 5) 0 j) =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 7 - 1})
          (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 3 +
            Polynomial.X ^ 2 + Polynomial.X) := by
    simp only [polyOfRow]
    congr 1
    have hterm : ∀ j : Fin (2 * 3 + 1),
        (if (witnessMat3 ^ 5) 0 j ≠ 0 then
          (Polynomial.X : Polynomial (ZMod 2)) ^ (2 * 3 + 1 - j.val) else 0) =
          if j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 ∨ j = 6 then
            (Polynomial.X : Polynomial (ZMod 2)) ^ (7 - j.val) else 0 := fun j ↦ by
      simp only [h5 j]
    simp_rw [hterm]
    rw [Fin.sum_univ_seven]
    simp
  obtain ⟨_, hcyc, hne⟩ := erratum_arc_endpoints_ambiguous_m3
  refine ⟨hp4, hp5.trans hcyc.symm, ?_⟩
  rw [hp5, ← hcyc]
  exact hne.symm

/-! ### Erratum 4: Cellular Automaton Rules `S` and `L` and Conjecture 1 -/

/-- Literal cellular automaton map `S` flipping the largest active index in `Fin (2 * m + 1)`. -/
def literalS (m : ℕ) (Λ : Fin (2 * m + 1) → ZMod 2) : Fin (2 * m + 1) → ZMod 2 :=
  if h : (Finset.univ.filter fun i ↦ Λ i ≠ 0).Nonempty then
    let mx := (Finset.univ.filter fun i ↦ Λ i ≠ 0).max' h
    fun j ↦ if j = mx then Λ j + 1 else Λ j
  else Λ

/-- Literal cellular automaton map `L` flipping `min + 1` and `min + 2` modulo `2 * m + 1`. -/
def literalL (m : ℕ) (Λ : Fin (2 * m + 1) → ZMod 2) : Fin (2 * m + 1) → ZMod 2 :=
  if h : (Finset.univ.filter fun i ↦ Λ i ≠ 0).Nonempty then
    let mn := (Finset.univ.filter fun i ↦ Λ i ≠ 0).min' h
    fun j ↦ if j = mn + 1 then Λ j + 1 else if j = mn + 2 then Λ j + 1 else Λ j
  else Λ

/-- Literal composite cellular automaton evolution `H_{245} = L ∘ S`. -/
def literalH245 (m : ℕ) : (Fin (2 * m + 1) → ZMod 2) → (Fin (2 * m + 1) → ZMod 2) :=
  literalL m ∘ literalS m

/-- Swapped cellular automaton map flipping the smallest active index in `Fin (2 * m + 1)`. -/
def swappedS (m : ℕ) (Λ : Fin (2 * m + 1) → ZMod 2) : Fin (2 * m + 1) → ZMod 2 :=
  if h : (Finset.univ.filter fun i ↦ Λ i ≠ 0).Nonempty then
    let mn := (Finset.univ.filter fun i ↦ Λ i ≠ 0).min' h
    fun j ↦ if j = mn then Λ j + 1 else Λ j
  else Λ

/-- Swapped cellular automaton map flipping `max + 1` and `max + 2` modulo `2 * m + 1`. -/
def swappedL (m : ℕ) (Λ : Fin (2 * m + 1) → ZMod 2) : Fin (2 * m + 1) → ZMod 2 :=
  if h : (Finset.univ.filter fun i ↦ Λ i ≠ 0).Nonempty then
    let mx := (Finset.univ.filter fun i ↦ Λ i ≠ 0).max' h
    fun j ↦ if j = mx + 1 then Λ j + 1 else if j = mx + 2 then Λ j + 1 else Λ j
  else Λ

/-- Swapped composite cellular automaton evolution `swappedL ∘ swappedS`. -/
def swappedH245 (m : ℕ) : (Fin (2 * m + 1) → ZMod 2) → (Fin (2 * m + 1) → ZMod 2) :=
  swappedL m ∘ swappedS m

/-- Initial cellular automaton vector `h'(h(e))` having `1` at indices `< 2` and `0` elsewhere. -/
def eVec (m : ℕ) : Fin (2 * m + 1) → ZMod 2 :=
  fun j ↦ if j.val < 2 then 1 else 0

/-- Boolean support indicator `h' ∘ h` mapping a row vector over `MaxPlus` to `Fin (2 * m + 1) →
ZMod 2`. -/
noncomputable def caOfRow {m : ℕ} (v : Fin (2 * m + 1) → MaxPlus) :
    Fin (2 * m + 1) → ZMod 2 :=
  by
    classical
    exact fun j ↦ if v (Fin.rev j) ≠ 0 then 1 else 0

/-- For `m = 2`, iterating `literalH245 2` three times on `eVec 2` fails to reach the all-ones
vector `(fun _ ↦ 1)`. -/
theorem erratum_literal_ca_fails_m2 :
    (literalH245 2)^[3] (eVec 2) ≠ (fun _ ↦ 1) := by
  intro h
  have h3 : (literalH245 2)^[3] (eVec 2) 3 = 1 := congrFun h 3
  revert h3
  decide

/-- For `m = 2`, iterating `swappedH245 2` three times on `eVec 2` reaches `(fun _ ↦ 1)`. -/
theorem erratum_swapped_ca_holds_m2 :
    (swappedH245 2)^[3] (eVec 2) = (fun _ ↦ 1) := by
  decide

/-- For `m = 3`, iterating `swappedH245 3` five times (`2 * 3 - 1 = 5`) on `eVec 3` fails to reach
`(fun _ ↦ 1)`, having entry `0` at index `2`. -/
theorem erratum_swapped_ca_fails_m3 :
    (swappedH245 3)^[5] (eVec 3) ≠ (fun _ ↦ 1) ∧
    (swappedH245 3)^[5] (eVec 3) 2 = 0 := by
  refine ⟨fun h ↦ ?_, by decide⟩
  have h2 : (swappedH245 3)^[5] (eVec 3) 2 = 1 := congrFun h 2
  revert h2
  decide

/-- Bridge to `witnessMat2`: on the first row `e` of `witnessMat2`, `caOfRow e = eVec 2`, and
`caOfRow (row 0 (witnessMat2 ^ 4)) ≠ (literalH245 2)^[3] (caOfRow e)`. -/
theorem erratum_literal_ca_witnessMat2 :
    caOfRow (fun j ↦ witnessMat2 0 j) = eVec 2 ∧
    caOfRow (fun j ↦ (witnessMat2 ^ 4) 0 j) ≠
      (literalH245 2)^[3] (caOfRow (fun j ↦ witnessMat2 0 j)) := by
  classical
  have h0 : caOfRow (fun j ↦ witnessMat2 0 j) = eVec 2 := by
    ext j
    fin_cases j <;>
      simp [caOfRow, eVec, witnessMat2, honestMatrixOfWeights_apply, maxPlusOfReal_ne_zero]
  have h4 : caOfRow (fun j ↦ (witnessMat2 ^ 4) 0 j) = (fun _ ↦ 1) := by
    ext j
    simp [caOfRow, isPerfect_witnessMat2.2.1 0 (Fin.rev j)]
  rw [h0, h4]
  exact ⟨rfl, erratum_literal_ca_fails_m2.symm⟩

/-- Alternative initial vector `uAlt ≠ e` on `Fin 5` having the same finite support `{3, 4}` as
the first row of `witnessMat2` with scaled weights `-2` and `10`. -/
noncomputable def uAlt : Fin (2 * 2 + 1) → MaxPlus :=
  fun j ↦ if j = 3 then maxPlusOfReal (-2) else if j = 4 then maxPlusOfReal 10 else 0

/-- Counterexample to the uniqueness conjecture: `uAlt` differs from the first row `e` of
`witnessMat2`, yet `uAlt ⊗ witnessMat2^k` has the exact same finite support as `e ⊗ witnessMat2^k`
for every `k : ℕ`, and `caOfRow (uAlt ⊗ witnessMat2^3) = (swappedH245 2)^[3] (caOfRow uAlt)`. -/
theorem erratum_conjecture1_false :
    uAlt ≠ (fun j ↦ witnessMat2 0 j) ∧
    (∀ (k : ℕ) (j : Fin (2 * 2 + 1)),
      (∑ l : Fin (2 * 2 + 1), uAlt l * (witnessMat2 ^ k) l j) ≠ 0 ↔
      (∑ l : Fin (2 * 2 + 1), witnessMat2 0 l * (witnessMat2 ^ k) l j) ≠ 0) ∧
    caOfRow (fun j ↦ ∑ l : Fin (2 * 2 + 1), uAlt l * (witnessMat2 ^ 3) l j) =
      (swappedH245 2)^[3] (caOfRow uAlt) := by
  have hne : uAlt ≠ (fun j ↦ witnessMat2 0 j) := by
    intro h
    have h4 : uAlt 4 = witnessMat2 0 4 := congrFun h 4
    have hu4 : uAlt 4 = maxPlusOfReal 10 := by simp [uAlt]
    have hw4 : witnessMat2 0 4 = maxPlusOfReal 5 := by
      rw [witnessMat2, honestMatrixOfWeights_add_one _ _ 0 4 (by decide)]
      norm_num
    rw [hu4, hw4] at h4
    linarith [maxPlusOfReal_inj.mp h4]
  have hsupp_eq : ∀ l : Fin (2 * 2 + 1), uAlt l ≠ 0 ↔ witnessMat2 0 l ≠ 0 := by
    intro l
    fin_cases l <;>
      simp [uAlt, witnessMat2, honestMatrixOfWeights_apply, maxPlusOfReal_ne_zero]
  have hpow_supp : ∀ (k : ℕ) (j : Fin (2 * 2 + 1)),
      (∑ l : Fin (2 * 2 + 1), uAlt l * (witnessMat2 ^ k) l j) ≠ 0 ↔
      (∑ l : Fin (2 * 2 + 1), witnessMat2 0 l * (witnessMat2 ^ k) l j) ≠ 0 := by
    intro k j
    simp only [maxPlus_sum_ne_zero_iff, maxPlus_mul_ne_zero_iff, Finset.mem_univ, true_and]
    exact exists_congr fun l ↦ and_congr_left fun _ ↦ hsupp_eq l
  have hca_u : caOfRow uAlt = eVec 2 := by
    classical
    ext j
    fin_cases j <;> simp [caOfRow, eVec, uAlt, maxPlusOfReal_ne_zero]
  have hca_pow3 :
      caOfRow (fun j ↦ ∑ l : Fin (2 * 2 + 1), uAlt l * (witnessMat2 ^ 3) l j) =
        (fun _ ↦ 1) := by
    classical
    ext j
    simp only [caOfRow, hpow_supp 3]
    have hall :
        (∑ l : Fin (2 * 2 + 1), witnessMat2 0 l * (witnessMat2 ^ 3) l (Fin.rev j)) ≠ 0 := by
      have hmul :
          (∑ l : Fin (2 * 2 + 1), witnessMat2 0 l * (witnessMat2 ^ 3) l (Fin.rev j)) =
            (witnessMat2 ^ 4) 0 (Fin.rev j) := by
        have hpow4 : (witnessMat2 ^ 4) 0 (Fin.rev j) =
            (witnessMat2 * witnessMat2 ^ 3) 0 (Fin.rev j) := by
          rw [pow_succ']
        rw [hpow4, Matrix.mul_apply]
      rw [hmul]
      exact isPerfect_witnessMat2.2.1 0 (Fin.rev j)
    simp [hall]
  refine ⟨hne, hpow_supp, ?_⟩
  rw [hca_pow3, hca_u, erratum_swapped_ca_holds_m2]

end Papers.arxiv_2407_10682

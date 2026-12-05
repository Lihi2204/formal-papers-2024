module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita A. Nemkov, Evgeniy O. Kiktenko,
   Aleksey K. Fedorov, "Barren plateaus are swamped with traps", arXiv:2405.05332,
   https://arxiv.org/abs/2405.05332, DOI: https://doi.org/10.1103/PhysRevA.111.012441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05332.CliffordVQA
public import Papers.arxiv_2405_05332.Concentration
public import Papers.arxiv_2405_05332.PauliClifford
public import Papers.arxiv_2405_05332.TrigPoly
public import Papers.arxiv_2405_05332.VariationalCalculus
public import Mathlib.Probability.Moments.Variance
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worked Circuit Examples, Theorem 1 Counterexample, and Section 4 Pauli Counts

This module formalizes the explicit circuit examples and combinatorial counts from
*Barren plateaus are swamped with traps* (`arXiv:2405.05332`):

* `prodCosCircuit`, `prodCos_expectVal_Z`, `prodCos_expectVal_Y0`: reusable product `X`-rotation
  circuit `U(φ) = ∏_k e^{-i X_k φ_k / 2}` yielding exact trigonometric products.
* `thm_zero_counterexample_two_paulis`: Case-1 disproof of literal Theorem 1
  showing that a two-term Pauli sum with `O(1)` weights and `Var[L] = (1/2) 4^{-n}` retains
  Clifford nonzero probabilities `1/2` for value, gradient, and Hessian for all `n ≥ 2`.
* `app_null_example`: Appendix B.1 (`\label{app null}`, L416), `L(φ) = ∏_k cos(φ_k)` with mean
  `0`, variance `2^{-n}`, extrema iff `∀ k, |cos(φ_k)| = 1`, and zero null directions.
* `app_bp_der_example`: Appendix B.2 (`\label{app bp der}`, L421),
  `e^{i (X_0 Z_1 ⋯ Z_{n-1}) π/4} (Z_0 ⋯ Z_{n-1}) e^{-i (X_0 Z_1 ⋯ Z_{n-1}) π/4} = Y_0`.
* `card_weight_two_pauli`, `card_nearest_neighbor_weight_two_pauli`: Section 4 counts
  `|P_2| = 9 n (n - 1) / 2` and `|P_2^{NN}| = 9 (n - 1)`.
-/

public section

namespace Papers.arxiv_2405_05332

open Matrix MeasureTheory ProbabilityTheory Finset
open Cslib.BitString Cslib.Quantum

/-! ### Reusable single-qubit `X`-rotation product circuit (`prodCosCircuit`) -/

/-- Indicator bitstring with a single `true` at qubit `q`. -/
def singleBit {n : ℕ} (q : Fin n) : Fin n → Bool :=
  fun i ↦ decide (i = q)

/-- Evaluation of `singleBit q` at `q`. -/
@[simp] theorem singleBit_self {n : ℕ} (q : Fin n) : singleBit q q = true := by
  simp [singleBit]

/-- Evaluation of `singleBit q` away from `q`. -/
@[simp] theorem singleBit_ne {n : ℕ} {q i : Fin n} (h : i ≠ q) : singleBit q i = false := by
  simp [singleBit, h]

/-- Symplectic inner product of `X_q` with `(a, b)` equals `b q`. -/
theorem sympInner_singleX {n : ℕ} (q : Fin n) (p : PauliLabel n) :
    sympInner (singleBit q, 0) p = p.2 q := by
  have h0 : (0 : Bool) = false := rfl
  have hmul : ∀ x y : Bool, x * y = (x && y) := fun _ _ ↦ rfl
  have h1 : singleBit q ⬝ᵥ p.2 = p.2 q := by
    rw [dotProduct, Finset.sum_eq_single q]
    · rw [singleBit_self, hmul, Bool.true_and]
    · intro i _ hi
      rw [singleBit_ne hi, hmul, Bool.false_and, h0]
    · intro h; exact (h (Finset.mem_univ q)).elim
  have h2 : (0 : Fin n → Bool) ⬝ᵥ p.1 = false := by
    rw [zero_dotProduct]; rfl
  rw [sympInner_eq_xor, h1, h2, Bool.xor_false]

/-- The `n`-qubit, `n`-parameter product-rotation circuit `U(φ) = ∏_{k=0}^{n-1} e^{-i X_k φ_k / 2}`
(Appendix B.1). -/
noncomputable def prodCosCircuit (n : ℕ) : CliffordCircuit n n where
  clifford := fun _ ↦ 1
  clifford_mem := fun _ ↦ isCliffordUnitary_one n
  generator := fun k ↦ (singleBit k, 0)

private theorem expectVal_mul_left {n : ℕ}
    (ρ R U O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    expectVal ρ (R * U) O = expectVal ρ U (Rᴴ * O * R) := by
  rw [expectVal_eq_re_trace, expectVal_eq_re_trace, Matrix.conjTranspose_mul]
  congr 2
  simp only [Matrix.mul_assoc]

private theorem expectVal_mul_singleX_of_commute {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (r : Fin n) (θ : ℝ) (p : PauliLabel n)
    (hbr : p.2 r = false) :
    expectVal (allZeroState n)
      (pauliRotation (hermitianPauli (singleBit r, 0)) θ * U) (hermitianPauli p) =
      expectVal (allZeroState n) U (hermitianPauli p) := by
  have hc : hermitianPauli (singleBit r, 0) * hermitianPauli p =
      hermitianPauli p * hermitianPauli (singleBit r, 0) := by
    rw [hermitianPauli_mul_comm_or_anticomm, sympInner_singleX, hbr, signVal_false,
      Complex.ofReal_one, one_smul]
  rw [expectVal_mul_left, pauliRotation_conj_of_commute (hermitianPauli_isHermitian _)
    (hermitianPauli_mul_self _) hc]

private theorem expectVal_mul_singleX_of_anticommute {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (r : Fin n) (θ : ℝ) (p : PauliLabel n)
    (hbr : p.2 r = true) :
    ∃ s' : Bool, expectVal (allZeroState n)
      (pauliRotation (hermitianPauli (singleBit r, 0)) θ * U) (hermitianPauli p) =
      Real.cos θ * expectVal (allZeroState n) U (hermitianPauli p) +
        Real.sin θ * (signVal s' *
          expectVal (allZeroState n) U (hermitianPauli (singleBit r + p.1, 0 + p.2))) := by
  have hsymp : sympInner (singleBit r, 0) p = true := by
    rw [sympInner_singleX]; exact hbr
  have hanti : hermitianPauli (singleBit r, 0) * hermitianPauli p =
      -(hermitianPauli p * hermitianPauli (singleBit r, 0)) := by
    rw [hermitianPauli_mul_comm_or_anticomm, hsymp, signVal_true, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_smul]
  rcases I_smul_hermitianPauli_mul_of_anticommute hsymp with ⟨s', hs'⟩
  refine ⟨s', ?_⟩
  rw [expectVal_mul_left, pauliRotation_conj_of_anticommute (hermitianPauli_isHermitian _)
    (hermitianPauli_mul_self _) hanti, hs', expectVal_eq_re_trace, expectVal_eq_re_trace,
    expectVal_eq_re_trace]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private theorem prodCosLayer_expectVal_eq_zero_of_ge {n : ℕ} (φ : Fin n → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n) (p : PauliLabel n),
      (∃ q : Fin n, k ≤ q.1 ∧ p.1 q = true) →
        expectVal (allZeroState n)
          (cliffordLayerProd (fun _ ↦ 1) (fun j : Fin n ↦ (singleBit j, 0)) φ k hk)
          (hermitianPauli p) = 0
  | 0, hk, p, ⟨q, _, hq⟩ => by
    rw [cliffordLayerProd_zero, expectVal_eq_re_trace]
    simp only [conjTranspose_one, Matrix.mul_one, trace_allZeroState_mul_hermitianPauli]
    have hne : p.1 ≠ 0 := fun h ↦ by
      have : p.1 q = false := congrFun h q
      rw [this] at hq
      exact Bool.false_ne_true hq
    simp [hne]
  | k + 1, hk, p, ⟨q, hqk, hq⟩ => by
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    let r : Fin n := ⟨k, hk⟩
    rw [cliffordLayerProd_succ]
    simp only [Matrix.one_mul]
    by_cases hbr : p.2 r = false
    · rw [expectVal_mul_singleX_of_commute _ r (φ r) p hbr]
      exact prodCosLayer_expectVal_eq_zero_of_ge φ k hk' p ⟨q, by omega, hq⟩
    · have hbr_true : p.2 r = true := Bool.eq_true_of_not_eq_false hbr
      rcases expectVal_mul_singleX_of_anticommute _ r (φ r) p hbr_true with ⟨s', hs'⟩
      rw [hs']
      have h1 := prodCosLayer_expectVal_eq_zero_of_ge φ k hk' p ⟨q, by omega, hq⟩
      have hne_qr : q ≠ r := by
        intro h; subst h; exact Nat.not_le_of_lt (Nat.lt_succ_self k) hqk
      have h2 := prodCosLayer_expectVal_eq_zero_of_ge φ k hk'
        (singleBit r + p.1, 0 + p.2) ⟨q, by omega, by
          change xor (singleBit r q) (p.1 q) = true
          rw [singleBit_ne hne_qr, hq]; rfl⟩
      rw [h1, h2]
      ring

private theorem prodCosLayer_expectVal_Z {n : ℕ} (φ : Fin n → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n) (b : Fin n → Bool),
      expectVal (allZeroState n)
        (cliffordLayerProd (fun _ ↦ 1) (fun j : Fin n ↦ (singleBit j, 0)) φ k hk)
        (hermitianPauli (0, b)) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k ∧ b j = true), Real.cos (φ j)
  | 0, hk, b => by
    rw [cliffordLayerProd_zero, expectVal_eq_re_trace]
    simp [trace_allZeroState_mul_hermitianPauli]
  | k + 1, hk, b => by
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    let r : Fin n := ⟨k, hk⟩
    rw [cliffordLayerProd_succ]
    simp only [Matrix.one_mul]
    by_cases hbr : b r = false
    · rw [expectVal_mul_singleX_of_commute _ r (φ r) (0, b) hbr,
        prodCosLayer_expectVal_Z φ k hk' b]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hj, hbj⟩
        exact ⟨Nat.lt_succ_of_lt hj, hbj⟩
      · rintro ⟨hj, hbj⟩
        refine ⟨?_, hbj⟩
        by_contra hge
        have hjeq : j = r := Fin.ext (by dsimp [r]; omega)
        subst hjeq
        rw [hbr] at hbj
        exact Bool.false_ne_true hbj
    · have hbr_true : b r = true := Bool.eq_true_of_not_eq_false hbr
      rcases expectVal_mul_singleX_of_anticommute _ r (φ r) (0, b) hbr_true with ⟨s', hs'⟩
      rw [hs']
      have hzero := prodCosLayer_expectVal_eq_zero_of_ge φ k hk' (singleBit r + 0, 0 + b)
        ⟨r, le_rfl, by simp⟩
      rw [hzero, mul_zero, mul_zero, add_zero, prodCosLayer_expectVal_Z φ k hk' b]
      have hset :
          Finset.univ.filter (fun j : Fin n ↦ j.1 < k + 1 ∧ b j = true) =
            insert r (Finset.univ.filter (fun j : Fin n ↦ j.1 < k ∧ b j = true)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hj, hbj⟩
          by_cases hjeq : j = r
          · exact Or.inl hjeq
          · refine Or.inr ⟨?_, hbj⟩
            have : j.1 ≠ k := fun h ↦ hjeq (Fin.ext h)
            omega
        · rintro (rfl | ⟨hj, hbj⟩)
          · exact ⟨Nat.lt_succ_self k, hbr_true⟩
          · exact ⟨Nat.lt_succ_of_lt hj, hbj⟩
      have hnotmem : r ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 < k ∧ b j = true) := by
        simp [r]
      rw [hset, Finset.prod_insert hnotmem]

/-- Exact formula for any `Z`-type Pauli string `(0, b)` under `prodCosCircuit n`:
`expectVal (allZeroState n) ((prodCosCircuit n).unitary φ) (hermitianPauli (0, b)) =
  ∏_{b_j = true} cos(φ_j)`. -/
theorem prodCos_expectVal_Z {n : ℕ} (φ : Fin n → ℝ) (b : Fin n → Bool) :
    expectVal (allZeroState n) ((prodCosCircuit n).unitary φ) (hermitianPauli (0, b)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ b j = true), Real.cos (φ j) := by
  rw [CliffordCircuit.unitary_eq_layerProd]
  dsimp only [prodCosCircuit]
  rw [prodCosLayer_expectVal_Z φ n le_rfl b]
  congr 1
  ext j
  simp

/-- Exact algebraic identity `i * X_q * (Y_q Z_{rest}) = - (Z_q Z_{rest})` when `b q = true`. -/
theorem I_smul_singleX_mul_singleY {n : ℕ} (q : Fin n) {b : Fin n → Bool} (hbq : b q = true) :
    Complex.I • (hermitianPauli (singleBit q, 0) * hermitianPauli (singleBit q, b)) =
      -(hermitianPauli (0, b)) := by
  have hw1 : overlapWeight (singleBit q) 0 = 0 := by
    rw [overlapWeight_eq_card]; simp
  have hw2 : overlapWeight (singleBit q) b = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ singleBit q i && b i) = {q} := by
      ext i
      by_cases hi : i = q
      · subst hi; simp [hbq]
      · simp [hi]
    rw [overlapWeight_eq_card, hfilt, Finset.card_singleton]
  have hw3 : overlapWeight (0 : Fin n → Bool) b = 0 := by
    rw [overlapWeight_eq_card]; simp
  have hsqX : pauliXPow (singleBit q) * pauliXPow (singleBit q) = 1 := pauliXPow_mul_self _
  rw [hermitianPauli_eq_smul, hermitianPauli_eq_smul, hermitianPauli_eq_smul, hw1, hw2, hw3,
    pow_zero, pow_one, one_smul, one_smul, pauliString, pauliString, pauliString, pauliZPow_zero,
    pauliXPow_zero, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc,
    hsqX, Matrix.one_mul, Complex.I_mul_I, neg_one_smul]

private theorem prodCosLayer_expectVal_Y0 {n : ℕ} (hn : 0 < n) (φ : Fin n → ℝ) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (hk : k ≤ n) (b : Fin n → Bool), b ⟨0, hn⟩ = true →
      expectVal (allZeroState n)
        (cliffordLayerProd (fun _ ↦ 1) (fun j : Fin n ↦ (singleBit j, 0)) φ k hk)
        (hermitianPauli (singleBit ⟨0, hn⟩, b)) =
        -Real.sin (φ ⟨0, hn⟩) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.1 ∧ j.1 < k ∧ b j = true),
            Real.cos (φ j)
  | 0, hk1, _, _, _ => (Nat.not_succ_le_zero 0 hk1).elim
  | 1, _, hk, b, hb0 => by
    let r0 : Fin n := ⟨0, hn⟩
    have hsymp : sympInner (singleBit r0, 0) (singleBit r0, b) = true := by
      rw [sympInner_singleX]; exact hb0
    have hanti : hermitianPauli (singleBit r0, 0) * hermitianPauli (singleBit r0, b) =
        -(hermitianPauli (singleBit r0, b) * hermitianPauli (singleBit r0, 0)) := by
      rw [hermitianPauli_mul_comm_or_anticomm, hsymp, signVal_true, Complex.ofReal_neg,
        Complex.ofReal_one, neg_one_smul]
    rw [cliffordLayerProd_succ, cliffordLayerProd_zero, expectVal_mul_mul]
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [expectVal_eq_re_trace, show allZeroState n *
        (pauliRotation (hermitianPauli (singleBit r0, 0)) (φ r0))ᴴ *
        hermitianPauli (singleBit r0, b) *
        pauliRotation (hermitianPauli (singleBit r0, 0)) (φ r0) =
      allZeroState n *
        ((pauliRotation (hermitianPauli (singleBit r0, 0)) (φ r0))ᴴ *
          hermitianPauli (singleBit r0, b) *
          pauliRotation (hermitianPauli (singleBit r0, 0)) (φ r0)) by simp only [Matrix.mul_assoc],
      pauliRotation_conj_of_anticommute (hermitianPauli_isHermitian _)
        (hermitianPauli_mul_self _) hanti, I_smul_singleX_mul_singleY r0 hb0]
    have hne : singleBit r0 ≠ (0 : Fin n → Bool) := fun h ↦ by
      have := congrFun h r0; simp at this
    have hempty : Finset.univ.filter (fun j : Fin n ↦ 0 < j.1 ∧ j.1 < 1 ∧ b j = true) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hempty, Finset.prod_empty, mul_one]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_neg, trace_allZeroState_mul_hermitianPauli, hne,
      ↓reduceIte, mul_zero, smul_eq_mul, zero_add, mul_neg, mul_one, Complex.neg_re,
      Complex.ofReal_re, r0]
  | k + 2, _, hk, b, hb0 => by
    have hk' : k + 1 ≤ n := Nat.le_of_succ_le hk
    let r : Fin n := ⟨k + 1, hk⟩
    let r0 : Fin n := ⟨0, hn⟩
    rw [cliffordLayerProd_succ]
    simp only [Matrix.one_mul]
    by_cases hbr : b r = false
    · rw [expectVal_mul_singleX_of_commute _ r (φ r) (singleBit r0, b) hbr,
        prodCosLayer_expectVal_Y0 hn φ (k + 1) (Nat.le_add_left 1 k) hk' b hb0]
      congr 2
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h0, hj, hbj⟩
        exact ⟨h0, Nat.lt_succ_of_lt hj, hbj⟩
      · rintro ⟨h0, hj, hbj⟩
        refine ⟨h0, ?_, hbj⟩
        by_contra hge
        have hjeq : j = r := Fin.ext (by dsimp [r]; omega)
        subst hjeq
        rw [hbr] at hbj
        exact Bool.false_ne_true hbj
    · have hbr_true : b r = true := Bool.eq_true_of_not_eq_false hbr
      rcases expectVal_mul_singleX_of_anticommute _ r (φ r) (singleBit r0, b) hbr_true with
        ⟨s', hs'⟩
      rw [hs']
      have hne_r0 : r ≠ r0 := by
        intro h
        have hv : k + 1 = 0 := congrArg Fin.val h
        omega
      have hzero := prodCosLayer_expectVal_eq_zero_of_ge φ (k + 1) hk'
        (singleBit r + singleBit r0, 0 + b) ⟨r, le_rfl, by
          change xor (singleBit r r) (singleBit r0 r) = true
          rw [singleBit_self, singleBit_ne hne_r0]; rfl⟩
      rw [hzero, mul_zero, mul_zero, add_zero,
        prodCosLayer_expectVal_Y0 hn φ (k + 1) (Nat.le_add_left 1 k) hk' b hb0]
      have hset :
          Finset.univ.filter (fun j : Fin n ↦ 0 < j.1 ∧ j.1 < k + 2 ∧ b j = true) =
            insert r (Finset.univ.filter (fun j : Fin n ↦ 0 < j.1 ∧ j.1 < k + 1 ∧ b j = true)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h0, hj, hbj⟩
          by_cases hjeq : j = r
          · exact Or.inl hjeq
          · refine Or.inr ⟨h0, ?_, hbj⟩
            have : j.1 ≠ k + 1 := fun h ↦ hjeq (Fin.ext h)
            omega
        · rintro (rfl | ⟨h0, hj, hbj⟩)
          · exact ⟨Nat.succ_pos k, Nat.lt_succ_self _, hbr_true⟩
          · exact ⟨h0, Nat.lt_succ_of_lt hj, hbj⟩
      have hnotmem : r ∉ Finset.univ.filter
          (fun j : Fin n ↦ 0 < j.1 ∧ j.1 < k + 1 ∧ b j = true) := by
        simp [r]
      rw [hset, Finset.prod_insert hnotmem]
      ring

/-- Exact formula for `Y_0 Z_{rest}` under `prodCosCircuit n` (used for the Theorem 2
counterexample): when `b 0 = true`,
`expectVal (allZeroState n) ((prodCosCircuit n).unitary φ) (hermitianPauli (singleBit 0, b)) =
  -sin(φ_0) * ∏_{j > 0, b_j = true} cos(φ_j)`. -/
theorem prodCos_expectVal_Y0 {n : ℕ} (hn : 0 < n) (φ : Fin n → ℝ)
    {b : Fin n → Bool} (hb0 : b ⟨0, hn⟩ = true) :
    expectVal (allZeroState n) ((prodCosCircuit n).unitary φ)
        (hermitianPauli (singleBit ⟨0, hn⟩, b)) =
      -Real.sin (φ ⟨0, hn⟩) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.1 ∧ b j = true), Real.cos (φ j) := by
  rw [CliffordCircuit.unitary_eq_layerProd]
  dsimp only [prodCosCircuit]
  rw [prodCosLayer_expectVal_Y0 hn φ n hn le_rfl b hb0]
  congr 2
  ext j
  simp

/-! ### Case-1 Counterexample Disproof for Literal Theorem 1 -/

/-- **Case-1 Disproof of literal Theorem 1 (`\label{thm zero}`, L143–161):** for every `n ≥ 2`,
there exists a 1-parameter, 2-term `CliffordVQA` on `n` qubits with distinct non-identity Pauli
strings and `O(1)` coefficients (`1` and `-(1 - 2^{-n})`) whose total loss has mean `0` and
exponentially vanishing variance `(1/2) * 4^{-n} ≤ 2^{-n}`, yet the Clifford nonzero probabilities
of `L - E[L]`, `∂_0 L`, and `∂_0^2 L` are all identically `1/2`. -/
theorem thm_zero_counterexample_two_paulis {n : ℕ} (hn : 2 ≤ n) :
    ∃ vqa : CliffordVQA n 1 2,
      vqa.observable.pauli 0 ≠ vqa.observable.pauli 1 ∧
      vqa.observable.pauli 0 ≠ (0, 0) ∧
      vqa.observable.pauli 1 ≠ (0, 0) ∧
      (∀ i : Fin 2, (1 / 2 : ℝ) ≤ |vqa.observable.coeff i| ∧ |vqa.observable.coeff i| ≤ 1) ∧
      ∫ φ, vqa.loss φ ∂uniformAnglePiMeasure (Fin 1) = 0 ∧
      variance vqa.loss (uniformAnglePiMeasure (Fin 1)) = (1 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ n ∧
      cliffordProb (fun a : Fin 1 → Fin 4 ↦
        0 < |vqa.loss (cliffordPoint a) - ∫ φ, vqa.loss φ ∂uniformAnglePiMeasure (Fin 1)|) =
        1 / 2 ∧
      cliffordProb (fun a : Fin 1 → Fin 4 ↦
        0 < |partialDeriv 0 vqa.loss (cliffordPoint a)|) = 1 / 2 ∧
      cliffordProb (fun a : Fin 1 → Fin 4 ↦
        0 < |hessianMatrix vqa.loss (cliffordPoint a) 0 0|) = 1 / 2 := by
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  let q0 : Fin n := ⟨0, hn0⟩
  let q1 : Fin n := ⟨1, hn1⟩
  let circ : CliffordCircuit n 1 :=
    { clifford := fun _ ↦ 1
      clifford_mem := fun _ ↦ isCliffordUnitary_one n
      generator := fun _ ↦ (singleBit q0, 0) }
  let obs : PauliObservable n 2 :=
    { coeff := ![1, -(1 - (2 : ℝ)⁻¹ ^ n)]
      pauli := ![(0, singleBit q0), (0, singleBit q0 + singleBit q1)] }
  let vqa : CliffordVQA n 1 2 :=
    { initState := allZeroState n
      initState_stabilizer := isStabilizerState_allZeroState n
      circuit := circ
      observable := obs }
  have hterm : ∀ (b : Fin n → Bool), b q0 = true → ∀ φ : Fin 1 → ℝ,
      expectVal (allZeroState n) (circ.unitary φ) (hermitianPauli (0, b)) = Real.cos (φ 0) := by
    intro b hbq0 φ
    have hunit : circ.unitary φ =
        1 * pauliRotation (hermitianPauli (singleBit q0, 0)) (φ 0) * 1 := by
      rw [CliffordCircuit.unitary_eq_layerProd, cliffordLayerProd_succ, cliffordLayerProd_zero]
      rfl
    have hsymp : sympInner (singleBit q0, 0) (0, b) = true := by
      rw [sympInner_singleX]; exact hbq0
    have hanti : hermitianPauli (singleBit q0, 0) * hermitianPauli (0, b) =
        -(hermitianPauli (0, b) * hermitianPauli (singleBit q0, 0)) := by
      rw [hermitianPauli_mul_comm_or_anticomm, hsymp, signVal_true, Complex.ofReal_neg,
        Complex.ofReal_one, neg_one_smul]
    rcases I_smul_hermitianPauli_mul_of_anticommute hsymp with ⟨s', hs'⟩
    rw [hunit, expectVal_mul_mul]
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [expectVal_eq_re_trace, show allZeroState n *
        (pauliRotation (hermitianPauli (singleBit q0, 0)) (φ 0))ᴴ * hermitianPauli (0, b) *
        pauliRotation (hermitianPauli (singleBit q0, 0)) (φ 0) =
      allZeroState n *
        ((pauliRotation (hermitianPauli (singleBit q0, 0)) (φ 0))ᴴ * hermitianPauli (0, b) *
          pauliRotation (hermitianPauli (singleBit q0, 0)) (φ 0)) by simp only [Matrix.mul_assoc],
      pauliRotation_conj_of_anticommute (hermitianPauli_isHermitian _)
        (hermitianPauli_mul_self _) hanti, hs']
    have hne : singleBit q0 ≠ (0 : Fin n → Bool) := by
      intro h
      have := congrFun h q0
      simp at this
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      trace_allZeroState_mul_hermitianPauli, add_zero, hne, ↓reduceIte, mul_zero, smul_eq_mul,
      mul_one, Complex.ofReal_re]
  have hloss : ∀ φ : Fin 1 → ℝ, vqa.loss φ = (2 : ℝ)⁻¹ ^ n * Real.cos (φ 0) := by
    intro φ
    rw [vqa.loss_eq_sum_termLoss, Fin.sum_univ_two, vqa.termLoss_eq_mul, vqa.termLoss_eq_mul,
      vqa.unweightedTermLoss_eq, vqa.unweightedTermLoss_eq]
    have hq01 : q0 ≠ q1 := by intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    have h0 := hterm (singleBit q0) (singleBit_self q0) φ
    have h1 := hterm (singleBit q0 + singleBit q1) (by
      change xor (singleBit q0 q0) (singleBit q1 q0) = true
      rw [singleBit_self, singleBit_ne hq01]; rfl) φ
    change 1 * expectVal (allZeroState n) (circ.unitary φ) (hermitianPauli (0, singleBit q0)) +
      -(1 - (2 : ℝ)⁻¹ ^ n) * expectVal (allZeroState n) (circ.unitary φ)
        (hermitianPauli (0, singleBit q0 + singleBit q1)) = _
    rw [h0, h1]
    ring
  have hmean : ∫ φ, vqa.loss φ ∂uniformAnglePiMeasure (Fin 1) = 0 := by
    rw [lemma_avg_clifford vqa.loss_isTrigPolyDegOne.toDegTwo]
    have hsum : ∑ a : Fin 1 → Fin 4, vqa.loss (cliffordPoint a) = 0 := by
      have heq : ∑ a : Fin 1 → Fin 4, vqa.loss (cliffordPoint a) =
          ∑ k : Fin 4, (2 : ℝ)⁻¹ ^ n * Real.cos (cliffordAngle k) := by
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ fun a ↦ ?_
        rw [hloss, cliffordPoint_apply]; rfl
      rw [heq, Fin.sum_univ_four]
      have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_two, neg_zero]
      simp [cliffordAngle_zero, cliffordAngle_one, cliffordAngle_two, cliffordAngle_three, hcos3]
    rw [hsum, mul_zero]
  have hvar : variance vqa.loss (uniformAnglePiMeasure (Fin 1)) = (1 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ n := by
    rw [variance_eq_clifford_avg vqa.loss_isTrigPolyDegOne]
    simp only [hmean, sub_zero, Fintype.card_fin, pow_one]
    have heq : ∑ a : Fin 1 → Fin 4, vqa.loss (cliffordPoint a) ^ 2 =
        ∑ k : Fin 4, ((2 : ℝ)⁻¹ ^ n * Real.cos (cliffordAngle k)) ^ 2 := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ fun a ↦ ?_
      rw [hloss, cliffordPoint_apply]; rfl
    rw [heq, Fin.sum_univ_four]
    have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    simp only [cliffordAngle_zero, cliffordAngle_one, cliffordAngle_two, cliffordAngle_three,
      Real.cos_zero, Real.cos_pi_div_two, Real.cos_pi, hcos3]
    have h4 : ((2 : ℝ)⁻¹ ^ n) ^ 2 = (4 : ℝ)⁻¹ ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination (1 / 2 : ℝ) * h4
  have h2n_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have hp_val : cliffordProb (fun a : Fin 1 → Fin 4 ↦
      0 < |vqa.loss (cliffordPoint a) - ∫ φ, vqa.loss φ ∂uniformAnglePiMeasure (Fin 1)|) =
      1 / 2 := by
    rw [cliffordProb_eq_sum_ite]
    simp only [hmean, sub_zero, Fintype.card_fin, pow_one]
    have heq : ∑ a : Fin 1 → Fin 4, (if 0 < |vqa.loss (cliffordPoint a)| then (1 : ℝ) else 0) =
        ∑ k : Fin 4, if 0 < |(2 : ℝ)⁻¹ ^ n * Real.cos (cliffordAngle k)| then (1 : ℝ) else 0 := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ fun a ↦ ?_
      rw [hloss, cliffordPoint_apply]; rfl
    rw [heq, Fin.sum_univ_four]
    have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    simp only [cliffordAngle_zero, cliffordAngle_one, cliffordAngle_two, cliffordAngle_three,
      Real.cos_zero, Real.cos_pi_div_two, Real.cos_pi, hcos3, mul_one, mul_zero, mul_neg,
      abs_neg, abs_zero, lt_irrefl, ↓reduceIte, abs_of_pos h2n_pos, h2n_pos]
    norm_num
  have hgrad_eq : ∀ φ : Fin 1 → ℝ,
      partialDeriv 0 vqa.loss φ = -((2 : ℝ)⁻¹ ^ n) * Real.sin (φ 0) := by
    intro φ
    rw [partialDeriv_eq_paramShift vqa.loss_isTrigPolyDegOne, hloss, hloss]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Real.cos_add_pi_div_two,
      Real.cos_sub_pi_div_two]
    ring
  have hp_grad : cliffordProb (fun a : Fin 1 → Fin 4 ↦
      0 < |partialDeriv 0 vqa.loss (cliffordPoint a)|) = 1 / 2 := by
    rw [cliffordProb_eq_sum_ite]
    simp only [Fintype.card_fin, pow_one]
    have heq : ∑ a : Fin 1 → Fin 4,
        (if 0 < |partialDeriv 0 vqa.loss (cliffordPoint a)| then (1 : ℝ) else 0) =
        ∑ k : Fin 4, if 0 < |-((2 : ℝ)⁻¹ ^ n) * Real.sin (cliffordAngle k)| then (1 : ℝ) else 0 :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ fun a ↦ by
        rw [hgrad_eq, cliffordPoint_apply]; rfl
    rw [heq, Fin.sum_univ_four]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    simp only [cliffordAngle_zero, cliffordAngle_one, cliffordAngle_two, cliffordAngle_three,
      Real.sin_zero, Real.sin_pi_div_two, Real.sin_pi, hsin3, mul_zero, mul_one, mul_neg,
      neg_neg, abs_neg, abs_zero, lt_irrefl, ↓reduceIte, abs_of_pos h2n_pos, h2n_pos]
    norm_num
  have hhess_eq : ∀ φ : Fin 1 → ℝ,
      hessianMatrix vqa.loss φ 0 0 = -((2 : ℝ)⁻¹ ^ n) * Real.cos (φ 0) := by
    intro φ
    rw [hessianMatrix_eq_paramShift vqa.loss_isTrigPolyDegOne, hloss, hloss, hloss, hloss]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    have h1 : φ 0 + Real.pi / 2 + Real.pi / 2 = φ 0 + Real.pi := by ring
    have h2 : φ 0 - Real.pi / 2 + Real.pi / 2 = φ 0 := by ring
    have h3 : φ 0 + Real.pi / 2 - Real.pi / 2 = φ 0 := by ring
    have h4 : φ 0 - Real.pi / 2 - Real.pi / 2 = φ 0 - Real.pi := by ring
    rw [h1, h2, h3, h4, Real.cos_add_pi, Real.cos_sub_pi]
    ring
  have hp_hess : cliffordProb (fun a : Fin 1 → Fin 4 ↦
      0 < |hessianMatrix vqa.loss (cliffordPoint a) 0 0|) = 1 / 2 := by
    rw [cliffordProb_eq_sum_ite]
    simp only [Fintype.card_fin, pow_one]
    have heq : ∑ a : Fin 1 → Fin 4,
        (if 0 < |hessianMatrix vqa.loss (cliffordPoint a) 0 0| then (1 : ℝ) else 0) =
        ∑ k : Fin 4, if 0 < |-((2 : ℝ)⁻¹ ^ n) * Real.cos (cliffordAngle k)| then (1 : ℝ) else 0 :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ fun a ↦ by
        rw [hhess_eq, cliffordPoint_apply]; rfl
    rw [heq, Fin.sum_univ_four]
    have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    simp only [cliffordAngle_zero, cliffordAngle_one, cliffordAngle_two, cliffordAngle_three,
      Real.cos_zero, Real.cos_pi_div_two, Real.cos_pi, hcos3, mul_zero, mul_one, mul_neg,
      neg_neg, abs_neg, abs_zero, lt_irrefl, ↓reduceIte, abs_of_pos h2n_pos, h2n_pos]
    norm_num
  have hq01 : q0 ≠ q1 := by intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  refine ⟨vqa, ?_, ?_, ?_, ?_, hmean, hvar, hp_val, hp_grad, hp_hess⟩
  · intro h
    have hv := congrFun (congrArg Prod.snd h) q1
    change singleBit q0 q1 = xor (singleBit q0 q1) (singleBit q1 q1) at hv
    rw [singleBit_ne hq01.symm, singleBit_self] at hv
    exact Bool.false_ne_true hv
  · intro h
    have hv := congrFun (congrArg Prod.snd h) q0
    change singleBit q0 q0 = false at hv
    rw [singleBit_self] at hv
    exact Bool.false_ne_true hv.symm
  · intro h
    have hv := congrFun (congrArg Prod.snd h) q0
    change xor (singleBit q0 q0) (singleBit q1 q0) = false at hv
    rw [singleBit_self, singleBit_ne hq01] at hv
    exact Bool.false_ne_true hv.symm
  · intro i
    fin_cases i
    · change (1 / 2 : ℝ) ≤ |(1 : ℝ)| ∧ |(1 : ℝ)| ≤ 1
      norm_num
    · change (1 / 2 : ℝ) ≤ |-(1 - (2 : ℝ)⁻¹ ^ n)| ∧ |-(1 - (2 : ℝ)⁻¹ ^ n)| ≤ 1
      have hle : (2 : ℝ)⁻¹ ^ n ≤ 1 / 4 := by
        calc
          (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ 2 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hn
          _ = 1 / 4 := by norm_num
      have hpos : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ n := by linarith
      rw [abs_neg, abs_of_nonneg hpos]
      constructor <;> linarith

/-! ### Appendix B.1 and Appendix B.2 -/

/-- **Appendix B.1 (`\label{app null}`, L416):** the circuit `U(φ) = ∏_k e^{-i X_k φ_k / 2}` with
initial state `|0⟩⟨0|^{⊗ n}` and observable `O = Z_0 ⋯ Z_{n-1}` yields `L(φ) = ∏_k cos(φ_k)`,
has mean `0` and variance `2^{-n}` for `n ≥ 1`, attains extrema `|L(φ)| = 1` iff
`∀ k, |cos φ_k| = 1`, and at every extremum has `∂_k L = 0` and diagonal invertible Hessian
`∇² L(φ) = (-L(φ)) · I` (zero null directions). -/
theorem app_null_example {n : ℕ} (hn : 1 ≤ n) :
    let L : (Fin n → ℝ) → ℝ := fun φ ↦
      expectVal (allZeroState n) ((prodCosCircuit n).unitary φ)
        (hermitianPauli (0, fun _ ↦ true))
    (∀ φ : Fin n → ℝ, L φ = ∏ k : Fin n, Real.cos (φ k)) ∧
    ∫ φ, L φ ∂uniformAnglePiMeasure (Fin n) = 0 ∧
    variance L (uniformAnglePiMeasure (Fin n)) = (2 : ℝ)⁻¹ ^ n ∧
    (∀ φ : Fin n → ℝ, |L φ| = 1 ↔ ∀ k : Fin n, |Real.cos (φ k)| = 1) ∧
    (∀ φ : Fin n → ℝ, |L φ| = 1 →
      (∀ k : Fin n, partialDeriv k L φ = 0) ∧
      hessianMatrix L φ = (-L φ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  intro L
  have hL : ∀ φ : Fin n → ℝ, L φ = ∏ k : Fin n, Real.cos (φ k) := fun φ ↦ by
    simpa [L] using prodCos_expectVal_Z φ (fun _ ↦ true)
  have hL_deg : IsTrigPolyDegOne L :=
    (prodCosCircuit n).expectVal_isTrigPolyDegOne (allZeroState n) _
  have hmean : ∫ φ, L φ ∂uniformAnglePiMeasure (Fin n) = 0 := by
    let k0 : Fin n := ⟨0, hn⟩
    rw [integral_uniformAnglePiMeasure_update hL_deg.toDegTwo k0]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
    have hslice : ∀ t : ℝ,
        L (Function.update φ k0 t) =
          0 + (∏ j ∈ Finset.univ.erase k0, Real.cos (φ j)) * Real.cos t +
            0 * Real.sin t + 0 * Real.cos (2 * t) + 0 * Real.sin (2 * t) := fun t ↦ by
      rw [hL, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0), Function.update_self]
      have hprod : ∏ j ∈ Finset.univ.erase k0, Real.cos (Function.update φ k0 t j) =
          ∏ j ∈ Finset.univ.erase k0, Real.cos (φ j) :=
        Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hprod]; ring
    simp_rw [hslice]
    exact integral_uniformAngleMeasure_trigPolyDegTwo1D
  have hvar : variance L (uniformAnglePiMeasure (Fin n)) = (2 : ℝ)⁻¹ ^ n := by
    rw [variance_eq_clifford_avg hL_deg]
    simp only [hmean, sub_zero, Fintype.card_fin]
    have hcos_sq : ∀ k : Fin 4, Real.cos (cliffordAngle k) ^ 2 =
        if (k = 0 ∨ k = 2) then (1 : ℝ) else 0 := fun k ↦ by
      fin_cases k
      · simp
      · simp
      · simp
      · have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
          rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
            Real.cos_pi_div_two, neg_zero]
        simp [hcos3]
    have hsum : ∑ a : Fin n → Fin 4, L (cliffordPoint a) ^ 2 = (2 : ℝ) ^ n := by
      have hterm : ∀ a : Fin n → Fin 4,
          L (cliffordPoint a) ^ 2 = ∏ k : Fin n, Real.cos (cliffordAngle (a k)) ^ 2 := fun a ↦ by
        rw [hL, Finset.prod_pow]
        simp only [cliffordPoint_apply]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Fin 4) ↦ Real.cos (cliffordAngle x) ^ 2)]
      have h1 : ∑ x : Fin 4, Real.cos (cliffordAngle x) ^ 2 = 2 := by
        simp_rw [hcos_sq]; rw [Fin.sum_univ_four]; norm_num
      simp [h1]
    rw [hsum, inv_pow]
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [h4]; field_simp [h2n]
  have hprod_abs_le : ∀ (φ : Fin n → ℝ) (s : Finset (Fin n)),
      ∏ j ∈ s, |Real.cos (φ j)| ≤ 1 := by
    intro φ s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      calc
        |Real.cos (φ a)| * ∏ j ∈ s, |Real.cos (φ j)|
          ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one (φ a)) ih
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hext : ∀ φ : Fin n → ℝ, |L φ| = 1 ↔ ∀ k : Fin n, |Real.cos (φ k)| = 1 := fun φ ↦ by
    rw [hL, Finset.abs_prod]
    constructor
    · intro h k
      have hprod_le : ∏ j ∈ Finset.univ.erase k, |Real.cos (φ j)| ≤ 1 :=
        hprod_abs_le φ (Finset.univ.erase k)
      have hsplit : |Real.cos (φ k)| * ∏ j ∈ Finset.univ.erase k, |Real.cos (φ j)| = 1 := by
        rw [Finset.mul_prod_erase Finset.univ (fun j ↦ |Real.cos (φ j)|) (Finset.mem_univ k)]
        exact h
      have hge : 1 ≤ |Real.cos (φ k)| := by
        nlinarith [abs_nonneg (Real.cos (φ k)),
          Finset.prod_nonneg (s := Finset.univ.erase k)
            (f := fun j ↦ |Real.cos (φ j)|) (fun j _ ↦ abs_nonneg _)]
      exact le_antisymm (Real.abs_cos_le_one (φ k)) hge
    · intro hall
      simp [hall]
  have hgrad : ∀ (φ : Fin n → ℝ) (k : Fin n),
      partialDeriv k L φ = -Real.sin (φ k) * ∏ j ∈ Finset.univ.erase k, Real.cos (φ j) := by
    intro φ k
    let ek : Fin n → ℝ := Pi.single k (Real.pi / 2)
    rw [partialDeriv_eq_paramShift hL_deg, hL, hL,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    change (1 / 2 : ℝ) *
        (Real.cos ((φ + ek) k) * ∏ j ∈ Finset.univ.erase k, Real.cos ((φ + ek) j) -
          Real.cos ((φ - ek) k) * ∏ j ∈ Finset.univ.erase k, Real.cos ((φ - ek) j)) = _
    have h1 : ∏ j ∈ Finset.univ.erase k, Real.cos ((φ + ek) j) =
        ∏ j ∈ Finset.univ.erase k, Real.cos (φ j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [ek, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
    have h2 : ∏ j ∈ Finset.univ.erase k, Real.cos ((φ - ek) j) =
        ∏ j ∈ Finset.univ.erase k, Real.cos (φ j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [ek, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h1, h2]
    simp only [ek, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Real.cos_add_pi_div_two,
      Real.cos_sub_pi_div_two]
    ring
  refine ⟨hL, hmean, hvar, hext, fun φ hφ ↦ ?_⟩
  have hcos1 := (hext φ).mp hφ
  have hsin0 : ∀ k : Fin n, Real.sin (φ k) = 0 := fun k ↦ by
    have hsq : Real.cos (φ k) ^ 2 = 1 := by
      have := hcos1 k; rw [← sq_abs, this, one_pow]
    have hs : Real.sin (φ k) ^ 2 = 0 := by linarith [Real.cos_sq_add_sin_sq (φ k)]
    exact sq_eq_zero_iff.mp hs
  refine ⟨fun k ↦ by rw [hgrad, hsin0 k, neg_zero, zero_mul], ?_⟩
  ext k l
  let ek : Fin n → ℝ := Pi.single k (Real.pi / 2)
  let el : Fin n → ℝ := Pi.single l (Real.pi / 2)
  rw [hessianMatrix_eq_paramShift hL_deg, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  change (1 / 4 : ℝ) * (L (φ + ek + el) - L (φ + ek - el) - L (φ - ek + el) + L (φ - ek - el)) = _
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte, mul_one, hL]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hr1 : ∏ j ∈ Finset.univ.erase k, Real.cos ((φ + ek + ek) j) =
        ∏ j ∈ Finset.univ.erase k, Real.cos (φ j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [ek, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
    have hr2 : ∏ j ∈ Finset.univ.erase k, Real.cos ((φ + ek - ek) j) =
        ∏ j ∈ Finset.univ.erase k, Real.cos (φ j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [ek, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
    have hr3 : ∏ j ∈ Finset.univ.erase k, Real.cos ((φ - ek + ek) j) =
        ∏ j ∈ Finset.univ.erase k, Real.cos (φ j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [ek, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
    have hr4 : ∏ j ∈ Finset.univ.erase k, Real.cos ((φ - ek - ek) j) =
        ∏ j ∈ Finset.univ.erase k, Real.cos (φ j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [ek, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hr1, hr2, hr3, hr4]
    simp only [ek, el, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    have ha1 : φ k + Real.pi / 2 + Real.pi / 2 = φ k + Real.pi := by ring
    have ha2 : φ k + Real.pi / 2 - Real.pi / 2 = φ k := by ring
    have ha3 : φ k - Real.pi / 2 + Real.pi / 2 = φ k := by ring
    have ha4 : φ k - Real.pi / 2 - Real.pi / 2 = φ k - Real.pi := by ring
    rw [ha1, ha2, ha3, ha4, Real.cos_add_pi, Real.cos_sub_pi]
    ring
  · simp only [hkl, ↓reduceIte, mul_zero, hL]
    have hsplit : ∀ ψ : Fin n → ℝ,
        ∏ j : Fin n, Real.cos (ψ j) =
          Real.cos (ψ k) * Real.cos (ψ l) *
            ∏ j ∈ (Finset.univ.erase k).erase l, Real.cos (ψ j) := fun ψ ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase (Finset.univ.erase k) _
          (Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩), mul_assoc]
    rw [hsplit, hsplit, hsplit, hsplit]
    have hr1 : ∏ j ∈ (Finset.univ.erase k).erase l, Real.cos ((φ + ek + el) j) =
        ∏ j ∈ (Finset.univ.erase k).erase l, Real.cos (φ j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
        have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [ek, el, Pi.single_eq_of_ne hjl, Pi.single_eq_of_ne hjk]
    have hr2 : ∏ j ∈ (Finset.univ.erase k).erase l, Real.cos ((φ + ek - el) j) =
        ∏ j ∈ (Finset.univ.erase k).erase l, Real.cos (φ j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
        have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [ek, el, Pi.single_eq_of_ne hjl, Pi.single_eq_of_ne hjk]
    have hr3 : ∏ j ∈ (Finset.univ.erase k).erase l, Real.cos ((φ - ek + el) j) =
        ∏ j ∈ (Finset.univ.erase k).erase l, Real.cos (φ j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
        have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [ek, el, Pi.single_eq_of_ne hjl, Pi.single_eq_of_ne hjk]
    have hr4 : ∏ j ∈ (Finset.univ.erase k).erase l, Real.cos ((φ - ek - el) j) =
        ∏ j ∈ (Finset.univ.erase k).erase l, Real.cos (φ j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
        have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [ek, el, Pi.single_eq_of_ne hjl, Pi.single_eq_of_ne hjk]
    rw [hr1, hr2, hr3, hr4]
    simp only [ek, el, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hkl, Pi.single_eq_of_ne (Ne.symm hkl), add_zero, sub_zero,
      Real.cos_add_pi_div_two, Real.cos_sub_pi_div_two, hsin0 k, hsin0 l]
    ring

/-- **Appendix B.2 (`\label{app bp der}`, L421):** for `n ≥ 1`, `P = X_0 Z_1 ⋯ Z_{n-1}`, and
`O = Z_0 Z_1 ⋯ Z_{n-1}`, rotating `O` by `e^{-i P π/4}` (angle `π/2`) yields the single-qubit
observable `Y_0`: `e^{i P π/4} O e^{-i P π/4} = Y_0`. -/
theorem app_bp_der_example {n : ℕ} (hn : 1 ≤ n) :
    let q0 : Fin n := ⟨0, hn⟩
    let p : PauliLabel n := (singleBit q0, fun q ↦ decide (q ≠ q0))
    let o : PauliLabel n := (0, fun _ ↦ true)
    let y0 : PauliLabel n := (singleBit q0, singleBit q0)
    (pauliRotation (hermitianPauli p) (Real.pi / 2))ᴴ * hermitianPauli o *
      pauliRotation (hermitianPauli p) (Real.pi / 2) = hermitianPauli y0 := by
  intro q0 p o y0
  have h0 : (0 : Bool) = false := rfl
  have hmul : ∀ x y : Bool, x * y = (x && y) := fun _ _ ↦ rfl
  have hsymp : sympInner p o = true := by
    have h1 : singleBit q0 ⬝ᵥ (fun _ : Fin n ↦ true) = true := by
      rw [dotProduct, Finset.sum_eq_single q0]
      · simp [hmul]
      · intro q _ hq; rw [singleBit_ne hq, hmul, Bool.false_and, h0]
      · intro h; exact (h (Finset.mem_univ q0)).elim
    have h2 : p.2 ⬝ᵥ (0 : Fin n → Bool) = false := by
      rw [dotProduct_zero]; rfl
    rw [sympInner_eq_xor]
    change ((singleBit q0 ⬝ᵥ fun _ : Fin n ↦ true) ^^ (p.2 ⬝ᵥ 0)) = true
    rw [h1, h2, Bool.xor_false]
  have hanti : hermitianPauli p * hermitianPauli o = -(hermitianPauli o * hermitianPauli p) := by
    rw [hermitianPauli_mul_comm_or_anticomm, hsymp, signVal_true, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_smul]
  rw [pauliRotation_conj_of_anticommute (hermitianPauli_isHermitian p)
    (hermitianPauli_mul_self p) hanti, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul]
  have hwp : overlapWeight p.1 p.2 = 0 := by
    have hfilt : (Finset.univ.filter fun q : Fin n ↦ p.1 q && p.2 q) = ∅ := by
      ext q
      by_cases hq : q = q0
      · subst hq; simp [p]
      · simp [p, hq]
    rw [overlapWeight_eq_card, hfilt, Finset.card_empty]
  have hwo : overlapWeight o.1 o.2 = 0 := by
    rw [overlapWeight_eq_card]; simp [o]
  have hwy : overlapWeight y0.1 y0.2 = 1 := by
    have hfilt : (Finset.univ.filter fun q : Fin n ↦ y0.1 q && y0.2 q) = {q0} := by
      ext q
      by_cases hq : q = q0
      · subst hq; simp [y0]
      · simp [y0, hq]
    rw [overlapWeight_eq_card, hfilt, Finset.card_singleton]
  have hzb : p.2 + o.2 = singleBit q0 := by
    funext q
    change xor (decide (q ≠ q0)) true = decide (q = q0)
    by_cases hq : q = q0 <;> simp [hq]
  rw [hermitianPauli_eq_smul, hermitianPauli_eq_smul, hermitianPauli_eq_smul, hwp, hwo, hwy,
    pow_zero, pow_one, one_smul, one_smul, pauliString, pauliString, pauliString, pauliXPow_zero,
    Matrix.one_mul, Matrix.mul_assoc, pauliZPow_mul, hzb]

/-! ### Section 4 Pauli weight-2 counting formulas (line 320) -/

/-- Support weight (number of qubits with non-identity Pauli factor) of a Pauli label `p`. -/
def pauliWeight {n : ℕ} (p : PauliLabel n) : ℕ :=
  (Finset.univ.filter fun q : Fin n ↦ p.1 q || p.2 q).card

/-- Predicate stating that `p` is a nearest-neighbor weight-2 Pauli string supported on `{k, k+1}`
for some `k < n - 1` (Section 4, line 320). -/
def IsNearestNeighborWeightTwo {n : ℕ} (p : PauliLabel n) : Prop :=
  ∃ k : Fin (n - 1),
    (Finset.univ.filter fun q : Fin n ↦ p.1 q || p.2 q) =
      {⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩}

/-- Unfolding characterization of `IsNearestNeighborWeightTwo`. -/
theorem isNearestNeighborWeightTwo_iff {n : ℕ} (p : PauliLabel n) :
    IsNearestNeighborWeightTwo p ↔
      ∃ k : Fin (n - 1),
        (Finset.univ.filter fun q : Fin n ↦ p.1 q || p.2 q) =
          {⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩} := by
  rfl

instance instDecidablePredIsNearestNeighborWeightTwo {n : ℕ} :
    DecidablePred (IsNearestNeighborWeightTwo (n := n)) :=
  fun p ↦ decidable_of_iff (∃ k : Fin (n - 1),
    (Finset.univ.filter fun q : Fin n ↦ p.1 q || p.2 q) =
      {⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩}) (isNearestNeighborWeightTwo_iff p).symm

private theorem card_pauliLabel_with_support {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter fun p : PauliLabel n ↦
      (Finset.univ.filter fun q : Fin n ↦ p.1 q || p.2 q) = S).card = 3 ^ S.card := by
  classical
  let nonId : Finset (Bool × Bool) := {(true, false), (false, true), (true, true)}
  have hnonId_card : nonId.card = 3 := by decide
  have hbij :
      (Finset.univ.filter fun p : PauliLabel n ↦
          (Finset.univ.filter fun q : Fin n ↦ p.1 q || p.2 q) = S).card =
        (Fintype.card (S → {x : Bool × Bool // x ∈ nonId})) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun p hp ↦ fun q : S ↦ ⟨(p.1 q.1, p.2 q.1), by
        have hS : (Finset.univ.filter fun i : Fin n ↦ p.1 i || p.2 i) = S :=
          (Finset.mem_filter.mp hp).2
        have hmem : q.1 ∈ Finset.univ.filter fun i : Fin n ↦ p.1 i || p.2 i := by
          rw [hS]; exact q.2
        have hor : (p.1 q.1 || p.2 q.1) = true := (Finset.mem_filter.mp hmem).2
        cases h1 : p.1 q.1 <;> cases h2 : p.2 q.1 <;> simp [nonId, h1, h2] at hor ⊢⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have hS₁ : (Finset.univ.filter fun i : Fin n ↦ p₁.1 i || p₁.2 i) = S :=
          (Finset.mem_filter.mp hp₁).2
        have hS₂ : (Finset.univ.filter fun i : Fin n ↦ p₂.1 i || p₂.2 i) = S :=
          (Finset.mem_filter.mp hp₂).2
        have hzero : ∀ (p : PauliLabel n) (hS : (Finset.univ.filter fun i ↦ p.1 i || p.2 i) = S)
            (i : Fin n), i ∉ S → p.1 i = false ∧ p.2 i = false := fun p hS i hi ↦ by
          have hor : (p.1 i || p.2 i) = false := by
            by_contra hc
            have ht : (p.1 i || p.2 i) = true := Bool.eq_true_of_not_eq_false hc
            have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ p.1 j || p.2 j :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩
            rw [hS] at hmem
            exact hi hmem
          cases h1 : p.1 i <;> cases h2 : p.2 i <;> rw [h1, h2] at hor <;>
            first | exact ⟨rfl, rfl⟩ | exact absurd hor (by decide)
        ext i
        · by_cases hi : i ∈ S
          · exact congrArg (fun f ↦ (f ⟨i, hi⟩).1.1) h
          · rw [(hzero p₁ hS₁ i hi).1, (hzero p₂ hS₂ i hi).1]
        · by_cases hi : i ∈ S
          · exact congrArg (fun f ↦ (f ⟨i, hi⟩).1.2) h
          · rw [(hzero p₁ hS₁ i hi).2, (hzero p₂ hS₂ i hi).2])
      (fun f _ ↦ by
        refine ⟨(fun i ↦ if hi : i ∈ S then (f ⟨i, hi⟩).1.1 else false,
            fun i ↦ if hi : i ∈ S then (f ⟨i, hi⟩).1.2 else false), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ S
          · simp only [hi, ↓reduceDIte, iff_true]
            have hmem := (f ⟨i, hi⟩).2
            rcases Finset.mem_insert.mp hmem with h | h
            · simp [h]
            · rcases Finset.mem_insert.mp h with h | h
              · simp [h]
              · have h' := Finset.mem_singleton.mp h; simp [h']
          · simp [hi]
        · funext ⟨i, hi⟩
          exact Subtype.ext (by simp [hi]))
  rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hnonId_card]

/-- **Section 4 (line 320):** the number of weight-2 Pauli strings on `n` qubits is
`|P_2| = 9 * C(n, 2) = 9 n (n - 1) / 2`. -/
theorem card_weight_two_pauli (n : ℕ) :
    (Finset.univ.filter fun p : PauliLabel n ↦ pauliWeight p = 2).card = 9 * n.choose 2 ∧
      2 * (Finset.univ.filter fun p : PauliLabel n ↦ pauliWeight p = 2).card = 9 * n * (n - 1) := by
  let supp : PauliLabel n → Finset (Fin n) := fun p ↦
    Finset.univ.filter fun q : Fin n ↦ p.1 q || p.2 q
  have hpart :
      (Finset.univ.filter fun p : PauliLabel n ↦ pauliWeight p = 2).card =
        ∑ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
          (Finset.univ.filter fun p : PauliLabel n ↦ supp p = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      rw [Finset.mem_filter, Finset.mem_biUnion]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ, pauliWeight, supp]
      constructor
      · intro h; exact ⟨supp p, h, rfl⟩
      · rintro ⟨S, hS, rfl⟩; exact hS
    · intro S₁ _ S₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  have h1 : (Finset.univ.filter fun p : PauliLabel n ↦ pauliWeight p = 2).card =
      9 * n.choose 2 := by
    rw [hpart]
    have hterm : ∀ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter fun p : PauliLabel n ↦ supp p = S).card = 9 := fun S hS ↦ by
      have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
      rw [card_pauliLabel_with_support S, hcard]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  refine ⟨h1, ?_⟩
  rw [h1, ← mul_assoc, mul_comm 2 9, mul_assoc, Nat.choose_two_right]
  have heven : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · cases k with
      | zero => simp
      | succ k =>
        refine ⟨(k + 1) * (2 * k + 1), ?_⟩
        have hsub : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
        rw [hsub]; ring
    · exact ⟨(2 * k + 1) * k, by simp; ring⟩
  rw [Nat.mul_div_cancel' heven]
  ring

/-- **Section 4 (line 320):** for `n ≥ 1`, the number of nearest-neighbor weight-2 Pauli strings on
an `n`-qubit chain is `|P_2^{NN}| = 9 (n - 1)`. -/
theorem card_nearest_neighbor_weight_two_pauli {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun p : PauliLabel n ↦ IsNearestNeighborWeightTwo p).card =
      9 * (n - 1) := by
  let supp : PauliLabel n → Finset (Fin n) := fun p ↦
    Finset.univ.filter fun q : Fin n ↦ p.1 q || p.2 q
  let pairSet : Fin (n - 1) → Finset (Fin n) := fun k ↦
    {⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩}
  have hpair_card : ∀ k : Fin (n - 1), (pairSet k).card = 2 := fun k ↦ by
    refine Finset.card_pair ?_
    intro h
    have hv : k.1 = k.1 + 1 := congrArg Fin.val h
    omega
  have hpair_inj : Function.Injective pairSet := by
    intro k₁ k₂ h
    have hmem1 : (⟨k₁.1, by omega⟩ : Fin n) ∈ pairSet k₂ := by
      rw [← h]; simp [pairSet]
    have hmem2 : (⟨k₁.1 + 1, by omega⟩ : Fin n) ∈ pairSet k₂ := by
      rw [← h]; simp [pairSet]
    simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
    · exact Fin.ext (by have := congrArg Fin.val h1; simpa using this)
    · exact Fin.ext (by have := congrArg Fin.val h1; simpa using this)
    · have hv1 : k₁.1 = k₂.1 + 1 := congrArg Fin.val h1
      have hv2 : k₁.1 + 1 = k₂.1 := congrArg Fin.val h2
      omega
    · have hv1 : k₁.1 = k₂.1 + 1 := congrArg Fin.val h1
      have hv2 : k₁.1 + 1 = k₂.1 + 1 := congrArg Fin.val h2
      omega
  have hpart :
      (Finset.univ.filter fun p : PauliLabel n ↦ IsNearestNeighborWeightTwo p).card =
        ∑ k : Fin (n - 1),
          (Finset.univ.filter fun p : PauliLabel n ↦ supp p = pairSet k).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      rw [Finset.mem_filter, Finset.mem_biUnion]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        IsNearestNeighborWeightTwo, supp, pairSet]
    · intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne (hpair_inj ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2))
  rw [hpart]
  have hterm : ∀ k : Fin (n - 1),
      (Finset.univ.filter fun p : PauliLabel n ↦ supp p = pairSet k).card = 9 := fun k ↦ by
    rw [card_pauliLabel_with_support (pairSet k), hpair_card k]; norm_num
  simp [hterm, mul_comm]

end Papers.arxiv_2405_05332

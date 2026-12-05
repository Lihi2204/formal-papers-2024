module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Akherati, Xinmiao Zhang, "Efficient
   Homomorphically Encrypted Convolutional Neural Network Without Rotation", arXiv:2409.05205,
   https://arxiv.org/abs/2409.05205. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2409_05205.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rotation-Free Homomorphic Fully-Connected Layer Evaluation and ReLU-GC Masking

This module formalizes Section III.B (`thm:fc for sparse`, `alg:proposed_fc`, `main.tex:276-346`),
the zero-padding and row-block decomposition extensions (`main.tex:279, 612`, Table III), and
Section III.C ReLU evaluation via Garbled Circuits with additive secret sharing
(`main.tex:356-360`) from Sajjad Akherati and Xinmiao Zhang, *Efficient Homomorphically Encrypted
Convolutional Neural Network Without Rotation* (`arXiv:2409.05205`).

## Main definitions

* `fcInputPoly`, `fcWeightPoly`, `fcBiasPoly`: proposed FC layer polynomial packings `i(X)`,
  `w(X)`, and `b(X)` (`eq:i(x) formula`, `eq:w(x) formula`, `main.tex:285-290`).
* `fcInitServerPoly`, `fcServerEval`, `fcClientEval`, `fcNoisePoly`, `fcProtocolRun`:
  server-client joint FC evaluation protocol of Algorithm 2 (`alg:proposed_fc`, `main.tex:309-332`).
* `fcPadInput`, `fcPadWeight`, `fcPadBias`, `fcRowBlockCount`: zero-padding (`n_i * n_o < N`)
  and row-block decomposition (`n_i * n_o > N`, `main.tex:279, 612`).
* `reluGcProtocolStep`: additive-secret-sharing masking, ReLU Garbled Circuit evaluation, and
  unmasking into the next layer's `c_0`-encryption (`main.tex:356-360`).

## Main results

* `theorem_fc_for_sparse`: **Theorem 1** (`thm:fc for sparse`, `main.tex:290-308`) in
  `Cslib.Negacyclic R (n_i * n_o)`, following the paper's exact split-sum proof via
  `coeffs_mul_eq_sub_sum` (`eq:rho_k formula`).
* `theorem_fc_for_sparse_adjoinRoot`: **Theorem 1** transported directly to Mathlib's quotient
  ring `AdjoinRoot ((X : R[X]) ^ N + 1)` via `Cslib.Crypto.negacyclicEquiv`.
* `fc_literal_N_summation_counterexample`: compiling witness documenting the typographical upper
  summation bound `N - 1` vs. `n_i - 1` in `eq:i(x) formula` (`main.tex:285`).
* `theorem_fc_zero_padded`, `fcRowBlockCount_mul_ge`, `theorem_fc_row_block_decomposition`:
  correctness of zero-padding and row-block decomposition (`main.tex:279, 612`).
* `fcProtocolRun_eq`, `fcProtocolRun_recovers_fcEval`, `fcProtocolRun_first_no_only`:
  end-to-end correctness of Algorithm 2 (`alg:proposed_fc`) and sufficiency of extracting only the
  first `n_o` coefficients (`N + n_o` communication cost, `main.tex:345`).
* `reluGcProtocolStep_eq_encrypt_relu` and `additiveMask_uniform_of_uniform`: exact algebraic
  correctness and perfect one-time-pad hiding of the ReLU-GC additive secret-sharing protocol
  (`main.tex:356-360`).
-/

public section

namespace Papers.arxiv_2409_05205

open Cslib Polynomial
open scoped Matrix

/-! ### FC Layer Polynomial Packings and Theorem 1 (`thm:fc for sparse`) -/

section FcPacking

variable {R : Type*}

/-- Proposed FC input polynomial `i(X) = ∑_{l=0}^{n_i - 1} I_l X^{l * n_o}` in
`R[X] / (X^N + 1)` (`eq:i(x) formula`, `main.tex:285`, with the intended vector-length upper
limit `n_i - 1` matching the proof at `main.tex:299-305`). -/
def fcInputPoly [Ring R] (N ni no : ℕ) (I : Fin ni → R) : Negacyclic R N :=
  ∑ l : Fin ni, I l • negacyclicMonomial N ((l.val * no : ℕ) : ℤ)

/-- Proposed FC weight polynomial
`w(X) = ∑_{k < n_o} W_{k, 0} X^k - ∑_{k < n_o} ∑_{1 ≤ l < n_i} W_{k, n_i - l} X^{l * n_o + k}`
in `R[X] / (X^N + 1)` (`eq:w(x) formula`, `main.tex:286`). -/
def fcWeightPoly [Ring R] {ni no : ℕ} (hni : 0 < ni) (N : ℕ)
    (W : Matrix (Fin no) (Fin ni) R) : Negacyclic R N :=
  (∑ k : Fin no, W k ⟨0, hni⟩ • negacyclicMonomial N (k.val : ℤ)) -
  (∑ k : Fin no, ∑ l : Fin (ni - 1),
    W k ⟨ni - (l.val + 1), by omega⟩ •
      negacyclicMonomial N (((l.val + 1) * no + k.val : ℕ) : ℤ))

/-- FC bias polynomial `b(X) = ∑_{k=0}^{n_o - 1} B_k X^k` in `R[X] / (X^N + 1)`
(`main.tex:290, 316`). -/
def fcBiasPoly [Ring R] {no : ℕ} (N : ℕ) (B : Fin no → R) : Negacyclic R N :=
  ∑ k : Fin no, B k • negacyclicMonomial N (k.val : ℤ)

/-- Exact coefficient characterization of `fcInputPoly`: `i_m = I_j` if `m = j * n_o` and `0`
otherwise (`main.tex:299`). -/
theorem coeffs_fcInputPoly [Ring R] {ni no : ℕ} (hno : 0 < no)
    (I : Fin ni → R) (m : Fin (ni * no)) :
    (fcInputPoly (ni * no) ni no I).coeffs m =
      if m.val % no = 0 then
        I ⟨m.val / no, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq m.isLt (Nat.mul_comm ni no))⟩
      else 0 := by
  simp only [fcInputPoly, Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul,
    Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ l : Fin ni,
      I l * (negacyclicMonomial (R := R) (ni * no) ((l.val * no : ℕ) : ℤ)).coeffs m =
        if m.val = l.val * no then I l else 0 := by
    intro l
    have hlt : l.val * no < ni * no := Nat.mul_lt_mul_of_pos_right l.isLt hno
    rw [coeffs_negacyclicMonomial_nat_of_lt hlt]
    split_ifs <;> simp
  simp_rw [hterm]
  split_ifs with hmod
  · have hq_lt : m.val / no < ni :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq m.isLt (Nat.mul_comm ni no))
    have hmul : m.val = (m.val / no) * no := by
      have h := Nat.div_add_mod m.val no
      rw [hmod, add_zero, Nat.mul_comm] at h
      exact h.symm
    rw [Finset.sum_eq_single (⟨m.val / no, hq_lt⟩ : Fin ni)]
    · rw [ite_eq_left hmul]
    · intro l _ hl
      have hne : m.val ≠ l.val * no := by
        intro heq
        apply hl
        ext
        dsimp
        rw [heq, Nat.mul_div_cancel _ hno]
      rw [ite_eq_right hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : m.val ≠ l.val * no := by
      intro heq
      apply hmod
      rw [heq, Nat.mul_mod_left]
    rw [ite_eq_right hne]

/-- At degree `j * n_o`, `fcInputPoly` has coefficient `I j` (`main.tex:303`). -/
theorem coeffs_fcInputPoly_mul [Ring R] {ni no : ℕ} (hno : 0 < no)
    (I : Fin ni → R) (j : Fin ni) :
    (fcInputPoly (ni * no) ni no I).coeffs
        ⟨j.val * no, Nat.mul_lt_mul_of_pos_right j.isLt hno⟩ = I j := by
  rw [coeffs_fcInputPoly hno]
  have hmod : (j.val * no) % no = 0 := Nat.mul_mod_left j.val no
  simp only [hmod, ↓reduceIte]
  congr 1
  ext
  exact Nat.mul_div_cancel j.val hno

/-- For `1 ≤ m < n_o`, the `m`-th coefficient of `fcInputPoly` vanishes (`main.tex:299`). -/
theorem coeffs_fcInputPoly_eq_zero_of_lt [Ring R] {ni no m : ℕ} (hni : 0 < ni) (hno : 0 < no)
    (hm_pos : 0 < m) (hm_lt : m < no) (I : Fin ni → R) :
    (fcInputPoly (ni * no) ni no I).coeffs
        ⟨m, lt_of_lt_of_le hm_lt (Nat.le_mul_of_pos_left no hni)⟩ = 0 := by
  rw [coeffs_fcInputPoly hno]
  have hmod : m % no ≠ 0 := by
    rw [Nat.mod_eq_of_lt hm_lt]
    omega
  simp [hmod]

/-- For `k < n_o`, the `k`-th coefficient of `fcWeightPoly` is `W k 0` (`main.tex:299`). -/
theorem coeffs_fcWeightPoly_lt [Ring R] {ni no : ℕ} (hni : 0 < ni)
    (W : Matrix (Fin no) (Fin ni) R) (k : Fin no) :
    (fcWeightPoly hni (ni * no) W).coeffs
        ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_mul_of_pos_left no hni)⟩ = W k ⟨0, hni⟩ := by
  have hk_lt : k.val < ni * no := lt_of_lt_of_le k.isLt (Nat.le_mul_of_pos_left no hni)
  simp only [fcWeightPoly, Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_sum,
    Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
  have hfirst :
      (∑ k' : Fin no,
          W k' ⟨0, hni⟩ *
            (negacyclicMonomial (R := R) (ni * no) (k'.val : ℤ)).coeffs ⟨k.val, hk_lt⟩) =
        W k ⟨0, hni⟩ := by
    rw [Finset.sum_eq_single k]
    · rw [coeffs_negacyclicMonomial_nat_of_lt hk_lt]
      simp
    · intro k' _ hk'
      have hk'_lt : k'.val < ni * no := lt_of_lt_of_le k'.isLt (Nat.le_mul_of_pos_left no hni)
      rw [coeffs_negacyclicMonomial_nat_of_lt hk'_lt]
      have hne : k.val ≠ k'.val := fun h ↦ hk' (Fin.ext h.symm)
      rw [ite_eq_right hne, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsecond :
      (∑ k' : Fin no, ∑ l : Fin (ni - 1),
          W k' ⟨ni - (l.val + 1), by omega⟩ *
            (negacyclicMonomial (R := R) (ni * no)
              (((l.val + 1) * no + k'.val : ℕ) : ℤ)).coeffs ⟨k.val, hk_lt⟩) = 0 := by
    refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    have hdeg_lt : (l.val + 1) * no + k'.val < ni * no := by
      have h1 : l.val + 2 ≤ ni := by omega
      have h2 : k'.val < no := k'.isLt
      nlinarith
    rw [coeffs_negacyclicMonomial_nat_of_lt hdeg_lt]
    have hne : k.val ≠ (l.val + 1) * no + k'.val := by
      have h1 : no ≤ (l.val + 1) * no := Nat.le_mul_of_pos_left no (Nat.succ_pos l.val)
      have := k.isLt
      omega
    rw [ite_eq_right hne, mul_zero]
  rw [hfirst, hsecond, sub_zero]

/-- For `1 ≤ j < n_i` and `k < n_o`, the `((n_i - j) * n_o + k)`-th coefficient of
`fcWeightPoly` equals `-W k j` (`main.tex:303`). -/
theorem coeffs_fcWeightPoly_shifted [Ring R] {ni no : ℕ} (hni : 0 < ni)
    (W : Matrix (Fin no) (Fin ni) R) (k : Fin no) (j : Fin ni) (hj : 1 ≤ j.val) :
    (fcWeightPoly hni (ni * no) W).coeffs
        ⟨(ni - j.val) * no + k.val, by
          have h1 : ni - j.val + 1 ≤ ni := by omega
          have h2 : k.val < no := k.isLt
          nlinarith⟩ = -W k j := by
  have hidx_lt : (ni - j.val) * no + k.val < ni * no := by
    have h1 : ni - j.val + 1 ≤ ni := by omega
    have h2 : k.val < no := k.isLt
    nlinarith
  simp only [fcWeightPoly, Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_sum,
    Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
  have hfirst :
      (∑ k' : Fin no,
          W k' ⟨0, hni⟩ *
            (negacyclicMonomial (R := R) (ni * no) (k'.val : ℤ)).coeffs
              ⟨(ni - j.val) * no + k.val, hidx_lt⟩) = 0 := by
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    have hk'_lt : k'.val < ni * no := lt_of_lt_of_le k'.isLt (Nat.le_mul_of_pos_left no hni)
    rw [coeffs_negacyclicMonomial_nat_of_lt hk'_lt]
    have hne : (ni - j.val) * no + k.val ≠ k'.val := by
      have h1 : 1 ≤ ni - j.val := by omega
      have h2 : no ≤ (ni - j.val) * no := Nat.le_mul_of_pos_left no h1
      have := k'.isLt
      omega
    rw [ite_eq_right hne, mul_zero]
  have hsecond :
      (∑ k' : Fin no, ∑ l : Fin (ni - 1),
          W k' ⟨ni - (l.val + 1), by omega⟩ *
            (negacyclicMonomial (R := R) (ni * no)
              (((l.val + 1) * no + k'.val : ℕ) : ℤ)).coeffs
                ⟨(ni - j.val) * no + k.val, hidx_lt⟩) = W k j := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single (⟨ni - j.val - 1, by omega⟩ : Fin (ni - 1))]
      · have hdeg_lt : (ni - j.val - 1 + 1) * no + k.val < ni * no := by
          have : ni - j.val - 1 + 1 = ni - j.val := by omega
          rw [this]; exact hidx_lt
        rw [coeffs_negacyclicMonomial_nat_of_lt hdeg_lt]
        have heq_deg : (ni - j.val) * no + k.val = (ni - j.val - 1 + 1) * no + k.val := by
          have : ni - j.val - 1 + 1 = ni - j.val := by omega
          rw [this]
        have hj_eq : (⟨ni - (ni - j.val - 1 + 1), by omega⟩ : Fin ni) = j := by
          ext; dsimp; omega
        rw [ite_eq_left heq_deg, mul_one, hj_eq]
      · intro l _ hl
        have hdeg_lt : (l.val + 1) * no + k.val < ni * no := by
          have h1 : l.val + 2 ≤ ni := by omega
          have h2 : k.val < no := k.isLt
          nlinarith
        rw [coeffs_negacyclicMonomial_nat_of_lt hdeg_lt]
        have hne : (ni - j.val) * no + k.val ≠ (l.val + 1) * no + k.val := by
          intro heq
          have hmul : (ni - j.val) * no = (l.val + 1) * no := by omega
          have hno_pos : 0 < no := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
          have hq : ni - j.val = l.val + 1 := Nat.eq_of_mul_eq_mul_right hno_pos hmul
          apply hl
          ext; dsimp; omega
        rw [ite_eq_right hne, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hdeg_lt : (l.val + 1) * no + k'.val < ni * no := by
        have h1 : l.val + 2 ≤ ni := by omega
        have h2 : k'.val < no := k'.isLt
        nlinarith
      rw [coeffs_negacyclicMonomial_nat_of_lt hdeg_lt]
      have hne : (ni - j.val) * no + k.val ≠ (l.val + 1) * no + k'.val := by
        intro heq
        have hmod := congrArg (· % no) heq
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt k'.isLt] at hmod
        exact hk' (Fin.ext hmod.symm)
      rw [ite_eq_right hne, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hfirst, hsecond, zero_sub]

/-- For `k < n_o ≤ N`, the `k`-th coefficient of `fcBiasPoly` is `B k` (`main.tex:290`). -/
theorem coeffs_fcBiasPoly_lt [Ring R] {N no : ℕ} (hnoN : no ≤ N)
    (B : Fin no → R) (k : Fin no) :
    (fcBiasPoly N B).coeffs ⟨k.val, lt_of_lt_of_le k.isLt hnoN⟩ = B k := by
  have hk_lt : k.val < N := lt_of_lt_of_le k.isLt hnoN
  simp only [fcBiasPoly, Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · rw [coeffs_negacyclicMonomial_nat_of_lt hk_lt]
    simp
  · intro k' _ hk'
    have hk'_lt : k'.val < N := lt_of_lt_of_le k'.isLt hnoN
    rw [coeffs_negacyclicMonomial_nat_of_lt hk'_lt]
    have hne : k.val ≠ k'.val := fun h ↦ hk' (Fin.ext h.symm)
    rw [ite_eq_right hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Matrix-Vector Product Recovery (`main.tex:292-306`)**: for `0 < n_i`, `0 < n_o`,
`N = n_i * n_o`, and `k < n_o`, the `k`-th coefficient of `i(X) * w(X) mod (X^N + 1)` equals
`(W *ᵥ I) k`, proved directly via the paper's split-sum formula `eq:rho_k formula`. -/
theorem coeffs_fcInputPoly_mul_weightPoly [CommRing R] {ni no : ℕ} (hni : 0 < ni) (hno : 0 < no)
    (W : Matrix (Fin no) (Fin ni) R) (I : Fin ni → R) (k : Fin no) :
    (fcInputPoly (ni * no) ni no I * fcWeightPoly hni (ni * no) W).coeffs
        ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_mul_of_pos_left no hni)⟩ =
      (W *ᵥ I) k := by
  have hk_lt : k.val < ni * no := lt_of_lt_of_le k.isLt (Nat.le_mul_of_pos_left no hni)
  rw [coeffs_mul_eq_sub_sum]
  -- Step 1: First sum `0 ≤ l ≤ k < n_o` collapses to `l = 0`, giving `I_0 * W_{k, 0}`.
  have hsum1 :
      (∑ l ∈ (Finset.Icc 0 k.val).attach,
          (fcInputPoly (ni * no) ni no I).coeffs
            ⟨l.1, by have := (Finset.mem_Icc.mp l.2).2; omega⟩ *
          (fcWeightPoly hni (ni * no) W).coeffs ⟨k.val - l.1, by omega⟩) =
        I ⟨0, hni⟩ * W k ⟨0, hni⟩ := by
    rw [Finset.sum_eq_single (⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩ :
        { x // x ∈ Finset.Icc 0 k.val })]
    · have hi0 : (fcInputPoly (ni * no) ni no I).coeffs ⟨0, by positivity⟩ = I ⟨0, hni⟩ := by
        simpa using coeffs_fcInputPoly_mul hno I ⟨0, hni⟩
      have hw0 : (fcWeightPoly hni (ni * no) W).coeffs ⟨k.val - 0, by omega⟩ = W k ⟨0, hni⟩ := by
        simpa using coeffs_fcWeightPoly_lt hni W k
      dsimp only
      rw [show (⟨0, by omega⟩ : Fin (ni * no)) = ⟨0, by positivity⟩ from rfl, hi0, hw0]
    · intro l _ hl
      have hl_pos : 0 < l.1 := by
        have hne : l.1 ≠ 0 := fun h ↦ hl (Subtype.ext h)
        omega
      have hl_lt : l.1 < no := lt_of_le_of_lt (Finset.mem_Icc.mp l.2).2 k.isLt
      have hzero := coeffs_fcInputPoly_eq_zero_of_lt hni hno hl_pos hl_lt I
      convert zero_mul _ using 2
    · intro h
      exact absurd (Finset.mem_attach _ _) h
  -- Step 2: Second sum `k < l < N` retains only `l = j * n_o` for `1 ≤ j < n_i`,
  -- giving `∑_{j=1}^{n_i - 1} I_j * (-W_{k, j})`.
  have hq_pos_of_mem : ∀ l : { x // x ∈ Finset.Ioo k.val (ni * no) },
      l.1 % no = 0 → 0 < l.1 / no := by
    intro l hmod
    have hmem := Finset.mem_Ioo.mp l.2
    have hdiv := Nat.div_add_mod l.1 no
    rw [hmod, add_zero] at hdiv
    by_contra h0
    have hq0 : l.1 / no = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, mul_zero] at hdiv
    have hpos : 0 < l.1 := lt_of_le_of_lt (Nat.zero_le _) hmem.1
    omega
  have hsum2 :
      (∑ l ∈ (Finset.Ioo k.val (ni * no)).attach,
          (fcInputPoly (ni * no) ni no I).coeffs ⟨l.1, (Finset.mem_Ioo.mp l.2).2⟩ *
          (fcWeightPoly hni (ni * no) W).coeffs
            ⟨ni * no - l.1 + k.val, by have := (Finset.mem_Ioo.mp l.2).1; omega⟩) =
        ∑ j : Fin (ni - 1), I ⟨j.val + 1, by omega⟩ * (-W k ⟨j.val + 1, by omega⟩) := by
    have hfilt :
        (∑ l ∈ (Finset.Ioo k.val (ni * no)).attach,
            (fcInputPoly (ni * no) ni no I).coeffs ⟨l.1, (Finset.mem_Ioo.mp l.2).2⟩ *
            (fcWeightPoly hni (ni * no) W).coeffs
              ⟨ni * no - l.1 + k.val, by have := (Finset.mem_Ioo.mp l.2).1; omega⟩) =
          ∑ l ∈ (Finset.Ioo k.val (ni * no)).attach with l.1 % no = 0,
            (fcInputPoly (ni * no) ni no I).coeffs ⟨l.1, (Finset.mem_Ioo.mp l.2).2⟩ *
            (fcWeightPoly hni (ni * no) W).coeffs
              ⟨ni * no - l.1 + k.val, by have := (Finset.mem_Ioo.mp l.2).1; omega⟩ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with hmod
      · rfl
      · rw [coeffs_fcInputPoly hno, ite_eq_right hmod, zero_mul]
    rw [hfilt]
    refine Finset.sum_bij
      (fun l hl ↦ ⟨l.1 / no - 1, by
        have hmem := Finset.mem_Ioo.mp l.2
        have hmod : l.1 % no = 0 := (Finset.mem_filter.mp hl).2
        have hq_lt : l.1 / no < ni :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hmem.2 (Nat.mul_comm ni no))
        have hq_pos := hq_pos_of_mem l hmod
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro l₁ hl₁ l₂ hl₂ heq
      have hmod₁ : l₁.1 % no = 0 := (Finset.mem_filter.mp hl₁).2
      have hmod₂ : l₂.1 % no = 0 := (Finset.mem_filter.mp hl₂).2
      have hq₁_pos := hq_pos_of_mem l₁ hmod₁
      have hq₂_pos := hq_pos_of_mem l₂ hmod₂
      have hq_eq : l₁.1 / no = l₂.1 / no := by
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
      have hd₁ := Nat.div_add_mod l₁.1 no
      have hd₂ := Nat.div_add_mod l₂.1 no
      rw [hmod₁, add_zero] at hd₁
      rw [hmod₂, add_zero] at hd₂
      exact Subtype.ext (by rw [← hd₁, ← hd₂, hq_eq])
    · intro j _
      have hj_mem : (j.val + 1) * no ∈ Finset.Ioo k.val (ni * no) := by
        refine Finset.mem_Ioo.mpr ⟨?_, ?_⟩
        · have h1 : no ≤ (j.val + 1) * no := Nat.le_mul_of_pos_left no (Nat.succ_pos j.val)
          exact lt_of_lt_of_le k.isLt h1
        · exact Nat.mul_lt_mul_of_pos_right (by omega : j.val + 1 < ni) hno
      refine ⟨⟨(j.val + 1) * no, hj_mem⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Nat.mul_mod_left _ _⟩, ?_⟩
      ext
      dsimp
      rw [Nat.mul_div_cancel _ hno]
      omega
    · intro l hl
      have hmem := Finset.mem_Ioo.mp l.2
      have hmod : l.1 % no = 0 := (Finset.mem_filter.mp hl).2
      have hq_lt : l.1 / no < ni :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hmem.2 (Nat.mul_comm ni no))
      have hq_pos : 1 ≤ l.1 / no := hq_pos_of_mem l hmod
      have hl_eq : l.1 = (l.1 / no) * no := by
        have hdiv := Nat.div_add_mod l.1 no
        rw [hmod, add_zero, Nat.mul_comm] at hdiv
        exact hdiv.symm
      have hi_eq : (fcInputPoly (ni * no) ni no I).coeffs ⟨l.1, hmem.2⟩ =
          I ⟨l.1 / no - 1 + 1, by omega⟩ := by
        rw [coeffs_fcInputPoly hno, ite_eq_left hmod]
        congr 1; ext; dsimp; omega
      have hlt_sub : ni * no - l.1 + k.val < ni * no := by
        have := hmem.1
        have := hmem.2
        omega
      have hw_eq : (fcWeightPoly hni (ni * no) W).coeffs
          ⟨ni * no - l.1 + k.val, hlt_sub⟩ = -W k ⟨l.1 / no - 1 + 1, by omega⟩ := by
        have hw := coeffs_fcWeightPoly_shifted hni W k
          ⟨l.1 / no - 1 + 1, by omega⟩ (by dsimp; omega)
        convert hw using 2
        ext
        dsimp
        have hq_eq : l.1 / no - 1 + 1 = l.1 / no := by omega
        rw [hq_eq, Nat.sub_mul, ← hl_eq]
      rw [hi_eq, hw_eq]
  -- Step 3: Combine `I_0 * W_{k, 0} - ∑_{j=1}^{n_i - 1} I_j * (-W_{k, j}) = ∑ W_{k, j} * I_j`.
  rw [hsum1, hsum2]
  simp only [mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add, Matrix.mulVec, dotProduct]
  have hsplit_ni :
      (∑ j : Fin ni, W k j * I j) =
        W k ⟨0, hni⟩ * I ⟨0, hni⟩ +
          ∑ j : Fin (ni - 1), W k ⟨j.val + 1, by omega⟩ * I ⟨j.val + 1, by omega⟩ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hni⟩ : Fin ni))]
    congr 1
    refine Finset.sum_bij (fun j hj ↦ ⟨j.val - 1, by
      have hne : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ heq
      have hne₁ : j₁.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj₁).1 (Fin.ext h)
      have hne₂ : j₂.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj₂).1 (Fin.ext h)
      have hv := congrArg Fin.val heq
      dsimp at hv
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨j.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      · ext; simp
    · intro j hj
      have hne : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hj_eq : (⟨j.val - 1 + 1, by omega⟩ : Fin ni) = j := Fin.ext (by dsimp; omega)
      simp only [hj_eq]
  rw [hsplit_ni, mul_comm (I ⟨0, hni⟩)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Theorem 1 (`thm:fc for sparse`, `main.tex:290-308`)**:
for an FC layer with `n_i > 0` inputs, `n_o > 0` outputs, and `N = n_i * n_o`, the `k`-th output
`R_k = (W *ᵥ I + B)_k` equals the `k`-th coefficient of `(i(X) * w(X) + b(X)) mod (X^N + 1)`. -/
theorem theorem_fc_for_sparse [CommRing R] {ni no : ℕ} (hni : 0 < ni) (hno : 0 < no)
    (W : Matrix (Fin no) (Fin ni) R) (I : Fin ni → R) (B : Fin no → R) (k : Fin no) :
    (fcInputPoly (ni * no) ni no I * fcWeightPoly hni (ni * no) W +
        fcBiasPoly (ni * no) B).coeffs
        ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_mul_of_pos_left no hni)⟩ =
      fcEval W I B k := by
  rw [Negacyclic.coeffs_add, Pi.add_apply,
    coeffs_fcInputPoly_mul_weightPoly hni hno W I k,
    coeffs_fcBiasPoly_lt (Nat.le_mul_of_pos_left no hni) B k,
    fcEval_apply, Matrix.mulVec, dotProduct]

/-- **Theorem 1 in Mathlib's `AdjoinRoot (X^N + 1)` (`thm:fc for sparse`, `main.tex:290-291`)**:
constructing `i(X)`, `w(X)`, `b(X)` directly in `AdjoinRoot ((X : R[X]) ^ (n_i * n_o) + 1)` via
powers of `α = AdjoinRoot.root (X^N + 1)` and reading coefficients via
`Cslib.Crypto.negacyclicEquiv` recovers `R_k = (W *ᵥ I + B)_k` for every `k < n_o`. -/
theorem theorem_fc_for_sparse_adjoinRoot [CommRing R] [Nontrivial R] {ni no : ℕ}
    (hni : 0 < ni) (hno : 0 < no)
    (W : Matrix (Fin no) (Fin ni) R) (I : Fin ni → R) (B : Fin no → R) (k : Fin no) :
    let N := ni * no
    let hN : N ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hni) (Nat.ne_of_gt hno)
    let α : AdjoinRoot ((X : R[X]) ^ N + 1) := AdjoinRoot.root ((X : R[X]) ^ N + 1)
    let iA := ∑ l : Fin ni, algebraMap R _ (I l) * α ^ (l.val * no)
    let wA :=
      (∑ j : Fin no, algebraMap R _ (W j ⟨0, hni⟩) * α ^ j.val) -
      (∑ j : Fin no, ∑ l : Fin (ni - 1),
        algebraMap R _ (W j ⟨ni - (l.val + 1), by omega⟩) * α ^ ((l.val + 1) * no + j.val))
    let bA := ∑ j : Fin no, algebraMap R _ (B j) * α ^ j.val
    ((Cslib.Crypto.negacyclicEquiv (R := R) hN).symm (iA * wA + bA)).coeffs
        ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_mul_of_pos_left no hni)⟩ =
      fcEval W I B k := by
  intro N hN α iA wA bA
  have hi : Cslib.Crypto.negacyclicEquiv (R := R) hN (fcInputPoly N ni no I) = iA := by
    simp only [fcInputPoly, iA, α, map_sum, Algebra.smul_def, map_mul, AlgEquiv.commutes,
      negacyclicEquiv_negacyclicMonomial_nat hN]
  have hw : Cslib.Crypto.negacyclicEquiv (R := R) hN (fcWeightPoly hni N W) = wA := by
    simp only [fcWeightPoly, wA, α, map_sub, map_sum, Algebra.smul_def, map_mul,
      AlgEquiv.commutes, negacyclicEquiv_negacyclicMonomial_nat hN]
  have hb : Cslib.Crypto.negacyclicEquiv (R := R) hN (fcBiasPoly N B) = bA := by
    simp only [fcBiasPoly, bA, α, map_sum, Algebra.smul_def, map_mul, AlgEquiv.commutes,
      negacyclicEquiv_negacyclicMonomial_nat hN]
  rw [← hi, ← hw, ← hb, ← map_mul, ← map_add, AlgEquiv.symm_apply_apply]
  exact theorem_fc_for_sparse hni hno W I B k

/-- **Formalization Note witness (`eq:i(x) formula`, `main.tex:285`)**:
if `eq:i(x) formula` were literally summed over `0 ≤ l < N = 4` on an arbitrary `Fin 4 → ℤ`
vector with a nonzero entry at `l = n_i = 2`, the term `X^{2 * 2} = X^4 = -1 mod (X^4 + 1)`
wraps around and alters the `X^0` coefficient, refuting Theorem 1 unless the upper summation limit
is `n_i - 1` (as used in the proof at `main.tex:299-305`). -/
theorem fc_literal_N_summation_counterexample :
    ∃ (I_ext : Fin 4 → ℤ) (W : Matrix (Fin 2) (Fin 2) ℤ) (B : Fin 2 → ℤ),
      let i_lit : Negacyclic ℤ 4 :=
        ∑ l : Fin 4, I_ext l • negacyclicMonomial 4 ((l.val * 2 : ℕ) : ℤ)
      (i_lit * fcWeightPoly (ni := 2) (no := 2) (by omega) 4 W + fcBiasPoly 4 B).coeffs
          ⟨0, by omega⟩ ≠
        fcEval W (fun j : Fin 2 ↦ I_ext ⟨j.val, by omega⟩) B ⟨0, by omega⟩ := by
  refine ⟨fun l ↦ if l.val = 2 then 1 else 0, 1, 0, ?_⟩
  dsimp only
  intro h
  have hcalc :
      ((∑ l : Fin 4,
          (if l.val = 2 then (1 : ℤ) else 0) •
            negacyclicMonomial (R := ℤ) 4 ((l.val * 2 : ℕ) : ℤ)) *
        fcWeightPoly (ni := 2) (no := 2) (by omega) 4 (1 : Matrix (Fin 2) (Fin 2) ℤ) +
        fcBiasPoly 4 (0 : Fin 2 → ℤ)).coeffs ⟨0, by omega⟩ = -1 := by
    have hi :
        (∑ l : Fin 4,
          (if l.val = 2 then (1 : ℤ) else 0) •
            negacyclicMonomial (R := ℤ) 4 ((l.val * 2 : ℕ) : ℤ)) = -1 := by
      rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin 4)]
      · simpa using negacyclicMonomial_self (R := ℤ) (N := 4) (by omega)
      · intro l _ hl
        have hne : l.val ≠ 2 := fun heq ↦ hl (Fin.ext heq)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hb : fcBiasPoly (R := ℤ) (no := 2) 4 (0 : Fin 2 → ℤ) = 0 := by
      simp [fcBiasPoly]
    rw [hi, hb, add_zero, neg_one_mul, Negacyclic.coeffs_neg, Pi.neg_apply,
      coeffs_fcWeightPoly_lt (by omega) (1 : Matrix (Fin 2) (Fin 2) ℤ) ⟨0, by omega⟩]
    simp
  have hrhs :
      fcEval (1 : Matrix (Fin 2) (Fin 2) ℤ)
        (fun j : Fin 2 ↦ if j.val = 2 then (1 : ℤ) else 0) (0 : Fin 2 → ℤ) ⟨0, by omega⟩ = 0 := by
    rw [fcEval_apply]
    simp only [Pi.zero_apply, add_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have : j.val ≠ 2 := by omega
    simp [this]
  rw [hcalc, hrhs] at h
  omega

end FcPacking

/-! ### Zero-Padding (`n_i * n_o < N`) and Row-Block Decomposition (`n_i * n_o > N`) -/

section FcExtensions

variable {R : Type*}

/-- Zero-pad an input vector `I : Fin n_i → R` to length `n_i' ≥ n_i` (`main.tex:279`). -/
def fcPadInput [Zero R] {ni ni' : ℕ} (I : Fin ni → R) (j : Fin ni') : R :=
  if h : j.val < ni then I ⟨j.val, h⟩ else 0

/-- Zero-pad a weight matrix `W : Matrix (Fin n_o) (Fin n_i) R` to size `n_o' × n_i'`
(`main.tex:279`). -/
def fcPadWeight [Zero R] {ni no ni' no' : ℕ} (W : Matrix (Fin no) (Fin ni) R) :
    Matrix (Fin no') (Fin ni') R :=
  Matrix.of fun k j ↦
    if hk : k.val < no then
      if hj : j.val < ni then W ⟨k.val, hk⟩ ⟨j.val, hj⟩ else 0
    else 0

/-- Zero-pad a bias vector `B : Fin n_o → R` to length `n_o' ≥ n_o` (`main.tex:279`). -/
def fcPadBias [Zero R] {no no' : ℕ} (B : Fin no → R) (k : Fin no') : R :=
  if h : k.val < no then B ⟨k.val, h⟩ else 0

/-- **Zero-Padding Correctness (`main.tex:279`)**: when `n_i ≤ n_i'`, `n_o ≤ n_o'`, and
`N = n_i' * n_o'`, applying Theorem 1 to the zero-padded FC layer recovers `(W *ᵥ I + B)_k`
for every `k < n_o`. -/
theorem theorem_fc_zero_padded [CommRing R] {ni no ni' no' : ℕ}
    (hni' : 0 < ni') (hno' : 0 < no') (hle_i : ni ≤ ni') (hle_o : no ≤ no')
    (W : Matrix (Fin no) (Fin ni) R) (I : Fin ni → R) (B : Fin no → R) (k : Fin no) :
    (fcInputPoly (ni' * no') ni' no' (fcPadInput (ni' := ni') I) *
        fcWeightPoly hni' (ni' * no') (fcPadWeight (ni' := ni') (no' := no') W) +
        fcBiasPoly (ni' * no') (fcPadBias (no' := no') B)).coeffs
        ⟨k.val, lt_of_lt_of_le (lt_of_lt_of_le k.isLt hle_o) (Nat.le_mul_of_pos_left no' hni')⟩ =
      fcEval W I B k := by
  have hk' : k.val < no' := lt_of_lt_of_le k.isLt hle_o
  have h := theorem_fc_for_sparse hni' hno'
    (fcPadWeight (ni' := ni') (no' := no') W) (fcPadInput (ni' := ni') I)
    (fcPadBias (no' := no') B) ⟨k.val, hk'⟩
  rw [h, fcEval_apply, fcEval_apply]
  congr 1
  · have hsum_filt :
        (∑ l : Fin ni', fcPadWeight (ni' := ni') (no' := no') W ⟨k.val, hk'⟩ l *
            fcPadInput (ni' := ni') I l) =
          ∑ l : Fin ni' with l.val < ni,
            fcPadWeight (ni' := ni') (no' := no') W ⟨k.val, hk'⟩ l *
              fcPadInput (ni' := ni') I l := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with hl
      · rfl
      · simp [fcPadInput, hl]
    rw [hsum_filt]
    refine Finset.sum_bij (fun l hl ↦ ⟨l.val, (Finset.mem_filter.mp hl).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro l₁ _ l₂ _ heq
      exact Fin.ext (congrArg (fun x : Fin ni ↦ x.val) heq)
    · intro j _
      exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hle_i⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by ext; rfl⟩
    · intro l hl
      have hl_lt : l.val < ni := (Finset.mem_filter.mp hl).2
      simp [fcPadWeight, fcPadInput, k.isLt, hl_lt]
  · simp [fcPadBias, k.isLt]

/-- Number of weight polynomials `⌈n_o / ⌊N / n_i⌋⌉` needed to pack all `n_o` rows of an FC
weight matrix when `⌊N / n_i⌋` rows fit into one polynomial (`main.tex:612`, Table III). -/
def fcRowBlockCount (N ni no : ℕ) : ℕ :=
  (no + (N / ni) - 1) / (N / ni)

/-- `⌈n_o / ⌊N / n_i⌋⌉` blocks of `⌊N / n_i⌋` rows cover all `n_o` output neurons whenever
`⌊N / n_i⌋ > 0` (`main.tex:612`). -/
theorem fcRowBlockCount_mul_ge {N ni no : ℕ} (hr : 0 < N / ni) :
    no ≤ fcRowBlockCount N ni no * (N / ni) := by
  unfold fcRowBlockCount
  set r := N / ni
  by_cases hno : no = 0
  · subst hno; exact Nat.zero_le _
  · have hdiv := Nat.div_add_mod (no + r - 1) r
    have hmod : (no + r - 1) % r < r := Nat.mod_lt _ hr
    rw [Nat.mul_comm] at hdiv
    omega

/-- **Row-Block Decomposition Correctness (`main.tex:279, 612`)**:
for any `r > 0` rows per block (in particular `r = ⌊N / n_i⌋`) and any output neuron `k < n_o`,
let block `b = k / r` and local offset `o = k % r < r`, and slice rows `[b * r, (b + 1) * r)`
(zero-padded past `n_o`) into a `r × n_i` weight sub-matrix `W_b` and bias `B_b`. Then Theorem 1
at degree `N_block = n_i * r` recovers `fcEval W I B k` at slot `o`. -/
theorem theorem_fc_row_block_decomposition [CommRing R] {ni no r : ℕ}
    (hni : 0 < ni) (hr : 0 < r)
    (W : Matrix (Fin no) (Fin ni) R) (I : Fin ni → R) (B : Fin no → R) (k : Fin no) :
    let b := k.val / r
    let o : Fin r := ⟨k.val % r, Nat.mod_lt k.val hr⟩
    let Wb : Matrix (Fin r) (Fin ni) R :=
      Matrix.of fun row col ↦
        if h : b * r + row.val < no then W ⟨b * r + row.val, h⟩ col else 0
    let Bb : Fin r → R := fun row ↦
      if h : b * r + row.val < no then B ⟨b * r + row.val, h⟩ else 0
    (fcInputPoly (ni * r) ni r I * fcWeightPoly hni (ni * r) Wb +
        fcBiasPoly (ni * r) Bb).coeffs
        ⟨o.val, lt_of_lt_of_le o.isLt (Nat.le_mul_of_pos_left r hni)⟩ =
      fcEval W I B k := by
  intro b o Wb Bb
  rw [theorem_fc_for_sparse hni hr Wb I Bb o, fcEval_apply, fcEval_apply]
  have hk_eq : b * r + o.val = k.val := by
    have h := Nat.div_add_mod k.val r
    rw [Nat.mul_comm] at h
    exact h
  have hk_lt : b * r + o.val < no := by rw [hk_eq]; exact k.isLt
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Wb, Matrix.of_apply, dite_eq_left hk_lt]
    congr 2
    exact Fin.ext hk_eq
  · simp only [Bb, dite_eq_left hk_lt]
    congr 1
    exact Fin.ext hk_eq

end FcExtensions

/-! ### Algorithm 2 (`alg:proposed_fc`) End-to-End Correctness -/

section FcProtocol

variable {R : Type*}

/-- Server initialization polynomial `p(X) = w(X) * a(X) + e_Δ(X)`
(Algorithm 2, Line 4, `main.tex:317`). -/
def fcInitServerPoly [CommRing R] {N : ℕ} (a w eDelta : Negacyclic R N) : Negacyclic R N :=
  w * a + eDelta

/-- Explicit formula for `fcInitServerPoly`. -/
theorem fcInitServerPoly_eq [CommRing R] {N : ℕ} (a w eDelta : Negacyclic R N) :
    fcInitServerPoly a w eDelta = w * a + eDelta := by
  simp [fcInitServerPoly]

/-- Server evaluation step `c_0^r(X) = c_0(X) * w(X) + b(X)`
(Algorithm 2, Line 10, `main.tex:325`). -/
def fcServerEval [CommRing R] {N : ℕ} (c0 w b : Negacyclic R N) : Negacyclic R N :=
  c0 * w + b

/-- Client evaluation and decryption step `c_1^r(X) = v(X) * s(X) * p(X)`
(Algorithm 2, Line 13, `main.tex:328`). -/
def fcClientEval [CommRing R] {N : ℕ} (v s p : Negacyclic R N) : Negacyclic R N :=
  v * s * p

/-- Effective noise polynomial of Algorithm 2: `v * e * w + e_0 * w + v * s * e_Δ`. -/
def fcNoisePoly [CommRing R] {N : ℕ} (e v e0 s w eDelta : Negacyclic R N) : Negacyclic R N :=
  v * e * w + e0 * w + v * s * eDelta

/-- Full server-client execution of Algorithm 2 (`alg:proposed_fc`, `main.tex:309-332`):
`r(X) = c_0^r(X) + c_1^r(X)`. -/
def fcProtocolRun [CommRing R] {N : ℕ}
    (pk : CkksPublicKey R N) (s v e0 m w b eDelta : Negacyclic R N) : Negacyclic R N :=
  let c0 := ckksEncryptC0 pk v e0 m
  let p := fcInitServerPoly pk.a w eDelta
  fcServerEval c0 w b + fcClientEval v s p

/-- Exact algebraic decryption identity for Algorithm 2 (`alg:proposed_fc`, `main.tex:309-332`):
`r(X) = (m(X) * w(X) + b(X)) + (v * e * w + e_0 * w + v * s * e_Δ)`. -/
theorem fcProtocolRun_eq [CommRing R] {N : ℕ}
    (s a e v e0 m w b eDelta : Negacyclic R N) :
    fcProtocolRun (ckksKeyGen s a e) s v e0 m w b eDelta =
      (m * w + b) + fcNoisePoly e v e0 s w eDelta := by
  simp only [fcProtocolRun, fcServerEval, fcClientEval, fcInitServerPoly, ckksKeyGen_a,
    fcNoisePoly]
  have h := ckksSplitDecrypt_eq s a e v e0 m w eDelta
  calc (ckksEncryptC0 (ckksKeyGen s a e) v e0 m * w + b) + v * s * (w * a + eDelta)
      = (ckksEncryptC0 (ckksKeyGen s a e) v e0 m * w + v * s * (w * a + eDelta)) + b := by ring
    _ = (m * w + (v * e * w + e0 * w + v * s * eDelta)) + b := by rw [h]
    _ = (m * w + b) + (v * e * w + e0 * w + v * s * eDelta) := by ring

/-- **End-to-End Correctness of Algorithm 2 (`alg:proposed_fc`, `main.tex:309-332, 345`)**:
for an FC layer with `0 < n_i`, `0 < n_o`, `N = n_i * n_o`, encrypted scaled input
`m = Δ_in • i(X)`, weight polynomial `w(X)`, and bias `b(X)`, the `k`-th coefficient of
`r(X) = c_0^r(X) + c_1^r(X)` equals `fcEval W (Δ_in • I) B k + noise_k` for every `k < n_o`,
with zero ciphertext rotations. -/
theorem fcProtocolRun_recovers_fcEval [CommRing R] {ni no : ℕ} (hni : 0 < ni) (hno : 0 < no)
    (s a e v e0 eDelta : Negacyclic R (ni * no)) (Δ_in : R)
    (W : Matrix (Fin no) (Fin ni) R) (I : Fin ni → R) (B : Fin no → R) (k : Fin no) :
    (fcProtocolRun (ckksKeyGen s a e) s v e0
        (Δ_in • fcInputPoly (ni * no) ni no I)
        (fcWeightPoly hni (ni * no) W)
        (fcBiasPoly (ni * no) B)
        eDelta).coeffs ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_mul_of_pos_left no hni)⟩ =
      fcEval W (Δ_in • I) B k +
        (fcNoisePoly e v e0 s (fcWeightPoly hni (ni * no) W) eDelta).coeffs
          ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_mul_of_pos_left no hni)⟩ := by
  rw [fcProtocolRun_eq, Negacyclic.coeffs_add, Pi.add_apply]
  congr 1
  have hlin : Δ_in • fcInputPoly (ni * no) ni no I = fcInputPoly (ni * no) ni no (Δ_in • I) := by
    simp only [fcInputPoly, Finset.smul_sum, Pi.smul_apply, smul_smul, smul_eq_mul]
  rw [hlin]
  exact theorem_fc_for_sparse hni hno W (Δ_in • I) B k

/-- **Bandwidth-Reduced First-`n_o` Extraction (`main.tex:345`)**:
the `k`-th FC output (`k < n_o`) depends solely on the `k`-th coefficient of `c_0^r` (sent from
server to client: `n_o` coefficients) and the `k`-th coefficient of `c_1^r` (computed on the
client), giving total per-evaluation communication of `N + n_o` coefficients. -/
theorem fcProtocolRun_first_no_only [CommRing R] {ni no : ℕ} (hni : 0 < ni)
    (pk : CkksPublicKey R (ni * no)) (s v e0 m w b eDelta : Negacyclic R (ni * no))
    (k : Fin no) :
    let idx : Fin (ni * no) := ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_mul_of_pos_left no hni)⟩
    (fcProtocolRun pk s v e0 m w b eDelta).coeffs idx =
      (fcServerEval (ckksEncryptC0 pk v e0 m) w b).coeffs idx +
        (fcClientEval v s (fcInitServerPoly pk.a w eDelta)).coeffs idx := by
  simp [fcProtocolRun]

end FcProtocol

/-! ### Section III.C: ReLU with Garbled Circuits and Additive Secret Sharing -/

section ReluGc

variable {R : Type*}

/-- One-layer ReLU Garbled Circuit transition with additive secret sharing masks `φ₁`, `φ₂`
(`main.tex:356-360`):
1. Server masks `c_0^r` by `+ φ₁`; client adds `c_1^r` to obtain `r + φ₁`.
2. Garbled circuit unmasks `(r + φ₁) - φ₁`, applies coordinatewise `reluOp`, and masks by `+ φ₂`.
3. Client computes the fresh `c_0`-encryption of `reluOp(r) + φ₂`.
4. Server subtracts `φ₂` to obtain the fresh `c_0`-encryption of `reluOp(r)`. -/
def reluGcProtocolStep [CommRing R] {N : ℕ}
    (pk : CkksPublicKey R N) (v' e0' c0r c1r φ1 φ2 : Negacyclic R N)
    (reluOp : Negacyclic R N → Negacyclic R N) : Negacyclic R N :=
  let clientMasked := (c0r + φ1) + c1r
  let gcOut := reluOp (clientMasked - φ1) + φ2
  let clientReEnc := ckksEncryptC0 pk v' e0' gcOut
  clientReEnc - φ2

/-- **Exact Correctness of the ReLU-GC Additive Secret-Sharing Protocol (`main.tex:359-360`)**:
subtracting `φ₂` on the server yields the exact fresh `c_0`-encryption of
`reluOp (c_0^r + c_1^r)`. -/
theorem reluGcProtocolStep_eq_encrypt_relu [CommRing R] {N : ℕ}
    (pk : CkksPublicKey R N) (v' e0' c0r c1r φ1 φ2 : Negacyclic R N)
    (reluOp : Negacyclic R N → Negacyclic R N) :
    reluGcProtocolStep pk v' e0' c0r c1r φ1 φ2 reluOp =
      ckksEncryptC0 pk v' e0' (reluOp (c0r + c1r)) := by
  simp only [reluGcProtocolStep]
  have hunmask : ((c0r + φ1) + c1r) - φ1 = c0r + c1r := by ring
  rw [hunmask, ckksEncryptC0_add_sub]

/-- **Perfect One-Time-Pad Hiding of Additive Secret Sharing (`main.tex:359`)**:
when the server's additive mask `φ₁` is drawn uniformly from `R_Q = Negacyclic (ZMod Q) N`, the
masked polynomial `r + φ₁` seen by the client is uniformly distributed over `R_Q` independently
of `r`. -/
theorem additiveMask_uniform_of_uniform {Q N : ℕ} [NeZero Q] (r : Negacyclic (ZMod Q) N) :
    (Cslib.Probability.PMF.uniformOfFintype (Negacyclic (ZMod Q) N)).map (fun φ ↦ r + φ) =
      Cslib.Probability.PMF.uniformOfFintype (Negacyclic (ZMod Q) N) :=
  Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.addLeft r)

end ReluGc

end Papers.arxiv_2409_05205

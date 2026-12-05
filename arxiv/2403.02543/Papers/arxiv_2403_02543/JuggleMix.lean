module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2403_02543.JuggleCore

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.PDQMASimCore

/-!
# Multi-Qubit Hadamard Layers and Exact `1 / 2`-Mixing for 2-State Blocks

Establishes `stateAt` concatenation identities, exact `H`-layer amplitude expansion
`stateAt_hadamardSeq_apply`, and exact `1 / 2` swap probability `hvTrans_hadamardRound_pair_eq_half`
for `hadamardRound` on equal-magnitude `±`-phase 2-state blocks under any hidden-variable theory
satisfying Marginalization and Indifference.

## Main definitions

* `Papers.arxiv_2403_02543.omega8`: eighth root of unity `exp(i π / 4)`.
* `Papers.arxiv_2403_02543.hadamardSeq`, `Papers.arxiv_2403_02543.hadamardRound`:
  multi-qubit Hadamard forward and roundtrip circuits.
* `Papers.arxiv_2403_02543.patchBits`, `Papers.arxiv_2403_02543.hadSign`: basis-slice patching
  and Hadamard parity sign.

## Main results

* `Papers.arxiv_2403_02543.stateAt_hadamardSeq_apply`: closed-form amplitude after `H^{⊗ d}`.
* `Papers.arxiv_2403_02543.hvTrans_hadamardRound_pair_eq_half`: exact `1 / 2` swap probability
  on equal-magnitude `±`-phase 2-state blocks.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.BitString Matrix Finset Real
open scoped BigOperators

/-- Eighth root of unity `ω = exp(i π / 4) = (1 + i) / √2`. -/
@[expose] noncomputable def omega8 : ℂ := Complex.exp (Complex.I * (π / 4))

theorem omega8_eq : omega8 = Complex.exp (Complex.I * (π / 4)) := rfl

theorem omega8_pow_eight : omega8 ^ 8 = 1 := by
  have h2 : omega8 ^ 2 = Complex.I := by
    rw [omega8, exp_I_pi_div_four, sq]
    have hsq : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
        zero_add, sub_zero, Complex.add_im]
      ring
    · simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
        zero_add, sub_zero, Complex.add_im]
      linarith
  calc omega8 ^ 8 = (omega8 ^ 2) ^ 4 := by ring
    _ = Complex.I ^ 4 := by rw [h2]
    _ = 1 := by norm_num


/-! ### Part 4: `stateAt` Concatenation, Hadamard Layers, and Multi-Qubit Mixing -/

theorem stateAt_append_left (m : ℕ) (gs₁ gs₂ : List DQPGate) (ψ₀ : Qubits m)
    {t : ℕ} (ht : t ≤ gs₁.length) :
    stateAt m (gs₁ ++ gs₂) ψ₀ t = stateAt m gs₁ ψ₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [stateAt_succ, List.getElem?_append_left (by omega : t < gs₁.length), ih (by omega)]

theorem stateAt_append_right (m : ℕ) (gs₁ gs₂ : List DQPGate) (ψ₀ : Qubits m) (t : ℕ) :
    stateAt m (gs₁ ++ gs₂) ψ₀ (gs₁.length + t) =
      stateAt m gs₂ (stateAt m gs₁ ψ₀ gs₁.length) t := by
  induction t with
  | zero => simp [stateAt_zero, stateAt_append_left m gs₁ gs₂ ψ₀ le_rfl]
  | succ t ih =>
    rw [show gs₁.length + (t + 1) = (gs₁.length + t) + 1 by omega]
    simp only [stateAt_succ, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, ih]

theorem hadamard_eval_involutive {m t : ℕ} (ht : t < m) (ψ : Qubits m) :
    (DQPGate.hadamard t).eval m ((DQPGate.hadamard t).eval m ψ) = ψ := by
  ext y
  rw [DQPGate.eval_apply (g := .hadamard t) ht]
  dsimp only
  rw [dite_eq_left ht, DQPGate.eval_apply (g := .hadamard t) ht,
    DQPGate.eval_apply (g := .hadamard t) ht]
  dsimp only
  simp only [ht, ↓reduceDIte]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hupd : Function.update (Function.update y ⟨t, ht⟩ (!y ⟨t, ht⟩)) ⟨t, ht⟩ (!!y ⟨t, ht⟩) =
    y := by
    simp [Function.update_idem]
  rw [Function.update_self, hupd]
  cases hy : y ⟨t, ht⟩
  · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
    linear_combination (ψ.ofLp y) * hsq * 2
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    linear_combination (ψ.ofLp y) * hsq * 2

theorem phaseT_eval_pow {m t : ℕ} (ht : t < m) (k : ℕ) (ψ : Qubits m) (y : Fin m → Bool) :
    (stateAt m (List.replicate k (.phaseT t)) ψ k).ofLp y =
      (if y ⟨t, ht⟩ then omega8 ^ k else 1) * ψ.ofLp y := by
  induction k with
  | zero => simp [stateAt_zero]
  | succ k ih =>
    have hget : (List.replicate (k + 1) (DQPGate.phaseT t))[k]? = some (.phaseT t) := by simp
    have hpref : stateAt m (List.replicate (k + 1) (.phaseT t)) ψ k =
        stateAt m (List.replicate k (.phaseT t)) ψ k := by
      have hrep : List.replicate (k + 1) (DQPGate.phaseT t) =
          List.replicate k (.phaseT t) ++ [.phaseT t] := List.replicate_succ'
      rw [hrep, stateAt_append_left m _ _ ψ (by simp)]
    rw [stateAt_succ, hget, hpref, DQPGate.eval_apply (g := .phaseT t) ht]
    dsimp only
    rw [dite_eq_left ht, ih]
    cases y ⟨t, ht⟩
    · simp
    · simp only [↓reduceIte, omega8, pow_succ']; ring

theorem phaseT_eval_eight {m t : ℕ} (ht : t < m) (ψ : Qubits m) :
    stateAt m (List.replicate 8 (.phaseT t)) ψ 8 = ψ := by
  ext y; rw [phaseT_eval_pow ht 8 ψ y, omega8_pow_eight]; split_ifs <;> simp

/-- Forward Hadamard layer `H(start), H(start + 1), …, H(start + d - 1)`. -/
@[expose] def hadamardSeq (start d : ℕ) : List DQPGate :=
  (List.range d).map fun j => .hadamard (start + j)

theorem hadamardSeq_eq (start d : ℕ) :
    hadamardSeq start d = (List.range d).map fun j => .hadamard (start + j) := rfl

/-- Roundtrip Hadamard layer `H(start)..H(start + ℓ - 1), H(start + ℓ - 1)..H(start)`. -/
@[expose] def hadamardRound (start ℓ : ℕ) : List DQPGate :=
  hadamardSeq start ℓ ++ (hadamardSeq start ℓ).reverse

theorem hadamardRound_eq (start ℓ : ℕ) :
    hadamardRound start ℓ = hadamardSeq start ℓ ++ (hadamardSeq start ℓ).reverse := rfl

theorem length_hadamardSeq (start d : ℕ) : (hadamardSeq start d).length = d := by
  simp [hadamardSeq]

theorem length_hadamardRound (start ℓ : ℕ) : (hadamardRound start ℓ).length = 2 * ℓ := by
  simp [hadamardRound, hadamardSeq]; omega

theorem getElem_hadamardRound_right {start ℓ k : ℕ} (hk1 : ℓ ≤ k) (hk2 : k < 2 * ℓ) :
    (hadamardRound start ℓ)[k]'(by rw [length_hadamardRound]; exact hk2) =
      .hadamard (start + (2 * ℓ - 1 - k)) := by
  have h1 : (hadamardSeq start ℓ ++ (hadamardSeq start ℓ).reverse)[k]'(by
        simp [length_hadamardSeq]; omega) =
      .hadamard (start + (2 * ℓ - 1 - k)) := by
    rw [List.getElem_append_right (by rw [length_hadamardSeq]; exact hk1),
      List.getElem_reverse]
    simp only [hadamardSeq, List.length_map, List.length_range, List.getElem_map,
      List.getElem_range]
    congr 1; omega
  exact h1

theorem wellFormed_hadamardSeq {m start d : ℕ} (h : start + d ≤ m) :
    ∀ g ∈ hadamardSeq start d, g.WellFormed m := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  have := List.mem_range.mp hj
  rw [DQPGate.wellFormed_hadamard]; omega

theorem wellFormed_hadamardRound {m start ℓ : ℕ} (h : start + ℓ ≤ m) :
    ∀ g ∈ hadamardRound start ℓ, g.WellFormed m := by
  intro g hg
  simp only [hadamardRound, List.mem_append, List.mem_reverse] at hg
  rcases hg with hg | hg <;> exact wellFormed_hadamardSeq h g hg

theorem stateAt_hadamardSeq_rev_cancel {m start d : ℕ} (h : start + d ≤ m) (ψ : Qubits m) :
    stateAt m ((hadamardSeq start d).reverse)
        (stateAt m (hadamardSeq start d) ψ d) d = ψ := by
  induction d generalizing ψ with
  | zero => simp [stateAt_zero]
  | succ d ih =>
    have hseq : hadamardSeq start (d + 1) = hadamardSeq start d ++ [.hadamard (start + d)] := by
      simp [hadamardSeq, List.range_succ]
    have hrev : (hadamardSeq start (d + 1)).reverse =
        [.hadamard (start + d)] ++ (hadamardSeq start d).reverse := by
      rw [hseq, List.reverse_append]; rfl
    have hlen_d : (hadamardSeq start d).length = d := length_hadamardSeq _ _
    have hinner : stateAt m (hadamardSeq start d ++ [.hadamard (start + d)]) ψ (d + 1) =
        (DQPGate.hadamard (start + d)).eval m (stateAt m (hadamardSeq start d) ψ d) := by
      rw [show d + 1 = (hadamardSeq start d).length + 1 by omega, stateAt_append_right, hlen_d]
      simp [stateAt_succ, stateAt_zero]
    rw [hrev, hseq, hinner,
      show d + 1 = ([DQPGate.hadamard (start + d)]).length + d by simp; omega,
      stateAt_append_right]
    simp only [List.length_singleton, stateAt_succ, stateAt_zero, List.getElem?_cons_zero,
      hadamard_eval_involutive (by omega : start + d < m)]
    exact ih (by omega) ψ

theorem stateAt_hadamardRound_self {m start ℓ : ℕ} (h : start + ℓ ≤ m) (ψ : Qubits m) :
    stateAt m (hadamardRound start ℓ) ψ (2 * ℓ) = ψ := by
  rw [hadamardRound, show 2 * ℓ = (hadamardSeq start ℓ).length + ℓ by simp [hadamardSeq]; omega,
    stateAt_append_right, length_hadamardSeq]
  exact stateAt_hadamardSeq_rev_cancel h ψ

/-- Replace wires `[start, start + d)` of basis string `y` with `u : Fin d → Bool`. -/
@[expose] def patchBits {m : ℕ} (start d : ℕ) (_h : start + d ≤ m)
    (y : Fin m → Bool) (u : Fin d → Bool) : Fin m → Bool :=
  fun i => if hi : start ≤ i.val ∧ i.val < start + d then u ⟨i.val - start, by omega⟩ else y i

theorem patchBits_apply {m : ℕ} (start d : ℕ) (h : start + d ≤ m)
    (y : Fin m → Bool) (u : Fin d → Bool) (i : Fin m) :
    patchBits start d h y u i =
      if hi : start ≤ i.val ∧ i.val < start + d then u ⟨i.val - start, by omega⟩ else y i := rfl

/-- Parity sign `(-1)^{∑_{j < d} (x_j ∧ y_j)}` over wires `[start, start + d)`. -/
@[expose] def hadSign {m : ℕ} (start d : ℕ) (h : start + d ≤ m)
    (y : Fin m → Bool) (u : Fin d → Bool) : ℂ :=
  ∏ j : Fin d, if y ⟨start + j.val, by omega⟩ && u j then (-1 : ℂ) else 1

theorem hadSign_eq {m : ℕ} (start d : ℕ) (h : start + d ≤ m)
    (y : Fin m → Bool) (u : Fin d → Bool) :
    hadSign start d h y u =
      ∏ j : Fin d, if y ⟨start + j.val, by omega⟩ && u j then (-1 : ℂ) else 1 := rfl

theorem hadSign_sq {m start d : ℕ} (h : start + d ≤ m) (y : Fin m → Bool) (u : Fin d → Bool) :
    hadSign start d h y u * hadSign start d h y u = 1 := by
  unfold hadSign; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => by cases y _ && u j <;> norm_num

theorem norm_hadSign {m start d : ℕ} (h : start + d ≤ m) (y : Fin m → Bool) (u : Fin d → Bool) :
    ‖hadSign start d h y u‖ = 1 := by
  unfold hadSign; rw [norm_prod]
  exact Finset.prod_eq_one fun j _ => by cases y _ && u j <;> simp

/-- Closed-form amplitude after applying `hadamardSeq start d` to any `m`-qubit state `ψ`. -/
theorem stateAt_hadamardSeq_apply {m start d : ℕ} (h : start + d ≤ m) (ψ : Qubits m)
    (y : Fin m → Bool) :
    (stateAt m (hadamardSeq start d) ψ d).ofLp y =
      (((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) *
        ∑ u : Fin d → Bool, hadSign start d h y u * ψ.ofLp (patchBits start d h y u) := by
  induction d generalizing y with
  | zero =>
    have hpatch : patchBits start 0 h y (fun i => i.elim0) = y := by
      funext i; simp [patchBits]
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {fun i => i.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact i.elim0
    simp only [stateAt_zero, pow_zero, Complex.ofReal_one, one_mul, huniq, Finset.sum_singleton,
      hadSign, Finset.univ_eq_empty, Finset.prod_empty, hpatch]
  | succ d ih =>
    have hseq : hadamardSeq start (d + 1) = hadamardSeq start d ++ [.hadamard (start + d)] := by
      simp [hadamardSeq, List.range_succ]
    have hstep : stateAt m (hadamardSeq start (d + 1)) ψ (d + 1) =
        (DQPGate.hadamard (start + d)).eval m (stateAt m (hadamardSeq start d) ψ d) := by
      rw [hseq, show d + 1 = (hadamardSeq start d).length + 1 by simp [hadamardSeq],
        stateAt_append_right, length_hadamardSeq]
      simp [stateAt_succ, stateAt_zero]
    have hlt : start + d < m := by omega
    rw [hstep, DQPGate.eval_apply (g := .hadamard (start + d)) hlt]
    dsimp only
    simp only [hlt, ↓reduceDIte]
    set y' := Function.update y ⟨start + d, hlt⟩ (!y ⟨start + d, hlt⟩)
    rw [ih (by omega) y, ih (by omega) y']
    let e : (Fin (d + 1) → Bool) ≃ (Fin d → Bool) × Bool :=
      { toFun := fun u => (fun j => u j.castSucc, u (Fin.last d))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun u => funext fun i => by
          cases i using Fin.lastCases with
          | last => simp
          | cast j => simp
        right_inv := fun ⟨u', b⟩ => Prod.ext (funext fun j => by simp) (by simp) }
    rw [Fintype.sum_equiv e _ (fun p =>
        hadSign start (d + 1) h y (Fin.snoc p.1 p.2) *
          ψ.ofLp (patchBits start (d + 1) h y (Fin.snoc p.1 p.2)))
      fun u => by
        simp only [e, Equiv.coe_fn_mk]
        have hu : Fin.snoc (α := fun _ => Bool) (fun j : Fin d => u j.castSucc) (u (Fin.last d)) =
            u := funext fun i => by
          cases i using Fin.lastCases with
          | last => simp
          | cast j => simp
        rw [hu]]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have hpatch_eq (u' : Fin d → Bool) (b : Bool) :
        patchBits start (d + 1) h y (Fin.snoc u' b) =
          patchBits start d (by omega) (if b = y ⟨start + d, hlt⟩ then y else y') u' := by
      funext i; dsimp only [patchBits]
      by_cases hi : start ≤ i.val ∧ i.val < start + d
      · have hi1 : start ≤ i.val ∧ i.val < start + (d + 1) := ⟨hi.1, by omega⟩
        rw [dite_eq_left hi1, dite_eq_left hi]
        have hcast : (⟨i.val - start, by omega⟩ : Fin (d + 1)) =
            (⟨i.val - start, by omega⟩ : Fin d).castSucc := rfl
        rw [hcast, Fin.snoc_castSucc]
      · by_cases hid : i.val = start + d
        · have hi1 : start ≤ i.val ∧ i.val < start + (d + 1) := ⟨by omega, by omega⟩
          rw [dite_eq_left hi1, dite_eq_right hi]
          have hlast : (⟨i.val - start, by omega⟩ : Fin (d + 1)) = Fin.last d :=
            Fin.ext (show i.val - start = d by omega)
          rw [hlast, Fin.snoc_last]
          have hieq : i = ⟨start + d, hlt⟩ := Fin.ext hid
          rw [hieq]; split_ifs with hby
          · exact hby
          · simp only [y', Function.update_self]
            cases hb : b <;> cases hyb : y ⟨start + d, hlt⟩ <;> simp_all
        · have hi1 : ¬ (start ≤ i.val ∧ i.val < start + (d + 1)) := by omega
          rw [dite_eq_right hi1, dite_eq_right hi]
          have hine : i ≠ ⟨start + d, hlt⟩ := fun he => hid (congrArg Fin.val he)
          split_ifs
          · rfl
          · exact (Function.update_of_ne hine _ _).symm
    have hsign_eq (u' : Fin d → Bool) (b : Bool) :
        hadSign start (d + 1) h y (Fin.snoc u' b) =
          hadSign start d (by omega) y u' * (if y ⟨start + d, hlt⟩ && b then (-1 : ℂ) else 1) := by
      unfold hadSign
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => by simp [Fin.snoc_castSucc]
      · simp [Fin.snoc_last]
    have hsign_y' (u' : Fin d → Bool) :
        hadSign start d (by omega) y' u' = hadSign start d (by omega) y u' := by
      unfold hadSign
      refine Finset.prod_congr rfl fun j _ => ?_
      have hne : (⟨start + j.val, by omega⟩ : Fin m) ≠ ⟨start + d, hlt⟩ :=
        Fin.ne_of_val_ne (by dsimp only; have := j.isLt; omega)
      simp [y', Function.update_of_ne hne]
    simp_rw [hsign_y', hsign_eq, hpatch_eq]
    rw [pow_succ', Complex.ofReal_mul]
    cases hy : y ⟨start + d, hlt⟩
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.false_and, mul_one,
        Finset.sum_add_distrib]
      ring
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, mul_neg_one, neg_mul, mul_one,
        Finset.sum_add_distrib]
      rw [Finset.sum_neg_distrib]
      ring

/-- Exact `1 / 2` swap probability for `hadamardRound` on any 2-element block `{x, y}` with equal
amplitudes up to `±1` that agrees outside `[start, start + ℓ)`. -/
theorem hvTrans_hadamardRound_pair_eq_half {T : HiddenVariableTheory}
    (hM : MarginalizationAxiom T) (hI : IndifferenceAxiom T)
    (m start ℓ : ℕ) (hstart : start + ℓ ≤ m) (gs : List DQPGate)
    {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1) {a : ℕ}
    (hslice : ∀ s : ℕ, (hs : s < 2 * ℓ) →
      ∃ hlt : a + s < gs.length, gs[a + s]'hlt = (hadamardRound start ℓ)[s]'(by
        rw [length_hadamardRound]; exact hs))
    (B : Set (Fin (2 ^ m)))
    (hB : ∀ s : ℕ, (hs : s < 2 * ℓ) →
      IsMatrixBlock (((hadamardRound start ℓ)[s]'(by
          rw [length_hadamardRound]; exact hs)).unitary m :
        Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) B)
    (x y : Fin m → Bool) (hxy : x ≠ y)
    (hxB : BitString.equivFin m x ∈ B) (hyB : BitString.equivFin m y ∈ B)
    (hagree : ∀ i : Fin m, (i.val < start ∨ start + ℓ ≤ i.val) → x i = y i)
    (hsupp : ∀ z : Fin m → Bool, BitString.equivFin m z ∈ B → z ≠ x → z ≠ y →
      (stateAt m gs ψ₀ a).ofLp z = 0)
    (hamp_pos : 0 < ‖(stateAt m gs ψ₀ a).ofLp x‖ ^ 2)
    (hsign : (stateAt m gs ψ₀ a).ofLp y = (stateAt m gs ψ₀ a).ofLp x ∨
      (stateAt m gs ψ₀ a).ofLp y = -(stateAt m gs ψ₀ a).ofLp x) :
    hvTrans T m gs ψ₀ a (2 * ℓ) (BitString.equivFin m x) (BitString.equivFin m y) = 1 / 2 := by
  have ha_le : a + 2 * ℓ ≤ gs.length := by
    by_cases hℓ0 : ℓ = 0
    · exfalso; apply hxy; funext i; exact hagree i (by omega)
    · obtain ⟨hlt, _⟩ := hslice (2 * ℓ - 1) (by omega); omega
  have hgs_eq : ∀ s : ℕ, (hs : s < 2 * ℓ) →
      gs[a + s]'(by omega) =
        (hadamardRound start ℓ)[s]'(by rw [length_hadamardRound]; exact hs) := by
    intro s hs; obtain ⟨_, heq⟩ := hslice s hs; exact heq
  -- Find the highest differing coordinate `d < ℓ`.
  have hdiff_ne : (Finset.univ.filter fun j : Fin ℓ =>
      x ⟨start + j.val, by omega⟩ ≠ y ⟨start + j.val, by omega⟩).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hxy; funext i
    by_cases hi : start ≤ i.val ∧ i.val < start + ℓ
    · by_contra hne
      have : (⟨i.val - start, by omega⟩ : Fin ℓ) ∈ Finset.univ.filter (fun j : Fin ℓ =>
          x ⟨start + j.val, by omega⟩ ≠ y ⟨start + j.val, by omega⟩) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have he : (⟨start + (i.val - start), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
        rwa [he]
      rw [hemp] at this; exact Finset.notMem_empty _ this
    · exact hagree i (by omega)
  let dFin := (Finset.univ.filter fun j : Fin ℓ =>
      x ⟨start + j.val, by omega⟩ ≠ y ⟨start + j.val, by omega⟩).max' hdiff_ne
  set d := dFin.val
  have hd_lt : d < ℓ := dFin.isLt
  have hxd_ne : x ⟨start + d, by omega⟩ ≠ y ⟨start + d, by omega⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem _ hdiff_ne)).2
  have hagree_hi : ∀ i : Fin m, (i.val < start ∨ start + d < i.val) → x i = y i := by
    intro i hi
    rcases hi with hlt | hgt
    · exact hagree i (Or.inl hlt)
    · by_cases hiℓ : i.val < start + ℓ
      · by_contra hne
        have hmem : (⟨i.val - start, by omega⟩ : Fin ℓ) ∈ Finset.univ.filter (fun j : Fin ℓ =>
            x ⟨start + j.val, by omega⟩ ≠ y ⟨start + j.val, by omega⟩) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have he : (⟨start + (i.val - start), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          rwa [he]
        have hle := Finset.le_max' _ _ hmem
        have : i.val - start ≤ d := hle
        omega
      · exact hagree i (Or.inr (by omega))
  -- Slice helper: relate `stateAt` on `gs` starting at `a` to `stateAt` on `hadamardRound start ℓ`.
  set ψa := stateAt m gs ψ₀ a
  have hst_slice : ∀ k ≤ 2 * ℓ,
      stateAt m gs ψ₀ (a + k) = stateAt m (hadamardRound start ℓ) ψa k := by
    intro k hk
    induction k with
    | zero => simp [ψa, stateAt_zero]
    | succ k ih =>
      rw [show a + (k + 1) = (a + k) + 1 by omega]
      have h1 : gs[a + k]? = some (gs[a + k]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have h2 : (hadamardRound start ℓ)[k]? =
          some ((hadamardRound start ℓ)[k]'(by rw [length_hadamardRound]; omega)) :=
        List.getElem?_eq_getElem (by rw [length_hadamardRound]; omega)
      simp only [stateAt_succ, h1, h2, ih (by omega), hgs_eq k (by omega)]
  have hst_end : stateAt m gs ψ₀ (a + 2 * ℓ) = ψa := by
    rw [hst_slice (2 * ℓ) le_rfl, stateAt_hadamardRound_self hstart ψa]
  -- Define states at `a + d` (`x_u`, `y_u`) and collapsed states `z_u` at `a + d + 1`.
  have hsd_le : start + d ≤ m := by omega
  have hsd1_le : start + d < m := by omega
  let xu (u : Fin d → Bool) : Fin m → Bool := patchBits start d hsd_le x u
  let yu (u : Fin d → Bool) : Fin m → Bool := patchBits start d hsd_le y u
  have hxu_yu_flip (u : Fin d → Bool) :
      yu u = Function.update (xu u) ⟨start + d, hsd1_le⟩ (!(xu u) ⟨start + d, hsd1_le⟩) := by
    funext i
    by_cases hi : start ≤ i.val ∧ i.val < start + d
    · have hne : i ≠ ⟨start + d, hsd1_le⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp [yu, xu, patchBits, hi, Function.update_of_ne hne]
    · by_cases hid : i.val = start + d
      · have hieq : i = ⟨start + d, hsd1_le⟩ := Fin.ext hid
        rw [hieq, Function.update_self]
        simp only [yu, xu, patchBits, show ¬ (start ≤ start + d ∧ start + d < start + d) by omega,
          ↓reduceDIte]
        cases hx : x ⟨start + d, hsd1_le⟩ <;> cases hy : y ⟨start + d, hsd1_le⟩ <;> simp_all
      · have hne : i ≠ ⟨start + d, hsd1_le⟩ := fun h => hid (congrArg Fin.val h)
        simp only [yu, xu, patchBits, hi, ↓reduceDIte, Function.update_of_ne hne]
        exact (hagree_hi i (by omega)).symm
  have hxu_in_B (u : Fin d → Bool) : BitString.equivFin m (xu u) ∈ B := by
    -- Flipping wires `start + j` (`j < d`) preserves `B` since `H(start + j)` has `B` as a block.
    have hflip_B (j : Fin d) (w : Fin m → Bool) :
        BitString.equivFin m w ∈ B ↔
          BitString.equivFin m (Function.update w ⟨start + j.val, by omega⟩
            (!w ⟨start + j.val, by omega⟩)) ∈ B := by
      have hgj : (hadamardRound start ℓ)[j.val]'(by rw [length_hadamardRound]; omega) =
          .hadamard (start + j.val) := by
        simp [hadamardRound, hadamardSeq, show j.val < ℓ by omega]
      have hBj := hB j.val (by omega)
      rw [hgj] at hBj
      have hne0 : (((DQPGate.hadamard (start + j.val)).unitary m :
          Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
          (BitString.equivFin m (Function.update w ⟨start + j.val, by omega⟩
            (!w ⟨start + j.val, by omega⟩)))
          (BitString.equivFin m w)) ≠ 0 := by
        have hge := dqpGate_unitary_norm_ge_on_supp (g := .hadamard (start + j.val))
          (by rw [DQPGate.wellFormed_hadamard]; omega) (BitString.equivFin m w)
          (BitString.equivFin m (Function.update w ⟨start + j.val, by omega⟩
            (!w ⟨start + j.val, by omega⟩)))
          (by simp [equivFin_update_not])
        intro h0; rw [h0, norm_zero] at hge
        have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
        linarith
      constructor
      · intro hw; by_contra hnot; exact hne0 (hBj _ _ (Or.inr ⟨hnot, hw⟩))
      · intro hw; by_contra hnot; exact hne0 (hBj _ _ (Or.inl ⟨hw, hnot⟩))
    have hstep : ∀ (k : ℕ) (hk : k ≤ d), BitString.equivFin m
        (fun i => if hi : start ≤ i.val ∧ i.val < start + k then u ⟨i.val - start, by omega⟩
          else x i) ∈ B := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : (fun i : Fin m => if hi : start ≤ i.val ∧ i.val < start + 0 then
            u ⟨i.val - start, by omega⟩ else x i) = x := funext fun i => dite_eq_right (by omega)
        rw [h0]; exact hxB
      | succ k ihk =>
        intro hk
        set w0 : Fin m → Bool := fun i =>
          if hi : start ≤ i.val ∧ i.val < start + k then u ⟨i.val - start, by omega⟩ else x i
        have hw0 : BitString.equivFin m w0 ∈ B := ihk (by omega)
        set w1 : Fin m → Bool := fun i =>
          if hi : start ≤ i.val ∧ i.val < start + (k + 1) then u ⟨i.val - start, by omega⟩ else x i
        by_cases hsame : u ⟨k, by omega⟩ = x ⟨start + k, by omega⟩
        · have heq : w1 = w0 := by
            funext i; dsimp only [w1, w0]
            by_cases h1 : start ≤ i.val ∧ i.val < start + k
            · have h2 : start ≤ i.val ∧ i.val < start + (k + 1) := ⟨h1.1, by omega⟩
              simp [h1, h2]
            · by_cases h2 : i.val = start + k
              · have h1' : start ≤ i.val ∧ i.val < start + (k + 1) := ⟨by omega, by omega⟩
                rw [dite_eq_left h1', dite_eq_right h1]
                have hi1 : (⟨i.val - start, by omega⟩ : Fin d) = ⟨k, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                have hi2 : i = ⟨start + k, by omega⟩ := Fin.ext h2
                rw [hi1, hi2, hsame]
              · have h2' : ¬ (start ≤ i.val ∧ i.val < start + (k + 1)) := by omega
                simp [h1, h2']
          rwa [heq]
        · have heq : w1 = Function.update w0 ⟨start + k, by omega⟩
              (!w0 ⟨start + k, by omega⟩) := by
            funext i; dsimp only [w1, w0]
            by_cases h1 : start ≤ i.val ∧ i.val < start + k
            · have h2 : start ≤ i.val ∧ i.val < start + (k + 1) := ⟨h1.1, by omega⟩
              have hne : i ≠ ⟨start + k, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
              simp [h1, h2, Function.update_of_ne hne]
            · by_cases h2 : i.val = start + k
              · have hi2 : i = ⟨start + k, by omega⟩ := Fin.ext h2
                rw [hi2, Function.update_self]
                rw [dite_eq_left (show start ≤ start + k ∧ start + k < start + (k + 1) by omega),
                  dite_eq_right (show ¬ (start ≤ start + k ∧ start + k < start + k) by omega)]
                have hi1 : (⟨start + k - start, by omega⟩ : Fin d) = ⟨k, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hi1]
                cases hu : u ⟨k, by omega⟩ <;> cases hx : x ⟨start + k, by omega⟩ <;> simp_all
              · have h2' : ¬ (start ≤ i.val ∧ i.val < start + (k + 1)) := by omega
                have hne : i ≠ ⟨start + k, by omega⟩ := fun h => h2 (congrArg Fin.val h)
                simp [h1, h2', Function.update_of_ne hne]
          rw [heq]; exact (hflip_B ⟨k, by omega⟩ w0).mp hw0
    exact hstep d le_rfl
  have hyu_in_B (u : Fin d → Bool) : BitString.equivFin m (yu u) ∈ B := by
    have hgd : (hadamardRound start ℓ)[d]'(by rw [length_hadamardRound]; omega) =
        .hadamard (start + d) := by
      simp [hadamardRound, hadamardSeq, hd_lt]
    have hBd := hB d (by omega); rw [hgd] at hBd
    have hne0 : (((DQPGate.hadamard (start + d)).unitary m :
        Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
        (BitString.equivFin m (yu u)) (BitString.equivFin m (xu u))) ≠ 0 := by
      have hge := dqpGate_unitary_norm_ge_on_supp (g := .hadamard (start + d))
        (by rw [DQPGate.wellFormed_hadamard]; omega) (BitString.equivFin m (xu u))
        (BitString.equivFin m (yu u))
        (by rw [hxu_yu_flip u]; simp [equivFin_update_not])
      intro h0; rw [h0, norm_zero] at hge
      have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
      linarith
    by_contra hnot; exact hne0 (hBd _ _ (Or.inr ⟨hnot, hxu_in_B u⟩))
  -- Exact amplitudes at time `a + d`.
  have hst_d : stateAt m gs ψ₀ (a + d) = stateAt m (hadamardSeq start d) ψa d := by
    rw [hst_slice d (by omega), hadamardRound,
      stateAt_append_left m (hadamardSeq start ℓ) _ ψa (by rw [length_hadamardSeq]; omega)]
    have hsplit : hadamardSeq start ℓ =
        hadamardSeq start d ++ (List.range (ℓ - d)).map (fun j => .hadamard (start + d + j)) := by
      unfold hadamardSeq
      have hℓ_eq : ℓ = d + (ℓ - d) := by omega
      conv_lhs => rw [hℓ_eq]
      rw [List.range_add, List.map_append, List.map_map]
      congr 1; apply List.map_congr_left; intro j _
      dsimp only [Function.comp_apply]; congr 1; omega
    rw [hsplit, stateAt_append_left m (hadamardSeq start d) _ ψa (by rw [length_hadamardSeq])]
  have hamp_xu (u : Fin d → Bool) :
      (stateAt m gs ψ₀ (a + d)).ofLp (xu u) =
        (((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * hadSign start d hsd_le (xu u)
          (fun j => x ⟨start + j.val, by omega⟩) * ψa.ofLp x := by
    rw [hst_d, stateAt_hadamardSeq_apply hsd_le ψa (xu u), mul_assoc]
    congr 1
    let ux : Fin d → Bool := fun j => x ⟨start + j.val, by omega⟩
    rw [Finset.sum_eq_single ux]
    · have hp : patchBits start d hsd_le (xu u) ux = x := by
        funext i; dsimp only [patchBits, xu, ux]
        by_cases hi : start ≤ i.val ∧ i.val < start + d
        · rw [dite_eq_left hi]
          exact congrArg x (Fin.ext (by dsimp; omega))
        · simp [hi]
      rw [hp]
    · intro v _ hne
      set w := patchBits start d hsd_le (xu u) v
      have hw_ne_x : w ≠ x := fun h => hne (funext fun j => by
        have := congrFun h ⟨start + j.val, by omega⟩
        simpa [w, patchBits, j.isLt, ux] using this)
      have hw_ne_y : w ≠ y := fun h => hxd_ne (by
        have := congrFun h ⟨start + d, hsd1_le⟩
        simpa [w, xu, patchBits] using this)
      have hwB : BitString.equivFin m w ∈ B := by
        have heq : w = xu v := by
          funext i; dsimp only [w, xu, patchBits]; split_ifs <;> rfl
        rw [heq]; exact hxu_in_B v
      rw [hsupp w hwB hw_ne_x hw_ne_y, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hamp_yu (u : Fin d → Bool) :
      (stateAt m gs ψ₀ (a + d)).ofLp (yu u) =
        (((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * hadSign start d hsd_le (yu u)
          (fun j => y ⟨start + j.val, by omega⟩) * ψa.ofLp y := by
    rw [hst_d, stateAt_hadamardSeq_apply hsd_le ψa (yu u), mul_assoc]
    congr 1
    let uy : Fin d → Bool := fun j => y ⟨start + j.val, by omega⟩
    rw [Finset.sum_eq_single uy]
    · have hp : patchBits start d hsd_le (yu u) uy = y := by
        funext i; dsimp only [patchBits, yu, uy]
        by_cases hi : start ≤ i.val ∧ i.val < start + d
        · rw [dite_eq_left hi]
          exact congrArg y (Fin.ext (by dsimp; omega))
        · simp [hi]
      rw [hp]
    · intro v _ hne
      set w := patchBits start d hsd_le (yu u) v
      have hw_ne_y : w ≠ y := fun h => hne (funext fun j => by
        have := congrFun h ⟨start + j.val, by omega⟩
        simpa [w, patchBits, j.isLt, uy] using this)
      have hw_ne_x : w ≠ x := fun h => hxd_ne (by
        have := congrFun h ⟨start + d, hsd1_le⟩
        simpa [w, yu, patchBits] using this.symm)
      have hwB : BitString.equivFin m w ∈ B := by
        have heq : w = yu v := by
          funext i; dsimp only [w, yu, patchBits]; split_ifs <;> rfl
        rw [heq]; exact hyu_in_B v
      rw [hsupp w hwB hw_ne_x hw_ne_y, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsupp_d : ∀ w : Fin m → Bool, BitString.equivFin m w ∈ B →
      (stateAt m gs ψ₀ (a + d)).ofLp w ≠ 0 →
      ∃ u : Fin d → Bool, w = xu u ∨ w = yu u := by
    intro w hwB hwne
    rw [hst_d, stateAt_hadamardSeq_apply hsd_le ψa w] at hwne
    have hsum_ne : (∑ u : Fin d → Bool, hadSign start d hsd_le w u *
        ψa.ofLp (patchBits start d hsd_le w u)) ≠ 0 :=
      fun h0 => hwne (by rw [h0, mul_zero])
    obtain ⟨v, _, hvne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hp_ne : ψa.ofLp (patchBits start d hsd_le w v) ≠ 0 :=
      fun h0 => hvne (by rw [h0, mul_zero])
    have hpB : BitString.equivFin m (patchBits start d hsd_le w v) ∈ B := by
      -- Same wire-flip invariance shows `patchBits start d hsd_le w v ∈ B`.
      by_contra hnot
      -- Actually `patchBits` only modifies wires `< start + d`, and `w ∈ B`.
      have hflip_B (j : Fin d) (z : Fin m → Bool) :
          BitString.equivFin m z ∈ B ↔
            BitString.equivFin m (Function.update z ⟨start + j.val, by omega⟩
              (!z ⟨start + j.val, by omega⟩)) ∈ B := by
        have hgj : (hadamardRound start ℓ)[j.val]'(by rw [length_hadamardRound]; omega) =
            .hadamard (start + j.val) := by
              simp [hadamardRound, hadamardSeq, show j.val < ℓ by omega]
        have hBj := hB j.val (by omega); rw [hgj] at hBj
        have hne0 : (((DQPGate.hadamard (start + j.val)).unitary m :
            Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
            (BitString.equivFin m (Function.update z ⟨start + j.val, by omega⟩
              (!z ⟨start + j.val, by omega⟩)))
            (BitString.equivFin m z)) ≠ 0 := by
          have hge := dqpGate_unitary_norm_ge_on_supp (g := .hadamard (start + j.val))
            (by rw [DQPGate.wellFormed_hadamard]; omega) (BitString.equivFin m z)
            (BitString.equivFin m (Function.update z ⟨start + j.val, by omega⟩
              (!z ⟨start + j.val, by omega⟩)))
            (by simp [equivFin_update_not])
          intro h0; rw [h0, norm_zero] at hge
          have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
          linarith
        constructor
        · intro hz; by_contra hno; exact hne0 (hBj _ _ (Or.inr ⟨hno, hz⟩))
        · intro hz; by_contra hno; exact hne0 (hBj _ _ (Or.inl ⟨hz, hno⟩))
      have hstep : ∀ (k : ℕ) (hk : k ≤ d), BitString.equivFin m
          (fun i => if hi : start ≤ i.val ∧ i.val < start + k then v ⟨i.val - start, by omega⟩
            else w i) ∈ B := by
        intro k; induction k with
        | zero =>
          intro _
          have h0 : (fun i : Fin m => if hi : start ≤ i.val ∧ i.val < start + 0 then
              v ⟨i.val - start, by omega⟩ else w i) = w := funext fun i => dite_eq_right (by omega)
          rw [h0]; exact hwB
        | succ k ihk =>
          intro hk
          set w0 : Fin m → Bool := fun i =>
            if hi : start ≤ i.val ∧ i.val < start + k then v ⟨i.val - start, by omega⟩ else w i
          have hw0 := ihk (by omega)
          set w1 : Fin m → Bool := fun i =>
            if hi : start ≤ i.val ∧ i.val < start + (k + 1) then v ⟨i.val - start, by omega⟩
            else w i
          by_cases hsame : v ⟨k, by omega⟩ = w ⟨start + k, by omega⟩
          · have heq : w1 = w0 := by
              funext i; dsimp only [w1, w0]
              by_cases h1 : start ≤ i.val ∧ i.val < start + k
              · simp [h1, show start ≤ i.val ∧ i.val < start + (k + 1) by omega]
              · by_cases h2 : i.val = start + k
                · rw [dite_eq_left (show start ≤ i.val ∧ i.val < start + (k + 1) by omega),
                    dite_eq_right h1]
                  have hi1 : (⟨i.val - start, by omega⟩ : Fin d) = ⟨k, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  have hi2 : i = ⟨start + k, by omega⟩ := Fin.ext h2
                  rw [hi1, hi2, hsame]
                · simp [h1, show ¬ (start ≤ i.val ∧ i.val < start + (k + 1)) by omega]
            rwa [heq]
          · have heq : w1 = Function.update w0 ⟨start + k, by omega⟩
                (!w0 ⟨start + k, by omega⟩) := by
              funext i; dsimp only [w1, w0]
              by_cases h1 : start ≤ i.val ∧ i.val < start + k
              · have hne : i ≠ ⟨start + k, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                simp [h1, show start ≤ i.val ∧ i.val < start + (k + 1) by omega,
                  Function.update_of_ne hne]
              · by_cases h2 : i.val = start + k
                · have hi2 : i = ⟨start + k, by omega⟩ := Fin.ext h2
                  rw [hi2, Function.update_self]
                  rw [dite_eq_left (show start ≤ start + k ∧ start + k < start + (k + 1) by omega),
                    dite_eq_right (show ¬ (start ≤ start + k ∧ start + k < start + k) by omega)]
                  have hi1 : (⟨start + k - start, by omega⟩ : Fin d) = ⟨k, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hi1]
                  cases hv : v ⟨k, by omega⟩ <;> cases hw : w ⟨start + k, by omega⟩ <;> simp_all
                · have hne : i ≠ ⟨start + k, by omega⟩ := fun h => h2 (congrArg Fin.val h)
                  simp [h1, show ¬ (start ≤ i.val ∧ i.val < start + (k + 1)) by omega,
                    Function.update_of_ne hne]
            rw [heq]; exact (hflip_B ⟨k, by omega⟩ w0).mp hw0
      exact hnot (hstep d le_rfl)
    have hxy_case : patchBits start d hsd_le w v = x ∨ patchBits start d hsd_le w v = y := by
      by_contra hneither; push Not at hneither
      exact hp_ne (hsupp _ hpB hneither.1 hneither.2)
    refine ⟨fun j => w ⟨start + j.val, by omega⟩, ?_⟩
    rcases hxy_case with hx_eq | hy_eq
    · left; funext i; dsimp only [xu, patchBits]
      by_cases hi : start ≤ i.val ∧ i.val < start + d
      · rw [dite_eq_left hi]; exact congrArg w (Fin.ext (by dsimp; omega))
      · rw [dite_eq_right hi]
        have h' := congrFun hx_eq i; rw [patchBits, dite_eq_right hi] at h'; exact h'
    · right; funext i; dsimp only [yu, patchBits]
      by_cases hi : start ≤ i.val ∧ i.val < start + d
      · rw [dite_eq_left hi]; exact congrArg w (Fin.ext (by dsimp; omega))
      · rw [dite_eq_right hi]
        have h' := congrFun hy_eq i; rw [patchBits, dite_eq_right hi] at h'; exact h'
  -- At step `a + d`, `H(start + d)` collapses each pair `{xu u, yu u}` to a single state `zu u`!
  have hgd_fwd : gs[a + d]'(by omega) = .hadamard (start + d) := by
    rw [hgs_eq d (by omega)]; simp [hadamardRound, hadamardSeq, hd_lt]
  have hgd_rev : gs[a + (2 * ℓ - 1 - d)]'(by omega) = .hadamard (start + d) := by
    rw [hgs_eq (2 * ℓ - 1 - d) (by omega), getElem_hadamardRound_right (by omega) (by omega)]
    congr 1; omega
  have hst_d1 : stateAt m gs ψ₀ (a + d + 1) =
      (DQPGate.hadamard (start + d)).eval m (stateAt m gs ψ₀ (a + d)) := by
    simp [stateAt_succ, show a + d < gs.length by omega, hgd_fwd]
  have hst_mid_symm : stateAt m gs ψ₀ (a + (2 * ℓ - 1 - d)) = stateAt m gs ψ₀ (a + d + 1) := by
    have hsplit1 : hadamardRound start ℓ =
        hadamardSeq start (d + 1) ++
          (hadamardRound (start + d + 1) (ℓ - 1 - d) ++ (hadamardSeq start (d + 1)).reverse) := by
      unfold hadamardRound hadamardSeq
      have h1 : (List.range ℓ).map (fun j => DQPGate.hadamard (start + j)) =
          (List.range (d + 1)).map (fun j => DQPGate.hadamard (start + j)) ++
            (List.range (ℓ - 1 - d)).map (fun j => DQPGate.hadamard (start + d + 1 + j)) := by
        have hℓ_eq : ℓ = (d + 1) + (ℓ - 1 - d) := by omega
        conv_lhs => rw [hℓ_eq]
        rw [List.range_add, List.map_append, List.map_map]
        congr 1; apply List.map_congr_left; intro j _; dsimp only [Function.comp_apply]
        congr 1; omega
      rw [h1, List.reverse_append, List.append_assoc, List.append_assoc]
    rw [show a + d + 1 = a + (d + 1) by omega, hst_slice (2 * ℓ - 1 - d) (by omega),
      hst_slice (d + 1) (by omega), hsplit1]
    have hlen1 : (hadamardSeq start (d + 1)).length = d + 1 := length_hadamardSeq _ _
    have hlen2 : (hadamardRound (start + d + 1) (ℓ - 1 - d)).length = 2 * (ℓ - 1 - d) :=
      length_hadamardRound _ _
    have hidx : 2 * ℓ - 1 - d = (hadamardSeq start (d + 1)).length +
        (hadamardRound (start + d + 1) (ℓ - 1 - d)).length := by rw [hlen1, hlen2]; omega
    rw [hidx, stateAt_append_right,
      stateAt_append_left m (hadamardRound (start + d + 1) (ℓ - 1 - d)) _ _ le_rfl,
      stateAt_append_left m (hadamardSeq start (d + 1)) _ ψa (by omega), hlen1, hlen2]
    exact stateAt_hadamardRound_self (by omega) _
  have hst_after_rev_d : stateAt m gs ψ₀ (a + (2 * ℓ - d)) = stateAt m gs ψ₀ (a + d) := by
    rw [show a + (2 * ℓ - d) = (a + (2 * ℓ - 1 - d)) + 1 by omega, stateAt_succ,
      List.getElem?_eq_getElem (by omega : a + (2 * ℓ - 1 - d) < gs.length),
      hgd_rev, hst_mid_symm, hst_d1]
    dsimp only
    exact hadamard_eval_involutive hsd1_le _
  -- For each `u`, compute the exact collapsed state `zu u ∈ {xu u, yu u}` at `a + d + 1`.
  have hpm_u (u : Fin d → Bool) :
      (stateAt m gs ψ₀ (a + d)).ofLp (yu u) = (stateAt m gs ψ₀ (a + d)).ofLp (xu u) ∨
      (stateAt m gs ψ₀ (a + d)).ofLp (yu u) = -(stateAt m gs ψ₀ (a + d)).ofLp (xu u) := by
    rw [hamp_xu u, hamp_yu u]
    have hs1 : hadSign start d hsd_le (xu u) (fun j => x ⟨start + j.val, by omega⟩) = 1 ∨
        hadSign start d hsd_le (xu u) (fun j => x ⟨start + j.val, by omega⟩) = -1 := by
      have h := hadSign_sq hsd_le (xu u) (fun j => x ⟨start + j.val, by omega⟩)
      exact sq_eq_one_iff.mp (by rw [sq]; exact h)
    have hs2 : hadSign start d hsd_le (yu u) (fun j => y ⟨start + j.val, by omega⟩) = 1 ∨
        hadSign start d hsd_le (yu u) (fun j => y ⟨start + j.val, by omega⟩) = -1 := by
      have h := hadSign_sq hsd_le (yu u) (fun j => y ⟨start + j.val, by omega⟩)
      exact sq_eq_one_iff.mp (by rw [sq]; exact h)
    rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;> rcases hsign with hs | hs
    all_goals rw [h1, h2, hs]
    · left; ring
    · right; ring
    · right; ring
    · left; ring
    · right; ring
    · left; ring
    · left; ring
    · right; ring
  have hcol_u (u : Fin d → Bool) :
      ∃ z : Fin m → Bool, (z = xu u ∨ z = yu u) ∧
        (∀ w : Fin m → Bool, (w = xu u ∨ w = yu u) → w ≠ z →
          (stateAt m gs ψ₀ (a + d + 1)).ofLp w = 0) ∧
        ‖(stateAt m gs ψ₀ (a + d + 1)).ofLp z‖ ^ 2 =
          2 * ‖(stateAt m gs ψ₀ (a + d)).ofLp (yu u)‖ ^ 2 := by
    have hnorm_eq : ‖(stateAt m gs ψ₀ (a + d)).ofLp (yu u)‖ ^ 2 =
        ‖(stateAt m gs ψ₀ (a + d)).ofLp (xu u)‖ ^ 2 := by
      rcases hpm_u u with h | h <;> simp [h]
    have hinv2 : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
        Real.sq_sqrt (by norm_num), one_div]
    have hfx : Function.update (xu u) ⟨start + d, hsd1_le⟩ (!(xu u) ⟨start + d, hsd1_le⟩) =
        yu u := (hxu_yu_flip u).symm
    have hfy : Function.update (yu u) ⟨start + d, hsd1_le⟩ (!(yu u) ⟨start + d, hsd1_le⟩) =
        xu u := by rw [hxu_yu_flip u]; simp [Function.update_idem]
    have hne_xy : xu u ≠ yu u := fun h => hxd_ne (by
      have := congrFun h ⟨start + d, hsd1_le⟩; simpa [xu, yu, patchBits] using this)
    have hx_bit_ne : (xu u) ⟨start + d, hsd1_le⟩ ≠ (yu u) ⟨start + d, hsd1_le⟩ := by
      simpa [xu, yu, patchBits] using hxd_ne
    have hfx_eval : (stateAt m gs ψ₀ (a + d + 1)).ofLp (xu u) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (if (xu u) ⟨start + d, hsd1_le⟩ then
            (stateAt m gs ψ₀ (a + d)).ofLp (yu u) - (stateAt m gs ψ₀ (a + d)).ofLp (xu u)
           else (stateAt m gs ψ₀ (a + d)).ofLp (xu u) + (stateAt m gs ψ₀ (a + d)).ofLp (yu u)) := by
      rw [hst_d1, DQPGate.eval_apply (g := .hadamard (start + d)) hsd1_le]
      dsimp only; simp only [hsd1_le, ↓reduceDIte, hfx]
    have hfy_eval : (stateAt m gs ψ₀ (a + d + 1)).ofLp (yu u) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (if (yu u) ⟨start + d, hsd1_le⟩ then
            (stateAt m gs ψ₀ (a + d)).ofLp (xu u) - (stateAt m gs ψ₀ (a + d)).ofLp (yu u)
           else (stateAt m gs ψ₀ (a + d)).ofLp (yu u) + (stateAt m gs ψ₀ (a + d)).ofLp (xu u)) := by
      rw [hst_d1, DQPGate.eval_apply (g := .hadamard (start + d)) hsd1_le]
      dsimp only; simp only [hsd1_le, ↓reduceDIte, hfy]
    rcases hpm_u u with hsame | hopp <;> cases hbx : (xu u) ⟨start + d, hsd1_le⟩ <;>
      cases hby : (yu u) ⟨start + d, hsd1_le⟩
    all_goals try exact absurd (hbx.trans hby.symm) hx_bit_ne
    · refine ⟨xu u, Or.inl rfl, fun w hw hne => ?_, ?_⟩
      · rcases hw with rfl | rfl
        · exact absurd rfl hne
        · rw [hfy_eval, hby, hsame]; simp
      · rw [hfx_eval, hbx, hsame]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← two_mul, norm_mul, norm_mul, mul_pow, mul_pow, hinv2]; norm_num; ring
    · refine ⟨yu u, Or.inr rfl, fun w hw hne => ?_, ?_⟩
      · rcases hw with rfl | rfl
        · rw [hfx_eval, hbx, hsame]; simp
        · exact absurd rfl hne
      · rw [hfy_eval, hby, hsame]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← two_mul, norm_mul, norm_mul, mul_pow, mul_pow, hinv2]; norm_num; ring
    · refine ⟨yu u, Or.inr rfl, fun w hw hne => ?_, ?_⟩
      · rcases hw with rfl | rfl
        · rw [hfx_eval, hbx, hopp]; simp
        · exact absurd rfl hne
      · rw [hfy_eval, hby, hopp]; simp only [↓reduceIte, sub_neg_eq_add]
        rw [← two_mul, norm_mul, norm_mul, mul_pow, mul_pow, hinv2, norm_neg]; norm_num; ring
    · refine ⟨xu u, Or.inl rfl, fun w hw hne => ?_, ?_⟩
      · rcases hw with rfl | rfl
        · exact absurd rfl hne
        · rw [hfy_eval, hby, hopp]; simp
      · rw [hfx_eval, hbx, hopp]; simp only [↓reduceIte]
        have : -(stateAt m gs ψ₀ (a + d)).ofLp (xu u) - (stateAt m gs ψ₀ (a + d)).ofLp (xu u) =
            -(2 * (stateAt m gs ψ₀ (a + d)).ofLp (xu u)) := by ring
        rw [this, norm_mul, norm_neg, norm_mul, mul_pow, mul_pow, hinv2, norm_neg]; norm_num; ring
  choose zu hzu_mem hzu_zero hzu_norm using hcol_u
  have hzu_pos (u : Fin d → Bool) :
      0 < ‖(stateAt m gs ψ₀ (a + d + 1)).ofLp (zu u)‖ ^ 2 := by
    rw [hzu_norm u, hamp_yu u]
    have hny : ‖ψa.ofLp y‖ ^ 2 = ‖ψa.ofLp x‖ ^ 2 := by rcases hsign with h | h <;> simp [h]
    rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_hadSign, one_pow, mul_one, hny]
    have hinv : 0 < ‖(((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ)‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; positivity
    positivity
  -- Factor `hvTrans a (2 * ℓ)` into `[a, a+d+1)`, `[a+d+1, a+2ℓ-1-d)`, `[a+2ℓ-1-d, a+2ℓ-d)`,
  -- `[a+2ℓ-d, a+2ℓ)`.
  have htrans_mid (u : Fin d → Bool) :
      hvTrans T m gs ψ₀ (a + d + 1) (2 * (ℓ - 1 - d))
        (BitString.equivFin m (zu u)) (BitString.equivFin m (zu u)) = 1 := by
    let Bu : Set (Fin (2 ^ m)) := B ∩ {i | ∀ k : Fin m,
      (k.val < start + d + 1 ∨ start + ℓ ≤ k.val) →
        (BitString.equivFin m).symm i k = zu u k}
    have hzuB : BitString.equivFin m (zu u) ∈ B := by
      rcases hzu_mem u with h | h <;> rw [h]
      · exact hxu_in_B u
      · exact hyu_in_B u
    have hBu_blk : IsMatrixBlock (hvTrans T m gs ψ₀ (a + d + 1) (2 * (ℓ - 1 - d))) Bu := by
      refine isMatrixBlock_hvTrans hI m gs hψ₀ (by omega) fun s hs => ?_
      have hgs_s : gs[a + d + 1 + s]'(by omega) =
          (hadamardRound start ℓ)[d + 1 + s]'(by rw [length_hadamardRound]; omega) := by
        convert hgs_eq (d + 1 + s) (by omega) using 2; omega
      rw [hgs_s]
      refine isMatrixBlock_inter (hB (d + 1 + s) (by omega)) ?_
      have hwire_gt : ∃ w, start + d + 1 ≤ w ∧ w < start + ℓ ∧
          (hadamardRound start ℓ)[d + 1 + s]'(by rw [length_hadamardRound]; omega) =
            .hadamard w := by
        unfold hadamardRound hadamardSeq
        by_cases h1 : d + 1 + s < ℓ
        · rw [List.getElem_append_left (by simp [h1]), List.getElem_map, List.getElem_range]
          exact ⟨start + (d + 1 + s), by omega, by omega, rfl⟩
        · rw [List.getElem_append_right (by simp; omega), List.getElem_reverse]
          simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
          exact ⟨start + (ℓ - 1 - (d + 1 + s - ℓ)), by omega, by omega, rfl⟩
      obtain ⟨w, hw1, hw2, hgw⟩ := hwire_gt
      rw [hgw]
      refine isMatrixBlock_dqpGate_of_invariant
        (by rw [DQPGate.wellFormed_hadamard]; omega) fun z => ?_
      simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
      refine forall_congr' fun k => imp_congr_right fun hk => ?_
      have hne : k ≠ ⟨w, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [DQPGate.targetWire_hadamard]
      rw [Function.update_of_ne hne]
    refine hvTrans_unique_output_eq hM m gs hψ₀ (by omega) hBu_blk
      ⟨hzuB, by simp⟩ ?_ ⟨hzuB, by simp⟩ (by simpa using hzu_pos u)
    intro j ⟨hjB, hjEq⟩ hjne
    set w := (BitString.equivFin m).symm j
    have hw_ne : w ≠ zu u := fun h => hjne ((BitString.equivFin m).symm.injective (by simpa [w]))
    rw [show a + d + 1 + 2 * (ℓ - 1 - d) = a + (2 * ℓ - 1 - d) by omega, hst_mid_symm]
    by_contra hamp_ne
    have hamp_ne' : (stateAt m gs ψ₀ (a + d + 1)).ofLp w ≠ 0 := hamp_ne
    rw [hst_d1, DQPGate.eval_apply (g := .hadamard (start + d)) hsd1_le] at hamp_ne'
    dsimp only at hamp_ne'
    simp only [hsd1_le, ↓reduceDIte] at hamp_ne'
    set w' := Function.update w ⟨start + d, hsd1_le⟩ (!w ⟨start + d, hsd1_le⟩)
    have hor : (stateAt m gs ψ₀ (a + d)).ofLp w ≠ 0 ∨ (stateAt m gs ψ₀ (a + d)).ofLp w' ≠ 0 := by
      by_contra hboth; push Not at hboth
      cases w ⟨start + d, hsd1_le⟩ <;> simp [hboth.1, hboth.2] at hamp_ne'
    have hw'_in_B : BitString.equivFin m w' ∈ B := by
      have hgd : (hadamardRound start ℓ)[d]'(by rw [length_hadamardRound]; omega) =
          .hadamard (start + d) := by simp [hadamardRound, hadamardSeq, hd_lt]
      have hBd := hB d (by omega); rw [hgd] at hBd
      have hne0 : (((DQPGate.hadamard (start + d)).unitary m :
          Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
          (BitString.equivFin m w') (BitString.equivFin m w)) ≠ 0 := by
        have hge := dqpGate_unitary_norm_ge_on_supp (g := .hadamard (start + d))
          (by rw [DQPGate.wellFormed_hadamard]; omega) (BitString.equivFin m w)
          (BitString.equivFin m w') (by simp [w', equivFin_update_not])
        intro h0; rw [h0, norm_zero] at hge
        have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
        linarith
      have hwB' : BitString.equivFin m w ∈ B := by simpa [w] using hjB
      by_contra hnot; exact hne0 (hBd _ _ (Or.inr ⟨hnot, hwB'⟩))
    have hmatch (z : Fin m → Bool) (hzB : BitString.equivFin m z ∈ B)
        (hzne : (stateAt m gs ψ₀ (a + d)).ofLp z ≠ 0)
        (hz_ag : ∀ k : Fin m, k.val < start + d → z k = zu u k) :
        z = xu u ∨ z = yu u := by
      obtain ⟨u', hu'⟩ := hsupp_d z hzB hzne
      have hu_eq : u' = u := by
        funext r
        have h1 := hz_ag ⟨start + r.val, by omega⟩ (by dsimp; omega)
        have hzu_r : zu u ⟨start + r.val, by omega⟩ = u r := by
          rcases hzu_mem u with h | h <;> rw [h] <;> simp [xu, yu, patchBits, r.isLt]
        rw [hzu_r] at h1
        rcases hu' with h | h <;> rw [h] at h1 <;> simpa [xu, yu, patchBits, r.isLt] using h1
      rwa [hu_eq] at hu'
    have hw_in_pair : w = xu u ∨ w = yu u := by
      rcases hor with h1 | h2
      · exact hmatch w (by simpa [w] using hjB) h1 fun k hk => hjEq k (Or.inl (by omega))
      · have hz := hmatch w' hw'_in_B h2 fun k hk => by
          have hne : k ≠ ⟨start + d, hsd1_le⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          dsimp only [w']; rw [Function.update_of_ne hne]; exact hjEq k (Or.inl (by omega))
        rcases hz with h | h
        · right
          have hw_eq : w = Function.update w' ⟨start + d, hsd1_le⟩ (!w' ⟨start + d, hsd1_le⟩) := by
            simp [w', Function.update_idem]
          rw [hw_eq, h, ← hxu_yu_flip u]
        · left
          have hw_eq : w = Function.update w' ⟨start + d, hsd1_le⟩ (!w' ⟨start + d, hsd1_le⟩) := by
            simp [w', Function.update_idem]
          rw [hw_eq, h, hxu_yu_flip u]; simp [Function.update_idem]
    exact hamp_ne (hzu_zero u w hw_in_pair hw_ne)
  -- Reverse `H(start + d)` at step `a + (2 * ℓ - 1 - d)`: exact `1 / 2` from `zu u` to `yu u`.
  have htrans_rev_d (u : Fin d → Bool) :
      hvTrans T m gs ψ₀ (a + (2 * ℓ - 1 - d)) 1
        (BitString.equivFin m (zu u)) (BitString.equivFin m (yu u)) = 1 / 2 := by
    let P_u : Set (Fin (2 ^ m)) := {BitString.equivFin m (xu u), BitString.equivFin m (yu u)}
    have hPu_blk : IsMatrixBlock (hvTrans T m gs ψ₀ (a + (2 * ℓ - 1 - d)) 1) P_u := by
      rw [hvTrans_one]
      refine isMatrixBlock_hvStep hI m gs hψ₀ (by omega) ?_
      rw [hgd_rev]
      simpa only [P_u, hxu_yu_flip u] using isMatrixBlock_hadamard_pair hsd1_le (xu u)
    have hzu_in : BitString.equivFin m (zu u) ∈ P_u := by
      rcases hzu_mem u with h | h <;> simp [P_u, h]
    have huniq : ∀ i ∈ P_u, i ≠ BitString.equivFin m (zu u) →
        (stateAt m gs ψ₀ (a + (2 * ℓ - 1 - d))).ofLp ((BitString.equivFin m).symm i) = 0 := by
      intro i hi hine
      rw [hst_mid_symm]
      have hw : (BitString.equivFin m).symm i = xu u ∨ (BitString.equivFin m).symm i = yu u := by
        rcases hi with rfl | rfl <;> simp
      exact hzu_zero u _ hw (fun h => hine ((BitString.equivFin m).symm.injective (by simpa)))
    have heq := hvTrans_unique_input_eq hM m gs hψ₀ (by omega) hPu_blk hzu_in
      (by rw [hst_mid_symm]; simpa using hzu_pos u) huniq (by exact Or.inr rfl)
    rw [heq, show a + (2 * ℓ - 1 - d) + 1 = a + (2 * ℓ - d) by omega, hst_after_rev_d,
      hst_mid_symm]
    simp only [Equiv.symm_apply_apply]
    rw [hzu_norm u]
    have hpos : 0 < ‖(stateAt m gs ψ₀ (a + d)).ofLp (yu u)‖ ^ 2 := by
      have h := hzu_pos u; rw [hzu_norm u] at h; linarith
    have hne' : ‖(stateAt m gs ψ₀ (a + d)).ofLp (yu u)‖ ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hpos; exact lt_irrefl 0 hpos
    field_simp [hne']
  -- Tail `H(start + d - 1)..H(start)` across `[a + 2ℓ - d, a + 2ℓ)`: `yu u → y` with prob `1`.
  have htrans_tail (u : Fin d → Bool) :
      hvTrans T m gs ψ₀ (a + (2 * ℓ - d)) d
        (BitString.equivFin m (yu u)) (BitString.equivFin m y) = 1 := by
    let By : Set (Fin (2 ^ m)) :=
      B ∩ {i | (BitString.equivFin m).symm i ⟨start + d, hsd1_le⟩ = y ⟨start + d, hsd1_le⟩}
    have hBy_blk : IsMatrixBlock (hvTrans T m gs ψ₀ (a + (2 * ℓ - d)) d) By := by
      refine isMatrixBlock_hvTrans hI m gs hψ₀ (by omega) fun s hs => ?_
      have hgs_s : gs[a + (2 * ℓ - d) + s]'(by omega) =
          (hadamardRound start ℓ)[2 * ℓ - d + s]'(by rw [length_hadamardRound]; omega) := by
        convert hgs_eq (2 * ℓ - d + s) (by omega) using 2; omega
      rw [hgs_s]
      refine isMatrixBlock_inter (hB (2 * ℓ - d + s) (by omega)) ?_
      have hgw : (hadamardRound start ℓ)[2 * ℓ - d + s]'(by rw [length_hadamardRound]; omega) =
          .hadamard (start + (d - 1 - s)) := by
        rw [getElem_hadamardRound_right (by omega) (by omega)]; congr 1; omega
      rw [hgw]
      refine isMatrixBlock_dqpGate_of_invariant
        (by rw [DQPGate.wellFormed_hadamard]; omega) fun z => ?_
      have hne : (⟨start + d, hsd1_le⟩ : Fin m) ≠ ⟨start + (d - 1 - s), by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply, DQPGate.targetWire_hadamard]
      rw [Function.update_of_ne hne]
    have hyu_in_By : BitString.equivFin m (yu u) ∈ By :=
      ⟨hyu_in_B u, by simp [yu, patchBits]⟩
    have hy_in_By : BitString.equivFin m y ∈ By := ⟨hyB, by simp⟩
    have hyu_pos : 0 < ‖(stateAt m gs ψ₀ (a + (2 * ℓ - d))).ofLp (yu u)‖ ^ 2 := by
      rw [hst_after_rev_d]; have h := hzu_pos u; rw [hzu_norm u] at h; linarith
    refine hvTrans_unique_output_eq hM m gs hψ₀ (by omega) hBy_blk hy_in_By ?_ hyu_in_By
      (by simpa using hyu_pos)
    intro j ⟨hjB, hjBit⟩ hjne
    rw [show a + (2 * ℓ - d) + d = a + 2 * ℓ by omega, hst_end]
    have hne_y : (BitString.equivFin m).symm j ≠ y :=
      fun h => hjne ((BitString.equivFin m).symm.injective (by simpa))
    have hne_x : (BitString.equivFin m).symm j ≠ x := fun h => by
      have hjBit' : (BitString.equivFin m).symm j ⟨start + d, hsd1_le⟩ = y ⟨start + d, hsd1_le⟩ :=
        hjBit
      rw [h] at hjBit'
      exact hxd_ne hjBit'
    exact hsupp _ (by simpa using hjB) hne_x hne_y
  -- Combine all 4 segments via `hvTrans_add`.
  have hzu_inj : Function.Injective zu := fun u₁ u₂ h => by
    funext r
    have hr := congrFun h ⟨start + r.val, by omega⟩
    have h1 : zu u₁ ⟨start + r.val, by omega⟩ = u₁ r := by
      rcases hzu_mem u₁ with h' | h' <;> rw [h'] <;> simp [xu, yu, patchBits, r.isLt]
    have h2 : zu u₂ ⟨start + r.val, by omega⟩ = u₂ r := by
      rcases hzu_mem u₂ with h' | h' <;> rw [h'] <;> simp [xu, yu, patchBits, r.isLt]
    rwa [h1, h2] at hr
  have hpost_half (u : Fin d → Bool) :
      hvTrans T m gs ψ₀ (a + d + 1) (2 * ℓ - d - 1)
        (BitString.equivFin m (zu u)) (BitString.equivFin m y) = 1 / 2 := by
    have hsplit_len : 2 * ℓ - d - 1 = 2 * (ℓ - 1 - d) + (1 + d) := by omega
    rw [hsplit_len, hvTrans_add, hvTrans_add]
    have hst1 := isRowStochastic_hvTrans T m gs hψ₀ (a + d + 1) (2 * (ℓ - 1 - d))
    have hst2 := isRowStochastic_hvTrans T m gs hψ₀ (a + (2 * ℓ - 1 - d)) 1
    have hst3 := isRowStochastic_hvTrans T m gs hψ₀ (a + (2 * ℓ - d)) d
    have hmid_zero : ∀ k : Fin (2 ^ m), k ≠ BitString.equivFin m (zu u) →
        hvTrans T m gs ψ₀ (a + d + 1) (2 * (ℓ - 1 - d)) (BitString.equivFin m (zu u)) k = 0 := by
      intro k hne
      have hsum := hst1.2 (BitString.equivFin m (zu u))
      have h1 := htrans_mid u
      have hrest : ∑ j ∈ Finset.univ.erase (BitString.equivFin m (zu u)),
          hvTrans T m gs ψ₀ (a + d + 1) (2 * (ℓ - 1 - d)) (BitString.equivFin m (zu u)) j = 0 := by
        have := Finset.add_sum_erase Finset.univ
          (fun j => hvTrans T m gs ψ₀ (a + d + 1) (2 * (ℓ - 1 - d))
            (BitString.equivFin m (zu u)) j) (Finset.mem_univ (BitString.equivFin m (zu u)))
        linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hst1.1 _ j).mp hrest k
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
    rw [Matrix.mul_apply, Finset.sum_eq_single (BitString.equivFin m (zu u))
      (fun k _ hne => by rw [hmid_zero k hne, zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
      htrans_mid u, one_mul,
      show a + d + 1 + 2 * (ℓ - 1 - d) = a + (2 * ℓ - 1 - d) by omega,
      Matrix.mul_apply,
      show a + (2 * ℓ - 1 - d) + 1 = a + (2 * ℓ - d) by omega]
    -- In the inner sum over `k`, only `xu u` and `yu u` have nonzero weight from `zu u`, and
    -- `xu u` cannot reach `y` across `[a + 2ℓ - d, a + 2ℓ)`.
    have hrev_supp : ∀ k : Fin (2 ^ m),
        k ≠ BitString.equivFin m (xu u) → k ≠ BitString.equivFin m (yu u) →
        hvTrans T m gs ψ₀ (a + (2 * ℓ - 1 - d)) 1 (BitString.equivFin m (zu u)) k = 0 := by
      intro k hne1 hne2
      rw [hvTrans_one]
      let P_u : Set (Fin (2 ^ m)) := {BitString.equivFin m (xu u), BitString.equivFin m (yu u)}
      have hblk : IsMatrixBlock (hvStep T m gs ψ₀ (a + (2 * ℓ - 1 - d))) P_u :=
        isMatrixBlock_hvStep hI m gs hψ₀ (by omega : a + (2 * ℓ - 1 - d) < gs.length)
          (by rw [hgd_rev]; simpa only [P_u, hxu_yu_flip u] using
            isMatrixBlock_hadamard_pair hsd1_le (xu u))
      refine hblk _ k (Or.inl ⟨?_, ?_⟩)
      · rcases hzu_mem u with h | h <;> rw [h]
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact hne1 rfl
        · exact hne2 rfl
    have hxu_to_y :
        hvTrans T m gs ψ₀ (a + (2 * ℓ - d)) d (BitString.equivFin m (xu u))
          (BitString.equivFin m y) = 0 := by
      let Bx : Set (Fin (2 ^ m)) :=
        {i | (BitString.equivFin m).symm i ⟨start + d, hsd1_le⟩ = x ⟨start + d, hsd1_le⟩}
      have hBx_blk : IsMatrixBlock (hvTrans T m gs ψ₀ (a + (2 * ℓ - d)) d) Bx := by
        refine isMatrixBlock_hvTrans hI m gs hψ₀ (by omega) fun s hs => ?_
        have hgs_s : gs[a + (2 * ℓ - d) + s]'(by omega) =
            (hadamardRound start ℓ)[2 * ℓ - d + s]'(by rw [length_hadamardRound]; omega) := by
          convert hgs_eq (2 * ℓ - d + s) (by omega) using 2; omega
        rw [hgs_s]
        have hgw : (hadamardRound start ℓ)[2 * ℓ - d + s]'(by rw [length_hadamardRound]; omega) =
            .hadamard (start + (d - 1 - s)) := by
          rw [getElem_hadamardRound_right (by omega) (by omega)]; congr 1; omega
        rw [hgw]
        refine isMatrixBlock_dqpGate_of_invariant
          (by rw [DQPGate.wellFormed_hadamard]; omega) fun z => ?_
        have hne : (⟨start + d, hsd1_le⟩ : Fin m) ≠ ⟨start + (d - 1 - s), by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        simp only [Bx, Set.mem_ofPred_eq, Equiv.symm_apply_apply, DQPGate.targetWire_hadamard]
        rw [Function.update_of_ne hne]
      exact hBx_blk _ _ (Or.inl ⟨by simp [Bx, xu, patchBits], by simp [Bx, hxd_ne.symm]⟩)
    rw [Finset.sum_eq_single (BitString.equivFin m (yu u))]
    · rw [htrans_rev_d u, htrans_tail u, mul_one]
    · intro k _ hney
      by_cases hkx : k = BitString.equivFin m (xu u)
      · rw [hkx, hxu_to_y, mul_zero]
      · rw [hrev_supp k hkx hney, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Finally sum over the support `{zu u | u : Fin d → Bool}` at time `a + d + 1`.
  have hpref_sum :
      ∑ u : Fin d → Bool,
        hvTrans T m gs ψ₀ a (d + 1) (BitString.equivFin m x) (BitString.equivFin m (zu u)) = 1 := by
    have hst := isRowStochastic_hvTrans T m gs hψ₀ a (d + 1)
    have hB_pref : IsMatrixBlock (hvTrans T m gs ψ₀ a (d + 1)) B :=
      isMatrixBlock_hvTrans hI m gs hψ₀ (by omega) fun s hs => by
        rw [hgs_eq s (by omega)]; exact hB s (by omega)
    rw [← hst.2 (BitString.equivFin m x), ← Finset.sum_image (f := fun j =>
        hvTrans T m gs ψ₀ a (d + 1) (BitString.equivFin m x) j)
      (g := fun u => BitString.equivFin m (zu u))
      (fun u₁ _ u₂ _ h => hzu_inj ((BitString.equivFin m).injective h))]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
    by_cases hjB : j ∈ B
    · have hm := hvTrans_marginal hM m gs hψ₀ (by omega : a + (d + 1) ≤ gs.length) j
      have hamp0 : (stateAt m gs ψ₀ (a + (d + 1))).ofLp ((BitString.equivFin m).symm j) = 0 := by
        set w := (BitString.equivFin m).symm j
        by_contra hne
        have hne' := hne
        rw [show a + (d + 1) = a + d + 1 by omega, hst_d1,
          DQPGate.eval_apply (g := .hadamard (start + d)) hsd1_le] at hne'
        dsimp only at hne'
        simp only [hsd1_le, ↓reduceDIte] at hne'
        set w' := Function.update w ⟨start + d, hsd1_le⟩ (!w ⟨start + d, hsd1_le⟩)
        have hor : (stateAt m gs ψ₀ (a + d)).ofLp w ≠ 0 ∨
            (stateAt m gs ψ₀ (a + d)).ofLp w' ≠ 0 := by
          by_contra hboth; push Not at hboth
          cases w ⟨start + d, hsd1_le⟩ <;> simp [hboth.1, hboth.2] at hne'
        have hw'_in_B : BitString.equivFin m w' ∈ B := by
          have hgd : (hadamardRound start ℓ)[d]'(by rw [length_hadamardRound]; omega) =
              .hadamard (start + d) := by simp [hadamardRound, hadamardSeq, hd_lt]
          have hBd := hB d (by omega); rw [hgd] at hBd
          have hne0 : (((DQPGate.hadamard (start + d)).unitary m :
              Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
              (BitString.equivFin m w') (BitString.equivFin m w)) ≠ 0 := by
            have hge := dqpGate_unitary_norm_ge_on_supp (g := .hadamard (start + d))
              (by rw [DQPGate.wellFormed_hadamard]; omega) (BitString.equivFin m w)
              (BitString.equivFin m w') (by simp [w', equivFin_update_not])
            intro h0; rw [h0, norm_zero] at hge
            have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
            linarith
          by_contra hno; exact hne0 (hBd _ _ (Or.inr ⟨hno, by simpa [w] using hjB⟩))
        have hw_pair : ∃ u : Fin d → Bool, w = xu u ∨ w = yu u := by
          rcases hor with h1 | h2
          · exact hsupp_d w (by simpa [w] using hjB) h1
          · obtain ⟨u, hu⟩ := hsupp_d w' hw'_in_B h2
            refine ⟨u, ?_⟩
            have hww' : w = Function.update w' ⟨start + d, hsd1_le⟩ (!w' ⟨start + d, hsd1_le⟩) := by
              simp [w', Function.update_idem]
            rcases hu with h | h
            · right; rw [hww', h, ← hxu_yu_flip u]
            · left; rw [hww', h, hxu_yu_flip u]; simp [Function.update_idem]
        obtain ⟨u, hu⟩ := hw_pair
        have hw_ne_zu : w ≠ zu u := fun h => hnot (Finset.mem_image.mpr
          ⟨u, Finset.mem_univ u, (BitString.equivFin m).symm.injective (by simpa [w] using h.symm)⟩)
        exact hne (by rw [show a + (d + 1) = a + d + 1 by omega]; exact hzu_zero u w hu hw_ne_zu)
      rw [hamp0, norm_zero, zero_pow two_ne_zero] at hm
      have hle : hvTrans T m gs ψ₀ a (d + 1) (BitString.equivFin m x) j *
          ‖ψa.ofLp x‖ ^ 2 ≤ 0 := by
        rw [← hm]
        have hle1 := Finset.single_le_sum
          (f := fun i => hvTrans T m gs ψ₀ a (d + 1) i j *
            ‖ψa.ofLp ((BitString.equivFin m).symm i)‖ ^ 2)
          (fun i _ => mul_nonneg (hst.1 i j) (sq_nonneg _))
          (Finset.mem_univ (BitString.equivFin m x))
        simpa only [Equiv.symm_apply_apply] using hle1
      have hmul0 : hvTrans T m gs ψ₀ a (d + 1) (BitString.equivFin m x) j *
          ‖ψa.ofLp x‖ ^ 2 = 0 := le_antisymm hle (mul_nonneg (hst.1 _ j) (sq_nonneg _))
      exact (mul_eq_zero.mp hmul0).resolve_right hamp_pos.ne'
    · exact hB_pref _ j (Or.inl ⟨hxB, hjB⟩)
  rw [show 2 * ℓ = (d + 1) + (2 * ℓ - d - 1) by omega, hvTrans_add, Matrix.mul_apply]
  have hsum_img :
      (∑ k : Fin (2 ^ m),
        hvTrans T m gs ψ₀ a (d + 1) (BitString.equivFin m x) k *
          hvTrans T m gs ψ₀ (a + (d + 1)) (2 * ℓ - d - 1) k (BitString.equivFin m y)) =
      ∑ k ∈ Finset.univ.image (fun u : Fin d → Bool => BitString.equivFin m (zu u)),
        hvTrans T m gs ψ₀ a (d + 1) (BitString.equivFin m x) k *
          hvTrans T m gs ψ₀ (a + (d + 1)) (2 * ℓ - d - 1) k (BitString.equivFin m y) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hnot => ?_
    have h0 : hvTrans T m gs ψ₀ a (d + 1) (BitString.equivFin m x) k = 0 := by
      have hst := isRowStochastic_hvTrans T m gs hψ₀ a (d + 1)
      have hsum_on : ∑ j ∈ Finset.univ.image (fun u : Fin d → Bool => BitString.equivFin m (zu u)),
          hvTrans T m gs ψ₀ a (d + 1) (BitString.equivFin m x) j = 1 := by
        rw [Finset.sum_image (fun u₁ _ u₂ _ h => hzu_inj ((BitString.equivFin m).injective h))]
        exact hpref_sum
      have hrest : ∑ j ∈ Finset.univ \
            Finset.univ.image (fun u : Fin d → Bool => BitString.equivFin m (zu u)),
          hvTrans T m gs ψ₀ a (d + 1) (BitString.equivFin m x) j = 0 := by
        have := Finset.sum_sdiff (Finset.subset_univ
          (Finset.univ.image fun u : Fin d → Bool => BitString.equivFin m (zu u)))
          (f := fun j => hvTrans T m gs ψ₀ a (d + 1) (BitString.equivFin m x) j)
        linarith [hst.2 (BitString.equivFin m x)]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hst.1 _ j).mp hrest k
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hnot⟩)
    rw [h0, zero_mul]
  rw [hsum_img, Finset.sum_image (fun u₁ _ u₂ _ h => hzu_inj ((BitString.equivFin m).injective h))]
  simp_rw [show a + (d + 1) = a + d + 1 by omega, hpost_half, ← Finset.sum_mul, hpref_sum, one_mul]


end Papers.arxiv_2403_02543

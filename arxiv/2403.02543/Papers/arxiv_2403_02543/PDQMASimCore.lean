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

public import Papers.arxiv_2403_02543.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.PDQMACompiler

/-!
# Analytical Core for Fixed-Point `PDQMA` Simulation

Bitwise indexing lemmas for `BitString.equivFin`, coordinatewise action of `CNOT` and `R_y(θ)`,
the pure-integer algebraic certificate for `(cos (π / 8), sin (π / 8))`, homogeneous `ℓ²`
branch-error propagation, and the universal perturbation bound for `branchAcceptWeight`.

## Main results

* `Papers.arxiv_2403_02543.testBit_equivFin`, `equivFin_update_not`: bitwise indexing for
  `BitString.equivFin`.
* `Papers.arxiv_2403_02543.checkTrigCert_sound`, `checkTrigCert_complete`: integer certificate
  for `(cos (π / 8), sin (π / 8))`.
* `Papers.arxiv_2403_02543.sqrt_sum_norm_sq_sub_le`: homogeneous `ℓ²` branch-error propagation.
* `Papers.arxiv_2403_02543.abs_branchAcceptWeight_sub_le`: universal perturbation bound for
  `branchAcceptWeight`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.Complexity Cslib.BitString
open Finset Real
open scoped BigOperators


/-- Bit `t` of `(BitString.equivFin m x).val` equals `x ⟨t, ht⟩`. -/
theorem testBit_equivFin (m : ℕ) (x : Fin m → Bool) {t : ℕ} (ht : t < m) :
    (BitString.equivFin m x : ℕ).testBit t = x ⟨t, ht⟩ := by
  induction m generalizing t with
  | zero => omega
  | succ m ih =>
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    conv_lhs => rw [hx, BitString.val_equivFin_cons]
    cases t with
    | zero =>
      cases h0 : x 0 <;> simp [Nat.testBit_zero, h0]
    | succ t =>
      have ht' : t < m := Nat.lt_of_succ_lt_succ ht
      have hdiv : ((x 0).toNat + 2 * (BitString.equivFin m (Fin.tail x) : ℕ)) / 2 =
          (BitString.equivFin m (Fin.tail x) : ℕ) := by
        cases x 0 <;> simp [Bool.toNat]
        omega
      rw [Nat.testBit_succ, hdiv, ih (Fin.tail x) ht']
      rfl

/-- Flipping bit `t` of `x` XORs `(BitString.equivFin m x).val` with `2 ^ t`. -/
theorem equivFin_update_not (m : ℕ) (x : Fin m → Bool) {t : ℕ} (ht : t < m) :
    (BitString.equivFin m (Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩)) : ℕ) =
      (BitString.equivFin m x : ℕ) ^^^ 2 ^ t := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i < m
  · rw [testBit_equivFin m _ hi, testBit_equivFin m x hi]
    by_cases hit : t = i
    · subst hit
      simp [Function.update_self]
    · have hne : (⟨i, hi⟩ : Fin m) ≠ ⟨t, ht⟩ := Fin.ne_of_val_ne (Ne.symm hit)
      rw [Function.update_of_ne hne]
      simp [hit]
  · have h1 : (BitString.equivFin m (Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩)) : ℕ) < 2 ^ i :=
      lt_of_lt_of_le (BitString.equivFin m _).isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : (BitString.equivFin m x : ℕ) < 2 ^ i :=
      lt_of_lt_of_le (BitString.equivFin m x).isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hne : t ≠ i := by omega
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
    simp [hne]

theorem nat_and_two_pow_pos_iff (y t : ℕ) : 0 < (y &&& 2 ^ t) ↔ y.testBit t = true := by
  rw [Nat.pos_iff_ne_zero]
  constructor
  · intro hne
    by_contra hf
    have hf' : y.testBit t = false := Bool.eq_false_iff.mpr hf
    apply hne
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hti : t = i
    · subst hti; simp [hf']
    · simp [hti]
  · intro ht h0
    have := congrArg (fun n => n.testBit t) h0
    simp [Nat.testBit_and, ht] at this

theorem xor_two_pow_lt {m y t : ℕ} (hy : y < 2 ^ m) (ht : t < m) : y ^^^ 2 ^ t < 2 ^ m := by
  have hx := equivFin_update_not m ((BitString.equivFin m).symm ⟨y, hy⟩) ht
  simp only [Equiv.apply_symm_apply] at hx
  rw [← hx]
  exact (BitString.equivFin m _).isLt

theorem list_ofFn_equivFin_symm {m y : ℕ} (hy : y < 2 ^ m) :
    List.ofFn ((BitString.equivFin m).symm ⟨y, hy⟩) =
      (List.range m).map (fun i => decide (0 < (y &&& 2 ^ i))) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_ofFn] at hi
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  have htb := testBit_equivFin m ((BitString.equivFin m).symm ⟨y, hy⟩) hi
  simp only [Equiv.apply_symm_apply] at htb
  rw [Bool.eq_iff_iff, decide_eq_true_eq, nat_and_two_pow_pos_iff, htb]

/-! ### Part 2: Coordinatewise Gate Action and Approximate Rotations -/

private theorem qubits_ofLp_sum {ι : Type*} {m : ℕ} (s : Finset ι) (f : ι → Qubits m)
    (y : Fin m → Bool) : (∑ i ∈ s, f i).ofLp y = ∑ i ∈ s, (f i).ofLp y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private theorem qubits_eq_sum_ket {m : ℕ} (ψ : Qubits m) :
    ψ = ∑ x : Fin m → Bool, ψ.ofLp x • ket x := by
  ext y
  rw [qubits_ofLp_sum]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem applyCNOT_sum {ι : Type*} (m c t : ℕ) (s : Finset ι) (f : ι → Qubits m) :
    applyCNOT m c t (∑ i ∈ s, f i) = ∑ i ∈ s, applyCNOT m c t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : applyCNOT m c t 0 = 0 := by simpa using applyCNOT_smul m c t 0 0
    simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, applyCNOT_add, ih, Finset.sum_insert ha]

private theorem applySingleGate_sum {ι : Type*} (m : ℕ) (G : Gate 1) (t : ℕ) (s : Finset ι)
    (f : ι → Qubits m) :
    applySingleGate m G t (∑ i ∈ s, f i) = ∑ i ∈ s, applySingleGate m G t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : applySingleGate m G t 0 = 0 := by simpa using applySingleGate_smul m G t 0 0
    simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, applySingleGate_add, ih, Finset.sum_insert ha]

/-- Coordinatewise action of `applyCNOT` on an arbitrary `m`-qubit state `ψ`. -/
theorem applyCNOT_apply {m c t : ℕ} (h : c < m ∧ t < m ∧ c ≠ t) (ψ : Qubits m)
    (x : Fin m → Bool) :
    (applyCNOT m c t ψ).ofLp x =
      if x ⟨c, h.1⟩ then ψ.ofLp (Function.update x ⟨t, h.2.1⟩ (!x ⟨t, h.2.1⟩)) else ψ.ofLp x := by
  conv_lhs => rw [qubits_eq_sum_ket ψ, applyCNOT_sum]
  simp_rw [applyCNOT_smul, applyCNOT_ket h.1 h.2.1 h.2.2]
  rw [qubits_ofLp_sum]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
  let φ : (Fin m → Bool) → (Fin m → Bool) := fun y =>
    if y ⟨c, h.1⟩ then Function.update y ⟨t, h.2.1⟩ (!y ⟨t, h.2.1⟩) else y
  have hinv : ∀ y, φ (φ y) = y := fun y => by
    dsimp only [φ]
    by_cases hyc : y ⟨c, h.1⟩ = true
    · have hc_upd : Function.update y ⟨t, h.2.1⟩ (!y ⟨t, h.2.1⟩) ⟨c, h.1⟩ = true := by
        rw [Function.update_of_ne (Fin.ne_of_val_ne h.2.2), hyc]
      simp only [hyc, hc_upd, ↓reduceIte, Function.update_idem, Function.update_self, Bool.not_not,
        Function.update_eq_self]
    · simp [hyc]
  have hφ_eq : ∀ y : Fin m → Bool,
      Function.update y ⟨t, h.2.1⟩ (y ⟨t, h.2.1⟩ ^^ y ⟨c, h.1⟩) = φ y := fun y => by
    dsimp only [φ]
    cases hyc : y ⟨c, h.1⟩ <;> simp
  have hcond : ∀ y : Fin m → Bool, (x = φ y) ↔ y = φ x := fun y =>
    ⟨fun heq => by rw [heq, hinv], fun heq => by rw [heq, hinv]⟩
  simp_rw [hφ_eq, hcond]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  dsimp only [φ]; split_ifs <;> rfl

/-- Coordinatewise action of `applySingleGate m (rotGate θ) t` on an arbitrary `m`-qubit state. -/
theorem applySingleGate_rotGate_apply {m t : ℕ} (ht : t < m) (θ : ℝ) (ψ : Qubits m)
    (x : Fin m → Bool) :
    (applySingleGate m (rotGate θ) t ψ).ofLp x =
      if x ⟨t, ht⟩ = false then
        (cos θ : ℂ) * ψ.ofLp x - (sin θ : ℂ) * ψ.ofLp (Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩))
      else
        (sin θ : ℂ) * ψ.ofLp (Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩)) + (cos θ : ℂ) * ψ.ofLp x := by
  conv_lhs => rw [qubits_eq_sum_ket ψ, applySingleGate_sum]
  simp_rw [applySingleGate_smul, applySingleGate_rotGate_ket ht θ]
  rw [qubits_ofLp_sum]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply, mul_add,
    Finset.sum_add_distrib]
  have h1 : (∑ y : Fin m → Bool, ψ.ofLp y * ((cos θ : ℂ) * if x = y then 1 else 0)) =
      (cos θ : ℂ) * ψ.ofLp x := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  let flip : (Fin m → Bool) → (Fin m → Bool) := fun y => Function.update y ⟨t, ht⟩ (!y ⟨t, ht⟩)
  have hflip_inv : ∀ y, flip (flip y) = y := fun y => by
    simp only [flip, Function.update_idem, Function.update_self, Bool.not_not,
      Function.update_eq_self]
  have hcond : ∀ y, (x = flip y) ↔ y = flip x := fun y =>
    ⟨fun heq => by rw [heq, hflip_inv], fun heq => by rw [heq, hflip_inv]⟩
  have h2 : (∑ y : Fin m → Bool,
      ψ.ofLp y * ((if y ⟨t, ht⟩ then -(sin θ : ℂ) else (sin θ : ℂ)) *
        if x = flip y then 1 else 0)) =
      ψ.ofLp (flip x) * (if (flip x) ⟨t, ht⟩ then -(sin θ : ℂ) else (sin θ : ℂ)) := by
    simp_rw [hcond]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, h2]
  have hft : (flip x) ⟨t, ht⟩ = !x ⟨t, ht⟩ := Function.update_self _ _ _
  rw [hft]
  cases hx : x ⟨t, ht⟩ <;> simp [flip, hx] <;> ring

/-- Approximate real rotation `[[c, -s], [s, c]]` applied to wire `t < m` (identity if `t ≥ m`). -/
@[expose] noncomputable def applyApproxRot (m : ℕ) (c s : ℝ) (t : ℕ) (ψ : Qubits m) : Qubits m :=
  WithLp.toLp 2 fun x : Fin m → Bool =>
    if ht : t < m then
      if x ⟨t, ht⟩ = false then
        (c : ℂ) * ψ.ofLp x - (s : ℂ) * ψ.ofLp (Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩))
      else
        (s : ℂ) * ψ.ofLp (Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩)) + (c : ℂ) * ψ.ofLp x
    else ψ.ofLp x

theorem applyApproxRot_apply (m : ℕ) (c s : ℝ) (t : ℕ) (ψ : Qubits m) (x : Fin m → Bool) :
    (applyApproxRot m c s t ψ).ofLp x =
      if ht : t < m then
        if x ⟨t, ht⟩ = false then
          (c : ℂ) * ψ.ofLp x - (s : ℂ) * ψ.ofLp (Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩))
        else
          (s : ℂ) * ψ.ofLp (Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩)) + (c : ℂ) * ψ.ofLp x
      else ψ.ofLp x := rfl

private theorem norm_sq_rot_pair (c s : ℝ) (u v : ℂ) :
    ‖(c : ℂ) * u - (s : ℂ) * v‖ ^ 2 + ‖(s : ℂ) * u + (c : ℂ) * v‖ ^ 2 =
      (c ^ 2 + s ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem norm_sq_applyApproxRot {m t : ℕ} (ht : t < m) (c s : ℝ) (ψ : Qubits m) :
    ‖applyApproxRot m c s t ψ‖ ^ 2 = (c ^ 2 + s ^ 2) * ‖ψ‖ ^ 2 := by
  let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun x => Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩)
      invFun := fun x => Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩)
      left_inv := fun x => by
        simp [Function.update_idem, Function.update_self, Function.update_eq_self]
      right_inv := fun x => by
        simp [Function.update_idem, Function.update_self, Function.update_eq_self] }
  have h1 : ‖applyApproxRot m c s t ψ‖ ^ 2 =
      ∑ x : Fin m → Bool, ‖(applyApproxRot m c s t ψ).ofLp (flip x)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Fintype.sum_equiv flip _ _ fun _ => rfl).symm
  have h2 : ‖ψ‖ ^ 2 = ∑ x : Fin m → Bool, ‖ψ.ofLp (flip x)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Fintype.sum_equiv flip _ _ fun _ => rfl).symm
  have hdouble : 2 * ‖applyApproxRot m c s t ψ‖ ^ 2 = 2 * ((c ^ 2 + s ^ 2) * ‖ψ‖ ^ 2) := by
    have hL : 2 * ‖applyApproxRot m c s t ψ‖ ^ 2 =
        ∑ x : Fin m → Bool,
          (‖(applyApproxRot m c s t ψ).ofLp x‖ ^ 2 +
            ‖(applyApproxRot m c s t ψ).ofLp (flip x)‖ ^ 2) := by
      rw [two_mul, Finset.sum_add_distrib, ← h1, ← EuclideanSpace.norm_sq_eq]
    have hR : 2 * ((c ^ 2 + s ^ 2) * ‖ψ‖ ^ 2) =
        ∑ x : Fin m → Bool, (c ^ 2 + s ^ 2) * (‖ψ.ofLp x‖ ^ 2 + ‖ψ.ofLp (flip x)‖ ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← h2, ← EuclideanSpace.norm_sq_eq]
      ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hft : (flip x) ⟨t, ht⟩ = !x ⟨t, ht⟩ := Function.update_self _ _ _
    have hff : flip (flip x) = x := flip.symm_apply_apply x
    simp only [applyApproxRot, ht, ↓reduceDIte]
    change ‖if x ⟨t, ht⟩ = false then (c : ℂ) * ψ.ofLp x - (s : ℂ) * ψ.ofLp (flip x)
          else (s : ℂ) * ψ.ofLp (flip x) + (c : ℂ) * ψ.ofLp x‖ ^ 2 +
        ‖if (flip x) ⟨t, ht⟩ =
          false then (c : ℂ) * ψ.ofLp (flip x) - (s : ℂ) * ψ.ofLp (flip (flip x))
          else (s : ℂ) * ψ.ofLp (flip (flip x)) + (c : ℂ) * ψ.ofLp (flip x)‖ ^ 2 =
      (c ^ 2 + s ^ 2) * (‖ψ.ofLp x‖ ^ 2 + ‖ψ.ofLp (flip x)‖ ^ 2)
    rw [hft, hff]
    cases x ⟨t, ht⟩
    · simpa using norm_sq_rot_pair c s (ψ.ofLp x) (ψ.ofLp (flip x))
    · simp only [Bool.true_eq_false, ↓reduceIte, Bool.not_true]
      have := norm_sq_rot_pair c s (ψ.ofLp (flip x)) (ψ.ofLp x)
      linarith
  linarith

theorem norm_applyApproxRot {m t : ℕ} (ht : t < m) (c s : ℝ) (ψ : Qubits m) :
    ‖applyApproxRot m c s t ψ‖ = √(c ^ 2 + s ^ 2) * ‖ψ‖ := by
  have h1 := norm_sq_applyApproxRot ht c s ψ
  have h2 : (√(c ^ 2 + s ^ 2) * ‖ψ‖) ^ 2 = (c ^ 2 + s ^ 2) * ‖ψ‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (h1.trans h2.symm)

theorem applySingleGate_rotGate_sub_applyApproxRot {m t : ℕ} (ht : t < m) (θ c s : ℝ)
    (ψ : Qubits m) :
    applySingleGate m (rotGate θ) t ψ - applyApproxRot m c s t ψ =
      applyApproxRot m (cos θ - c) (sin θ - s) t ψ := by
  ext x
  simp only [PiLp.sub_apply, applySingleGate_rotGate_apply ht θ ψ x, applyApproxRot, ht,
    ↓reduceDIte, Complex.ofReal_sub]
  cases x ⟨t, ht⟩ <;> simp <;> ring

theorem norm_applySingleGate_rotGate_sub_applyApproxRot {m t : ℕ} (ht : t < m) (θ c s : ℝ)
    (ψ : Qubits m) :
    ‖applySingleGate m (rotGate θ) t ψ - applyApproxRot m c s t ψ‖ =
      √((cos θ - c) ^ 2 + (sin θ - s) ^ 2) * ‖ψ‖ := by
  rw [applySingleGate_rotGate_sub_applyApproxRot ht, norm_applyApproxRot ht]

/-! ### Part 3: Integer Algebraic Certificate for `(cos(π / 8), sin(π / 8))` -/

/-- Pure-integer certificate checking that `(cNat / D, sNat / D)` approximates
`(cos (π / 8), sin (π / 8))` to error `O(1 / D)`. -/
@[expose] def checkTrigCert (D cNat sNat : ℕ) : Bool :=
  let D2 := D * D
  let D3 := D2 * D
  let D4 := D2 * D2
  let c2 := cNat * cNat
  let s2 := sNat * sNat
  let diff := 2 * c2 - D2
  let lhs := 2 * (diff * diff)
  decide (0 < sNat) && decide (sNat < cNat) && decide (cNat < D) &&
    decide (D2 < 2 * c2) &&
    decide (lhs ≤ D4 + 16 * D3) && decide (D4 ≤ lhs + 16 * D3) &&
    decide (c2 + s2 ≤ D2 + 4 * D) && decide (D2 ≤ c2 + s2 + 4 * D)

theorem checkTrigCert_eq (D cNat sNat : ℕ) :
    checkTrigCert D cNat sNat =
      let D2 := D * D
      let D3 := D2 * D
      let D4 := D2 * D2
      let c2 := cNat * cNat
      let s2 := sNat * sNat
      let diff := 2 * c2 - D2
      let lhs := 2 * (diff * diff)
      decide (0 < sNat) && decide (sNat < cNat) && decide (cNat < D) &&
        decide (D2 < 2 * c2) &&
        decide (lhs ≤ D4 + 16 * D3) && decide (D4 ≤ lhs + 16 * D3) &&
        decide (c2 + s2 ≤ D2 + 4 * D) && decide (D2 ≤ c2 + s2 + 4 * D) := rfl

private theorem cos_pi_div_eight_pos : 0 < cos (π / 8) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem sin_pi_div_eight_pos : 0 < sin (π / 8) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private theorem two_cos_sq_pi_div_eight_sub_one :
    2 * cos (π / 8) ^ 2 - 1 = √2 / 2 := by
  have h1 : 2 * cos (π / 8) ^ 2 - 1 = cos (2 * (π / 8)) := (Real.cos_two_mul (π / 8)).symm
  rw [h1, show (2 : ℝ) * (π / 8) = π / 4 by ring, Real.cos_pi_div_four]

private theorem cos_pi_div_eight_gt_half : (1 / 2 : ℝ) < cos (π / 8) := by
  have h := two_cos_sq_pi_div_eight_sub_one
  have hsq : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [cos_pi_div_eight_pos]

private theorem sin_pi_div_eight_gt_quarter : (1 / 4 : ℝ) < sin (π / 8) := by
  have h := two_cos_sq_pi_div_eight_sub_one
  have hcs := Real.cos_sq_add_sin_sq (π / 8)
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt : √2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  nlinarith [sin_pi_div_eight_pos]

theorem checkTrigCert_sound {D cNat sNat : ℕ} (hD : 0 < D)
    (hcert : checkTrigCert D cNat sNat = true) :
    |(cNat : ℝ) / D - cos (π / 8)| + |(sNat : ℝ) / D - sin (π / 8)| ≤ 160 / (D : ℝ) := by
  simp only [checkTrigCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨hs0, hsc⟩, hcD⟩, h2c⟩, hL1⟩, hL2⟩, hcs1⟩, hcs2⟩
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  set c : ℝ := (cNat : ℝ) / D
  set s : ℝ := (sNat : ℝ) / D
  have hc0 : 0 < c := div_pos (by exact_mod_cast (lt_trans hs0 hsc)) hDr
  have hc1 : c < 1 := (div_lt_one hDr).mpr (by exact_mod_cast hcD)
  have hs_pos : 0 < s := div_pos (by exact_mod_cast hs0) hDr
  have hdiff_sub : ((2 * (cNat * cNat) - D * D : ℕ) : ℝ) = 2 * (cNat : ℝ) ^ 2 - (D : ℝ) ^ 2 := by
    rw [Nat.cast_sub (le_of_lt h2c)]; push_cast; ring
  have hL1r : 2 * (2 * (cNat : ℝ) ^ 2 - (D : ℝ) ^ 2) ^ 2 ≤ (D : ℝ) ^ 4 + 16 * (D : ℝ) ^ 3 := by
    have hcast : ((2 * ((2 * (cNat * cNat) - D * D) * (2 * (cNat * cNat) - D * D)) : ℕ) : ℝ) ≤
        (((D * D) * (D * D) + 16 * ((D * D) * D) : ℕ) : ℝ) := Nat.cast_le.mpr hL1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hdiff_sub] at hcast
    linarith
  have hL2r : (D : ℝ) ^ 4 ≤ 2 * (2 * (cNat : ℝ) ^ 2 - (D : ℝ) ^ 2) ^ 2 + 16 * (D : ℝ) ^ 3 := by
    have hcast : (((D * D) * (D * D) : ℕ) : ℝ) ≤
        ((2 * ((2 * (cNat * cNat) - D * D) * (2 * (cNat * cNat) - D * D)) +
          16 * ((D * D) * D) : ℕ) : ℝ) := Nat.cast_le.mpr hL2
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hdiff_sub] at hcast
    linarith
  have hu_pos : 0 < 2 * c ^ 2 - 1 := by
    have h2cr : (D : ℝ) ^ 2 < 2 * (cNat : ℝ) ^ 2 := by
      have : (D * D : ℝ) < (2 * (cNat * cNat) : ℝ) := by exact_mod_cast h2c
      linarith
    have : 2 * c ^ 2 - 1 = (2 * (cNat : ℝ) ^ 2 - (D : ℝ) ^ 2) / (D : ℝ) ^ 2 := by
      dsimp only [c]; field_simp
    rw [this]
    exact div_pos (by linarith) (by positivity)
  have hu_err : |2 * (2 * c ^ 2 - 1) ^ 2 - 1| ≤ 16 / (D : ℝ) := by
    have hrew : 2 * (2 * c ^ 2 - 1) ^ 2 - 1 =
        (2 * (2 * (cNat : ℝ) ^ 2 - (D : ℝ) ^ 2) ^ 2 - (D : ℝ) ^ 4) / (D : ℝ) ^ 4 := by
      dsimp only [c]; field_simp
    rw [hrew, abs_div, abs_of_pos (pow_pos hDr 4), div_le_iff₀ (pow_pos hDr 4)]
    have hnum : |2 * (2 * (cNat : ℝ) ^ 2 - (D : ℝ) ^ 2) ^ 2 - (D : ℝ) ^ 4| ≤ 16 * (D : ℝ) ^ 3 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |2 * (2 * (cNat : ℝ) ^ 2 - (D : ℝ) ^ 2) ^ 2 - (D : ℝ) ^ 4|
        ≤ 16 * (D : ℝ) ^ 3 := hnum
      _ = 16 / (D : ℝ) * (D : ℝ) ^ 4 := by field_simp
  set u : ℝ := 2 * c ^ 2 - 1
  set u0 : ℝ := √2 / 2
  have hu0_sq : 2 * u0 ^ 2 = 1 := by
    dsimp only [u0]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hu0_gt : (1 / 2 : ℝ) < u0 := by
    dsimp only [u0]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hfac : 2 * u ^ 2 - 1 = 2 * (u - u0) * (u + u0) := by linarith [hu0_sq]
  have hu_diff : |u - u0| ≤ 16 / (D : ℝ) := by
    have habs : |2 * u ^ 2 - 1| = 2 * |u - u0| * (u + u0) := by
      rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (show 0 < u + u0 by linarith)]
    have hge1 : 1 ≤ 2 * (u + u0) := by linarith
    have hle : |u - u0| ≤ |u - u0| * (2 * (u + u0)) :=
      le_mul_of_one_le_right (abs_nonneg _) hge1
    linarith
  have hc_err : |c - cos (π / 8)| ≤ 16 / (D : ℝ) := by
    have hu_eq : u - u0 = 2 * (c - cos (π / 8)) * (c + cos (π / 8)) := by
      have h0 := two_cos_sq_pi_div_eight_sub_one
      dsimp only [u, u0]; linarith
    have habs : |u - u0| = 2 * |c - cos (π / 8)| * (c + cos (π / 8)) := by
      rw [hu_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (show 0 < c + cos (π / 8) by linarith [cos_pi_div_eight_pos])]
    have hge1 : 1 ≤ 2 * (c + cos (π / 8)) := by linarith [cos_pi_div_eight_gt_half]
    have hle : |c - cos (π / 8)| ≤ |c - cos (π / 8)| * (2 * (c + cos (π / 8))) :=
      le_mul_of_one_le_right (abs_nonneg _) hge1
    linarith
  have hcs_err : |c ^ 2 + s ^ 2 - 1| ≤ 4 / (D : ℝ) := by
    have hcs1r : (cNat : ℝ) ^ 2 + (sNat : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 + 4 * (D : ℝ) := by
      have : (cNat * cNat + sNat * sNat : ℝ) ≤ (D * D + 4 * D : ℝ) := by exact_mod_cast hcs1
      linarith
    have hcs2r : (D : ℝ) ^ 2 ≤ (cNat : ℝ) ^ 2 + (sNat : ℝ) ^ 2 + 4 * (D : ℝ) := by
      have : (D * D : ℝ) ≤ (cNat * cNat + sNat * sNat + 4 * D : ℝ) := by exact_mod_cast hcs2
      linarith
    have hrew : c ^ 2 + s ^ 2 - 1 =
      ((cNat : ℝ) ^ 2 + (sNat : ℝ) ^ 2 - (D : ℝ) ^ 2) / (D : ℝ) ^ 2 := by
      dsimp only [c, s]; field_simp
    rw [hrew, abs_div, abs_of_pos (sq_pos_of_pos hDr), div_le_iff₀ (sq_pos_of_pos hDr)]
    have hnum : |(cNat : ℝ) ^ 2 + (sNat : ℝ) ^ 2 - (D : ℝ) ^ 2| ≤ 4 * (D : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(cNat : ℝ) ^ 2 + (sNat : ℝ) ^ 2 - (D : ℝ) ^ 2|
        ≤ 4 * (D : ℝ) := hnum
      _ = 4 / (D : ℝ) * (D : ℝ) ^ 2 := by field_simp
  have hcsq_err : |c ^ 2 - cos (π / 8) ^ 2| ≤ 32 / (D : ℝ) := by
    have : c ^ 2 - cos (π / 8) ^ 2 = (c - cos (π / 8)) * (c + cos (π / 8)) := by ring
    rw [this, abs_mul, abs_of_pos (show 0 < c + cos (π / 8) by linarith [cos_pi_div_eight_pos])]
    have hle2 : c + cos (π / 8) ≤ 2 := by linarith [Real.cos_le_one (π / 8)]
    have h1 := mul_le_mul hc_err hle2 (by linarith [cos_pi_div_eight_pos]) (by positivity)
    have hmul : 16 / (D : ℝ) * 2 = 32 / (D : ℝ) := by ring
    linarith only [h1, hmul]
  have hssq_err : |s ^ 2 - sin (π / 8) ^ 2| ≤ 36 / (D : ℝ) := by
    have h1 := Real.cos_sq_add_sin_sq (π / 8)
    have : s ^ 2 - sin (π / 8) ^ 2 = (c ^ 2 + s ^ 2 - 1) - (c ^ 2 - cos (π / 8) ^ 2) := by linarith
    rw [this]
    calc |(c ^ 2 + s ^ 2 - 1) - (c ^ 2 - cos (π / 8) ^ 2)|
        ≤ |c ^ 2 + s ^ 2 - 1| + |c ^ 2 - cos (π / 8) ^ 2| := abs_sub _ _
      _ ≤ 4 / (D : ℝ) + 32 / (D : ℝ) := add_le_add hcs_err hcsq_err
      _ = 36 / (D : ℝ) := by ring
  have hs_err : |s - sin (π / 8)| ≤ 144 / (D : ℝ) := by
    have : s ^ 2 - sin (π / 8) ^ 2 = (s - sin (π / 8)) * (s + sin (π / 8)) := by ring
    rw [this, abs_mul,
      abs_of_pos (show 0 < s + sin (π / 8) by linarith [sin_pi_div_eight_pos])] at hssq_err
    have hge : (1 / 4 : ℝ) ≤ s + sin (π / 8) := by linarith [sin_pi_div_eight_gt_quarter]
    have h1 : |s - sin (π / 8)| * (1 / 4) ≤ |s - sin (π / 8)| * (s + sin (π / 8)) :=
      mul_le_mul_of_nonneg_left hge (abs_nonneg _)
    have h4 : 4 * (36 / (D : ℝ)) = 144 / (D : ℝ) := by ring
    linarith only [h1, hssq_err, h4]
  have hsum160 : 16 / (D : ℝ) + 144 / (D : ℝ) = 160 / (D : ℝ) := by ring
  linarith only [hc_err, hs_err, hsum160]

theorem checkTrigCert_complete {D : ℕ} (hD : 64 ≤ D) :
    checkTrigCert D ⌊(D : ℝ) * cos (π / 8)⌋₊ ⌊(D : ℝ) * sin (π / 8)⌋₊ = true := by
  have hDr : (64 : ℝ) ≤ D := by exact_mod_cast hD
  have hDp : (0 : ℝ) < D := by linarith
  set cNat := ⌊(D : ℝ) * cos (π / 8)⌋₊
  set sNat := ⌊(D : ℝ) * sin (π / 8)⌋₊
  have hc_le : (cNat : ℝ) ≤ (D : ℝ) * cos (π / 8) :=
    Nat.floor_le (mul_nonneg (le_of_lt hDp) (le_of_lt cos_pi_div_eight_pos))
  have hc_gt : (D : ℝ) * cos (π / 8) - 1 < (cNat : ℝ) := by
    linarith [Nat.lt_floor_add_one ((D : ℝ) * cos (π / 8))]
  have hs_le : (sNat : ℝ) ≤ (D : ℝ) * sin (π / 8) :=
    Nat.floor_le (mul_nonneg (le_of_lt hDp) (le_of_lt sin_pi_div_eight_pos))
  have hs_gt : (D : ℝ) * sin (π / 8) - 1 < (sNat : ℝ) := by
    linarith [Nat.lt_floor_add_one ((D : ℝ) * sin (π / 8))]
  have hcos_lt_one : cos (π / 8) < 1 := by
    nlinarith [Real.cos_sq_add_sin_sq (π / 8), sin_pi_div_eight_gt_quarter, cos_pi_div_eight_pos]
  have hsin_lt_cos : sin (π / 8) < cos (π / 8) - 1 / 4 := by
    have h1 := two_cos_sq_pi_div_eight_sub_one
    have h2 := Real.cos_sq_add_sin_sq (π / 8)
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrt1 : (1.4 : ℝ) < √2 := by nlinarith [Real.sqrt_nonneg 2]
    have hrt2 : √2 < (1.42 : ℝ) := by nlinarith [Real.sqrt_nonneg 2]
    have hc_lo : (0.9 : ℝ) < cos (π / 8) := by nlinarith [cos_pi_div_eight_pos]
    have hs_hi : sin (π / 8) < (0.45 : ℝ) := by nlinarith [sin_pi_div_eight_pos]
    linarith
  have hs0 : 0 < sNat := by
    have : (1 : ℝ) < (sNat : ℝ) := by nlinarith [sin_pi_div_eight_gt_quarter]
    exact_mod_cast (by linarith : (0 : ℝ) < (sNat : ℝ))
  have hsc : sNat < cNat := by
    have : (sNat : ℝ) < (cNat : ℝ) := by nlinarith
    exact_mod_cast this
  have hcD : cNat < D := by
    have : (cNat : ℝ) < (D : ℝ) := by nlinarith
    exact_mod_cast this
  have h2c : D * D < 2 * (cNat * cNat) := by
    have hcos_lo : (0.8 : ℝ) < cos (π / 8) := by
      have h1 := two_cos_sq_pi_div_eight_sub_one
      have hrt : (1.4 : ℝ) < √2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      nlinarith [cos_pi_div_eight_pos]
    have hc_075 : 3 / 4 * (D : ℝ) < (cNat : ℝ) := by nlinarith
    have : (D : ℝ) ^ 2 < 2 * (cNat : ℝ) ^ 2 := by nlinarith
    exact_mod_cast (by linarith : (D * D : ℝ) < (2 * (cNat * cNat) : ℝ))
  have hdiff_sub : ((2 * (cNat * cNat) - D * D : ℕ) : ℝ) = 2 * (cNat : ℝ) ^ 2 - (D : ℝ) ^ 2 := by
    rw [Nat.cast_sub (le_of_lt h2c)]; push_cast; ring
  have hdelta_lo : -1 < (cNat : ℝ) - (D : ℝ) * cos (π / 8) := by linarith
  have hdelta_hi : (cNat : ℝ) - (D : ℝ) * cos (π / 8) ≤ 0 := by linarith
  set δ : ℝ := (cNat : ℝ) - (D : ℝ) * cos (π / 8)
  have hdiff_eq : 2 * (cNat : ℝ) ^ 2 - (D : ℝ) ^ 2 =
      (D : ℝ) ^ 2 * (√2 / 2) + (4 * (D : ℝ) * cos (π / 8) * δ + 2 * δ ^ 2) := by
    have h1 := two_cos_sq_pi_div_eight_sub_one
    have hcn : (cNat : ℝ) = (D : ℝ) * cos (π / 8) + δ := by dsimp only [δ]; ring
    rw [hcn]; linear_combination (D : ℝ) ^ 2 * h1
  set η : ℝ := 4 * (D : ℝ) * cos (π / 8) * δ + 2 * δ ^ 2
  have hη_abs : |η| ≤ 4 * (D : ℝ) + 2 := by
    rw [abs_le]
    have hcos1 : cos (π / 8) ≤ 1 := Real.cos_le_one _
    have hδsq : 0 ≤ δ ^ 2 := sq_nonneg δ
    have hδsq1 : δ ^ 2 ≤ 1 := by nlinarith
    constructor <;> nlinarith [cos_pi_div_eight_pos]
  have hL_eq : 2 * (2 * (cNat : ℝ) ^ 2 - (D : ℝ) ^ 2) ^ 2 - (D : ℝ) ^ 4 =
      2 * √2 * (D : ℝ) ^ 2 * η + 2 * η ^ 2 := by
    rw [hdiff_eq]
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hsq]; ring
  have hL_abs : |2 * (2 * (cNat : ℝ) ^ 2 - (D : ℝ) ^ 2) ^ 2 - (D : ℝ) ^ 4| ≤ 16 * (D : ℝ) ^ 3 := by
    rw [hL_eq]
    have hrt : √2 ≤ 3 / 2 := by
      have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith only [hsq, Real.sqrt_nonneg 2]
    have hη_le : |η| ≤ 5 * (D : ℝ) := by linarith only [hη_abs, hDr]
    have h1 : |2 * √2 * (D : ℝ) ^ 2 * η| ≤ 3 * (D : ℝ) ^ 2 * (5 * (D : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 * √2 * (D : ℝ) ^ 2 by positivity)]
      have hcoef : 2 * √2 * (D : ℝ) ^ 2 ≤ 3 * (D : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (show 2 * √2 ≤
          3 by linarith only [hrt]) (sq_nonneg (D : ℝ))
        linarith only [this]
      exact mul_le_mul hcoef hη_le (abs_nonneg η) (by positivity)
    have h2 : |2 * η ^ 2| ≤ 50 * (D : ℝ) ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have hη_sq : η ^ 2 ≤ (5 * (D : ℝ)) ^ 2 := by
        have hlo : -(5 * (D : ℝ)) ≤ η := (abs_le.mp hη_le).1
        have hhi : η ≤ 5 * (D : ℝ) := (abs_le.mp hη_le).2
        nlinarith only [hlo, hhi]
      linarith only [hη_sq]
    have h50 : 50 * (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right (show (50 : ℝ) ≤
        (D : ℝ) by linarith only [hDr]) (sq_nonneg (D : ℝ))
      have hpow3 : (D : ℝ) * (D : ℝ) ^ 2 = (D : ℝ) ^ 3 := by ring
      linarith only [this, hpow3]
    have h15 : 3 * (D : ℝ) ^ 2 * (5 * (D : ℝ)) = 15 * (D : ℝ) ^ 3 := by ring
    calc |2 * √2 * (D : ℝ) ^ 2 * η + 2 * η ^ 2|
        ≤ |2 * √2 * (D : ℝ) ^ 2 * η| + |2 * η ^ 2| := abs_add_le _ _
      _ ≤ 3 * (D : ℝ) ^ 2 * (5 * (D : ℝ)) + 50 * (D : ℝ) ^ 2 := add_le_add h1 h2
      _ ≤ 16 * (D : ℝ) ^ 3 := by linarith only [h50, h15]
  have hL1 : 2 * ((2 * (cNat * cNat) - D * D) * (2 * (cNat * cNat) - D * D)) ≤
      (D * D) * (D * D) + 16 * ((D * D) * D) := by
    have hab := (abs_le.mp hL_abs).2
    refine Nat.cast_le (α := ℝ).mp ?_
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hdiff_sub]
    have hpow : (2 * (cNat : ℝ) ^ 2 - (D : ℝ) ^ 2) * (2 * (cNat : ℝ) ^ 2 - (D : ℝ) ^ 2) =
        (2 * (cNat : ℝ) ^ 2 - (D : ℝ) ^ 2) ^ 2 := by ring
    have hd4 : ((D : ℝ) * (D : ℝ)) * ((D : ℝ) * (D : ℝ)) = (D : ℝ) ^ 4 := by ring
    have hd3 : ((D : ℝ) * (D : ℝ)) * (D : ℝ) = (D : ℝ) ^ 3 := by ring
    linarith only [hab, hpow, hd4, hd3]
  have hL2 : (D * D) * (D * D) ≤
      2 * ((2 * (cNat * cNat) - D * D) * (2 * (cNat * cNat) - D * D)) + 16 * ((D * D) * D) := by
    have hab := (abs_le.mp hL_abs).1
    refine Nat.cast_le (α := ℝ).mp ?_
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hdiff_sub]
    have hpow : (2 * (cNat : ℝ) ^ 2 - (D : ℝ) ^ 2) * (2 * (cNat : ℝ) ^ 2 - (D : ℝ) ^ 2) =
        (2 * (cNat : ℝ) ^ 2 - (D : ℝ) ^ 2) ^ 2 := by ring
    have hd4 : ((D : ℝ) * (D : ℝ)) * ((D : ℝ) * (D : ℝ)) = (D : ℝ) ^ 4 := by ring
    have hd3 : ((D : ℝ) * (D : ℝ)) * (D : ℝ) = (D : ℝ) ^ 3 := by ring
    linarith only [hab, hpow, hd4, hd3]
  have hcs1 : cNat * cNat + sNat * sNat ≤ D * D + 4 * D := by
    have hcs := Real.cos_sq_add_sin_sq (π / 8)
    have hc_sq : (cNat : ℝ) ^ 2 ≤ ((D : ℝ) * cos (π / 8)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg cNat) hc_le 2
    have hs_sq : (sNat : ℝ) ^ 2 ≤ ((D : ℝ) * sin (π / 8)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg sNat) hs_le 2
    have hsum_eq : ((D : ℝ) * cos (π / 8)) ^ 2 + ((D : ℝ) * sin (π / 8)) ^ 2 = (D : ℝ) ^ 2 := by
      linear_combination (D : ℝ) ^ 2 * hcs
    have h1 : (cNat : ℝ) * (cNat : ℝ) + (sNat : ℝ) * (sNat : ℝ) ≤
        (D : ℝ) * (D : ℝ) + 4 * (D : ℝ) := by
      have hsq1 : (cNat : ℝ) ^ 2 = (cNat : ℝ) * (cNat : ℝ) := sq _
      have hsq2 : (sNat : ℝ) ^ 2 = (sNat : ℝ) * (sNat : ℝ) := sq _
      have hsq3 : (D : ℝ) ^ 2 = (D : ℝ) * (D : ℝ) := sq _
      linarith only [hc_sq, hs_sq, hsum_eq, hDp, hsq1, hsq2, hsq3]
    exact_mod_cast h1
  have hcs2 : D * D ≤ cNat * cNat + sNat * sNat + 4 * D := by
    have hcs := Real.cos_sq_add_sin_sq (π / 8)
    have hcos1 : cos (π / 8) ≤ 1 := Real.cos_le_one _
    have hsin1 : sin (π / 8) ≤ 1 := Real.sin_le_one _
    have hc2 : ((D : ℝ) * cos (π / 8)) ^ 2 - 2 * (D : ℝ) ≤ (cNat : ℝ) ^ 2 := by
      nlinarith only [hc_gt, hc_le, hDp, hcos1, cos_pi_div_eight_pos,
        Nat.cast_nonneg (α := ℝ) cNat]
    have hs2 : ((D : ℝ) * sin (π / 8)) ^ 2 - 2 * (D : ℝ) ≤ (sNat : ℝ) ^ 2 := by
      nlinarith only [hs_gt, hs_le, hDp, hsin1, sin_pi_div_eight_pos,
        Nat.cast_nonneg (α := ℝ) sNat]
    have hsum_eq : ((D : ℝ) * cos (π / 8)) ^ 2 + ((D : ℝ) * sin (π / 8)) ^ 2 = (D : ℝ) ^ 2 := by
      linear_combination (D : ℝ) ^ 2 * hcs
    have h1 : (D : ℝ) * (D : ℝ) ≤
        (cNat : ℝ) * (cNat : ℝ) + (sNat : ℝ) * (sNat : ℝ) + 4 * (D : ℝ) := by
      have hsq1 : (cNat : ℝ) ^ 2 = (cNat : ℝ) * (cNat : ℝ) := sq _
      have hsq2 : (sNat : ℝ) ^ 2 = (sNat : ℝ) * (sNat : ℝ) := sq _
      have hsq3 : (D : ℝ) ^ 2 = (D : ℝ) * (D : ℝ) := sq _
      linarith only [hc2, hs2, hsum_eq, hsq1, hsq2, hsq3]
    exact_mod_cast h1
  simp only [checkTrigCert, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨hs0, hsc⟩, hcD⟩, h2c⟩, hL1⟩, hL2⟩, hcs1⟩, hcs2⟩

/-! ### Part 4: Single-Branch Indexing and Homogeneous `ℓ²` Error Propagation -/

/-- Number of `.measure` gates in a `List PDQPGate`. -/
@[expose] def countMeasures : List PDQPGate → ℕ
  | [] => 0
  | .measure _ :: gs => countMeasures gs + 1
  | _ :: gs => countMeasures gs

@[simp] theorem countMeasures_nil : countMeasures [] = 0 := rfl
@[simp] theorem countMeasures_cnot (c t : ℕ) (gs : List PDQPGate) :
    countMeasures (.cnot c t :: gs) = countMeasures gs := rfl
@[simp] theorem countMeasures_rotPi8 (t : ℕ) (gs : List PDQPGate) :
    countMeasures (.rotPi8 t :: gs) = countMeasures gs := rfl
@[simp] theorem countMeasures_measure (t : ℕ) (gs : List PDQPGate) :
    countMeasures (.measure t :: gs) = countMeasures gs + 1 := rfl

/-- Number of `.rotPi8` gates in a `List PDQPGate`. -/
@[expose] def countRots : List PDQPGate → ℕ
  | [] => 0
  | .rotPi8 _ :: gs => countRots gs + 1
  | _ :: gs => countRots gs

@[simp] theorem countRots_nil : countRots [] = 0 := rfl
@[simp] theorem countRots_cnot (c t : ℕ) (gs : List PDQPGate) :
    countRots (.cnot c t :: gs) = countRots gs := rfl
@[simp] theorem countRots_rotPi8 (t : ℕ) (gs : List PDQPGate) :
    countRots (.rotPi8 t :: gs) = countRots gs + 1 := rfl
@[simp] theorem countRots_measure (t : ℕ) (gs : List PDQPGate) :
    countRots (.measure t :: gs) = countRots gs := rfl

theorem countMeasures_le_length (gs : List PDQPGate) : countMeasures gs ≤ gs.length := by
  induction gs with
  | nil => simp [countMeasures]
  | cons g gs ih => cases g <;> simp [countMeasures] <;> omega

theorem countRots_le_length (gs : List PDQPGate) : countRots gs ≤ gs.length := by
  induction gs with
  | nil => simp [countRots]
  | cons g gs ih => cases g <;> simp [countRots] <;> omega

/-- Exact single branch indexed by measurement-outcome bits `bIdx` starting at bit `k`. -/
@[expose] noncomputable def evalSingleBranch (m : ℕ) : List PDQPGate → ℕ → ℕ → Qubits m → Qubits m
  | [], _, _, ψ => ψ
  | .cnot c t :: gs, bIdx, k, ψ => evalSingleBranch m gs bIdx k (applyCNOT m c t ψ)
  | .rotPi8 t :: gs, bIdx, k, ψ =>
      evalSingleBranch m gs bIdx k (applySingleGate m rotPi8Gate t ψ)
  | .measure t :: gs, bIdx, k, ψ =>
      evalSingleBranch m gs bIdx (k + 1) (projBit m t (bIdx.testBit k) ψ)

/-- Approximate single branch using `applyApproxRot m c s` in place of `rotPi8Gate`. -/
@[expose] noncomputable def evalSingleBranchApprox (m : ℕ) (c s : ℝ) :
    List PDQPGate → ℕ → ℕ → Qubits m → Qubits m
  | [], _, _, ψ => ψ
  | .cnot c' t :: gs, bIdx, k, ψ => evalSingleBranchApprox m c s gs bIdx k (applyCNOT m c' t ψ)
  | .rotPi8 t :: gs, bIdx, k, ψ =>
      evalSingleBranchApprox m c s gs bIdx k (applyApproxRot m c s t ψ)
  | .measure t :: gs, bIdx, k, ψ =>
      evalSingleBranchApprox m c s gs bIdx (k + 1) (projBit m t (bIdx.testBit k) ψ)

@[simp] theorem evalSingleBranchApprox_nil (m : ℕ) (c s : ℝ) (bIdx k : ℕ) (ψ : Qubits m) :
    evalSingleBranchApprox m c s [] bIdx k ψ = ψ := rfl
@[simp] theorem evalSingleBranchApprox_cnot (m : ℕ) (c s : ℝ) (c' t : ℕ) (gs : List PDQPGate)
    (bIdx k : ℕ) (ψ : Qubits m) :
    evalSingleBranchApprox m c s (.cnot c' t :: gs) bIdx k ψ =
      evalSingleBranchApprox m c s gs bIdx k (applyCNOT m c' t ψ) := rfl
@[simp] theorem evalSingleBranchApprox_rotPi8 (m : ℕ) (c s : ℝ) (t : ℕ) (gs : List PDQPGate)
    (bIdx k : ℕ) (ψ : Qubits m) :
    evalSingleBranchApprox m c s (.rotPi8 t :: gs) bIdx k ψ =
      evalSingleBranchApprox m c s gs bIdx k (applyApproxRot m c s t ψ) := rfl
@[simp] theorem evalSingleBranchApprox_measure (m : ℕ) (c s : ℝ) (t : ℕ) (gs : List PDQPGate)
    (bIdx k : ℕ) (ψ : Qubits m) :
    evalSingleBranchApprox m c s (.measure t :: gs) bIdx k ψ =
      evalSingleBranchApprox m c s gs bIdx (k + 1) (projBit m t (bIdx.testBit k) ψ) := rfl

private theorem evalSingleBranch_shift (m : ℕ) (gs : List PDQPGate) (bIdx k : ℕ) (ψ : Qubits m) :
    evalSingleBranch m gs bIdx (k + 1) ψ = evalSingleBranch m gs (bIdx / 2) k ψ := by
  induction gs generalizing k ψ with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | cnot c t => exact ih k _
    | rotPi8 t => exact ih k _
    | measure t =>
      simp only [evalSingleBranch, Nat.testBit_succ]
      exact ih (k + 1) _

private theorem evalSingleBranchApprox_shift (m : ℕ) (c s : ℝ) (gs : List PDQPGate)
    (bIdx k : ℕ) (ψ : Qubits m) :
    evalSingleBranchApprox m c s gs bIdx (k + 1) ψ =
      evalSingleBranchApprox m c s gs (bIdx / 2) k ψ := by
  induction gs generalizing k ψ with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | cnot c' t => exact ih k _
    | rotPi8 t => exact ih k _
    | measure t =>
      simp only [evalSingleBranchApprox, Nat.testBit_succ]
      exact ih (k + 1) _

private def finTwoPowSuccEquiv (M : ℕ) : Fin (2 ^ (M + 1)) ≃ Fin (2 ^ M) × Bool where
  toFun i := (⟨i.val / 2, by
    have hi : i.val < 2 ^ M * 2 := by simpa [pow_succ] using i.isLt
    omega⟩, i.val.testBit 0)
  invFun p := ⟨2 * p.1.val + p.2.toNat, by
    have hp := p.1.isLt; rw [pow_succ]; cases p.2 <;> simp <;> omega⟩
  left_inv i := by
    apply Fin.ext
    simp only [Nat.testBit_zero]
    have hdm := Nat.div_add_mod i.val 2
    rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> simp [h] <;> omega
  right_inv p := by
    rcases p with ⟨q, b⟩
    apply Prod.ext
    · apply Fin.ext; cases b <;> simp; omega
    · cases b <;> simp [Nat.testBit_zero]

private theorem sum_fin_congr {a b : ℕ} (h : a = b) (f : ℕ → ℝ) :
    (∑ i : Fin a, f i.val) = ∑ i : Fin b, f i.val :=
  Fintype.sum_equiv (finCongr h) _ _ fun _ => rfl

private theorem sum_fin_two_pow_succ {M : ℕ} (f : ℕ → ℝ) :
    (∑ i : Fin (2 ^ (M + 1)), f i.val) =
      (∑ q : Fin (2 ^ M), f (2 * q.val)) + (∑ q : Fin (2 ^ M), f (2 * q.val + 1)) := by
  rw [Fintype.sum_equiv (finTwoPowSuccEquiv M) _
    (fun p : Fin (2 ^ M) × Bool => f (2 * p.1.val + p.2.toNat)) (fun i => by
      congr 1
      have h := congrArg Fin.val ((finTwoPowSuccEquiv M).left_inv i)
      exact h.symm)]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool, add_comm]
  simp

theorem sum_map_evalBranches_eq_sum_singleBranch (m : ℕ) (gs : List PDQPGate) (ψ : Qubits m)
    (F : Qubits m → ℝ) :
    ((evalBranches m gs ψ).map F).sum =
      ∑ bIdx : Fin (2 ^ countMeasures gs), F (evalSingleBranch m gs bIdx.val 0 ψ) := by
  induction gs generalizing ψ with
  | nil =>
    rw [sum_fin_congr (f := fun n => F (evalSingleBranch m [] n 0 ψ))
      (show 2 ^ countMeasures [] = 1 by rfl), Fin.sum_univ_one]
    simp [evalBranches_nil, evalSingleBranch]
  | cons g gs ih =>
    cases g with
    | cnot c t =>
      rw [sum_fin_congr (f := fun n => F (evalSingleBranch m (.cnot c t :: gs) n 0 ψ))
        (show 2 ^ countMeasures (.cnot c t :: gs) = 2 ^ countMeasures gs by rfl)]
      exact ih (applyCNOT m c t ψ)
    | rotPi8 t =>
      rw [sum_fin_congr (f := fun n => F (evalSingleBranch m (.rotPi8 t :: gs) n 0 ψ))
        (show 2 ^ countMeasures (.rotPi8 t :: gs) = 2 ^ countMeasures gs by rfl)]
      exact ih (applySingleGate m rotPi8Gate t ψ)
    | measure t =>
      rw [sum_fin_congr (f := fun n => F (evalSingleBranch m (.measure t :: gs) n 0 ψ))
        (show 2 ^ countMeasures (.measure t :: gs) = 2 ^ (countMeasures gs + 1) by rfl)]
      simp only [evalBranches_measure, List.map_append, List.sum_append]
      rw [sum_fin_two_pow_succ (f := fun n => F (evalSingleBranch m (.measure t :: gs) n 0 ψ)),
        ih, ih]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ => ?_)
        (Finset.sum_congr rfl fun q _ => ?_)
      · simp only [evalSingleBranch, evalSingleBranch_shift]
        have h0 : (2 * q.val).testBit 0 = false := by simp [Nat.testBit_zero]
        have hdiv : (2 * q.val) / 2 = q.val := by omega
        rw [h0, hdiv]
      · simp only [evalSingleBranch, evalSingleBranch_shift]
        have h1 : (2 * q.val + 1).testBit 0 = true := by simp [Nat.testBit_zero]
        have hdiv : (2 * q.val + 1) / 2 = q.val := by omega
        rw [h1, hdiv]

private theorem sqrt_add_sq_le {a0 b0 a1 b1 : ℝ} (_ha0 : 0 ≤ a0) (_hb0 : 0 ≤ b0)
    (_ha1 : 0 ≤ a1) (_hb1 : 0 ≤ b1) :
    √((a0 + b0) ^ 2 + (a1 + b1) ^ 2) ≤ √(a0 ^ 2 + a1 ^ 2) + √(b0 ^ 2 + b1 ^ 2) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hcs : a0 * b0 + a1 * b1 ≤ √(a0 ^ 2 + a1 ^ 2) * √(b0 ^ 2 + b1 ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hsq : (a0 * b0 + a1 * b1) ^ 2 ≤ (a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2) := by
      nlinarith [sq_nonneg (a0 * b1 - a1 * b0)]
    exact Real.le_sqrt_of_sq_le hsq
  have hs1 : √(a0 ^ 2 + a1 ^ 2) ^ 2 = a0 ^ 2 + a1 ^ 2 := Real.sq_sqrt (by positivity)
  have hs2 : √(b0 ^ 2 + b1 ^ 2) ^ 2 = b0 ^ 2 + b1 ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

theorem sum_norm_sq_evalSingleBranchApprox (m : ℕ) (c s : ℝ) (gs : List PDQPGate)
    (hgs : ∀ g ∈ gs, g.WellFormed m) (ψ : Qubits m) :
    (∑ bIdx : Fin (2 ^ countMeasures gs),
      ‖evalSingleBranchApprox m c s gs bIdx.val 0 ψ‖ ^ 2) =
      (c ^ 2 + s ^ 2) ^ countRots gs * ‖ψ‖ ^ 2 := by
  induction gs generalizing ψ with
  | nil =>
    rw [sum_fin_congr (f := fun n => ‖evalSingleBranchApprox m c s [] n 0 ψ‖ ^ 2)
      (show 2 ^ countMeasures [] = 1 by rfl), Fin.sum_univ_one]
    simp [countRots, evalSingleBranchApprox]
  | cons g gs ih =>
    have hg := hgs g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, g'.WellFormed m := fun g' h' => hgs g' (List.mem_cons_of_mem _ h')
    cases g with
    | cnot c' t =>
      rw [sum_fin_congr (f := fun n => ‖evalSingleBranchApprox m c s (.cnot c' t :: gs) n 0 ψ‖ ^ 2)
        (show 2 ^ countMeasures (.cnot c' t :: gs) = 2 ^ countMeasures gs by rfl)]
      dsimp only [countRots, evalSingleBranchApprox]
      rw [ih hrest, norm_applyCNOT]
    | rotPi8 t =>
      rw [sum_fin_congr (f := fun n => ‖evalSingleBranchApprox m c s (.rotPi8 t :: gs) n 0 ψ‖ ^ 2)
        (show 2 ^ countMeasures (.rotPi8 t :: gs) = 2 ^ countMeasures gs by rfl)]
      dsimp only [countRots, evalSingleBranchApprox]
      rw [ih hrest, norm_sq_applyApproxRot hg, pow_succ]
      ring
    | measure t =>
      rw [sum_fin_congr (f := fun n => ‖evalSingleBranchApprox m c s (.measure t :: gs) n 0 ψ‖ ^ 2)
        (show 2 ^ countMeasures (.measure t :: gs) = 2 ^ (countMeasures gs + 1) by rfl),
        sum_fin_two_pow_succ (f := fun n =>
          ‖evalSingleBranchApprox m c s (.measure t :: gs) n 0 ψ‖ ^ 2)]
      dsimp only [countRots]
      have h0 : (∑ q : Fin (2 ^ countMeasures gs),
          ‖evalSingleBranchApprox m c s (.measure t :: gs) (2 * q.val) 0 ψ‖ ^ 2) =
          (c ^ 2 + s ^ 2) ^ countRots gs * ‖projBit m t false ψ‖ ^ 2 := by
        convert ih hrest (projBit m t false ψ) using 2 with q
        simp only [evalSingleBranchApprox, evalSingleBranchApprox_shift]
        have hb : (2 * q.val).testBit 0 = false := by simp [Nat.testBit_zero]
        have hd : (2 * q.val) / 2 = q.val := by omega
        rw [hb, hd]
      have h1 : (∑ q : Fin (2 ^ countMeasures gs),
          ‖evalSingleBranchApprox m c s (.measure t :: gs) (2 * q.val + 1) 0 ψ‖ ^ 2) =
          (c ^ 2 + s ^ 2) ^ countRots gs * ‖projBit m t true ψ‖ ^ 2 := by
        convert ih hrest (projBit m t true ψ) using 2 with q
        simp only [evalSingleBranchApprox, evalSingleBranchApprox_shift]
        have hb : (2 * q.val + 1).testBit 0 = true := by simp [Nat.testBit_zero]
        have hd : (2 * q.val + 1) / 2 = q.val := by omega
        rw [hb, hd]
      rw [h0, h1, ← mul_add, norm_sq_projBit_add m t hg]

/-- Homogeneous `ℓ²` branch-error bound between exact and approximate execution of `gs`. -/
theorem sqrt_sum_norm_sq_sub_le (m : ℕ) {c s ε : ℝ} (hε : 0 ≤ ε)
    (hrot_err : √((cos (π / 8) - c) ^ 2 + (sin (π / 8) - s) ^ 2) ≤ ε)
    (hrot_norm : √(c ^ 2 + s ^ 2) ≤ 1 + ε)
    (gs : List PDQPGate) (hgs : ∀ g ∈ gs, g.WellFormed m) (ψ ψ' : Qubits m) :
    √(∑ bIdx : Fin (2 ^ countMeasures gs),
        ‖evalSingleBranch m gs bIdx.val 0 ψ -
          evalSingleBranchApprox m c s gs bIdx.val 0 ψ'‖ ^ 2) ≤
      ‖ψ - ψ'‖ + (countRots gs : ℝ) * ε * (1 + ε) ^ countRots gs * ‖ψ'‖ := by
  induction gs generalizing ψ ψ' with
  | nil =>
    rw [sum_fin_congr (f := fun n =>
      ‖evalSingleBranch m [] n 0 ψ - evalSingleBranchApprox m c s [] n 0 ψ'‖ ^ 2)
      (show 2 ^ countMeasures [] = 1 by rfl), Fin.sum_univ_one]
    simp [countRots, evalSingleBranch, evalSingleBranchApprox]
  | cons g gs ih =>
    have hg := hgs g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, g'.WellFormed m := fun g' h' => hgs g' (List.mem_cons_of_mem _ h')
    cases g with
    | cnot c' t =>
      rw [sum_fin_congr (f := fun n =>
        ‖evalSingleBranch m (.cnot c' t :: gs) n 0 ψ -
          evalSingleBranchApprox m c s (.cnot c' t :: gs) n 0 ψ'‖ ^ 2)
        (show 2 ^ countMeasures (.cnot c' t :: gs) = 2 ^ countMeasures gs by rfl)]
      dsimp only [countRots, evalSingleBranch, evalSingleBranchApprox]
      have h := ih hrest (applyCNOT m c' t ψ) (applyCNOT m c' t ψ')
      rwa [← applyCNOT_sub, norm_applyCNOT, norm_applyCNOT] at h
    | rotPi8 t =>
      rw [sum_fin_congr (f := fun n =>
        ‖evalSingleBranch m (.rotPi8 t :: gs) n 0 ψ -
          evalSingleBranchApprox m c s (.rotPi8 t :: gs) n 0 ψ'‖ ^ 2)
        (show 2 ^ countMeasures (.rotPi8 t :: gs) = 2 ^ countMeasures gs by rfl)]
      dsimp only [countRots, evalSingleBranch, evalSingleBranchApprox]
      have hsub := ih hrest (applySingleGate m rotPi8Gate t ψ) (applyApproxRot m c s t ψ')
      have h1 : ‖applySingleGate m rotPi8Gate t ψ - applyApproxRot m c s t ψ'‖ ≤
          ‖ψ - ψ'‖ + ε * ‖ψ'‖ := by
        have htri : applySingleGate m rotPi8Gate t ψ - applyApproxRot m c s t ψ' =
            applySingleGate m rotPi8Gate t (ψ - ψ') +
              (applySingleGate m (rotGate (π / 8)) t ψ' - applyApproxRot m c s t ψ') := by
          rw [applySingleGate_sub, rotPi8Gate_eq]; abel
        rw [htri]
        calc ‖applySingleGate m rotPi8Gate t (ψ - ψ') +
                (applySingleGate m (rotGate (π / 8)) t ψ' - applyApproxRot m c s t ψ')‖
            ≤ ‖applySingleGate m rotPi8Gate t (ψ - ψ')‖ +
                ‖applySingleGate m (rotGate (π / 8)) t ψ' - applyApproxRot m c s t ψ'‖ :=
              norm_add_le _ _
          _ = ‖ψ - ψ'‖ + √((cos (π / 8) - c) ^ 2 + (sin (π / 8) - s) ^ 2) * ‖ψ'‖ := by
              rw [norm_applySingleGate, norm_applySingleGate_rotGate_sub_applyApproxRot hg]
          _ ≤ ‖ψ - ψ'‖ + ε * ‖ψ'‖ := by
              gcongr
      have h2 : ‖applyApproxRot m c s t ψ'‖ ≤ (1 + ε) * ‖ψ'‖ := by
        rw [norm_applyApproxRot hg]
        exact mul_le_mul_of_nonneg_right hrot_norm (norm_nonneg _)
      have hpow1 : (1 : ℝ) ≤ (1 + ε) ^ (countRots gs + 1) :=
        one_le_pow₀ (by linarith)
      have h3 : (countRots gs : ℝ) * ε * (1 + ε) ^ countRots gs * ‖applyApproxRot m c s t ψ'‖ ≤
          (countRots gs : ℝ) * ε * (1 + ε) ^ (countRots gs + 1) * ‖ψ'‖ := by
        calc (countRots gs : ℝ) * ε * (1 + ε) ^ countRots gs * ‖applyApproxRot m c s t ψ'‖
            ≤ (countRots gs : ℝ) * ε * (1 + ε) ^ countRots gs * ((1 + ε) * ‖ψ'‖) := by
              gcongr
          _ = (countRots gs : ℝ) * ε * (1 + ε) ^ (countRots gs + 1) * ‖ψ'‖ := by
              rw [pow_succ]; ring
      calc √(∑ bIdx : Fin (2 ^ countMeasures gs),
              ‖evalSingleBranch m gs bIdx.val 0 (applySingleGate m rotPi8Gate t ψ) -
                evalSingleBranchApprox m c s gs bIdx.val 0 (applyApproxRot m c s t ψ')‖ ^ 2)
          ≤ ‖applySingleGate m rotPi8Gate t ψ - applyApproxRot m c s t ψ'‖ +
              (countRots gs : ℝ) * ε * (1 + ε) ^ countRots gs * ‖applyApproxRot m c s t ψ'‖ := hsub
        _ ≤ ‖ψ - ψ'‖ + ε * ‖ψ'‖ +
              (countRots gs : ℝ) * ε * (1 + ε) ^ (countRots gs + 1) * ‖ψ'‖ := add_le_add h1 h3
        _ ≤ ‖ψ - ψ'‖ + ε * (1 + ε) ^ (countRots gs + 1) * ‖ψ'‖ +
              (countRots gs : ℝ) * ε * (1 + ε) ^ (countRots gs + 1) * ‖ψ'‖ := by
              have hεn : 0 ≤ ε * ‖ψ'‖ := by positivity
              have : ε * ‖ψ'‖ ≤ ε * (1 + ε) ^ (countRots gs + 1) * ‖ψ'‖ := by
                have := mul_le_mul_of_nonneg_left hpow1 hεn
                linarith
              linarith
        _ = ‖ψ - ψ'‖ + ((countRots gs + 1 : ℕ) : ℝ) * ε * (1 + ε) ^ (countRots gs + 1) * ‖ψ'‖ := by
              push_cast; ring
    | measure t =>
      rw [sum_fin_congr (f := fun n =>
        ‖evalSingleBranch m (.measure t :: gs) n 0 ψ -
          evalSingleBranchApprox m c s (.measure t :: gs) n 0 ψ'‖ ^ 2)
        (show 2 ^ countMeasures (.measure t :: gs) = 2 ^ (countMeasures gs + 1) by rfl),
        sum_fin_two_pow_succ (f := fun n =>
          ‖evalSingleBranch m (.measure t :: gs) n 0 ψ -
            evalSingleBranchApprox m c s (.measure t :: gs) n 0 ψ'‖ ^ 2)]
      dsimp only [countRots]
      set S0 : ℝ := ∑ q : Fin (2 ^ countMeasures gs),
        ‖evalSingleBranch m gs q.val 0 (projBit m t false ψ) -
          evalSingleBranchApprox m c s gs q.val 0 (projBit m t false ψ')‖ ^ 2
      set S1 : ℝ := ∑ q : Fin (2 ^ countMeasures gs),
        ‖evalSingleBranch m gs q.val 0 (projBit m t true ψ) -
          evalSingleBranchApprox m c s gs q.val 0 (projBit m t true ψ')‖ ^ 2
      have hS0_eq : (∑ q : Fin (2 ^ countMeasures gs),
          ‖evalSingleBranch m (.measure t :: gs) (2 * q.val) 0 ψ -
            evalSingleBranchApprox m c s (.measure t :: gs) (2 * q.val) 0 ψ'‖ ^ 2) = S0 := by
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [evalSingleBranch, evalSingleBranchApprox, evalSingleBranch_shift,
          evalSingleBranchApprox_shift]
        have hb : (2 * q.val).testBit 0 = false := by simp [Nat.testBit_zero]
        have hd : (2 * q.val) / 2 = q.val := by omega
        rw [hb, hd]
      have hS1_eq : (∑ q : Fin (2 ^ countMeasures gs),
          ‖evalSingleBranch m (.measure t :: gs) (2 * q.val + 1) 0 ψ -
            evalSingleBranchApprox m c s (.measure t :: gs) (2 * q.val + 1) 0 ψ'‖ ^ 2) = S1 := by
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [evalSingleBranch, evalSingleBranchApprox, evalSingleBranch_shift,
          evalSingleBranchApprox_shift]
        have hb : (2 * q.val + 1).testBit 0 = true := by simp [Nat.testBit_zero]
        have hd : (2 * q.val + 1) / 2 = q.val := by omega
        rw [hb, hd]
      rw [hS0_eq, hS1_eq]
      have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h0 := ih hrest (projBit m t false ψ) (projBit m t false ψ')
      have h1 := ih hrest (projBit m t true ψ) (projBit m t true ψ')
      set C : ℝ := (countRots gs : ℝ) * ε * (1 + ε) ^ countRots gs
      have hC_nn : 0 ≤ C := by positivity
      have hS0_le : S0 ≤ (‖projBit m t false (ψ - ψ')‖ + C * ‖projBit m t false ψ'‖) ^ 2 := by
        rw [projBit_sub]
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg S0) h0 2
        rwa [Real.sq_sqrt hS0_nn] at hsq
      have hS1_le : S1 ≤ (‖projBit m t true (ψ - ψ')‖ + C * ‖projBit m t true ψ'‖) ^ 2 := by
        rw [projBit_sub]
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg S1) h1 2
        rwa [Real.sq_sqrt hS1_nn] at hsq
      calc √(S0 + S1)
          ≤ √((‖projBit m t false (ψ - ψ')‖ + C * ‖projBit m t false ψ'‖) ^ 2 +
              (‖projBit m t true (ψ - ψ')‖ + C * ‖projBit m t true ψ'‖) ^ 2) :=
            Real.sqrt_le_sqrt (add_le_add hS0_le hS1_le)
        _ ≤ √(‖projBit m t false (ψ - ψ')‖ ^ 2 + ‖projBit m t true (ψ - ψ')‖ ^ 2) +
              √((C * ‖projBit m t false ψ'‖) ^ 2 + (C * ‖projBit m t true ψ'‖) ^ 2) :=
            sqrt_add_sq_le (norm_nonneg _) (by positivity) (norm_nonneg _) (by positivity)
        _ = ‖ψ - ψ'‖ + C * ‖ψ'‖ := by
            rw [norm_sq_projBit_add m t hg, Real.sqrt_sq (norm_nonneg _)]
            have hfac : (C * ‖projBit m t false ψ'‖) ^ 2 + (C * ‖projBit m t true ψ'‖) ^ 2 =
                (C * ‖ψ'‖) ^ 2 := by
              have hp := norm_sq_projBit_add m t hg ψ'
              calc (C * ‖projBit m t false ψ'‖) ^ 2 + (C * ‖projBit m t true ψ'‖) ^ 2
                  = C ^ 2 * (‖projBit m t false ψ'‖ ^ 2 + ‖projBit m t true ψ'‖ ^ 2) := by ring
                _ = C ^ 2 * ‖ψ'‖ ^ 2 := by rw [hp]
                _ = (C * ‖ψ'‖) ^ 2 := by ring
            rw [hfac, Real.sqrt_sq (by positivity)]

/-! ### Part 5: Universal Perturbation Bound for `branchAcceptWeight` -/

private theorem sum_abs_prod_sub_le {ι : Type*} [Fintype ι] {p p' : ι → ℝ}
    (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) (hp' : ∀ y, 0 ≤ p' y) (hp'1 : ∑ y, p' y = 1)
    (q : ℕ) :
    (∑ s : Fin q → ι, |∏ j : Fin q, p (s j) - ∏ j : Fin q, p' (s j)|) ≤
      (q : ℝ) * ∑ y : ι, |p y - p' y| := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : (∑ s : Fin (q + 1) →
      ι, |∏ j : Fin (q + 1), p (s j) - ∏ j : Fin (q + 1), p' (s j)|) =
        ∑ y : ι, ∑ r : Fin q → ι,
          |p y * (∏ j : Fin q, p (r j)) - p' y * (∏ j : Fin q, p' (r j))| := by
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (q +
        1) => ι)) _ _ fun ⟨y, r⟩ => ?_).symm
      simp [Fin.prod_univ_succ]
    rw [hsplit]
    have hpt (y : ι) (r : Fin q → ι) :
        |p y * (∏ j : Fin q, p (r j)) - p' y * (∏ j : Fin q, p' (r j))| ≤
          |p y - p' y| * (∏ j : Fin q, p (r j)) +
            p' y * |∏ j : Fin q, p (r j) - ∏ j : Fin q, p' (r j)| := by
      have heq : p y * (∏ j : Fin q, p (r j)) - p' y * (∏ j : Fin q, p' (r j)) =
          (p y - p' y) * (∏ j : Fin q, p (r j)) +
            p' y * (∏ j : Fin q, p (r j) - ∏ j : Fin q, p' (r j)) := by ring
      rw [heq]
      calc |(p y - p' y) * (∏ j : Fin q, p (r j)) +
              p' y * (∏ j : Fin q, p (r j) - ∏ j : Fin q, p' (r j))|
          ≤ |(p y - p' y) * (∏ j : Fin q, p (r j))| +
              |p' y * (∏ j : Fin q, p (r j) - ∏ j : Fin q, p' (r j))| := abs_add_le _ _
        _ = |p y - p' y| * (∏ j : Fin q, p (r j)) +
              p' y * |∏ j : Fin q, p (r j) - ∏ j : Fin q, p' (r j)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun j _ => hp (r j)),
              abs_of_nonneg (hp' y)]
    have hprod1 : (∑ r : Fin q → ι, ∏ j : Fin q, p (r j)) = 1 := by
      rw [← Fintype.prod_sum fun (_ : Fin q) (y : ι) => p y]
      exact Finset.prod_eq_one fun _ _ => hp1
    calc (∑ y : ι, ∑ r : Fin q → ι,
            |p y * (∏ j : Fin q, p (r j)) - p' y * (∏ j : Fin q, p' (r j))|)
        ≤ ∑ y : ι, ∑ r : Fin q → ι,
            (|p y - p' y| * (∏ j : Fin q, p (r j)) +
              p' y * |∏ j : Fin q, p (r j) - ∏ j : Fin q, p' (r j)|) :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun r _ => hpt y r
      _ = (∑ y : ι, |p y - p' y|) * (∑ r : Fin q → ι, ∏ j : Fin q, p (r j)) +
            (∑ y : ι, p' y) * (∑ r : Fin q →
              ι, |∏ j : Fin q, p (r j) - ∏ j : Fin q, p' (r j)|) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (∑ y : ι, |p y - p' y|) * 1 + 1 * ((q : ℝ) * ∑ y : ι, |p y - p' y|) := by
          rw [hprod1, hp'1]
          gcongr
      _ = ((q + 1 : ℕ) : ℝ) * ∑ y : ι, |p y - p' y| := by push_cast; ring

theorem sum_mul_le_sqrt_mul_sqrt {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (_ha : ∀ i, 0 ≤ a i) (_hb : ∀ i, 0 ≤ b i) :
    (∑ i : ι, a i * b i) ≤ √(∑ i : ι, a i ^ 2) * √(∑ i : ι, b i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) a b
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le hcs

theorem sqrt_sum_add_sq_le {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    √(∑ i : ι, (a i + b i) ^ 2) ≤ √(∑ i : ι, a i ^ 2) + √(∑ i : ι, b i ^ 2) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hcs := sum_mul_le_sqrt_mul_sqrt a b ha hb
  have hexp : (∑ i : ι, (a i + b i) ^ 2) =
      (∑ i : ι, a i ^ 2) + 2 * (∑ i : ι, a i * b i) + (∑ i : ι, b i ^ 2) := by
    simp_rw [add_sq, Finset.sum_add_distrib]
    have h2 : (∑ i : ι, 2 * a i * b i) = 2 * ∑ i : ι, a i * b i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2]
  have hs1 := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (a i))
  have hs2 := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (b i))
  nlinarith

/-- Universal perturbation bound for `branchAcceptWeight`, valid for all `u, v : Qubits m`
(including `u = 0` or `v = 0`). -/
theorem abs_branchAcceptWeight_sub_le {m q : ℕ} (A : List Bool × List (List Bool) → Bool)
    (x : List Bool) (u v : Qubits m) :
    |branchAcceptWeight (q := q) A x u - branchAcceptWeight (q := q) A x v| ≤
      ((2 * q + 1 : ℕ) : ℝ) * ‖u - v‖ * (‖u‖ + ‖v‖) := by
  by_cases hu : ‖u‖ = 0
  · have hu0 : u = 0 := norm_eq_zero.mp hu
    subst hu0
    have hwu : branchAcceptWeight (q := q) A x (0 : Qubits m) = 0 := by simp [branchAcceptWeight_eq]
    rw [hwu, zero_sub, abs_neg, abs_of_nonneg (branchAcceptWeight_nonneg _ _ _), zero_sub,
      norm_neg, norm_zero, zero_add]
    calc branchAcceptWeight (q := q) A x v
        ≤ ‖v‖ ^ 2 := branchAcceptWeight_le_norm_sq _ _ _
      _ = 1 * ‖v‖ * ‖v‖ := by ring
      _ ≤ ((2 * q + 1 : ℕ) : ℝ) * ‖v‖ * ‖v‖ := by
          have h1 : (1 : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * q + 1)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg v))
            (norm_nonneg v)
  · by_cases hv : ‖v‖ = 0
    · have hv0 : v = 0 := norm_eq_zero.mp hv
      subst hv0
      have hwv : branchAcceptWeight (q := q) A x (0 : Qubits m) = 0 := by
        simp [branchAcceptWeight_eq]
      rw [hwv, sub_zero, abs_of_nonneg (branchAcceptWeight_nonneg _ _ _), sub_zero, norm_zero,
        add_zero]
      calc branchAcceptWeight (q := q) A x u
          ≤ ‖u‖ ^ 2 := branchAcceptWeight_le_norm_sq _ _ _
        _ = 1 * ‖u‖ * ‖u‖ := by ring
        _ ≤ ((2 * q + 1 : ℕ) : ℝ) * ‖u‖ * ‖u‖ := by
            have h1 : (1 : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ 2 * q + 1)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg u))
              (norm_nonneg u)
    · set pu : (Fin m → Bool) → ℝ := fun y => ‖u.ofLp y‖ ^ 2 / ‖u‖ ^ 2
      set pv : (Fin m → Bool) → ℝ := fun y => ‖v.ofLp y‖ ^ 2 / ‖v‖ ^ 2
      have hpu_nn : ∀ y, 0 ≤ pu y := fun _ => by positivity
      have hpv_nn : ∀ y, 0 ≤ pv y := fun _ => by positivity
      have hpu1 : ∑ y, pu y = 1 := by
        simp only [pu, ← Finset.sum_div, ← EuclideanSpace.norm_sq_eq, div_self (pow_ne_zero 2 hu)]
      have hpv1 : ∑ y, pv y = 1 := by
        simp only [pv, ← Finset.sum_div, ← EuclideanSpace.norm_sq_eq, div_self (pow_ne_zero 2 hv)]
      set αu : ℝ := ∑ s : Fin q → (Fin m → Bool),
        (if A (x, List.ofFn fun j => List.ofFn (s j)) then (1 : ℝ) else 0) * ∏ j, pu (s j)
      set αv : ℝ := ∑ s : Fin q → (Fin m → Bool),
        (if A (x, List.ofFn fun j => List.ofFn (s j)) then (1 : ℝ) else 0) * ∏ j, pv (s j)
      have hwu : branchAcceptWeight (q := q) A x u = ‖u‖ ^ 2 * αu := by
        simp [branchAcceptWeight_eq, hu, αu, pu]
      have hwv : branchAcceptWeight (q := q) A x v = ‖v‖ ^ 2 * αv := by
        simp [branchAcceptWeight_eq, hv, αv, pv]
      have hαv_nn : 0 ≤ αv := Finset.sum_nonneg fun s _ => by
        have := Finset.prod_nonneg fun j (_ : j ∈ Finset.univ) => hpv_nn (s j)
        split_ifs <;> positivity
      have hαv_le : αv ≤ 1 := by
        calc αv ≤ ∑ s : Fin q → (Fin m → Bool), ∏ j, pv (s j) := Finset.sum_le_sum fun s _ => by
              have := Finset.prod_nonneg fun j (_ : j ∈ Finset.univ) => hpv_nn (s j)
              split_ifs <;> linarith
          _ = 1 := by
              rw [← Fintype.prod_sum fun (_ : Fin q) (y : Fin m → Bool) => pv y]
              exact Finset.prod_eq_one fun _ _ => hpv1
      have hα_diff : |αu - αv| ≤ (q : ℝ) * ∑ y, |pu y - pv y| := by
        have hsub : αu - αv = ∑ s : Fin q → (Fin m → Bool),
            (if A (x, List.ofFn fun j => List.ofFn (s j)) then (1 : ℝ) else 0) *
              (∏ j, pu (s j) - ∏ j, pv (s j)) := by
          dsimp only [αu, αv]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hsub]
        calc |∑ s : Fin q → (Fin m → Bool),
                (if A (x, List.ofFn fun j => List.ofFn (s j)) then (1 : ℝ) else 0) *
                  (∏ j, pu (s j) - ∏ j, pv (s j))|
            ≤ ∑ s : Fin q → (Fin m → Bool),
                |(if A (x, List.ofFn fun j => List.ofFn (s j)) then (1 : ℝ) else 0) *
                  (∏ j, pu (s j) - ∏ j, pv (s j))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s : Fin q → (Fin m → Bool), |∏ j, pu (s j) - ∏ j, pv (s j)| :=
              Finset.sum_le_sum fun s _ => by
                split_ifs <;> simp [abs_nonneg]
          _ ≤ (q : ℝ) * ∑ y, |pu y - pv y| := sum_abs_prod_sub_le hpu_nn hpu1 hpv_nn hpv1 q
      have htv : ‖u‖ ^ 2 * ∑ y, |pu y - pv y| ≤ 2 * ‖u - v‖ * (‖u‖ + ‖v‖) := by
        rw [Finset.mul_sum]
        have hterm (y : Fin m → Bool) :
            ‖u‖ ^ 2 * |pu y - pv y| ≤
              ‖(u - v).ofLp y‖ * (‖u.ofLp y‖ + ‖v.ofLp y‖) + |‖v‖ ^ 2 - ‖u‖ ^ 2| * pv y := by
          have h1 : ‖u‖ ^ 2 * (pu y - pv y) =
              (‖u.ofLp y‖ ^ 2 - ‖v.ofLp y‖ ^ 2) + (‖v‖ ^ 2 - ‖u‖ ^ 2) * pv y := by
            dsimp only [pu, pv]
            have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 hu
            have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv
            field_simp; ring
          conv_lhs => rw [← abs_of_nonneg (sq_nonneg ‖u‖), ← abs_mul, h1]
          calc |(‖u.ofLp y‖ ^ 2 - ‖v.ofLp y‖ ^ 2) + (‖v‖ ^ 2 - ‖u‖ ^ 2) * pv y|
              ≤ |‖u.ofLp y‖ ^ 2 - ‖v.ofLp y‖ ^ 2| + |(‖v‖ ^ 2 - ‖u‖ ^ 2) * pv y| := abs_add_le _ _
            _ = |‖u.ofLp y‖ - ‖v.ofLp y‖| * (‖u.ofLp y‖ + ‖v.ofLp y‖) +
                  |‖v‖ ^ 2 - ‖u‖ ^ 2| * pv y := by
                have hdiff : ‖u.ofLp y‖ ^ 2 - ‖v.ofLp y‖ ^ 2 =
                    (‖u.ofLp y‖ - ‖v.ofLp y‖) * (‖u.ofLp y‖ + ‖v.ofLp y‖) := by ring
                rw [hdiff, abs_mul, abs_of_nonneg (show 0 ≤ ‖u.ofLp y‖ + ‖v.ofLp y‖ by positivity),
                  abs_mul, abs_of_nonneg (hpv_nn y)]
            _ ≤ ‖(u - v).ofLp y‖ * (‖u.ofLp y‖ + ‖v.ofLp y‖) + |‖v‖ ^ 2 - ‖u‖ ^ 2| * pv y := by
                gcongr
                exact abs_norm_sub_norm_le (u.ofLp y) (v.ofLp y)
        calc ∑ y, ‖u‖ ^ 2 * |pu y - pv y|
            ≤ ∑ y, (‖(u - v).ofLp y‖ * (‖u.ofLp y‖ + ‖v.ofLp y‖) +
                |‖v‖ ^ 2 - ‖u‖ ^ 2| * pv y) := Finset.sum_le_sum fun y _ => hterm y
          _ = (∑ y, ‖(u - v).ofLp y‖ * (‖u.ofLp y‖ + ‖v.ofLp y‖)) +
                |‖v‖ ^ 2 - ‖u‖ ^ 2| * ∑ y, pv y := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ √(∑ y, ‖(u - v).ofLp y‖ ^ 2) * √(∑ y, (‖u.ofLp y‖ + ‖v.ofLp y‖) ^ 2) +
                |‖v‖ ^ 2 - ‖u‖ ^ 2| * 1 := by
              rw [hpv1]
              gcongr
              exact sum_mul_le_sqrt_mul_sqrt _ _ (fun _ => norm_nonneg _) (fun _ => by positivity)
          _ ≤ ‖u - v‖ * (‖u‖ + ‖v‖) + ‖u - v‖ * (‖u‖ + ‖v‖) := by
              have hsq_uv : √(∑ y, ‖(u - v).ofLp y‖ ^ 2) = ‖u - v‖ := by
                rw [← EuclideanSpace.norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
              have hmink : √(∑ y, (‖u.ofLp y‖ + ‖v.ofLp y‖) ^ 2) ≤ ‖u‖ + ‖v‖ := by
                calc √(∑ y, (‖u.ofLp y‖ + ‖v.ofLp y‖) ^ 2)
                    ≤ √(∑ y, ‖u.ofLp y‖ ^ 2) + √(∑ y, ‖v.ofLp y‖ ^ 2) :=
                      sqrt_sum_add_sq_le _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
                  _ = ‖u‖ + ‖v‖ := by
                      rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq,
                        Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
              have hnormdiff : |‖v‖ ^ 2 - ‖u‖ ^ 2| ≤ ‖u - v‖ * (‖u‖ + ‖v‖) := by
                have hfac : ‖v‖ ^ 2 - ‖u‖ ^ 2 = (‖v‖ - ‖u‖) * (‖v‖ + ‖u‖) := by ring
                rw [hfac, abs_mul, abs_of_nonneg (show 0 ≤ ‖v‖ + ‖u‖ by positivity), abs_sub_comm]
                calc |‖u‖ - ‖v‖| * (‖v‖ + ‖u‖)
                    ≤ ‖u - v‖ * (‖v‖ + ‖u‖) :=
                      mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le u v) (by positivity)
                  _ = ‖u - v‖ * (‖u‖ + ‖v‖) := by ring
              rw [hsq_uv]
              nlinarith [norm_nonneg (u - v)]
          _ = 2 * ‖u - v‖ * (‖u‖ + ‖v‖) := by ring
      rw [hwu, hwv]
      have hdecomp : ‖u‖ ^ 2 * αu - ‖v‖ ^ 2 * αv =
          (‖u‖ ^ 2 - ‖v‖ ^ 2) * αv + ‖u‖ ^ 2 * (αu - αv) := by ring
      rw [hdecomp]
      have h1 : |(‖u‖ ^ 2 - ‖v‖ ^ 2) * αv| ≤ ‖u - v‖ * (‖u‖ + ‖v‖) := by
        rw [abs_mul, abs_of_nonneg hαv_nn]
        have hfac : ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (show 0 ≤ ‖u‖ + ‖v‖ by positivity)]
        have hle1 : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
        calc |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) * αv
            ≤ |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) * 1 := mul_le_mul_of_nonneg_left hαv_le (by positivity)
          _ = |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) := mul_one _
          _ ≤ ‖u - v‖ * (‖u‖ + ‖v‖) := mul_le_mul_of_nonneg_right hle1 (by positivity)
      have h2 : |‖u‖ ^ 2 * (αu - αv)| ≤ (q : ℝ) * (2 * ‖u - v‖ * (‖u‖ + ‖v‖)) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖u‖)]
        calc ‖u‖ ^ 2 * |αu - αv|
            ≤ ‖u‖ ^ 2 * ((q : ℝ) * ∑ y, |pu y - pv y|) :=
              mul_le_mul_of_nonneg_left hα_diff (sq_nonneg _)
          _ = (q : ℝ) * (‖u‖ ^ 2 * ∑ y, |pu y - pv y|) := by ring
          _ ≤ (q : ℝ) * (2 * ‖u - v‖ * (‖u‖ + ‖v‖)) :=
              mul_le_mul_of_nonneg_left htv (Nat.cast_nonneg q)
      calc |(‖u‖ ^ 2 - ‖v‖ ^ 2) * αv + ‖u‖ ^ 2 * (αu - αv)|
          ≤ |(‖u‖ ^ 2 - ‖v‖ ^ 2) * αv| + |‖u‖ ^ 2 * (αu - αv)| := abs_add_le _ _
        _ ≤ ‖u - v‖ * (‖u‖ + ‖v‖) + (q : ℝ) * (2 * ‖u - v‖ * (‖u‖ + ‖v‖)) := add_le_add h1 h2
        _ = ((2 * q + 1 : ℕ) : ℝ) * ‖u - v‖ * (‖u‖ + ‖v‖) := by push_cast; ring


end Papers.arxiv_2403_02543

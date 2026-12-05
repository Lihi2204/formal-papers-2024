module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, "Quantum
   Threshold is Powerful", arXiv:2411.04953, https://arxiv.org/abs/2411.04953. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Fourier
public import Papers.arxiv_2411_04953.UnitarySynthesis
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Qudit Modular Arithmetic, Lemma `MODA`, and One-Hot Encoded Qudit Fanout

This module formalizes Section 4 ("Quantum `MOD` gates are powerful even on their own",
`main.tex:444-550` and Appendix A `main.tex:624-644`) of Daniel Grier and Jackson Morris,
*"Quantum Threshold is Powerful"* (`arXiv:2411.04953`), reusing `Cslib.Quantum.qft` from
`CslibFrontier.Foundations.Quantum.Fourier`:

* **Lemma `MODA` (`lemma_moda`, `main.tex:482-484, 624-644`)**: for every `p ≥ 2` (and in fact
  every `[NeZero p]`), `M_{n, p} = (Q_p†)^{⊗ (n + 1)} F_{n, p} Q_p^{⊗ (n + 1)}`.
* **One-hot encoded qudit Fanout (`exists_exact_encoded_quditFanout`, `main.tex:488-532`)**:
  via the one-hot qudit encoding `E |j⟩ = ⊗_{k=0}^{p-1} |δ_{k, j}⟩`, exact constant-depth
  simulation of `M_{m, p}` over `QNC^0[p]`, and conjugation by `Q̃_p^{⊗ (m + 1)}`, we obtain
  constant-depth linear-size `qncModGates p` circuits implementing the encoded qudit Fanout
  gate `F_{m, p}` on `((m + 1) * p) + 2 p^2` qubits for every integer `p ≥ 2`.

## Main definitions

* `quditModGate`, `quditFanoutGate`, `qftTensor`: qudit modular-sum, fanout, and Fourier unitaries.
* `oneHotBit`, `oneHotTuple`: one-hot encoding `E : ZMod p → (Fin p → Bool)`.

## Main results

* `lemma_moda`: `quditModGate n p = star (qftTensor (n + 1) p) * quditFanoutGate n p *
  qftTensor (n + 1) p`.
* `exists_exact_encoded_quditFanout`: constant-depth, linear-size exact `qncModGates p`
  implementation of the one-hot encoded qudit Fanout unitary `F_{m, p}`.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix

/-! ### Qudit Arithmetic Gates and Lemma `MODA` (`main.tex:470-484, 624-644`) -/

/-- Unitary permutation matrix associated with a bijection `σ : Equiv.Perm α`. -/
private def permUnitary {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    unitaryGroup α ℂ :=
  ⟨Matrix.of fun y x => if y = σ x then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ.symm x)]
    · simp
    · intro z _ hz
      have hne : x ≠ σ z := fun h => hz (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

private theorem permUnitary_apply {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (y x : α) :
    (permUnitary σ : Matrix α α ℂ) y x = if y = σ x then 1 else 0 := rfl

private theorem mul_permUnitary_apply {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (σ : Equiv.Perm α) (y x : α) :
    (A * (permUnitary σ : Matrix α α ℂ)) y x = A y (σ x) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ x)]
  · simp [permUnitary_apply]
  · intro z _ hz; simp [permUnitary_apply, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem permUnitary_mul_apply {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (A : Matrix α α ℂ) (y x : α) :
    ((permUnitary σ : Matrix α α ℂ) * A) y x = A (σ.symm y) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm y)]
  · simp [permUnitary_apply]
  · intro z _ hz
    have hne : y ≠ σ z := fun h => hz (by rw [h, Equiv.symm_apply_apply])
    simp [permUnitary_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Permutation underlying `M_{n, p} |b, x⟩ = |b - ∑ x_i, x⟩` on `Fin (n + 1) → ZMod p`. -/
def quditModPerm (n p : ℕ) : Equiv.Perm (Fin (n + 1) → ZMod p) where
  toFun x := Fin.cons (x 0 - ∑ i : Fin n, x i.succ) (fun i => x i.succ)
  invFun x := Fin.cons (x 0 + ∑ i : Fin n, x i.succ) (fun i => x i.succ)
  left_inv x := by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp
    · simp
  right_inv x := by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp
    · simp

/-- Permutation underlying `F_{n, p} |b, x⟩ = |b, x_1 + b, ..., x_n + b⟩`. -/
def quditFanoutPerm (n p : ℕ) : Equiv.Perm (Fin (n + 1) → ZMod p) where
  toFun x := Fin.cons (x 0) (fun i => x i.succ + x 0)
  invFun x := Fin.cons (x 0) (fun i => x i.succ - x 0)
  left_inv x := by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp
    · simp
  right_inv x := by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp
    · simp

theorem quditFanoutPerm_apply (n p : ℕ) (x : Fin (n + 1) → ZMod p) (k : Fin (n + 1)) :
    quditFanoutPerm n p x k =
      Fin.cons (α := fun _ => ZMod p) (x 0) (fun i => x i.succ + x 0) k := by
  simp [quditFanoutPerm]

/-- Qudit modular-sum gate `M_{n, p}` (`main.tex:472`). -/
noncomputable def quditModGate (n p : ℕ) [NeZero p] :
    unitaryGroup (Fin (n + 1) → ZMod p) ℂ :=
  permUnitary (quditModPerm n p)

/-- Qudit fanout gate `F_{n, p}` (`main.tex:473`). -/
noncomputable def quditFanoutGate (n p : ℕ) [NeZero p] :
    unitaryGroup (Fin (n + 1) → ZMod p) ℂ :=
  permUnitary (quditFanoutPerm n p)

/-- Tensor power `Q_p^{⊗ k}` of the single-qudit quantum Fourier transform `Cslib.Quantum.qft p`
(`main.tex:479`). -/
noncomputable def qftTensor (k p : ℕ) [NeZero p] : unitaryGroup (Fin k → ZMod p) ℂ :=
  ⟨Matrix.of fun y x => ∏ i : Fin k, (qft p : Matrix (ZMod p) (ZMod p) ℂ) (y i) (x i), by
    rw [Matrix.mem_unitaryGroup_iff']
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ z : Fin k → ZMod p,
        (star (∏ i : Fin k, (qft p : Matrix (ZMod p) (ZMod p) ℂ) (z i) (y i))) *
        (∏ i : Fin k, (qft p : Matrix (ZMod p) (ZMod p) ℂ) (z i) (x i))) =
        ∏ i : Fin k, ∑ a : ZMod p,
          star ((qft p : Matrix (ZMod p) (ZMod p) ℂ) a (y i)) *
            (qft p : Matrix (ZMod p) (ZMod p) ℂ) a (x i) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [hsum]
    have hqft_orth (a b : ZMod p) :
        (∑ c : ZMod p, star ((qft p : Matrix (ZMod p) (ZMod p) ℂ) c a) *
          (qft p : Matrix (ZMod p) (ZMod p) ℂ) c b) = if a = b then 1 else 0 := by
      have hu := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp (qft p).2) a) b
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
    rw [Finset.prod_congr rfl fun i _ => hqft_orth (y i) (x i)]
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [ite_eq_right hyx]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hyx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)⟩

theorem qftTensor_apply (k p : ℕ) [NeZero p] (y x : Fin k → ZMod p) :
    (qftTensor k p : Matrix _ _ ℂ) y x =
      ∏ i : Fin k, (qft p : Matrix (ZMod p) (ZMod p) ℂ) (y i) (x i) := by
  simp only [qftTensor]; rfl

theorem quditModGate_apply (n p : ℕ) [NeZero p] (y x : Fin (n + 1) → ZMod p) :
    (quditModGate n p : Matrix _ _ ℂ) y x = if y = quditModPerm n p x then 1 else 0 := by
  simp only [quditModGate, permUnitary]; rfl

theorem quditFanoutGate_apply (n p : ℕ) [NeZero p] (y x : Fin (n + 1) → ZMod p) :
    (quditFanoutGate n p : Matrix _ _ ℂ) y x = if y = quditFanoutPerm n p x then 1 else 0 := by
  simp only [quditFanoutGate, permUnitary]; rfl

/-- **Lemma `MODA` (Proposition 4.2 of `[qacc]`, `main.tex:482-484, 624-644`)**:
`M_{n, p} = (Q_p†)^{⊗ (n + 1)} F_{n, p} Q_p^{⊗ (n + 1)}` for every `p` with `[NeZero p]`. -/
theorem lemma_moda (n p : ℕ) [NeZero p] :
    quditModGate n p = star (qftTensor (n + 1) p) * quditFanoutGate n p * qftTensor (n + 1) p := by
  have hcomm : qftTensor (n + 1) p * quditModGate n p =
      quditFanoutGate n p * qftTensor (n + 1) p := by
    apply Subtype.ext; ext y x
    rw [Submonoid.coe_mul, Submonoid.coe_mul, quditModGate, quditFanoutGate,
      mul_permUnitary_apply, permUnitary_mul_apply, qftTensor_apply, qftTensor_apply]
    have hprod_eq (u v : Fin (n + 1) → ZMod p) :
        (∏ i : Fin (n + 1), (qft p : Matrix (ZMod p) (ZMod p) ℂ) (u i) (v i)) =
          ((((Real.sqrt p)⁻¹ : ℝ) : ℂ) ^ (n + 1)) *
            ZMod.stdAddChar (∑ i : Fin (n + 1), u i * v i) := by
      simp only [qft_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1
      have hchar (s : Finset (Fin (n + 1))) :
          (∏ i ∈ s, (ZMod.stdAddChar (u i * v i) : ℂ)) =
            ZMod.stdAddChar (∑ i ∈ s, u i * v i) := by
        classical
        induction s using Finset.induction_on with
        | empty => simp [AddChar.map_zero_eq_one]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddChar.map_add_eq_mul]
      exact hchar Finset.univ
    rw [hprod_eq, hprod_eq]
    congr 2
    simp only [Fin.sum_univ_succ, quditModPerm, quditFanoutPerm, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ]
    rw [mul_sub, Finset.mul_sum, sub_add_eq_add_sub, add_sub_assoc]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hstar_mul : star (qftTensor (n + 1) p) * qftTensor (n + 1) p = 1 :=
    Subtype.ext (Unitary.coe_star_mul_self (qftTensor (n + 1) p))
  calc
    quditModGate n p = 1 * quditModGate n p := (one_mul _).symm
    _ = (star (qftTensor (n + 1) p) * qftTensor (n + 1) p) * quditModGate n p := by
      rw [hstar_mul]
    _ = star (qftTensor (n + 1) p) * (qftTensor (n + 1) p * quditModGate n p) := mul_assoc ..
    _ = star (qftTensor (n + 1) p) * (quditFanoutGate n p * qftTensor (n + 1) p) := by rw [hcomm]
    _ = star (qftTensor (n + 1) p) * quditFanoutGate n p * qftTensor (n + 1) p :=
      (mul_assoc ..).symm

/-- Dual form of Lemma `MODA`: `F_{n, p} = Q_p^{⊗ (n + 1)} M_{n, p} (Q_p†)^{⊗ (n + 1)}`. -/
theorem lemma_moda_fanout (n p : ℕ) [NeZero p] :
    quditFanoutGate n p =
      qftTensor (n + 1) p * quditModGate n p * star (qftTensor (n + 1) p) := by
  have hmul_star : qftTensor (n + 1) p * star (qftTensor (n + 1) p) = 1 :=
    Subtype.ext (Unitary.coe_mul_star_self (qftTensor (n + 1) p))
  rw [lemma_moda]
  calc
    quditFanoutGate n p = 1 * quditFanoutGate n p * 1 := by simp
    _ = (qftTensor (n + 1) p * star (qftTensor (n + 1) p)) * quditFanoutGate n p *
          (qftTensor (n + 1) p * star (qftTensor (n + 1) p)) := by
      rw [hmul_star]
    _ = qftTensor (n + 1) p *
          (star (qftTensor (n + 1) p) * quditFanoutGate n p * qftTensor (n + 1) p) *
          star (qftTensor (n + 1) p) := by simp only [mul_assoc]

/-! ### One-Hot Encoding and Encoded Constant-Size Qudit Unitaries (`main.tex:488-532`) -/

/-- One-hot bitstring `E |j⟩ = |δ_{0, j}, ..., δ_{p-1, j}⟩` (`main.tex:491`). -/
def oneHotBit (p : ℕ) (j : ZMod p) : Fin p → Bool :=
  fun r => decide (r.1 = j.val)

theorem oneHotBit_apply (p : ℕ) (j : ZMod p) (r : Fin p) :
    oneHotBit p j r = decide (r.1 = j.val) := by
  simp [oneHotBit]

theorem oneHotBit_injective (p : ℕ) [NeZero p] : Function.Injective (oneHotBit p) := by
  intro j₁ j₂ h
  have h1 := congrFun h ⟨j₁.val, ZMod.val_lt j₁⟩
  simp only [oneHotBit, decide_true, true_eq_decide_iff] at h1
  exact ZMod.val_injective p h1

/-- Multi-qudit wire map `(i, r) ↦ i * p + r` on `k * p` qubits. -/
def quditWire (k p : ℕ) (i : Fin k) (r : Fin p) : Fin (k * p) :=
  ⟨i.1 * p + r.1, by
    have hmul : (i.1 + 1) * p ≤ k * p := Nat.mul_le_mul_right p i.isLt
    rw [Nat.add_mul, one_mul] at hmul; omega⟩

theorem quditWire_val (k p : ℕ) (i : Fin k) (r : Fin p) :
    (quditWire k p i r).1 = i.1 * p + r.1 := by
  simp only [quditWire]

theorem quditWire_inj (k p : ℕ) {i₁ i₂ : Fin k} {r₁ r₂ : Fin p}
    (h : quditWire k p i₁ r₁ = quditWire k p i₂ r₂) : i₁ = i₂ ∧ r₁ = r₂ := by
  have hv := congrArg Fin.val h
  rw [quditWire_val, quditWire_val] at hv
  have hi : i₁.1 = i₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right p hlt; nlinarith [r₁.isLt, r₂.isLt]
    · have := Nat.mul_le_mul_right p hgt; nlinarith [r₁.isLt, r₂.isLt]
  exact ⟨Fin.ext hi, Fin.ext (by nlinarith)⟩

/-- Embedding of the `i`-th qudit block (`p` qubits) into `Fin (k * p)`. -/
def quditBlockEmb (k p : ℕ) (i : Fin k) : Fin p ↪ Fin (k * p) :=
  ⟨fun r => quditWire k p i r, fun _ _ h => (quditWire_inj k p h).2⟩

/-- One-hot encoding of a tuple `x : Fin k → ZMod p` into `k * p` qubits. -/
def oneHotTuple (k p : ℕ) [NeZero p] (x : Fin k → ZMod p) : Fin (k * p) → Bool :=
  fun q =>
    have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hlt : q.1 < p * k := Nat.lt_of_lt_of_eq q.isLt (mul_comm k p)
    oneHotBit p (x ⟨q.1 / p, Nat.div_lt_of_lt_mul hlt⟩)
      ⟨q.1 % p, Nat.mod_lt q.1 hp⟩

theorem oneHotTuple_quditWire (k p : ℕ) [NeZero p] (x : Fin k → ZMod p) (i : Fin k) (r : Fin p) :
    oneHotTuple k p x (quditWire k p i r) = oneHotBit p (x i) r := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hdiv : (i.1 * p + r.1) / p = i.1 := by
    rw [mul_comm i.1 p, Nat.mul_add_div hp, Nat.div_eq_of_lt r.isLt, add_zero]
  have hmod : (i.1 * p + r.1) % p = r.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  dsimp only [oneHotTuple]
  congr 1
  · congr 1; apply Fin.ext; simp only [quditWire_val]; exact hdiv
  · apply Fin.ext; simp only [quditWire_val]; exact hmod

theorem oneHotTuple_comp_block (k p : ℕ) [NeZero p] (x : Fin k → ZMod p) (i : Fin k) :
    oneHotTuple k p x ∘ quditBlockEmb k p i = oneHotBit p (x i) :=
  funext fun r => oneHotTuple_quditWire k p x i r

/-- Encoded Fourier unitary `Q̃_p : Gate p` acting as `qft p` on the one-hot subspace and identity
on its orthogonal complement (`main.tex:495-499`). -/
private noncomputable def qTildeGate (p : ℕ) [NeZero p] : Gate p := by
  classical
  refine ⟨Matrix.of fun y x =>
    if hy : ∃ k : ZMod p, oneHotBit p k = y then
      if hx : ∃ j : ZMod p, oneHotBit p j = x then
        (qft p : Matrix (ZMod p) (ZMod p) ℂ) hy.choose hx.choose
      else 0
    else if ∃ j : ZMod p, oneHotBit p j = x then 0
    else if y = x then 1 else 0, ?_⟩
  change (Matrix.of _) ∈ unitaryGroup (Fin p → Bool) ℂ
  rw [Matrix.mem_unitaryGroup_iff']
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hy : ∃ k : ZMod p, oneHotBit p k = y
  · obtain ⟨ky, hky⟩ := hy
    have hex_y : ∃ k : ZMod p, oneHotBit p k = y := ⟨ky, hky⟩
    have hky_ch : hex_y.choose = ky := oneHotBit_injective p (hex_y.choose_spec.trans hky.symm)
    by_cases hx : ∃ j : ZMod p, oneHotBit p j = x
    · obtain ⟨jx, hjx⟩ := hx
      have hex_x : ∃ j : ZMod p, oneHotBit p j = x := ⟨jx, hjx⟩
      have hjx_ch : hex_x.choose = jx := oneHotBit_injective p (hex_x.choose_spec.trans hjx.symm)
      have hsum_img : (∑ z : Fin p → Bool,
          star (if hz : ∃ a : ZMod p, oneHotBit p a = z then
            (qft p : Matrix _ _ ℂ) hz.choose ky else 0) *
          (if hz : ∃ a : ZMod p, oneHotBit p a = z then
            (qft p : Matrix _ _ ℂ) hz.choose jx else 0)) =
          ∑ a : ZMod p, star ((qft p : Matrix _ _ ℂ) a ky) *
            (qft p : Matrix _ _ ℂ) a jx := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (oneHotBit p)))]
        · rw [Finset.sum_image (fun a _ b _ h => oneHotBit_injective p h)]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hex : ∃ a', oneHotBit p a' = oneHotBit p a := ⟨a, rfl⟩
          have hch : hex.choose = a := oneHotBit_injective p hex.choose_spec
          rw [dite_eq_left hex, dite_eq_left hex, hch]
        · intro z _ hz
          have hnot : ¬∃ a : ZMod p, oneHotBit p a = z := fun ⟨a, ha⟩ =>
            hz (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
          simp [hnot]
      have hlhs : (∑ z : Fin p → Bool,
          star (if hz : ∃ k : ZMod p, oneHotBit p k = z then
              if hy₁ : ∃ j : ZMod p, oneHotBit p j = y then
                (qft p : Matrix (ZMod p) (ZMod p) ℂ) hz.choose hy₁.choose
              else 0
            else if ∃ j : ZMod p, oneHotBit p j = y then 0
            else if z = y then 1 else 0) *
          (if hz : ∃ k : ZMod p, oneHotBit p k = z then
            if hx₁ : ∃ j : ZMod p, oneHotBit p j = x then
              (qft p : Matrix (ZMod p) (ZMod p) ℂ) hz.choose hx₁.choose
            else 0
          else if ∃ j : ZMod p, oneHotBit p j = x then 0
          else if z = x then 1 else 0)) =
          ∑ a : ZMod p, star ((qft p : Matrix _ _ ℂ) a ky) *
            (qft p : Matrix _ _ ℂ) a jx := by
        rw [← hsum_img]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : ∃ a : ZMod p, oneHotBit p a = z
        · simp only [dite_eq_left hz, dite_eq_left hex_y, dite_eq_left hex_x, hky_ch, hjx_ch]
        · simp only [dite_eq_right hz, ite_eq_left hex_y, ite_eq_left hex_x, star_zero, zero_mul]
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [hlhs]
      have hu := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp (qft p).2) ky) jx
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] at hu
      rw [hu]
      have hiff : ky = jx ↔ y = x :=
        ⟨fun h => by rw [← hky, ← hjx, h],
          fun h => oneHotBit_injective p (hky.trans (h.trans hjx.symm))⟩
      exact if_congr hiff rfl rfl
    · have hne : y ≠ x := fun h => hx ⟨ky, hky.trans h⟩
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun z _ => ?_
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hz : ∃ a : ZMod p, oneHotBit p a = z
      · simp only [dite_eq_left hz, dite_eq_right hx, mul_zero]
      · simp only [dite_eq_right hz, ite_eq_left hex_y, star_zero, zero_mul]
  · by_cases hx : ∃ j : ZMod p, oneHotBit p j = x
    · obtain ⟨jx, hjx⟩ := hx
      have hex_x : ∃ j : ZMod p, oneHotBit p j = x := ⟨jx, hjx⟩
      have hne : y ≠ x := fun h => hy ⟨jx, hjx.trans h.symm⟩
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun z _ => ?_
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hz : ∃ a : ZMod p, oneHotBit p a = z
      · simp only [dite_eq_left hz, dite_eq_right hy, star_zero, zero_mul]
      · simp only [dite_eq_right hz, ite_eq_left hex_x, mul_zero]
    · rw [Finset.sum_eq_single x]
      · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
        simp only [dite_eq_right hx, ite_eq_right hy, ite_eq_right hx]
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [hyx, Ne.symm hyx]
      · intro z _ hzx
        simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
        by_cases hz : ∃ a : ZMod p, oneHotBit p a = z
        · simp only [dite_eq_left hz, dite_eq_right hx, mul_zero]
        · simp only [dite_eq_right hz, ite_eq_right hx, ite_eq_right hzx, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h

private theorem qTildeGate_apply_oneHot (p : ℕ) [NeZero p] (y : Fin p → Bool) (j : ZMod p) :
    (qTildeGate p : Matrix _ _ ℂ) y (oneHotBit p j) =
      if hy : ∃ k : ZMod p, oneHotBit p k = y then
        (qft p : Matrix (ZMod p) (ZMod p) ℂ) hy.choose j
      else 0 := by
  classical
  change (if hy : ∃ k : ZMod p, oneHotBit p k = y then
      if hx : ∃ j' : ZMod p, oneHotBit p j' = oneHotBit p j then
        (qft p : Matrix (ZMod p) (ZMod p) ℂ) hy.choose hx.choose
      else 0
    else if ∃ j' : ZMod p, oneHotBit p j' = oneHotBit p j then 0
    else if y = oneHotBit p j then 1 else 0) = _
  have hx : ∃ j' : ZMod p, oneHotBit p j' = oneHotBit p j := ⟨j, rfl⟩
  have hch : hx.choose = j := oneHotBit_injective p hx.choose_spec
  by_cases hy : ∃ k : ZMod p, oneHotBit p k = y
  · rw [dite_eq_left hy, dite_eq_left hy, dite_eq_left hx, hch]
  · rw [dite_eq_right hy, dite_eq_right hy, ite_eq_left hx]

/-- Constant-size permutation unitary `U_shift : Gate (p * p + p)` mapping
`|E(s_0), ..., E(s_{p-1}), E(b)⟩ ↦ |E(s_0), ..., E(s_{p-1}), E(b - ∑_k k * s_k)⟩` on the one-hot
subspace and identity outside (`main.tex:526-532`). -/
private noncomputable def shiftPerm (p : ℕ) [NeZero p] :
    Equiv.Perm (Fin (p * p + p) → Bool) := by
  classical
  let extractRes (u : Fin (p * p + p) → Bool) (k : Fin p) : Fin p → Bool :=
    fun r => u (Fin.castAdd p (quditWire p p k r))
  let extractB (u : Fin (p * p + p) → Bool) : Fin p → Bool :=
    fun r => u (Fin.natAdd (p * p) r)
  let valid (u : Fin (p * p + p) → Bool) : Prop :=
    (∀ k : Fin p, ∃ s : ZMod p, oneHotBit p s = extractRes u k) ∧
    (∃ b : ZMod p, oneHotBit p b = extractB u)
  let shiftB (u : Fin (p * p + p) → Bool) (sgn : ZMod p) : Fin (p * p + p) → Bool :=
    if hv : valid u then
      let delta : ZMod p := ∑ k : Fin p, (k.1 : ZMod p) * (hv.1 k).choose
      let newB : ZMod p := hv.2.choose + sgn * delta
      fun q => if hq : q.1 < p * p then u q else oneHotBit p newB ⟨q.1 - p * p, by omega⟩
    else u
  have hvalid_pres (u : Fin (p * p + p) → Bool) (sgn : ZMod p) :
      valid (shiftB u sgn) ↔ valid u := by
    by_cases hv : valid u
    · constructor
      · intro _; exact hv
      · intro _
        refine ⟨fun k => ?_, ?_⟩
        · obtain ⟨s, hs⟩ := hv.1 k
          refine ⟨s, funext fun r => ?_⟩
          have hlt : (Fin.castAdd p (quditWire p p k r)).1 < p * p := (quditWire p p k r).isLt
          dsimp only [extractRes, shiftB]
          rw [dite_eq_left hv, dite_eq_left hlt]
          exact congrFun hs r
        · refine ⟨hv.2.choose + sgn * ∑ k : Fin p, (k.1 : ZMod p) * (hv.1 k).choose,
            funext fun r => ?_⟩
          have hge : ¬((Fin.natAdd (p * p) r).1 < p * p) := by simp
          dsimp only [extractB, shiftB]
          rw [dite_eq_left hv, dite_eq_right hge]
          congr 1; exact Fin.ext (by simp)
    · dsimp only [shiftB]; rw [dite_eq_right hv]
  have hcancel (u : Fin (p * p + p) → Bool) (sgn : ZMod p) :
      shiftB (shiftB u sgn) (-sgn) = u := by
    by_cases hv : valid u
    · have hv' : valid (shiftB u sgn) := (hvalid_pres u sgn).mpr hv
      have hres_eq (k : Fin p) : extractRes (shiftB u sgn) k = extractRes u k := by
        funext r
        have hlt : (Fin.castAdd p (quditWire p p k r)).1 < p * p := (quditWire p p k r).isLt
        dsimp only [extractRes, shiftB]; rw [dite_eq_left hv, dite_eq_left hlt]
      have hch_res (k : Fin p) : (hv'.1 k).choose = (hv.1 k).choose :=
        oneHotBit_injective p
          ((hv'.1 k).choose_spec.trans ((hres_eq k).trans (hv.1 k).choose_spec.symm))
      have hB_eq : extractB (shiftB u sgn) =
          oneHotBit p (hv.2.choose + sgn * ∑ k : Fin p, (k.1 : ZMod p) * (hv.1 k).choose) := by
        funext r
        have hge : ¬((Fin.natAdd (p * p) r).1 < p * p) := by simp
        dsimp only [extractB, shiftB]; rw [dite_eq_left hv, dite_eq_right hge]
        congr 1; exact Fin.ext (by simp)
      have hch_B : hv'.2.choose =
          hv.2.choose + sgn * ∑ k : Fin p, (k.1 : ZMod p) * (hv.1 k).choose :=
        oneHotBit_injective p (hv'.2.choose_spec.trans hB_eq)
      funext q
      dsimp only [shiftB]
      rw [dite_eq_left hv']
      by_cases hq : q.1 < p * p
      · rw [dite_eq_left hq, dite_eq_left hv, dite_eq_left hq]
      · rw [dite_eq_right hq]
        have hsum_eq : (∑ k : Fin p, (k.1 : ZMod p) * (hv'.1 k).choose) =
            ∑ k : Fin p, (k.1 : ZMod p) * (hv.1 k).choose :=
          Finset.sum_congr rfl fun k _ => by rw [hch_res k]
        rw [hch_B, hsum_eq]
        have hring : hv.2.choose + sgn * (∑ k : Fin p, (k.1 : ZMod p) * (hv.1 k).choose) +
            -sgn * (∑ k : Fin p, (k.1 : ZMod p) * (hv.1 k).choose) = hv.2.choose := by ring
        rw [hring]
        have hqeq : q = Fin.natAdd (p * p) ⟨q.1 - p * p, by omega⟩ := Fin.ext (by simp; omega)
        have hb := congrFun hv.2.choose_spec ⟨q.1 - p * p, by omega⟩
        simpa [extractB, ← hqeq] using hb
    · have hv' : ¬valid (shiftB u sgn) := by rwa [hvalid_pres]
      dsimp only [shiftB]; rw [dite_eq_right hv', dite_eq_right hv]
  exact
    { toFun := fun u => shiftB u (-1)
      invFun := fun u => shiftB u 1
      left_inv := fun u => by simpa using hcancel u (-1)
      right_inv := fun u => hcancel u 1 }

private noncomputable def shiftGate (p : ℕ) [NeZero p] : Gate (p * p + p) :=
  Gate.ofPerm (shiftPerm p)

private theorem eval_shiftGate_oneHot (p : ℕ) [NeZero p] (s : Fin p → ZMod p) (b : ZMod p) :
    (unitaryEquiv (shiftGate p))
      (ket fun q : Fin (p * p + p) =>
        if hq : q.1 < p * p then oneHotTuple p p s ⟨q.1, hq⟩
        else oneHotBit p b ⟨q.1 - p * p, by omega⟩) =
    ket fun q : Fin (p * p + p) =>
      if hq : q.1 < p * p then oneHotTuple p p s ⟨q.1, hq⟩
      else oneHotBit p (b - ∑ k : Fin p, (k.1 : ZMod p) * s k) ⟨q.1 - p * p, by omega⟩ := by
  classical
  let u : Fin (p * p + p) → Bool := fun q =>
    if hq : q.1 < p * p then oneHotTuple p p s ⟨q.1, hq⟩
    else oneHotBit p b ⟨q.1 - p * p, by omega⟩
  have hperm : shiftPerm p u = fun q : Fin (p * p + p) =>
      if hq : q.1 < p * p then oneHotTuple p p s ⟨q.1, hq⟩
      else oneHotBit p (b - ∑ k : Fin p, (k.1 : ZMod p) * s k) ⟨q.1 - p * p, by omega⟩ := by
    dsimp only [shiftPerm, Equiv.coe_fn_mk]
    have hv : (∀ k : Fin p, ∃ sk : ZMod p, oneHotBit p sk =
          fun r => u (Fin.castAdd p (quditWire p p k r))) ∧
        (∃ b' : ZMod p, oneHotBit p b' = fun r => u (Fin.natAdd (p * p) r)) := by
      refine ⟨fun k => ⟨s k, funext fun r => ?_⟩, ⟨b, funext fun r => ?_⟩⟩
      · dsimp only [u]
        rw [dite_eq_left (by simp [(quditWire p p k r).isLt])]
        exact (oneHotTuple_quditWire p p s k r).symm
      · dsimp only [u]
        rw [dite_eq_right (by simp)]
        congr 1; exact Fin.ext (by simp)
    rw [dite_eq_left hv]
    have hchs (k : Fin p) : (hv.1 k).choose = s k := by
      refine oneHotBit_injective p ((hv.1 k).choose_spec.trans (funext fun r => ?_))
      dsimp only [u]; rw [dite_eq_left (by simp [(quditWire p p k r).isLt])]
      exact oneHotTuple_quditWire p p s k r
    have hchb : hv.2.choose = b := by
      refine oneHotBit_injective p (hv.2.choose_spec.trans (funext fun r => ?_))
      dsimp only [u]; rw [dite_eq_right (by simp)]
      congr 1; exact Fin.ext (by simp)
    funext q
    by_cases hq : q.1 < p * p
    · rw [dite_eq_left hq, dite_eq_left hq]; dsimp only [u]; rw [dite_eq_left hq]
    · rw [dite_eq_right hq, dite_eq_right hq, hchb]
      have hsum : (∑ k : Fin p, (k.1 : ZMod p) * (hv.1 k).choose) =
          ∑ k : Fin p, (k.1 : ZMod p) * s k :=
        Finset.sum_congr rfl fun k _ => by rw [hchs k]
      rw [hsum, neg_one_mul, ← sub_eq_add_neg]
  ext y
  rw [shiftGate, unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single u]
  · rw [ket_apply, ite_eq_left rfl, mul_one, Gate.ofPerm_apply, ket_apply, hperm]
  · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h


/-! ### Exact Constant-Depth Simulation of Encoded `M_{m, p}` and `F_{m, p}` over `QNC[p]` -/

/-- For every `p ≥ 2`, there exist constant-depth, linear-size circuits over `qncModGates p`
with `2 * p * p` ancillas implementing the one-hot encoded qudit Fanout unitary `F_{m, p}`
(`main.tex:488-532`). -/
theorem exists_exact_encoded_quditFanout {p : ℕ} (hp : 2 ≤ p) [NeZero p] :
    ∃ (dE sE : ℕ), ∀ m : ℕ,
      ∃ C : LayeredCircuit ((m + 1) * p + (p * p + p * p)),
        C.depth ≤ dE ∧ C.size ≤ sE * (m + 1) ∧ C.IsOver (qncModGates p) ∧
        ∀ x : Fin (m + 1) → ZMod p,
          C.eval (embedZero (a := p * p + p * p) (ket (oneHotTuple (m + 1) p x))) =
            embedZero (a := p * p + p * p)
              (ket (oneHotTuple (m + 1) p (quditFanoutPerm m p x))) := by
  classical
  have hp_pos : 0 < p := by omega
  have hCNOT_mod : HasCNOT (qncModGates p) :=
    hasCNOT_of_qncGates_subset (qncGates_subset_qncModGates p)
  obtain ⟨dQ, sQ, hQ_all⟩ := exists_exact_of_hasCNOT hCNOT_mod (k := p) hp_pos
  obtain ⟨Cq, hCq_d, hCq_s, hCq_mod, hCq_mat⟩ := hQ_all (qTildeGate p)
  obtain ⟨dS, sS, hS_all⟩ :=
    exists_exact_of_hasCNOT hCNOT_mod (k := p * p + p) (by omega)
  obtain ⟨Cs, hCs_d, hCs_s, hCs_mod, hCs_mat⟩ := hS_all (shiftGate p)
  have hStar : StarClosed (qncModGates p) := starClosed_qncModGates p
  refine ⟨2 * dQ + 2 * p + dS, 2 * sQ + 2 * p * p + sS, fun m => ?_⟩
  let M : ℕ := (m + 1) * p
  let Amod : ℕ := p * p + p * p
  let resWire (k ℓ : Fin p) : Fin (M + Amod) :=
    Fin.natAdd M (Fin.castAdd (p * p) (quditWire p p k ℓ))
  let padWire (k t : Fin p) : Fin (M + Amod) :=
    Fin.natAdd M (Fin.natAdd (p * p) (quditWire p p k t))
  let dataWire (i : Fin (m + 1)) (k : Fin p) : Fin (M + Amod) :=
    Fin.castAdd Amod (quditWire (m + 1) p i k)
  let modBlockEmb (ℓ : Fin p) (k : Fin p) : Fin ((m + (p - ℓ.1) % p) + 1) ↪ Fin (M + Amod) :=
    let pad : ℕ := (p - ℓ.1) % p
    have hpad_lt : pad < p := Nat.mod_lt _ hp_pos
    ⟨fun j =>
      if hj1 : j.1 < m then dataWire (⟨j.1, hj1⟩ : Fin m).succ k
      else if hj2 : j.1 < m + pad then padWire k ⟨j.1 - m, by omega⟩
      else resWire k ℓ,
    fun j₁ j₂ h => by
      dsimp only at h
      have hv := congrArg Fin.val h
      by_cases h11 : j₁.1 < m <;> by_cases h21 : j₂.1 < m
      · rw [dite_eq_left h11, dite_eq_left h21] at h
        have hi := (quditWire_inj (m + 1) p (Fin.castAdd_injective _ _ h)).1
        have hval := congrArg Fin.val hi
        simp only [Fin.val_succ, add_left_inj] at hval
        exact Fin.ext hval
      · rw [dite_eq_left h11, dite_eq_right h21] at hv
        split_ifs at hv <;> simp only [dataWire, padWire, resWire, Fin.val_castAdd,
          Fin.val_natAdd] at hv <;>
          have := (quditWire (m + 1) p (⟨j₁.1, h11⟩ : Fin m).succ k).isLt <;> omega
      · rw [dite_eq_right h11, dite_eq_left h21] at hv
        split_ifs at hv <;> simp only [dataWire, padWire, resWire, Fin.val_castAdd,
          Fin.val_natAdd] at hv <;>
          have := (quditWire (m + 1) p (⟨j₂.1, h21⟩ : Fin m).succ k).isLt <;> omega
      · rw [dite_eq_right h11, dite_eq_right h21] at h
        by_cases h12 : j₁.1 < m + pad <;> by_cases h22 : j₂.1 < m + pad
        · rw [dite_eq_left h12, dite_eq_left h22] at h
          have hr := (quditWire_inj p p
            (Fin.natAdd_injective _ _ (Fin.natAdd_injective _ _ h))).2
          have := congrArg Fin.val hr; dsimp only at this; exact Fin.ext (by omega)
        · rw [dite_eq_left h12, dite_eq_right h22] at h
          have h' := congrArg Fin.val (Fin.natAdd_injective _ _ h)
          simp only [Fin.val_natAdd, Fin.val_castAdd] at h'
          have := (quditWire p p k ℓ).isLt; omega
        · rw [dite_eq_right h12, dite_eq_left h22] at h
          have h' := congrArg Fin.val (Fin.natAdd_injective _ _ h)
          simp only [Fin.val_natAdd, Fin.val_castAdd] at h'
          have := (quditWire p p k ℓ).isLt; omega
        · exact Fin.ext (by omega)⟩
  let modLayerFor (ℓ : Fin p) : LayeredCircuit (M + Amod) :=
    let pad : ℕ := (p - ℓ.1) % p
    have hpad_lt : pad < p := Nat.mod_lt _ hp_pos
    let blockEmb (k : Fin p) := modBlockEmb ℓ k
    let flipPad : LayeredCircuit (m + pad + 1) :=
      LayeredCircuit.ofSingles
        ((List.finRange pad).map fun t =>
          ⟨1, Gate.not, ⟨fun _ => ⟨m + t.1, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩)
        (fun g hg => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl)
    let unitBlock : LayeredCircuit (m + pad + 1) :=
      LayeredCircuit.seq
        [flipPad,
         LayeredCircuit.singleGate ⟨m + pad + 1, modGate (m + pad) p, Function.Embedding.refl _⟩,
         flipPad]
    LayeredCircuit.parallelCopies unitBlock ((List.finRange p).map blockEmb) (by
      have hblock (k : Fin p) (j : Fin (m + pad + 1)) :
          blockEmb k j =
            if hj1 : j.1 < m then dataWire (⟨j.1, hj1⟩ : Fin m).succ k
            else if hj2 : j.1 < m + pad then padWire k ⟨j.1 - m, by omega⟩
            else resWire k ℓ := rfl
      rw [List.pairwise_map]
      refine (List.nodup_finRange p).imp fun {k₁ k₂} hk j₁ j₂ h => ?_
      rw [hblock, hblock] at h
      by_cases h11 : j₁.1 < m <;> by_cases h21 : j₂.1 < m
      · rw [dite_eq_left h11, dite_eq_left h21] at h
        exact hk (quditWire_inj (m + 1) p (Fin.castAdd_injective _ _ h)).2
      · rw [dite_eq_left h11, dite_eq_right h21] at h
        have hv := congrArg Fin.val h
        split_ifs at hv <;> simp only [dataWire, padWire, resWire, Fin.val_castAdd,
          Fin.val_natAdd] at hv <;>
          have := (quditWire (m + 1) p (⟨j₁.1, h11⟩ : Fin m).succ k₁).isLt <;> omega
      · rw [dite_eq_right h11, dite_eq_left h21] at h
        have hv := congrArg Fin.val h
        split_ifs at hv <;> simp only [dataWire, padWire, resWire, Fin.val_castAdd,
          Fin.val_natAdd] at hv <;>
          have := (quditWire (m + 1) p (⟨j₂.1, h21⟩ : Fin m).succ k₂).isLt <;> omega
      · rw [dite_eq_right h11, dite_eq_right h21] at h
        by_cases h12 : j₁.1 < m + pad <;> by_cases h22 : j₂.1 < m + pad
        · rw [dite_eq_left h12, dite_eq_left h22] at h
          exact hk (quditWire_inj p p (Fin.natAdd_injective _ _ (Fin.natAdd_injective _ _ h))).1
        · rw [dite_eq_left h12, dite_eq_right h22] at h
          have hv := congrArg Fin.val (Fin.natAdd_injective _ _ h)
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          have := (quditWire p p k₂ ℓ).isLt; omega
        · rw [dite_eq_right h12, dite_eq_left h22] at h
          have hv := congrArg Fin.val (Fin.natAdd_injective _ _ h)
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          have := (quditWire p p k₁ ℓ).isLt; omega
        · rw [dite_eq_right h12, dite_eq_right h22] at h
          exact hk (quditWire_inj p p (Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _ h))).1)
  let prepRes : LayeredCircuit (M + Amod) :=
    LayeredCircuit.seq ((List.finRange p).map modLayerFor)
  -- Embedding of `shiftGate p` on `(resWire, qudit 0)`.
  let shiftEmb : Fin (p * p + p) ↪ Fin (M + Amod) :=
    ⟨fun q =>
      if hq : q.1 < p * p then Fin.natAdd M (Fin.castAdd (p * p) ⟨q.1, hq⟩)
      else Fin.castAdd Amod (quditWire (m + 1) p 0 ⟨q.1 - p * p, by omega⟩),
    fun q₁ q₂ h => by
      dsimp only at h
      by_cases h1 : q₁.1 < p * p <;> by_cases h2 : q₂.1 < p * p
      · rw [dite_eq_left h1, dite_eq_left h2] at h
        have hv := congrArg Fin.val (Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _ h))
        exact Fin.ext hv
      · rw [dite_eq_left h1, dite_eq_right h2] at h
        have hv := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        have := (quditWire (m + 1) p 0 ⟨q₂.1 - p * p, by omega⟩).isLt; omega
      · rw [dite_eq_right h1, dite_eq_left h2] at h
        have hv := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        have := (quditWire (m + 1) p 0 ⟨q₁.1 - p * p, by omega⟩).isLt; omega
      · rw [dite_eq_right h1, dite_eq_right h2] at h
        have hv := congrArg Fin.val (quditWire_inj (m + 1) p (Fin.castAdd_injective _ _ h)).2
        dsimp only at hv; exact Fin.ext (by omega)⟩
  let encModCircuit : LayeredCircuit (M + Amod) :=
    LayeredCircuit.seq [prepRes, Cs.mapWires shiftEmb, prepRes.dagger]
  -- Bounds on `prepRes` and `encModCircuit`.
  have hmodLayer_d (ℓ : Fin p) : (modLayerFor ℓ).depth ≤ 1 := by
    refine (LayeredCircuit.depth_parallelCopies_le _ _ _).trans ?_
    simp
  have hmodLayer_s (ℓ : Fin p) : (modLayerFor ℓ).size = p := by
    simp [modLayerFor, LayeredCircuit.size_parallelCopies]
  have hmodLayer_over (ℓ : Fin p) : (modLayerFor ℓ).IsOver (qncModGates p) := by
    refine LayeredCircuit.isOver_parallelCopies ?_ _ _
    refine LayeredCircuit.isOver_seq fun E hE => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl
    · exact LayeredCircuit.isOver_ofSingles _ _ _
    · exact LayeredCircuit.isOver_singleGate (Or.inr ⟨m + (p - ℓ.1) % p, rfl⟩)
    · exact LayeredCircuit.isOver_ofSingles _ _ _
  have hprepRes_d : prepRes.depth ≤ p := by
    rw [LayeredCircuit.depth_seq, List.map_map]
    calc
      ((List.finRange p).map (fun ℓ => (modLayerFor ℓ).depth)).sum ≤
          ((List.finRange p).map (fun _ => 1)).sum :=
        List.sum_le_sum fun ℓ _ => hmodLayer_d ℓ
      _ = p := by rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul,
        mul_one]
  have hprepRes_s : prepRes.size = p * p := by
    rw [LayeredCircuit.size_seq, List.map_map]
    simp only [Function.comp_def, hmodLayer_s, List.map_const', List.sum_replicate,
      List.length_finRange, smul_eq_mul]
  have hprepRes_over : prepRes.IsOver (qncModGates p) := by
    refine LayeredCircuit.isOver_seq fun E hE => ?_
    obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hE
    exact hmodLayer_over ℓ
  have hencMod_d : encModCircuit.depth ≤ 2 * p + dS := by
    simp only [encModCircuit, LayeredCircuit.depth_seq, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, LayeredCircuit.depth_mapWires,
      LayeredCircuit.depth_dagger]
    omega
  have hencMod_s : encModCircuit.size ≤ 2 * p * p + sS := by
    simp only [encModCircuit, LayeredCircuit.size_seq, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, LayeredCircuit.size_mapWires,
      LayeredCircuit.size_dagger, hprepRes_s]
    have hmul : p * p + (Cs.size + p * p) = 2 * p * p + Cs.size := by ring
    omega
  have hencMod_over : encModCircuit.IsOver (qncModGates p) := by
    refine LayeredCircuit.isOver_seq fun E hE => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl
    · exact hprepRes_over
    · exact LayeredCircuit.isOver_mapWires _ hCs_mod
    · exact LayeredCircuit.isOver_dagger hStar hprepRes_over
  -- Action of `encModCircuit` on `embedZero (ket (oneHotTuple (m + 1) p x))`!
  have hencMod_eval (x : Fin (m + 1) → ZMod p) :
      encModCircuit.eval (embedZero (a := Amod) (ket (oneHotTuple (m + 1) p x))) =
        embedZero (a := Amod) (ket (oneHotTuple (m + 1) p (quditModPerm m p x))) := by
    -- Compute residues `sVec k = ∑_{i : Fin m} δ_{k, x i.succ} ∈ ZMod p`.
    let sVec : Fin p → ZMod p := fun k =>
      (((Finset.univ.filter fun i : Fin m => (x i.succ).val = k.1).card : ℕ) : ZMod p)
    have hsum_sVec : (∑ k : Fin p, (k.1 : ZMod p) * sVec k) = ∑ i : Fin m, x i.succ := by
      have hcard_eq (k : Fin p) :
          sVec k = ∑ i ∈ Finset.univ.filter (fun i : Fin m => (x i.succ).val =
            k.1), (1 : ZMod p) := by
        simp [sVec]
      rw [Finset.sum_congr rfl fun k _ => by rw [hcard_eq k, Finset.mul_sum, mul_one]]
      have hpart : (∑ k : Fin p,
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => (x i.succ).val = k.1), (k.1 : ZMod p)) =
          ∑ k : Fin p,
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => (x i.succ).val = k.1), x i.succ := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
        have hval : (x i.succ).val = k.1 := (Finset.mem_filter.mp hi).2
        rw [← hval, ZMod.natCast_zmod_val]
      rw [hpart, ← Finset.sum_fiberwise_of_maps_to (g :=
        fun i : Fin m => (⟨(x i.succ).val, ZMod.val_lt _⟩ : Fin p))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp [Fin.ext_iff]
    -- State with `oneHotTuple (m + 1) p v` on data, `oneHotTuple p p sVec` on `res`, `0` on `pad`.
    let stateWithRes (v : Fin (m + 1) → ZMod p) : Fin (M + Amod) → Bool := fun q =>
      if hq : q.1 < M then oneHotTuple (m + 1) p v ⟨q.1, hq⟩
      else if hq2 : q.1 - M < p * p then oneHotTuple p p sVec ⟨q.1 - M, hq2⟩
      else false
    have hprep_action (v : Fin (m + 1) → ZMod p) (hv_tail : ∀ i : Fin m, v i.succ = x i.succ) :
        prepRes.eval (ket (inputPad M Amod (oneHotTuple (m + 1) p v))) =
          ket (stateWithRes v) := by
      -- Action of `modLayerFor ℓ` on a bitstring whose `data` encodes `v`, `pad` is all-0,
      -- and `resWire k ℓ` is `false` for all `k`.
      have hlayer_act (ℓ : Fin p) (u : Fin (M + Amod) → Bool)
          (hud : ∀ (i : Fin m) (k : Fin p), u (dataWire i.succ k) = oneHotBit p (x i.succ) k)
          (hup : ∀ (k t : Fin p), u (padWire k t) = false)
          (hur : ∀ (k : Fin p), u (resWire k ℓ) = false) :
          (modLayerFor ℓ).eval (ket u) =
            ket (fun q => if hq : ∃ k : Fin p, resWire k ℓ = q then
              oneHotBit p (sVec hq.choose) ℓ else u q) := by
        let pad : ℕ := (p - ℓ.1) % p
        have hpad_lt : pad < p := Nat.mod_lt _ hp_pos
        let flipPad : LayeredCircuit (m + pad + 1) :=
          LayeredCircuit.ofSingles
            ((List.finRange pad).map fun t =>
              ⟨1, Gate.not, ⟨fun _ => ⟨m + t.1, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩)
            (fun g hg => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl)
        have hflip_ket (w : Fin (m + pad + 1) → Bool) :
            flipPad.eval (ket w) =
              ket (fun j => if m ≤ j.1 ∧ j.1 < m + pad then !w j else w j) := by
          have hnot_gate (idx : Fin (m + pad + 1)) (z : Fin (m + pad + 1) → Bool) :
              (⟨1, Gate.not, ⟨fun _ => idx, fun a b _ => Subsingleton.elim a b⟩⟩ :
                PlacedGate (m + pad + 1)).eval (ket z) = ket (Function.update z idx (!z idx)) := by
            have hgw (i : Fin 1) :
                (⟨1, Gate.not, ⟨fun _ => idx, fun a b _ => Subsingleton.elim a b⟩⟩ :
                  PlacedGate (m + pad + 1)).wires i = idx := rfl
            ext y
            rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single z]
            · rw [ket_apply, ite_eq_left rfl, mul_one, PlacedGate.matrix_apply, ket_apply,
                Gate.not_apply]
              simp only [Function.comp_def, hgw]
              by_cases hy : y = Function.update z idx (!z idx)
              · subst hy
                rw [ite_eq_left rfl,
                  ite_eq_left (fun j hj => Function.update_of_ne (fun h => hj ⟨0, h.symm⟩) _ _),
                  ite_eq_left (funext fun _ => by simp)]
              · rw [ite_eq_right hy]
                by_cases hoff : ∀ j, (¬∃ _ : Fin 1, idx = j) → y j = z j
                · rw [ite_eq_left hoff]
                  refine ite_eq_right fun h => hy (funext fun j => ?_)
                  by_cases hj : j = idx
                  · subst hj; simpa using congrFun h 0
                  · rw [Function.update_of_ne hj]; exact hoff j fun ⟨_, hq⟩ => hj hq.symm
                · rw [ite_eq_right hoff]
            · intro z' _ hz'; rw [ket_apply, ite_eq_right hz', mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hlist : ∀ (ts : List (Fin pad)) (hnd : ts.Nodup) (z : Fin (m + pad + 1) → Bool),
              Circuit.eval (ts.map fun t =>
                (⟨1, Gate.not, ⟨fun _ => ⟨m + t.1, by omega⟩,
                  fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate (m + pad + 1))) (ket z) =
              ket (fun j => if ∃ t ∈ ts, m + t.1 = j.1 then !z j else z j) := by
            intro ts
            induction ts with
            | nil => intro _ z; simp
            | cons t rest ih =>
              intro hnd z
              obtain ⟨htnot, hnd'⟩ := List.nodup_cons.mp hnd
              rw [List.map_cons, Circuit.eval_cons, hnot_gate, ih hnd']
              congr 1; funext j
              by_cases hj : j = ⟨m + t.1, by omega⟩
              · subst hj
                have hnotR : ¬∃ t' ∈ rest, m + t'.1 = m + t.1 := by
                  rintro ⟨t', ht', heq⟩
                  have htt : t' = t := Fin.ext (by omega)
                  exact htnot (htt ▸ ht')
                rw [ite_eq_right hnotR, Function.update_self,
                  ite_eq_left ⟨t, List.mem_cons_self, rfl⟩]
              · have hne : m + t.1 ≠ j.1 := fun h => hj (Fin.ext h.symm)
                have hiff : (∃ t' ∈ rest, m + t'.1 = j.1) ↔
                    (∃ t' ∈ t :: rest, m + t'.1 = j.1) :=
                  ⟨fun ⟨t', ht', h⟩ => ⟨t', List.mem_cons_of_mem _ ht', h⟩, fun ⟨t', ht', h⟩ =>
                    (List.mem_cons.mp ht').elim (fun hEq => absurd (hEq ▸ h) hne) fun hr => ⟨t', hr,
                      h⟩⟩
                rw [Function.update_of_ne hj, if_congr hiff rfl rfl]
          rw [LayeredCircuit.eval_eq, LayeredCircuit.toCircuit_ofSingles,
            hlist (List.finRange pad) (List.nodup_finRange pad) w]
          congr 1; funext j
          have hiff : (∃ t ∈ List.finRange pad, m + t.1 = j.1) ↔ (m ≤ j.1 ∧ j.1 < m + pad) := by
            constructor
            · rintro ⟨t, _, heq⟩; omega
            · rintro ⟨h1, h2⟩
              exact ⟨⟨j.1 - m, by omega⟩, List.mem_finRange _, by dsimp only; omega⟩
          exact if_congr hiff rfl rfl
        -- Compute the action of `unitBlock` on `(data, 0^pad, false)`.
        let unitBlock : LayeredCircuit (m + pad + 1) :=
          LayeredCircuit.seq
            [flipPad,
             LayeredCircuit.singleGate ⟨m + pad + 1, modGate (m +
               pad) p, Function.Embedding.refl _⟩,
             flipPad]
        have hunit_act (k : Fin p) :
            unitBlock.eval (ket (snocBit (fun j : Fin (m + pad) =>
                if hj : j.1 < m then oneHotBit p (x (⟨j.1, hj⟩ : Fin m).succ) k else false)
                false)) =
              ket (snocBit (fun j : Fin (m + pad) =>
                if hj : j.1 < m then oneHotBit p (x (⟨j.1, hj⟩ : Fin m).succ) k else false)
                (oneHotBit p (sVec k) ℓ)) := by
          let ctrl0 : Fin (m + pad) → Bool := fun j =>
            if hj : j.1 < m then oneHotBit p (x (⟨j.1, hj⟩ : Fin m).succ) k else false
          let ctrl1 : Fin (m + pad) → Bool := fun j =>
            if hj : j.1 < m then oneHotBit p (x (⟨j.1, hj⟩ : Fin m).succ) k else true
          have hfl1 : flipPad.eval (ket (snocBit ctrl0 false)) = ket (snocBit ctrl1 false) := by
            rw [hflip_ket]; congr 1; funext j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp [snocBit_last]
            · simp only [snocBit_apply, Fin.snoc_castSucc, Fin.val_castSucc]
              by_cases hi : i.1 < m
              · rw [ite_eq_right (by omega)]; dsimp only [ctrl0, ctrl1]; rw [dite_eq_left hi,
                dite_eq_left hi]
              · rw [ite_eq_left ⟨by omega, i.isLt⟩]; dsimp only [ctrl0, ctrl1]
                rw [dite_eq_right hi, dite_eq_right hi]; rfl
          have hfl2 (b : Bool) :
              flipPad.eval (ket (snocBit ctrl1 b)) = ket (snocBit ctrl0 b) := by
            rw [hflip_ket]; congr 1; funext j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp [snocBit_last]
            · simp only [snocBit_apply, Fin.snoc_castSucc, Fin.val_castSucc]
              by_cases hi : i.1 < m
              · rw [ite_eq_right (by omega)]; dsimp only [ctrl0, ctrl1]; rw [dite_eq_left hi,
                dite_eq_left hi]
              · rw [ite_eq_left ⟨by omega, i.isLt⟩]; dsimp only [ctrl0, ctrl1]
                rw [dite_eq_right hi, dite_eq_right hi]; rfl
          have hhw : hammingWeight ctrl1 =
              (Finset.univ.filter fun i : Fin m => (x i.succ).val = k.1).card + pad := by
            rw [hammingWeight_eq]
            let s1 : Finset (Fin (m + pad)) :=
              (Finset.univ.filter fun i : Fin m => (x i.succ).val = k.1).map
                ⟨Fin.castAdd pad, Fin.castAdd_injective m pad⟩
            let s2 : Finset (Fin (m + pad)) :=
              Finset.univ.map ⟨Fin.natAdd m, Fin.natAdd_injective pad m⟩
            have hdisj : Disjoint s1 s2 := by
              refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
              obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hq1
              obtain ⟨t, _, ht⟩ := Finset.mem_map.mp hq2
              have hv := congrArg Fin.val ht; simp at hv; omega
            have heq : (Finset.univ.filter fun j : Fin (m + pad) => ctrl1 j = true) = s1 ∪ s2 := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, s1, s2,
                Finset.mem_map, Function.Embedding.coeFn_mk]
              by_cases hj : j.1 < m
              · dsimp only [ctrl1]; rw [dite_eq_left hj, oneHotBit]
                constructor
                · intro h; left; refine ⟨⟨j.1, hj⟩, ?_, Fin.ext rfl⟩
                  simpa [eq_comm] using h
                · rintro (⟨i, hi, hij⟩ | ⟨t, htj⟩)
                  · have : i = ⟨j.1, hj⟩ := Fin.ext (by simpa using congrArg Fin.val hij)
                    subst this; simpa [eq_comm] using hi
                  · have hv := congrArg Fin.val htj; simp at hv; omega
              · dsimp only [ctrl1]; rw [dite_eq_right hj]
                exact ⟨fun _ => Or.inr ⟨⟨j.1 - m, by omega⟩, Fin.ext (by simp; omega)⟩,
                  fun _ => rfl⟩
            rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
              Finset.card_univ, Fintype.card_fin]
          have hdiv_iff : decide (p ∣ hammingWeight ctrl1) = oneHotBit p (sVec k) ℓ := by
            rw [hhw, oneHotBit]
            set c := (Finset.univ.filter fun i : Fin m => (x i.succ).val = k.1).card
            have hval : (sVec k).val = c % p := by
              dsimp only [sVec, c]; exact ZMod.val_natCast (n := p) c
            rw [hval]
            have hiff : p ∣ c + pad ↔ ℓ.1 = c % p := by
              rw [Nat.dvd_iff_mod_eq_zero]
              by_cases h0 : ℓ.1 = 0
              · have hpad0 : pad = 0 := by dsimp only [pad]; simp [h0]
                rw [hpad0, add_zero, h0]; exact eq_comm
              · have hpad_eq : pad = p - ℓ.1 := by
                  dsimp only [pad]
                  exact Nat.mod_eq_of_lt (by omega)
                rw [hpad_eq]
                have hmod : (c + (p - ℓ.1)) % p = (c % p + (p - ℓ.1)) % p := by
                  conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
                  rw [Nat.add_mod]
                rw [hmod]
                have hc_lt : c % p < p := Nat.mod_lt c hp_pos
                have hℓ_lt : ℓ.1 < p := ℓ.isLt
                constructor
                · intro h
                  have hle : c % p + (p - ℓ.1) < 2 * p := by omega
                  have : (c % p + (p - ℓ.1)) = 0 ∨ (c % p + (p - ℓ.1)) = p := by
                    obtain ⟨q, hq⟩ := Nat.dvd_iff_mod_eq_zero.mpr h
                    have hq_lt : q < 2 := by nlinarith
                    have : q = 0 ∨ q = 1 := by omega
                    rcases this with rfl | rfl <;> omega
                  omega
                · intro h; rw [← h, show ℓ.1 + (p - ℓ.1) = p by omega, Nat.mod_self]
            exact decide_eq_decide.mpr hiff
          have hmod_gate :
              (LayeredCircuit.singleGate ⟨m + pad + 1, modGate (m + pad) p,
                Function.Embedding.refl _⟩).eval (ket (snocBit ctrl1 false)) =
              ket (snocBit ctrl1 (oneHotBit p (sVec k) ℓ)) := by
            rw [LayeredCircuit.eval_eq_unitaryEquiv]
            have hm : (LayeredCircuit.singleGate ⟨m + pad + 1, modGate (m + pad) p,
                Function.Embedding.refl _⟩).matrix = modGate (m + pad) p := by
              apply Subtype.ext; ext a b
              rw [LayeredCircuit.matrix_singleGate, PlacedGate.matrix_apply,
                ite_eq_left (fun j hj => absurd ⟨j, rfl⟩ hj)]; rfl
            rw [hm, eval_modGate_ket, Bool.false_xor, hdiv_iff]
          simp only [unitBlock, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
          change flipPad.eval ((LayeredCircuit.singleGate _).eval
            (flipPad.eval (ket (snocBit ctrl0 false)))) = _
          rw [hfl1, hmod_gate, hfl2]
        -- Unfold `modLayerFor ℓ` as sequential `mapWires (blockEmb k) unitBlock` over `k : Fin p`.
        rw [LayeredCircuit.eval_parallelCopies_eq_seq, List.map_map]
        let blockEmb (k : Fin p) := modBlockEmb ℓ k
        have hblock (k : Fin p) (j : Fin (m + pad + 1)) :
            blockEmb k j =
              if hj1 : j.1 < m then dataWire (⟨j.1, hj1⟩ : Fin m).succ k
              else if hj2 : j.1 < m + pad then padWire k ⟨j.1 - m, by omega⟩
              else resWire k ℓ := rfl
        have hstep : ∀ (ks : List (Fin p)) (hnd : ks.Nodup) (w : Fin (M + Amod) → Bool),
            (∀ (i : Fin m) (k : Fin p), w (dataWire i.succ k) = oneHotBit p (x i.succ) k) →
            (∀ (k t : Fin p), w (padWire k t) = false) →
            (∀ k ∈ ks, w (resWire k ℓ) = false) →
            (LayeredCircuit.seq (ks.map fun k => unitBlock.mapWires (blockEmb k))).eval (ket w) =
              ket (fun q => if hq : ∃ k ∈ ks, resWire k ℓ = q then
                oneHotBit p (sVec hq.choose) ℓ else w q) := by
          intro ks
          induction ks with
          | nil => intro _ w _ _ _; simp
          | cons k rest ih =>
            intro hnd w hwd hwp hwr
            obtain ⟨hknot, hnd'⟩ := List.nodup_cons.mp hnd
            rw [List.map_cons, LayeredCircuit.eval_seq_cons]
            let ctrl0 : Fin (m + pad) → Bool := fun j =>
              if hj : j.1 < m then oneHotBit p (x (⟨j.1, hj⟩ : Fin m).succ) k else false
            have hw_emb : ket w = embedState (blockEmb k) w (ket (snocBit ctrl0 false)) := by
              rw [embedState_ket]; congr 1; funext q
              by_cases hq : ∃ j, blockEmb k j = q
              · obtain ⟨j, rfl⟩ := hq; rw [glue_apply_emb, hblock]
                by_cases hj1 : j.1 < m
                · rw [dite_eq_left hj1, hwd]
                  have hcs : j = (⟨j.1, by omega⟩ : Fin (m + pad)).castSucc := Fin.ext rfl
                  conv_rhs => rw [hcs, snocBit_apply, Fin.snoc_castSucc]
                  dsimp only [ctrl0]; rw [dite_eq_left hj1]
                · rw [dite_eq_right hj1]
                  by_cases hj2 : j.1 < m + pad
                  · rw [dite_eq_left hj2, hwp]
                    have hcs : j = (⟨j.1, hj2⟩ : Fin (m + pad)).castSucc := Fin.ext rfl
                    rw [hcs, snocBit_apply, Fin.snoc_castSucc]; dsimp only [ctrl0]
                    rw [dite_eq_right hj1]
                  · rw [dite_eq_right hj2, hwr k List.mem_cons_self]
                    have hls : j = Fin.last (m + pad) := Fin.ext (by
                      simp only [Fin.val_last]; have := j.isLt; dsimp only [pad] at hj2 ⊢; omega)
                    rw [hls, snocBit_last]
              · exact (glue_of_not _ _ _ (forall_not_of_not_exists hq)).symm
            rw [hw_emb, LayeredCircuit.eval_mapWires_embedState, hunit_act k, embedState_ket]
            let w1 : Fin (M + Amod) → Bool := Function.update w (resWire k ℓ)
              (oneHotBit p (sVec k) ℓ)
            have hgeq : glue (blockEmb k) (snocBit ctrl0 (oneHotBit p (sVec k) ℓ)) w = w1 := by
              funext q
              by_cases hq : ∃ j, blockEmb k j = q
              · obtain ⟨j, rfl⟩ := hq; rw [glue_apply_emb, hblock]
                by_cases hj1 : j.1 < m
                · rw [dite_eq_left hj1]
                  have hne : dataWire (⟨j.1, hj1⟩ : Fin m).succ k ≠ resWire k ℓ := fun h => by
                    have hv := congrArg Fin.val h
                    simp only [dataWire, resWire, Fin.val_castAdd, Fin.val_natAdd] at hv
                    have hlt : (quditWire (m + 1) p (⟨j.1, hj1⟩ : Fin m).succ k).1 < M :=
                      (quditWire (m + 1) p _ k).isLt
                    omega
                  dsimp only [w1]; rw [Function.update_of_ne hne, hwd]
                  have hcs : j = (⟨j.1, by omega⟩ : Fin (m + pad)).castSucc := Fin.ext rfl
                  conv_lhs => rw [hcs, snocBit_apply, Fin.snoc_castSucc]
                  dsimp only [ctrl0]; rw [dite_eq_left hj1]
                · rw [dite_eq_right hj1]
                  by_cases hj2 : j.1 < m + pad
                  · rw [dite_eq_left hj2]
                    have hne : padWire k ⟨j.1 - m, by omega⟩ ≠ resWire k ℓ := fun h => by
                      have hv := congrArg Fin.val (Fin.natAdd_injective _ _ h)
                      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
                      have := (quditWire p p k ℓ).isLt; omega
                    dsimp only [w1]; rw [Function.update_of_ne hne, hwp]
                    have hcs : j = (⟨j.1, hj2⟩ : Fin (m + pad)).castSucc := Fin.ext rfl
                    rw [hcs, snocBit_apply, Fin.snoc_castSucc]; dsimp only [ctrl0]
                    rw [dite_eq_right hj1]
                  · rw [dite_eq_right hj2]
                    have hls : j = Fin.last (m + pad) := Fin.ext (by
                      simp only [Fin.val_last]; have := j.isLt; dsimp only [pad] at hj2 ⊢; omega)
                    rw [hls, snocBit_last]; dsimp only [w1]; rw [Function.update_self]
              · rw [glue_of_not _ _ _ (forall_not_of_not_exists hq)]
                have hne : q ≠ resWire k ℓ := fun h => hq ⟨Fin.last (m + pad), by
                  rw [hblock, dite_eq_right (by simp), dite_eq_right (by simp), h]⟩
                dsimp only [w1]; rw [Function.update_of_ne hne]
            rw [hgeq]
            have hw1d (i : Fin m) (k' : Fin p) :
                w1 (dataWire i.succ k') = oneHotBit p (x i.succ) k' := by
              have hne : dataWire i.succ k' ≠ resWire k ℓ := fun h => by
                have hv := congrArg Fin.val h
                simp only [dataWire, resWire, Fin.val_castAdd, Fin.val_natAdd] at hv
                have := (quditWire (m + 1) p i.succ k').isLt; omega
              dsimp only [w1]; rw [Function.update_of_ne hne, hwd]
            have hw1p (k' t : Fin p) : w1 (padWire k' t) = false := by
              have hne : padWire k' t ≠ resWire k ℓ := fun h => by
                have hv := congrArg Fin.val (Fin.natAdd_injective _ _ h)
                simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
                have := (quditWire p p k ℓ).isLt; omega
              dsimp only [w1]; rw [Function.update_of_ne hne, hwp]
            have hw1r (k' : Fin p) (hk' : k' ∈ rest) : w1 (resWire k' ℓ) = false := by
              have hne : resWire k' ℓ ≠ resWire k ℓ := fun h =>
                hknot ((quditWire_inj p p
                  (Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _ h))).1 ▸ hk')
              dsimp only [w1]; rw [Function.update_of_ne hne, hwr k' (List.mem_cons_of_mem _ hk')]
            rw [ih hnd' w1 hw1d hw1p hw1r]
            congr 1; funext q
            by_cases hqk : q = resWire k ℓ
            · subst hqk
              have hnotR : ¬∃ k' ∈ rest, resWire k' ℓ = resWire k ℓ := by
                rintro ⟨k', hk', h⟩
                exact hknot ((quditWire_inj p p
                  (Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _ h))).1 ▸ hk')
              have hexC : ∃ k' ∈ k :: rest, resWire k' ℓ = resWire k ℓ :=
                ⟨k, List.mem_cons_self, rfl⟩
              have hch : hexC.choose = k :=
                (quditWire_inj p p
                  (Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _ hexC.choose_spec.2))).1
              rw [dite_eq_right hnotR, dite_eq_left hexC,
                hch]; dsimp only [w1]; rw [Function.update_self]
            · have hiff : (∃ k' ∈ rest, resWire k' ℓ = q) ↔ (∃ k' ∈ k :: rest, resWire k' ℓ = q) :=
                ⟨fun ⟨k', hk', h⟩ => ⟨k', List.mem_cons_of_mem _ hk', h⟩, fun ⟨k', hk', h⟩ =>
                  (List.mem_cons.mp hk').elim (fun hEq => absurd (hEq ▸ h).symm hqk) fun hr => ⟨k',
                    hr, h⟩⟩
              by_cases hR : ∃ k' ∈ rest, resWire k' ℓ = q
              · have hC := hiff.mp hR
                have hch : hR.choose = hC.choose :=
                  (quditWire_inj p p (Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _
                    (hR.choose_spec.2.trans hC.choose_spec.2.symm)))).1
                rw [dite_eq_left hR, dite_eq_left hC, hch]
              · rw [dite_eq_right hR, dite_eq_right (fun h => hR (hiff.mpr h))]
                dsimp only [w1]; rw [Function.update_of_ne hqk]
        have hstep_full :=
          hstep (List.finRange p) (List.nodup_finRange p) u hud hup (fun k _ => hur k)
        change (LayeredCircuit.seq ((List.finRange p).map
            fun k => unitBlock.mapWires (blockEmb k))).eval (ket u) = _
        rw [hstep_full]; congr 1; funext q
        have hiff : (∃ k : Fin p, resWire k ℓ = q) ↔ (∃ k ∈ List.finRange p, resWire k ℓ = q) :=
          ⟨fun ⟨k, h⟩ => ⟨k, List.mem_finRange k, h⟩, fun ⟨k, _, h⟩ => ⟨k, h⟩⟩
        by_cases h1 : ∃ k : Fin p, resWire k ℓ = q
        · have h2 := hiff.mp h1
          have hch : h1.choose = h2.choose :=
            (quditWire_inj p p (Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _
              (h1.choose_spec.trans h2.choose_spec.2.symm)))).1
          rw [dite_eq_left h1, dite_eq_left h2, hch]
        · rw [dite_eq_right h1, dite_eq_right (fun h => h1 (hiff.mpr h))]
      -- Fold `modLayerFor ℓ` over `ℓ ∈ List.finRange p`.
      have hfold : ∀ (ls : List (Fin p)) (hnd : ls.Nodup) (u : Fin (M + Amod) → Bool),
          (∀ (i : Fin m) (k : Fin p), u (dataWire i.succ k) = oneHotBit p (x i.succ) k) →
          (∀ (k t : Fin p), u (padWire k t) = false) →
          (∀ (k : Fin p) (ℓ : Fin p), ℓ ∈ ls → u (resWire k ℓ) = false) →
          (LayeredCircuit.seq (ls.map modLayerFor)).eval (ket u) =
            ket (fun q => if hq : ∃ (k : Fin p) (ℓ : Fin p), ℓ ∈ ls ∧ resWire k ℓ = q then
              oneHotBit p (sVec hq.choose) hq.choose_spec.choose else u q) := by
        intro ls
        induction ls with
        | nil => intro _ u _ _ _; simp
        | cons ℓ rest ih =>
          intro hnd u hud hup hur
          obtain ⟨hℓnot, hnd'⟩ := List.nodup_cons.mp hnd
          rw [List.map_cons, LayeredCircuit.eval_seq_cons,
            hlayer_act ℓ u hud hup (fun k => hur k ℓ List.mem_cons_self)]
          let u1 : Fin (M + Amod) → Bool := fun q =>
            if hq : ∃ k : Fin p, resWire k ℓ = q then oneHotBit p (sVec hq.choose) ℓ else u q
          have hu1d (i : Fin m) (k : Fin p) :
              u1 (dataWire i.succ k) = oneHotBit p (x i.succ) k := by
            have hnot : ¬∃ k' : Fin p, resWire k' ℓ = dataWire i.succ k := by
              rintro ⟨k', h⟩; have hv := congrArg Fin.val h
              simp only [dataWire, resWire, Fin.val_castAdd, Fin.val_natAdd] at hv
              have := (quditWire (m + 1) p i.succ k).isLt; omega
            dsimp only [u1]; rw [dite_eq_right hnot, hud]
          have hu1p (k t : Fin p) : u1 (padWire k t) = false := by
            have hnot : ¬∃ k' : Fin p, resWire k' ℓ = padWire k t := by
              rintro ⟨k', h⟩; have hv := congrArg Fin.val (Fin.natAdd_injective _ _ h)
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
              have := (quditWire p p k' ℓ).isLt; omega
            dsimp only [u1]; rw [dite_eq_right hnot, hup]
          have hu1r (k ℓ' : Fin p) (hℓ' : ℓ' ∈ rest) : u1 (resWire k ℓ') = false := by
            have hnot : ¬∃ k' : Fin p, resWire k' ℓ = resWire k ℓ' := by
              rintro ⟨k', h⟩
              exact hℓnot ((quditWire_inj p p
                (Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _ h))).2 ▸ hℓ')
            dsimp only [u1]; rw [dite_eq_right hnot, hur k ℓ' (List.mem_cons_of_mem _ hℓ')]
          rw [ih hnd' u1 hu1d hu1p hu1r]
          congr 1; funext q
          by_cases hqℓ : ∃ k : Fin p, resWire k ℓ = q
          · obtain ⟨k, rfl⟩ := hqℓ
            have hnotR : ¬∃ (k' ℓ' : Fin p), ℓ' ∈ rest ∧ resWire k' ℓ' = resWire k ℓ := by
              rintro ⟨k', ℓ', hℓ', h⟩
              exact hℓnot ((quditWire_inj p p
                (Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _ h))).2 ▸ hℓ')
            have hexC : ∃ (k' ℓ' : Fin p), ℓ' ∈ ℓ :: rest ∧ resWire k' ℓ' = resWire k ℓ :=
              ⟨k, ℓ, List.mem_cons_self, rfl⟩
            have hch1 : hexC.choose = k :=
              (quditWire_inj p p (Fin.castAdd_injective _ _
                (Fin.natAdd_injective _ _ hexC.choose_spec.choose_spec.2))).1
            have hch2 : hexC.choose_spec.choose = ℓ :=
              (quditWire_inj p p (Fin.castAdd_injective _ _
                (Fin.natAdd_injective _ _ hexC.choose_spec.choose_spec.2))).2
            have hex1 : ∃ k' : Fin p, resWire k' ℓ = resWire k ℓ := ⟨k, rfl⟩
            have hch1' : hex1.choose = k :=
              (quditWire_inj p p (Fin.castAdd_injective _ _
                (Fin.natAdd_injective _ _ hex1.choose_spec))).1
            rw [dite_eq_right hnotR, dite_eq_left hexC, hch2, hch1]
            dsimp only [u1]; rw [dite_eq_left hex1, hch1']
          · have hiff : (∃ (k ℓ' : Fin p), ℓ' ∈ rest ∧ resWire k ℓ' = q) ↔
                (∃ (k ℓ' : Fin p), ℓ' ∈ ℓ :: rest ∧ resWire k ℓ' = q) :=
              ⟨fun ⟨k, ℓ', hℓ', h⟩ => ⟨k, ℓ', List.mem_cons_of_mem _ hℓ', h⟩,
               fun ⟨k, ℓ', hℓ', h⟩ => (List.mem_cons.mp hℓ').elim
                 (fun hEq => absurd ⟨k, hEq ▸ h⟩ hqℓ) fun hr => ⟨k, ℓ', hr, h⟩⟩
            by_cases hR : ∃ (k ℓ' : Fin p), ℓ' ∈ rest ∧ resWire k ℓ' = q
            · have hC := hiff.mp hR
              have hch1 : hR.choose = hC.choose :=
                (quditWire_inj p p (Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _
                  (hR.choose_spec.choose_spec.2.trans hC.choose_spec.choose_spec.2.symm)))).1
              have hch2 : hR.choose_spec.choose = hC.choose_spec.choose :=
                (quditWire_inj p p (Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _
                  (hR.choose_spec.choose_spec.2.trans hC.choose_spec.choose_spec.2.symm)))).2
              rw [dite_eq_left hR, dite_eq_left hC, hch2, hch1]
            · rw [dite_eq_right hR, dite_eq_right (fun h => hR (hiff.mpr h))]
              dsimp only [u1]; rw [dite_eq_right hqℓ]
      dsimp only [prepRes]
      rw [hfold (List.finRange p) (List.nodup_finRange p) _
        (fun i k => by
          rw [inputPad_apply, dite_eq_left (by simp [dataWire])]
          have hfin : (⟨(dataWire i.succ k).1, (quditWire (m + 1) p i.succ k).isLt⟩ : Fin M) =
              quditWire (m + 1) p i.succ k := Fin.ext rfl
          rw [hfin, oneHotTuple_quditWire, hv_tail i])
        (fun k t => by rw [inputPad_apply, dite_eq_right (by simp [padWire])])
        (fun k ℓ _ => by rw [inputPad_apply, dite_eq_right (by simp [resWire])])]
      congr 1; funext q
      by_cases hq : q.1 < M
      · have hnot : ¬∃ (k ℓ : Fin p), ℓ ∈ List.finRange p ∧ resWire k ℓ = q := by
          rintro ⟨k, ℓ, _, h⟩; have hv := congrArg Fin.val h; simp [resWire] at hv; omega
        dsimp only [stateWithRes]; rw [dite_eq_right hnot, dite_eq_left hq, inputPad_apply,
          dite_eq_left hq]
      · by_cases hq2 : q.1 - M < p * p
        · let k₀ : Fin p := ⟨(q.1 - M) / p, Nat.div_lt_of_lt_mul (by omega)⟩
          let ℓ₀ : Fin p := ⟨(q.1 - M) % p, Nat.mod_lt _ hp_pos⟩
          have hqeq : resWire k₀ ℓ₀ = q := Fin.ext (by
            simp only [resWire, Fin.val_natAdd, Fin.val_castAdd, quditWire_val, k₀, ℓ₀]
            have := Nat.div_add_mod (q.1 - M) p; rw [mul_comm] at this; omega)
          have hex : ∃ (k ℓ : Fin p), ℓ ∈ List.finRange p ∧ resWire k ℓ = q :=
            ⟨k₀, ℓ₀, List.mem_finRange _, hqeq⟩
          have hch1 : hex.choose = k₀ :=
            (quditWire_inj p p (Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _
              (hex.choose_spec.choose_spec.2.trans hqeq.symm)))).1
          have hch2 : hex.choose_spec.choose = ℓ₀ :=
            (quditWire_inj p p (Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _
              (hex.choose_spec.choose_spec.2.trans hqeq.symm)))).2
          dsimp only [stateWithRes]
          rw [dite_eq_left hex, dite_eq_right hq, dite_eq_left hq2, hch2, hch1]
          have hqsub : (⟨q.1 - M, hq2⟩ : Fin (p * p)) = quditWire p p k₀ ℓ₀ := Fin.ext (by
            simp only [quditWire_val, k₀, ℓ₀]
            have := Nat.div_add_mod (q.1 - M) p; rw [mul_comm] at this; omega)
          rw [hqsub, oneHotTuple_quditWire]
        · have hnot : ¬∃ (k ℓ : Fin p), ℓ ∈ List.finRange p ∧ resWire k ℓ = q := by
            rintro ⟨k, ℓ, _, h⟩; have hv := congrArg Fin.val h
            simp only [resWire, Fin.val_natAdd, Fin.val_castAdd] at hv
            have := (quditWire p p k ℓ).isLt; omega
          dsimp only [stateWithRes]
          rw [dite_eq_right hnot, dite_eq_right hq, dite_eq_right hq2, inputPad_apply,
            dite_eq_right hq]
    -- Action of `Cs.mapWires shiftEmb` on `ket (stateWithRes x)`!
    have hshiftEmb_apply (q : Fin (p * p + p)) :
        shiftEmb q =
          if hq : q.1 < p * p then Fin.natAdd M (Fin.castAdd (p * p) ⟨q.1, hq⟩)
          else Fin.castAdd Amod (quditWire (m + 1) p 0 ⟨q.1 - p * p, by omega⟩) := rfl
    have hshift_action :
        (Cs.mapWires shiftEmb).eval (ket (stateWithRes x)) =
          ket (stateWithRes (quditModPerm m p x)) := by
      let uIn : Fin (p * p + p) → Bool := fun q =>
        if hq : q.1 < p * p then oneHotTuple p p sVec ⟨q.1, hq⟩
        else oneHotBit p (x 0) ⟨q.1 - p * p, by omega⟩
      have hst_in : ket (stateWithRes x) = embedState shiftEmb (stateWithRes x) (ket uIn) := by
        rw [embedState_ket]; congr 1; funext q
        by_cases hq : ∃ j, shiftEmb j = q
        · obtain ⟨j, rfl⟩ := hq; rw [glue_apply_emb, hshiftEmb_apply]
          dsimp only [stateWithRes, uIn]
          by_cases hj : j.1 < p * p
          · rw [dite_eq_left hj, dite_eq_left hj]
            have hge : ¬(M + j.1 < M) := by omega
            have hsub : M + j.1 - M = j.1 := Nat.add_sub_cancel_left M j.1
            simp only [Fin.val_natAdd, Fin.val_castAdd, hge, ↓reduceDIte, hsub, hj]
          · rw [dite_eq_right hj, dite_eq_right hj]
            have hlt : (quditWire (m + 1) p 0 ⟨j.1 - p * p, by omega⟩).1 < M :=
              (quditWire (m + 1) p 0 _).isLt
            simp only [Fin.val_castAdd, hlt, ↓reduceDIte]
            exact oneHotTuple_quditWire (m + 1) p x 0 ⟨j.1 - p * p, by omega⟩
        · exact (glue_of_not _ _ _ (forall_not_of_not_exists hq)).symm
      rw [hst_in, LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.eval_eq_unitaryEquiv,
        hCs_mat, eval_shiftGate_oneHot, embedState_ket]
      congr 1; funext q
      by_cases hq : ∃ j, shiftEmb j = q
      · obtain ⟨j, rfl⟩ := hq; rw [glue_apply_emb, hshiftEmb_apply]
        dsimp only [stateWithRes]
        by_cases hj : j.1 < p * p
        · rw [dite_eq_left hj, dite_eq_left hj]
          have hge : ¬(M + j.1 < M) := by omega
          have hsub : M + j.1 - M = j.1 := Nat.add_sub_cancel_left M j.1
          simp only [Fin.val_natAdd, Fin.val_castAdd, hge, ↓reduceDIte, hsub, hj]
        · rw [dite_eq_right hj, dite_eq_right hj]
          have hlt : (quditWire (m + 1) p 0 ⟨j.1 - p * p, by omega⟩).1 < M :=
            (quditWire (m + 1) p 0 _).isLt
          simp only [Fin.val_castAdd, hlt, ↓reduceDIte]
          rw [oneHotTuple_quditWire, hsum_sVec]; rfl
      · rw [glue_of_not _ _ _ (forall_not_of_not_exists hq)]
        dsimp only [stateWithRes]
        by_cases hlt : q.1 < M
        · rw [dite_eq_left hlt, dite_eq_left hlt]
          have hgep : p ≤ q.1 := by
            by_contra hlp; push Not at hlp
            refine hq ⟨⟨p * p + q.1, by omega⟩, ?_⟩
            rw [hshiftEmb_apply, dite_eq_right (by dsimp only; omega)]
            apply Fin.ext; simp [quditWire_val]
          dsimp only [oneHotTuple]
          have hdiv_pos : 0 < q.1 / p := Nat.div_pos hgep hp_pos
          have hdiv_lt : q.1 / p < m + 1 :=
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt (mul_comm (m + 1) p))
          have hsucc : (⟨q.1 / p, hdiv_lt⟩ : Fin (m + 1)) =
              Fin.succ ⟨q.1 / p - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hsucc]; rfl
        · rw [dite_eq_right hlt, dite_eq_right hlt]
    -- Combine `prepRes`, `Cs.mapWires shiftEmb`, `prepRes.dagger`!
    rw [embedZero_ket, embedZero_ket]
    simp only [encModCircuit, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
    change prepRes.dagger.eval ((Cs.mapWires shiftEmb).eval
      (prepRes.eval (ket (inputPad M Amod (oneHotTuple (m + 1) p x))))) = _
    rw [hprep_action x (fun _ => rfl), hshift_action,
      ← hprep_action (quditModPerm m p x) (fun _ => rfl), prepRes.eval_dagger_eval]
  -- Step B: Build `qTildeAll` on the `m + 1` qudit blocks and `encFanoutCircuit`!
  let qTildeAll : LayeredCircuit M :=
    LayeredCircuit.parallelCopies Cq ((List.finRange (m + 1)).map (quditBlockEmb (m + 1) p)) (by
      rw [List.pairwise_map]
      exact (List.nodup_finRange (m + 1)).imp fun h r₁ r₂ heq =>
        h (quditWire_inj (m + 1) p heq).1)
  let encFanoutCircuit : LayeredCircuit (M + Amod) :=
    LayeredCircuit.seq
      [qTildeAll.dagger.mapWires (firstEmb M Amod), encModCircuit,
       qTildeAll.mapWires (firstEmb M Amod)]
  have hqTildeAll_eval (x : Fin (m + 1) → ZMod p) :
      qTildeAll.eval (ket (oneHotTuple (m + 1) p x)) =
        ∑ y : Fin (m + 1) → ZMod p,
          (qftTensor (m + 1) p : Matrix _ _ ℂ) y x • ket (oneHotTuple (m + 1) p y) := by
    ext w
    rw [LayeredCircuit.eval_ket_apply, WithLp.ofLp_sum, Finset.sum_apply,
      LayeredCircuit.matrix_parallelCopies]
    have hcov : ∀ j : Fin M,
        (∀ e ∈ (List.finRange (m + 1)).map (quditBlockEmb (m + 1) p), ∀ r, e r ≠ j) →
        w j = oneHotTuple (m + 1) p x j := fun j hj => by
      exfalso
      have hdiv : j.1 / p < m + 1 :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (mul_comm (m + 1) p))
      refine hj (quditBlockEmb (m + 1) p ⟨j.1 / p, hdiv⟩)
        (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩) ⟨j.1 % p, Nat.mod_lt j.1 hp_pos⟩ ?_
      apply Fin.ext
      change (quditWire (m + 1) p ⟨j.1 / p, hdiv⟩ ⟨j.1 % p, Nat.mod_lt j.1 hp_pos⟩).1 = j.1
      rw [quditWire_val]
      have := Nat.div_add_mod j.1 p; rw [mul_comm] at this; omega
    rw [ite_eq_left hcov, List.map_map]
    have hprod_fin : ((List.finRange (m + 1)).map
        ((fun e : Fin p ↪ Fin M =>
            (Cq.matrix : Matrix _ _ ℂ) (w ∘ e) (oneHotTuple (m + 1) p x ∘ e)) ∘
          quditBlockEmb (m + 1) p)).prod =
        ∏ i : Fin (m + 1), (qTildeGate p : Matrix _ _ ℂ) (w ∘ quditBlockEmb (m + 1) p i)
          (oneHotBit p (x i)) := by
      rw [Fin.prod_univ_def]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      change (Cq.matrix : Matrix _ _ ℂ) (w ∘ quditBlockEmb (m + 1) p i)
        (oneHotTuple (m + 1) p x ∘ quditBlockEmb (m + 1) p i) = _
      rw [hCq_mat, oneHotTuple_comp_block]
    rw [hprod_fin]
    by_cases hw : ∃ y : Fin (m + 1) → ZMod p, oneHotTuple (m + 1) p y = w
    · obtain ⟨y, rfl⟩ := hw
      rw [Finset.sum_eq_single y]
      · rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, ite_eq_left rfl,
          mul_one, qftTensor_apply]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [oneHotTuple_comp_block, qTildeGate_apply_oneHot]
        have hex : ∃ k : ZMod p, oneHotBit p k = oneHotBit p (y i) := ⟨y i, rfl⟩
        rw [dite_eq_left hex, oneHotBit_injective p hex.choose_spec]
      · intro y' _ hy'
        have hne : oneHotTuple (m + 1) p y ≠ oneHotTuple (m + 1) p y' := fun h => by
          apply hy'; funext i
          have hi := congrArg (· ∘ quditBlockEmb (m + 1) p i) h
          rw [oneHotTuple_comp_block, oneHotTuple_comp_block] at hi
          exact (oneHotBit_injective p hi).symm
        simp [ket_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hnotall : ¬∀ i : Fin (m + 1), ∃ k : ZMod p, oneHotBit p k =
          w ∘ quditBlockEmb (m + 1) p i := by
        intro hall; apply hw
        refine ⟨fun i => (hall i).choose, funext fun q => ?_⟩
        let i₀ : Fin (m + 1) :=
          ⟨q.1 / p, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq q.isLt (mul_comm (m + 1) p))⟩
        let r₀ : Fin p := ⟨q.1 % p, Nat.mod_lt q.1 hp_pos⟩
        have hqeq : quditWire (m + 1) p i₀ r₀ = q := Fin.ext (by
          simp only [quditWire_val, i₀, r₀]
          have := Nat.div_add_mod q.1 p; rw [mul_comm] at this; omega)
        rw [← hqeq, oneHotTuple_quditWire]
        exact congrFun (hall i₀).choose_spec r₀
      push Not at hnotall
      obtain ⟨i₀, hi₀⟩ := hnotall
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        rw [qTildeGate_apply_oneHot, dite_eq_right (not_exists.mpr hi₀)])]
      symm; refine Finset.sum_eq_zero fun y _ => ?_
      have hne : w ≠ oneHotTuple (m + 1) p y := fun h => hw ⟨y, h.symm⟩
      simp [ket_apply, hne]
  have hqTildeAll_dag_eval (x : Fin (m + 1) → ZMod p) :
      qTildeAll.dagger.eval (ket (oneHotTuple (m + 1) p x)) =
        ∑ y : Fin (m + 1) → ZMod p,
          ((star (qftTensor (m + 1) p) : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x •
            ket (oneHotTuple (m + 1) p y) := by
    have heq : qTildeAll.eval (∑ y : Fin (m + 1) → ZMod p,
          ((star (qftTensor (m + 1) p) : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x •
            ket (oneHotTuple (m + 1) p y)) =
        ket (oneHotTuple (m + 1) p x) := by
      rw [map_sum]
      simp only [map_smul, hqTildeAll_eval, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hcoef (z : Fin (m + 1) → ZMod p) :
          (∑ y : Fin (m + 1) → ZMod p,
            ((star (qftTensor (m + 1) p) : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x *
              (qftTensor (m + 1) p : Matrix _ _ ℂ) z y) = if z = x then 1 else 0 := by
        have hu := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (qftTensor (m + 1) p).2) z) x
        simp only [Matrix.mul_apply, Matrix.one_apply] at hu
        rw [← hu]
        refine Finset.sum_congr rfl fun y _ => mul_comm _ _
      simp only [← Finset.sum_smul, hcoef]
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [← heq]
    exact qTildeAll.eval_dagger_eval _
  have hencFanout_eval (x : Fin (m + 1) → ZMod p) :
      encFanoutCircuit.eval (embedZero (a := Amod) (ket (oneHotTuple (m + 1) p x))) =
        embedZero (a := Amod) (ket (oneHotTuple (m + 1) p (quditFanoutPerm m p x))) := by
    have hmap_emb (D : LayeredCircuit M) (v : Qubits M) :
        (D.mapWires (firstEmb M Amod)).eval (embedZero (a := Amod) v) =
          embedZero (a := Amod) (D.eval v) := by
      rw [embedZero_eq_embedState, embedZero_eq_embedState, LayeredCircuit.eval_mapWires_embedState]
    simp only [encFanoutCircuit, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
    rw [hmap_emb, hqTildeAll_dag_eval, embedZero_eq_embedState, map_sum, map_sum, map_sum]
    simp only [map_smul]
    have hstep (y : Fin (m + 1) → ZMod p) :
        (qTildeAll.mapWires (firstEmb M Amod)).eval
          (encModCircuit.eval (embedState (firstEmb M Amod) (fun _ => false)
            (ket (oneHotTuple (m + 1) p y)))) =
        ∑ z : Fin (m + 1) → ZMod p,
          (qftTensor (m + 1) p : Matrix _ _ ℂ) z (quditModPerm m p y) •
            embedZero (a := Amod) (ket (oneHotTuple (m + 1) p z)) := by
      rw [← embedZero_eq_embedState, hencMod_eval, hmap_emb, hqTildeAll_eval,
        embedZero_eq_embedState, map_sum]
      refine Finset.sum_congr rfl fun z _ => by rw [map_smul, ← embedZero_eq_embedState]
    simp only [hstep, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hcoef (z : Fin (m + 1) → ZMod p) :
        (∑ y : Fin (m + 1) → ZMod p,
          ((star (qftTensor (m + 1) p) : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x *
            (qftTensor (m + 1) p : Matrix _ _ ℂ) z (quditModPerm m p y)) =
        if z = quditFanoutPerm m p x then 1 else 0 := by
      have hm := congrFun (congrFun (congrArg Subtype.val (lemma_moda_fanout m p)) z) x
      rw [quditFanoutGate_apply] at hm
      rw [hm, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [quditModGate, mul_permUnitary_apply, mul_comm]
    simp only [← Finset.sum_smul, hcoef]
    rw [Finset.sum_eq_single (quditFanoutPerm m p x)]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hqTildeAll_d : qTildeAll.depth ≤ dQ :=
    (LayeredCircuit.depth_parallelCopies_le _ _ _).trans hCq_d
  have hqTildeAll_s : qTildeAll.size ≤ (m + 1) * sQ := by
    rw [LayeredCircuit.size_parallelCopies, List.length_map, List.length_finRange]
    exact Nat.mul_le_mul_left _ hCq_s
  have hqTildeAll_over : qTildeAll.IsOver (qncModGates p) :=
    LayeredCircuit.isOver_parallelCopies hCq_mod _ _
  have hencFan_d : encFanoutCircuit.depth ≤ 2 * dQ + 2 * p + dS := by
    simp only [encFanoutCircuit, LayeredCircuit.depth_seq, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, LayeredCircuit.depth_mapWires,
      LayeredCircuit.depth_dagger]
    omega
  have hencFan_s : encFanoutCircuit.size ≤ (2 * sQ + 2 * p * p + sS) * (m + 1) := by
    have h1 : encFanoutCircuit.size ≤ 2 * (m + 1) * sQ + 2 * p * p + sS := by
      simp only [encFanoutCircuit, LayeredCircuit.size_seq, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, LayeredCircuit.size_mapWires,
        LayeredCircuit.size_dagger]
      calc
        qTildeAll.size + (encModCircuit.size + qTildeAll.size)
            ≤ (m + 1) * sQ + ((2 * p * p + sS) + (m + 1) * sQ) :=
              Nat.add_le_add hqTildeAll_s (Nat.add_le_add hencMod_s hqTildeAll_s)
        _ = 2 * (m + 1) * sQ + 2 * p * p + sS := by ring
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have h2 : 2 * p * p + sS ≤ (2 * p * p + sS) * (m + 1) := Nat.le_mul_of_pos_right _ hm1
    calc
      encFanoutCircuit.size ≤ 2 * (m + 1) * sQ + (2 * p * p + sS) := by omega
      _ ≤ 2 * (m + 1) * sQ + (2 * p * p + sS) * (m + 1) := Nat.add_le_add_left h2 _
      _ = (2 * sQ + 2 * p * p + sS) * (m + 1) := by ring
  have hencFan_over : encFanoutCircuit.IsOver (qncModGates p) := by
    refine LayeredCircuit.isOver_seq fun E hE => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl
    · exact LayeredCircuit.isOver_mapWires _ (LayeredCircuit.isOver_dagger hStar hqTildeAll_over)
    · exact hencMod_over
    · exact LayeredCircuit.isOver_mapWires _ hqTildeAll_over
  exact ⟨encFanoutCircuit, hencFan_d, hencFan_s, hencFan_over, hencFanout_eval⟩

end Papers.arxiv_2411_04953

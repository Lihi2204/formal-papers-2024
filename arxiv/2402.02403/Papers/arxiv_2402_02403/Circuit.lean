module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2402_02403.Routing

import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Group

/-!
# Layered Quantum Circuits, `G`-Compliance, and Routing Correspondence

This module formalizes the quantum circuit model of arXiv:2402.02403 (Sections 1, 2, and Appendix A)
on top of `Cslib.Quantum` (`CslibFrontier.Computability.Circuit.Quantum.Basic`):

* `swapGate`: the 2-qubit SWAP unitary `|a, b⟩ ↦ |b, a⟩` as a `Cslib.Quantum.Gate 2`.
* `permUnitary π`: the `n`-qubit permutation unitary `|x⟩ ↦ |x ∘ π⁻¹⟩` (Eq.
  `eq:unitary_permutation`), satisfying homomorphism, injectivity, and wire-conjugation laws.
* `GateOp n`, `Layer n`, and `LayeredCircuit n`: layered 1- and 2-qubit quantum circuits with
  pairwise disjoint wire sets per layer, evaluating into `Cslib.Quantum.Circuit n`.
* `IsCompliant` and **Equation (20)** (`exists_compliant_swapCircuit_iff_exists_routingProtocol`):
  exact depth-preserving correspondence between `G`-compliant SWAP circuits and routing protocols.
-/

public section

namespace Papers.arxiv_2402_02403

open SimpleGraph Finset

/-! ### SWAP Gate and Qubit Permutation Unitaries (Eq. `eq:unitary_permutation`) -/

/-- Involutive bit-pair swap on `Fin 2 → Bool`, swapping bit `0` and bit `1`. -/
def swapBitsFun (b : Fin 2 → Bool) : Fin 2 → Bool :=
  fun i ↦ b ⟨1 - i.val, by omega⟩

private theorem swapBitsFun_involutive : Function.Involutive swapBitsFun := by
  intro b
  funext i
  fin_cases i <;> rfl

/-- The 2-qubit SWAP gate `|a, b⟩ ↦ |b, a⟩` as a `Cslib.Quantum.Gate 2`. -/
noncomputable def swapGate : Cslib.Quantum.Gate 2 :=
  Cslib.Quantum.Gate.ofInvolutive swapBitsFun swapBitsFun_involutive

/-- The `n`-qubit permutation unitary `P(π) : |x⟩ ↦ |x ∘ π⁻¹⟩`, sending the logical qubit state at
wire `v` to physical wire `π v`. -/
noncomputable def permUnitary {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  Cslib.Quantum.Gate.ofPerm (Equiv.arrowCongr π (Equiv.refl Bool))

/-- Matrix entries of `permUnitary π`: `1` iff `y = x ∘ π⁻¹`, else `0`. -/
theorem permUnitary_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (y x : Fin n → Bool) :
    (permUnitary π : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x ∘ π.symm then 1 else 0 := by
  have h : (Equiv.arrowCongr π (Equiv.refl Bool)) x = x ∘ π.symm := rfl
  rw [permUnitary, Cslib.Quantum.Gate.ofPerm_apply, h]

/-- `permUnitary 1 = 1`. -/
@[simp]
theorem permUnitary_one (n : ℕ) : permUnitary (1 : Equiv.Perm (Fin n)) = 1 := by
  apply Subtype.ext
  ext y x
  rw [permUnitary_apply, Submonoid.coe_one, Matrix.one_apply]
  have hx : x ∘ (1 : Equiv.Perm (Fin n)).symm = x := rfl
  rw [hx]

/-- `permUnitary` is a group homomorphism from `Equiv.Perm (Fin n)` to `unitaryGroup`. -/
@[simp]
theorem permUnitary_mul {n : ℕ} (π₂ π₁ : Equiv.Perm (Fin n)) :
    permUnitary (π₂ * π₁) = permUnitary π₂ * permUnitary π₁ := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, permUnitary_apply]
  have hsum :
      ∑ z : Fin n → Bool,
        (if y = z ∘ ⇑π₂.symm then (1 : ℂ) else 0) * (if z = x ∘ ⇑π₁.symm then 1 else 0) =
        if y = (x ∘ ⇑π₁.symm) ∘ ⇑π₂.symm then 1 else 0 := by
    rw [Finset.sum_eq_single (x ∘ ⇑π₁.symm)]
    · simp
    · intro z _ hz
      rw [ite_eq_right hz, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum]
  have heq : ((x ∘ ⇑π₁.symm) ∘ ⇑π₂.symm) = x ∘ ⇑(π₂ * π₁).symm := by
    funext i
    rfl
  rw [heq]

/-- `permUnitary π⁻¹ = (permUnitary π)⁻¹`. -/
@[simp]
theorem permUnitary_inv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permUnitary π⁻¹ = (permUnitary π)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← permUnitary_mul, inv_mul_cancel, permUnitary_one]

/-- `permUnitary` is injective on `Equiv.Perm (Fin n)`: distinct qubit permutations yield distinct
unitary matrices. -/
theorem permUnitary_injective {n : ℕ} : Function.Injective (@permUnitary n) := by
  intro π₁ π₂ h
  apply Equiv.ext
  intro v
  let x : Fin n → Bool := fun j ↦ decide (j = v)
  have hentry := congrFun (congrFun (congrArg Subtype.val h) (x ∘ π₁.symm)) x
  rw [permUnitary_apply, permUnitary_apply, ite_eq_left rfl] at hentry
  have hfun : x ∘ π₁.symm = x ∘ π₂.symm := by
    by_contra hne
    rw [ite_eq_right hne] at hentry
    exact one_ne_zero hentry
  have hval := congrFun hfun (π₁ v)
  simp only [Function.comp_apply, Equiv.symm_apply_apply, x, decide_true] at hval
  have hv : π₂.symm (π₁ v) = v := of_decide_eq_true hval.symm
  calc π₁ v = π₂ (π₂.symm (π₁ v)) := (π₂.apply_symm_apply _).symm
    _ = π₂ v := congrArg π₂ hv

/-- Conjugating a placed gate by `permUnitary σ` permutes its wires by `σ`. -/
theorem permUnitary_conj_place {n k : ℕ} (σ : Equiv.Perm (Fin n)) (A : Fin k ↪ Fin n)
    (U : Cslib.Quantum.Gate k) :
    permUnitary σ⁻¹ * Cslib.Quantum.place (A.trans σ.toEmbedding) U * permUnitary σ =
      Cslib.Quantum.place A U := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, permUnitary_apply]
  have hleft :
      ∑ z : Fin n → Bool,
        (∑ a : Fin n → Bool,
          (if y = a ∘ ⇑σ⁻¹.symm then (1 : ℂ) else 0) *
            (Cslib.Quantum.place (A.trans σ.toEmbedding) U : Matrix _ _ ℂ) a z) *
          (if z = x ∘ ⇑σ.symm then 1 else 0) =
        (Cslib.Quantum.place (A.trans σ.toEmbedding) U : Matrix _ _ ℂ)
          (y ∘ ⇑σ.symm) (x ∘ ⇑σ.symm) := by
    rw [Finset.sum_eq_single (x ∘ ⇑σ.symm)]
    · simp only [ite_true, mul_one]
      rw [Finset.sum_eq_single (y ∘ ⇑σ.symm)]
      · have hy : y = (y ∘ ⇑σ.symm) ∘ ⇑σ⁻¹.symm := by
          funext i
          change y i = y (σ.symm (σ i))
          simp
        rw [ite_eq_left hy, one_mul]
      · intro a _ ha
        have hne : y ≠ a ∘ ⇑σ⁻¹.symm := by
          intro heq
          apply ha
          funext i
          have := congrFun heq (σ.symm i)
          change y (σ.symm i) = a (σ (σ.symm i)) at this
          simpa using this.symm
        rw [ite_eq_right hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; rw [ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hleft, Cslib.Quantum.place_apply, Cslib.Quantum.place_apply]
  have hiff :
      (∀ j, (¬∃ i, (A.trans σ.toEmbedding) i = j) → (y ∘ ⇑σ.symm) j = (x ∘ ⇑σ.symm) j) ↔
        (∀ j, (¬∃ i, A i = j) → y j = x j) := by
    constructor
    · intro h j hj
      have hj' : ¬∃ i, (A.trans σ.toEmbedding) i = σ j := by
        rintro ⟨i, hi⟩
        exact hj ⟨i, σ.injective hi⟩
      simpa [Function.comp_apply] using h (σ j) hj'
    · intro h j hj
      apply h (σ.symm j)
      rintro ⟨i, hi⟩
      exact hj ⟨i, by simpa using congrArg σ hi⟩
  have hcomp_y : (y ∘ ⇑σ.symm) ∘ ⇑(A.trans σ.toEmbedding) = y ∘ ⇑A := by
    funext i; simp [Function.comp_apply]
  have hcomp_x : (x ∘ ⇑σ.symm) ∘ ⇑(A.trans σ.toEmbedding) = x ∘ ⇑A := by
    funext i; simp [Function.comp_apply]
  rw [hcomp_y, hcomp_x]
  exact if_congr hiff rfl rfl

/-- Two placed gates acting on disjoint qubit sets commute. -/
theorem place_comm_of_disjoint {n k₁ k₂ : ℕ} {A₁ : Fin k₁ ↪ Fin n} {A₂ : Fin k₂ ↪ Fin n}
    (hdisj : ∀ i₁ i₂, A₁ i₁ ≠ A₂ i₂) (U₁ : Cslib.Quantum.Gate k₁) (U₂ : Cslib.Quantum.Gate k₂) :
    Cslib.Quantum.place A₁ U₁ * Cslib.Quantum.place A₂ U₂ =
      Cslib.Quantum.place A₂ U₂ * Cslib.Quantum.place A₁ U₁ := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Cslib.Quantum.place_apply]
  let zL : Fin n → Bool := fun j ↦ if ∃ i, A₂ i = j then y j else x j
  let zR : Fin n → Bool := fun j ↦ if ∃ i, A₁ i = j then y j else x j
  have hdisj' : ∀ j, (∃ i, A₁ i = j) → ¬∃ i, A₂ i = j := by
    rintro j ⟨i₁, rfl⟩ ⟨i₂, h⟩
    exact hdisj i₁ i₂ h.symm
  have hdisj'' : ∀ j, (∃ i, A₂ i = j) → ¬∃ i, A₁ i = j := by
    rintro j ⟨i₂, rfl⟩ ⟨i₁, h⟩
    exact hdisj i₁ i₂ h
  by_cases hoff : ∀ j, (¬∃ i, A₁ i = j) → (¬∃ i, A₂ i = j) → y j = x j
  · have hLHS :
        ∑ z : Fin n → Bool,
          (if ∀ j, (¬∃ i, A₁ i = j) → y j = z j then
            (U₁ : Matrix _ _ ℂ) (y ∘ A₁) (z ∘ A₁) else 0) *
          (if ∀ j, (¬∃ i, A₂ i = j) → z j = x j then
            (U₂ : Matrix _ _ ℂ) (z ∘ A₂) (x ∘ A₂) else 0) =
          (U₁ : Matrix _ _ ℂ) (y ∘ A₁) (x ∘ A₁) * (U₂ : Matrix _ _ ℂ) (y ∘ A₂) (x ∘ A₂) := by
      rw [Finset.sum_eq_single zL]
      · have h1 : ∀ j, (¬∃ i, A₁ i = j) → y j = zL j := by
          intro j hj
          simp only [zL]
          split_ifs with h2
          · rfl
          · exact hoff j hj h2
        have h2 : ∀ j, (¬∃ i, A₂ i = j) → zL j = x j := by
          intro j hj
          simp [zL, hj]
        have hc1 : zL ∘ A₁ = x ∘ A₁ := by
          funext i; simp [zL, hdisj' (A₁ i) ⟨i, rfl⟩]
        have hc2 : zL ∘ A₂ = y ∘ A₂ := by
          funext i; simp [zL]
        rw [ite_eq_left h1, ite_eq_left h2, hc1, hc2]
      · intro z _ hz
        by_cases h1 : ∀ j, (¬∃ i, A₁ i = j) → y j = z j
        · by_cases h2 : ∀ j, (¬∃ i, A₂ i = j) → z j = x j
          · exfalso
            apply hz
            funext j
            simp only [zL]
            split_ifs with hj2
            · exact (h1 j (hdisj'' j hj2)).symm
            · exact h2 j hj2
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hRHS :
        ∑ z : Fin n → Bool,
          (if ∀ j, (¬∃ i, A₂ i = j) → y j = z j then
            (U₂ : Matrix _ _ ℂ) (y ∘ A₂) (z ∘ A₂) else 0) *
          (if ∀ j, (¬∃ i, A₁ i = j) → z j = x j then
            (U₁ : Matrix _ _ ℂ) (z ∘ A₁) (x ∘ A₁) else 0) =
          (U₂ : Matrix _ _ ℂ) (y ∘ A₂) (x ∘ A₂) * (U₁ : Matrix _ _ ℂ) (y ∘ A₁) (x ∘ A₁) := by
      rw [Finset.sum_eq_single zR]
      · have h1 : ∀ j, (¬∃ i, A₂ i = j) → y j = zR j := by
          intro j hj
          simp only [zR]
          split_ifs with h2
          · rfl
          · exact hoff j h2 hj
        have h2 : ∀ j, (¬∃ i, A₁ i = j) → zR j = x j := by
          intro j hj
          simp [zR, hj]
        have hc1 : zR ∘ A₂ = x ∘ A₂ := by
          funext i; simp [zR, hdisj'' (A₂ i) ⟨i, rfl⟩]
        have hc2 : zR ∘ A₁ = y ∘ A₁ := by
          funext i; simp [zR]
        rw [ite_eq_left h1, ite_eq_left h2, hc1, hc2]
      · intro z _ hz
        by_cases h1 : ∀ j, (¬∃ i, A₂ i = j) → y j = z j
        · by_cases h2 : ∀ j, (¬∃ i, A₁ i = j) → z j = x j
          · exfalso
            apply hz
            funext j
            simp only [zR]
            split_ifs with hj1
            · exact (h1 j (hdisj' j hj1)).symm
            · exact h2 j hj1
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hLHS, hRHS, mul_comm]
  · push Not at hoff
    rcases hoff with ⟨j, hj1, hj2, hjne⟩
    have hL0 :
        ∑ z : Fin n → Bool,
          (if ∀ j, (¬∃ i, A₁ i = j) → y j = z j then
            (U₁ : Matrix _ _ ℂ) (y ∘ A₁) (z ∘ A₁) else 0) *
          (if ∀ j, (¬∃ i, A₂ i = j) → z j = x j then
            (U₂ : Matrix _ _ ℂ) (z ∘ A₂) (x ∘ A₂) else 0) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases h1 : ∀ j, (¬∃ i, A₁ i = j) → y j = z j
      · by_cases h2 : ∀ j, (¬∃ i, A₂ i = j) → z j = x j
        · exact absurd ((h1 j (not_exists.mpr hj1)).trans (h2 j (not_exists.mpr hj2))) hjne
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    have hR0 :
        ∑ z : Fin n → Bool,
          (if ∀ j, (¬∃ i, A₂ i = j) → y j = z j then
            (U₂ : Matrix _ _ ℂ) (y ∘ A₂) (z ∘ A₂) else 0) *
          (if ∀ j, (¬∃ i, A₁ i = j) → z j = x j then
            (U₁ : Matrix _ _ ℂ) (z ∘ A₁) (x ∘ A₁) else 0) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases h1 : ∀ j, (¬∃ i, A₂ i = j) → y j = z j
      · by_cases h2 : ∀ j, (¬∃ i, A₁ i = j) → z j = x j
        · exact absurd ((h1 j (not_exists.mpr hj2)).trans (h2 j (not_exists.mpr hj1))) hjne
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    rw [hL0, hR0]

/-- Wire embedding `Fin 1 ↪ Fin n` selecting qubit `q`. -/
def singleEmb {n : ℕ} (q : Fin n) : Fin 1 ↪ Fin n where
  toFun _ := q
  inj' a b _ := Subsingleton.elim a b

/-- Wire embedding `Fin 2 ↪ Fin n` selecting distinct qubits `p` and `q`. -/
def pairEmb {n : ℕ} (p q : Fin n) (hne : p ≠ q) : Fin 2 ↪ Fin n where
  toFun i := if i.val = 0 then p else q
  inj' a b h := by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hne
    · exact absurd h.symm hne
    · rfl

/-- Placing `swapGate` on `(p, q)` realizes `permUnitary (Equiv.swap p q)`. -/
theorem place_swapGate {n : ℕ} {p q : Fin n} (hne : p ≠ q) :
    Cslib.Quantum.place (pairEmb p q hne) swapGate = permUnitary (Equiv.swap p q) := by
  apply Subtype.ext
  ext y x
  rw [Cslib.Quantum.place_apply, permUnitary_apply]
  simp only [swapGate, Cslib.Quantum.Gate.ofInvolutive, Cslib.Quantum.Gate.ofPerm_apply]
  have hiff :
      ((∀ j, (¬∃ i, pairEmb p q hne i = j) → y j = x j) ∧
        y ∘ pairEmb p q hne = swapBitsFun (x ∘ pairEmb p q hne)) ↔
        y = x ∘ (Equiv.swap p q).symm := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hjp : j = p
      · subst hjp
        have h0 := congrFun hon 0
        simpa [pairEmb, swapBitsFun] using h0
      · by_cases hjq : j = q
        · subst hjq
          have h1 := congrFun hon 1
          simpa [pairEmb, swapBitsFun] using h1
        · have hjnot : ¬∃ i, pairEmb p q hne i = j := by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hjp hi.symm
            · exact hjq hi.symm
          have hsw : Equiv.swap p q j = j := Equiv.swap_apply_of_ne_of_ne hjp hjq
          simpa [Function.comp_apply, hsw] using hoff j hjnot
    · intro heq
      subst heq
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · have hjp : j ≠ p := fun h ↦ hj ⟨0, by simp [pairEmb, h]⟩
        have hjq : j ≠ q := fun h ↦ hj ⟨1, by simp [pairEmb, h]⟩
        simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hjp hjq]
      · funext i
        fin_cases i <;> simp [pairEmb, swapBitsFun, Function.comp_apply]
  by_cases h1 : ∀ j, (¬∃ i, pairEmb p q hne i = j) → y j = x j
  · rw [ite_eq_left h1]
    have hiff' :
        (y ∘ pairEmb p q hne = swapBitsFun (x ∘ pairEmb p q hne)) ↔
          y = x ∘ (Equiv.swap p q).symm :=
      ⟨fun h ↦ hiff.mp ⟨h1, h⟩, fun h ↦ (hiff.mpr h).2⟩
    exact if_congr hiff' rfl rfl
  · rw [ite_eq_right h1]
    have hnot : y ≠ x ∘ (Equiv.swap p q).symm := fun h ↦ h1 (hiff.mpr h).1
    rw [ite_eq_right hnot]

/-! ### Layered Quantum Circuits and `G`-Compliance -/

/-- A 1-qubit or 2-qubit gate operation on `n` qubits (with SWAP gates distinguished for routing
equivalence tracking). -/
inductive GateOp (n : ℕ) where
  /-- A 1-qubit gate `U` on qubit `q`. -/
  | single (U : Cslib.Quantum.Gate 1) (q : Fin n)
  /-- A 2-qubit gate `U` on distinct qubits `(p, q)`. -/
  | two (U : Cslib.Quantum.Gate 2) (p q : Fin n) (hne : p ≠ q)
  /-- A SWAP gate exchanging distinct qubits `p` and `q`. -/
  | swap (p q : Fin n) (hne : p ≠ q)

namespace GateOp

variable {n : ℕ}

/-- Whether a gate operation is a SWAP gate. -/
def isSwap : GateOp n → Bool
  | .swap _ _ _ => true
  | _ => false

/-- A single-qubit gate is not a SWAP gate. -/
@[simp]
theorem isSwap_single (U : Cslib.Quantum.Gate 1) (q : Fin n) :
    (GateOp.single U q).isSwap = false := by rfl

/-- A 2-qubit gate is not a SWAP gate. -/
@[simp]
theorem isSwap_two (U : Cslib.Quantum.Gate 2) (p q : Fin n) (hne : p ≠ q) :
    (GateOp.two U p q hne).isSwap = false := by rfl

/-- A SWAP gate satisfies `isSwap = true`. -/
@[simp]
theorem isSwap_swap (p q : Fin n) (hne : p ≠ q) :
    (GateOp.swap p q hne).isSwap = true := by rfl

/-- The set of qubits touched by a gate operation. -/
def wires : GateOp n → Finset (Fin n)
  | .single _ q => {q}
  | .two _ p q _ => {p, q}
  | .swap p q _ => {p, q}

/-- Wire set of a single-qubit gate. -/
@[simp]
theorem wires_single (U : Cslib.Quantum.Gate 1) (q : Fin n) :
    (GateOp.single U q).wires = {q} := by rfl

/-- Wire set of a 2-qubit gate. -/
@[simp]
theorem wires_two (U : Cslib.Quantum.Gate 2) (p q : Fin n) (hne : p ≠ q) :
    (GateOp.two U p q hne).wires = {p, q} := by rfl

/-- Wire set of a SWAP gate. -/
@[simp]
theorem wires_swap (p q : Fin n) (hne : p ≠ q) :
    (GateOp.swap p q hne).wires = {p, q} := by rfl

/-- Convert a `GateOp n` to a `Cslib.Quantum.PlacedGate n`. -/
noncomputable def toPlacedGate : GateOp n → Cslib.Quantum.PlacedGate n
  | .single U q => ⟨1, U, singleEmb q⟩
  | .two U p q hne => ⟨2, U, pairEmb p q hne⟩
  | .swap p q hne => ⟨2, swapGate, pairEmb p q hne⟩

/-- The unitary matrix of a `GateOp n`. -/
noncomputable def matrix (g : GateOp n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  g.toPlacedGate.matrix

/-- Relabel the wires of a gate operation by a qubit permutation `σ`. -/
def mapWires (σ : Equiv.Perm (Fin n)) : GateOp n → GateOp n
  | .single U q => .single U (σ q)
  | .two U p q hne => .two U (σ p) (σ q) (σ.injective.ne hne)
  | .swap p q hne => .swap (σ p) (σ q) (σ.injective.ne hne)

/-- Relabeling a single-qubit gate maps its target qubit by `σ`. -/
@[simp]
theorem mapWires_single (σ : Equiv.Perm (Fin n)) (U : Cslib.Quantum.Gate 1) (q : Fin n) :
    (GateOp.single U q).mapWires σ = .single U (σ q) := by rfl

/-- Relabeling a 2-qubit gate maps both qubits by `σ`. -/
@[simp]
theorem mapWires_two (σ : Equiv.Perm (Fin n)) (U : Cslib.Quantum.Gate 2)
    (p q : Fin n) (hne : p ≠ q) :
    (GateOp.two U p q hne).mapWires σ = .two U (σ p) (σ q) (σ.injective.ne hne) := by rfl

/-- Relabeling a SWAP gate maps both qubits by `σ`. -/
@[simp]
theorem mapWires_swap (σ : Equiv.Perm (Fin n)) (p q : Fin n) (hne : p ≠ q) :
    (GateOp.swap p q hne).mapWires σ = .swap (σ p) (σ q) (σ.injective.ne hne) := by rfl

/-- `mapWires 1` is the identity. -/
@[simp]
theorem mapWires_one (g : GateOp n) : g.mapWires 1 = g := by
  cases g <;> rfl

/-- `mapWires` composes multiplicatively. -/
@[simp]
theorem mapWires_mul (σ₂ σ₁ : Equiv.Perm (Fin n)) (g : GateOp n) :
    g.mapWires (σ₂ * σ₁) = (g.mapWires σ₁).mapWires σ₂ := by
  cases g <;> rfl

/-- `mapWires` preserves `isSwap`. -/
@[simp]
theorem isSwap_mapWires (σ : Equiv.Perm (Fin n)) (g : GateOp n) :
    (g.mapWires σ).isSwap = g.isSwap := by
  cases g <;> rfl

/-- `mapWires` maps the wire set by `Finset.image σ`. -/
theorem wires_mapWires (σ : Equiv.Perm (Fin n)) (g : GateOp n) :
    (g.mapWires σ).wires = g.wires.image σ := by
  cases g <;> simp [mapWires, wires]

/-- A gate is `G`-compliant if every 2-qubit gate acts on an edge of `G` (1-qubit gates are
unrestricted). -/
def IsCompliant (G : SimpleGraph (Fin n)) : GateOp n → Prop
  | .single _ _ => True
  | .two _ p q _ => G.Adj p q
  | .swap p q _ => G.Adj p q

/-- Single-qubit gates are always `G`-compliant. -/
@[simp]
theorem isCompliant_single (G : SimpleGraph (Fin n)) (U : Cslib.Quantum.Gate 1) (q : Fin n) :
    (GateOp.single U q).IsCompliant G ↔ True := by rfl

/-- A 2-qubit gate on `(p, q)` is `G`-compliant iff `G.Adj p q`. -/
@[simp]
theorem isCompliant_two (G : SimpleGraph (Fin n)) (U : Cslib.Quantum.Gate 2)
    (p q : Fin n) (hne : p ≠ q) :
    (GateOp.two U p q hne).IsCompliant G ↔ G.Adj p q := by rfl

/-- A SWAP gate on `(p, q)` is `G`-compliant iff `G.Adj p q`. -/
@[simp]
theorem isCompliant_swap (G : SimpleGraph (Fin n)) (p q : Fin n) (hne : p ≠ q) :
    (GateOp.swap p q hne).IsCompliant G ↔ G.Adj p q := by rfl

/-- The permutation induced by a single gate (`Equiv.swap p q` for `swap`, `1` otherwise). -/
def swapPerm : GateOp n → Equiv.Perm (Fin n)
  | .swap p q _ => Equiv.swap p q
  | _ => 1

/-- Single-qubit gates induce the identity permutation. -/
@[simp]
theorem swapPerm_single (U : Cslib.Quantum.Gate 1) (q : Fin n) :
    (GateOp.single U q).swapPerm = 1 := by rfl

/-- Non-SWAP 2-qubit gates induce the identity permutation. -/
@[simp]
theorem swapPerm_two (U : Cslib.Quantum.Gate 2) (p q : Fin n) (hne : p ≠ q) :
    (GateOp.two U p q hne).swapPerm = 1 := by rfl

/-- A SWAP gate on `(p, q)` induces `Equiv.swap p q`. -/
@[simp]
theorem swapPerm_swap (p q : Fin n) (hne : p ≠ q) :
    (GateOp.swap p q hne).swapPerm = Equiv.swap p q := by rfl

/-- Every SWAP gate's unitary equals `permUnitary` of its `swapPerm`. -/
theorem matrix_of_isSwap {g : GateOp n} (h : g.isSwap = true) :
    g.matrix = permUnitary g.swapPerm := by
  cases g with
  | single _ _ => simp [isSwap] at h
  | two _ _ _ _ => simp [isSwap] at h
  | swap p q hne =>
    exact place_swapGate hne

/-- Conjugating `g.mapWires σ` by `permUnitary σ` recovers `g.matrix`. -/
theorem permUnitary_conj_matrix (σ : Equiv.Perm (Fin n)) (g : GateOp n) :
    permUnitary σ⁻¹ * (g.mapWires σ).matrix * permUnitary σ = g.matrix := by
  cases g with
  | single U q =>
    have hemb : singleEmb (σ q) = (singleEmb q).trans σ.toEmbedding := by
      ext i; rfl
    change permUnitary σ⁻¹ * Cslib.Quantum.place (singleEmb (σ q)) U * permUnitary σ =
      Cslib.Quantum.place (singleEmb q) U
    rw [hemb]
    exact permUnitary_conj_place σ (singleEmb q) U
  | two U p q hne =>
    have hemb :
        pairEmb (σ p) (σ q) (σ.injective.ne hne) = (pairEmb p q hne).trans σ.toEmbedding := by
      ext i; fin_cases i <;> rfl
    change permUnitary σ⁻¹ *
        Cslib.Quantum.place (pairEmb (σ p) (σ q) (σ.injective.ne hne)) U * permUnitary σ =
      Cslib.Quantum.place (pairEmb p q hne) U
    rw [hemb]
    exact permUnitary_conj_place σ (pairEmb p q hne) U
  | swap p q hne =>
    have hemb :
        pairEmb (σ p) (σ q) (σ.injective.ne hne) = (pairEmb p q hne).trans σ.toEmbedding := by
      ext i; fin_cases i <;> rfl
    change permUnitary σ⁻¹ *
        Cslib.Quantum.place (pairEmb (σ p) (σ q) (σ.injective.ne hne)) swapGate * permUnitary σ =
      Cslib.Quantum.place (pairEmb p q hne) swapGate
    rw [hemb]
    exact permUnitary_conj_place σ (pairEmb p q hne) swapGate

/-- Left-commutation form: `(g.mapWires σ).matrix * permUnitary σ = permUnitary σ * g.matrix`. -/
theorem mapWires_matrix_mul_permUnitary (σ : Equiv.Perm (Fin n)) (g : GateOp n) :
    (g.mapWires σ).matrix * permUnitary σ = permUnitary σ * g.matrix := by
  have h := permUnitary_conj_matrix σ g
  calc (g.mapWires σ).matrix * permUnitary σ
      = permUnitary σ * (permUnitary σ⁻¹ * (g.mapWires σ).matrix * permUnitary σ) := by
        simp [mul_assoc]
    _ = permUnitary σ * g.matrix := by rw [h]

private theorem mem_wires_of_toPlacedGate (g : GateOp n) (i : Fin g.toPlacedGate.arity) :
    g.toPlacedGate.wires i ∈ g.wires := by
  cases g with
  | single U q =>
    exact Finset.mem_singleton_self q
  | two U p q hne =>
    fin_cases i
    · exact Finset.mem_insert_self p {q}
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  | swap p q hne =>
    fin_cases i
    · exact Finset.mem_insert_self p {q}
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)

/-- Two gate operations on disjoint wire sets commute. -/
theorem matrix_comm_of_disjoint {g₁ g₂ : GateOp n} (hdisj : Disjoint g₁.wires g₂.wires) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix :=
  place_comm_of_disjoint
    (fun i₁ i₂ h ↦
      Finset.disjoint_left.mp hdisj (mem_wires_of_toPlacedGate g₁ i₁)
        (h ▸ mem_wires_of_toPlacedGate g₂ i₂))
    g₁.toPlacedGate.gate g₂.toPlacedGate.gate

/-- A gate's `swapPerm` is supported inside its wire set. -/
theorem swapPerm_apply_of_notMem {g : GateOp n} {v : Fin n} (hv : v ∉ g.wires) :
    g.swapPerm v = v := by
  cases g with
  | single _ _ => rfl
  | two _ _ _ _ => rfl
  | swap p q _ =>
    have hp : v ≠ p := fun h ↦ hv (h ▸ by simp [wires])
    have hq : v ≠ q := fun h ↦ hv (h ▸ by simp [wires])
    exact Equiv.swap_apply_of_ne_of_ne hp hq

end GateOp

/-- A single parallel layer of an `n`-qubit quantum circuit: a list of 1- and 2-qubit gates acting
on pairwise disjoint qubits. -/
@[ext]
structure Layer (n : ℕ) where
  /-- The gates in this parallel layer. -/
  gates : List (GateOp n)
  /-- All gates in a layer act on pairwise disjoint qubit sets. -/
  pairwise_disjoint : gates.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires

namespace Layer

variable {n : ℕ}

/-- The empty layer (identity depth-1 layer). -/
def empty (n : ℕ) : Layer n where
  gates := []
  pairwise_disjoint := List.Pairwise.nil

/-- The empty layer contains no gates. -/
@[simp]
theorem gates_empty (n : ℕ) : (empty n).gates = [] := by rfl

/-- A layer containing a single gate operation. -/
def singleton (g : GateOp n) : Layer n where
  gates := [g]
  pairwise_disjoint := List.pairwise_singleton _ _

/-- A singleton layer contains exactly `[g]`. -/
@[simp]
theorem gates_singleton (g : GateOp n) : (singleton g).gates = [g] := by rfl

/-- Convert a layer to a flat `Cslib.Quantum.Circuit n`. -/
noncomputable def toCslibCircuit (L : Layer n) : Cslib.Quantum.Circuit n :=
  L.gates.map GateOp.toPlacedGate

/-- The unitary matrix of a layer in `Cslib.Quantum`. -/
noncomputable def matrix (L : Layer n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  L.toCslibCircuit.matrix

/-- A layer is `G`-compliant if every gate in it is `G`-compliant. -/
def IsCompliant (G : SimpleGraph (Fin n)) (L : Layer n) : Prop :=
  ∀ g ∈ L.gates, g.IsCompliant G

/-- Extract `G`-compliance of an individual gate from layer compliance. -/
theorem IsCompliant.mem {G : SimpleGraph (Fin n)} {L : Layer n} (h : L.IsCompliant G)
    {g : GateOp n} (hg : g ∈ L.gates) : g.IsCompliant G :=
  h g hg

/-- Construct layer compliance from per-gate compliance. -/
theorem IsCompliant.of_forall {G : SimpleGraph (Fin n)} {L : Layer n}
    (h : ∀ g ∈ L.gates, g.IsCompliant G) : L.IsCompliant G :=
  h

/-- A layer is a SWAP layer if every gate in it is a SWAP gate. -/
def IsSwapLayer (L : Layer n) : Prop :=
  ∀ g ∈ L.gates, g.isSwap = true

/-- The empty layer is `G`-compliant. -/
@[simp]
theorem isCompliant_empty (G : SimpleGraph (Fin n)) : (empty n).IsCompliant G :=
  fun _ h ↦ nomatch h

/-- The empty layer is a SWAP layer. -/
@[simp]
theorem isSwapLayer_empty : (empty n).IsSwapLayer :=
  fun _ h ↦ nomatch h

/-- A singleton layer is `G`-compliant iff its gate is `G`-compliant. -/
@[simp]
theorem isCompliant_singleton (G : SimpleGraph (Fin n)) (g : GateOp n) :
    (singleton g).IsCompliant G ↔ g.IsCompliant G := by
  simp [IsCompliant, singleton]

/-- The non-SWAP gates of a layer. -/
def nonSwapGates (L : Layer n) : List (GateOp n) :=
  L.gates.filter fun g ↦ !g.isSwap

/-- Membership in `L.nonSwapGates`. -/
theorem mem_nonSwapGates_iff {L : Layer n} {g : GateOp n} :
    g ∈ L.nonSwapGates ↔ g ∈ L.gates ∧ g.isSwap = false := by
  simp [nonSwapGates]

/-- Non-SWAP gates of a singleton layer. -/
@[simp]
theorem nonSwapGates_singleton (g : GateOp n) :
    (singleton g).nonSwapGates = if g.isSwap then [] else [g] := by
  cases h : g.isSwap <;> simp [nonSwapGates, singleton, h]

/-- If no gate in `L` is a SWAP gate, then `L.nonSwapGates = L.gates`. -/
theorem nonSwapGates_eq_gates_of_forall_not_isSwap {L : Layer n}
    (h : ∀ g ∈ L.gates, g.isSwap = false) :
    L.nonSwapGates = L.gates :=
  List.filter_eq_self.mpr fun g hg ↦ by simp [h g hg]

/-- Appending gate lists commutes with `nonSwapGates`. -/
theorem nonSwapGates_mk_append {L₁ L₂ : Layer n}
    (h : (L₁.gates ++ L₂.gates).Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires) :
    (Layer.mk (L₁.gates ++ L₂.gates) h).nonSwapGates = L₁.nonSwapGates ++ L₂.nonSwapGates := by
  exact List.filter_append L₁.gates L₂.gates

/-- A layer has no non-SWAP gates iff it is a SWAP layer. -/
theorem nonSwapGates_eq_nil_iff (L : Layer n) : L.nonSwapGates = [] ↔ L.IsSwapLayer := by
  change (L.gates.filter fun g ↦ !g.isSwap) = [] ↔ ∀ g ∈ L.gates, g.isSwap = true
  rw [List.filter_eq_nil_iff]
  constructor
  · intro h g hg
    cases hb : g.isSwap
    · exact absurd (by simp [hb]) (h g hg)
    · rfl
  · intro h g hg
    simp [h g hg]

/-- The non-SWAP gates of a layer act on pairwise disjoint qubit sets. -/
theorem nonSwapGates_pairwise_disjoint (L : Layer n) :
    L.nonSwapGates.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires :=
  L.pairwise_disjoint.filter _

/-- The SWAP gates of a layer. -/
def swapGates (L : Layer n) : List (GateOp n) :=
  L.gates.filter GateOp.isSwap

/-- The permutation induced by all SWAP gates in a gate list. -/
def swapPermList : List (GateOp n) → Equiv.Perm (Fin n)
  | [] => 1
  | g :: gs => swapPermList gs * g.swapPerm

/-- The permutation induced by all SWAP gates in a layer `L`. -/
def swapPerm (L : Layer n) : Equiv.Perm (Fin n) :=
  swapPermList L.gates

/-- A layer with no gates induces the identity SWAP permutation. -/
theorem swapPerm_eq_one_of_gates_nil {L : Layer n} (h : L.gates = []) : L.swapPerm = 1 := by
  simp [swapPerm, h, swapPermList]

/-- The SWAP permutation of a singleton layer equals its gate's `swapPerm`. -/
@[simp]
theorem swapPerm_singleton (g : GateOp n) : (singleton g).swapPerm = g.swapPerm := by
  simp [swapPerm, singleton, swapPermList]

/-- If no gate in `L` touches `v`, then `L.swapPerm` fixes `v`. -/
theorem swapPerm_apply_of_forall_notMem {L : Layer n} {v : Fin n}
    (hv : ∀ g ∈ L.gates, v ∉ g.wires) :
    L.swapPerm v = v := by
  have haux : ∀ gs : List (GateOp n), (∀ g ∈ gs, v ∉ g.wires) → swapPermList gs v = v := by
    intro gs hgs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      simp only [swapPermList, Equiv.Perm.mul_apply]
      rw [GateOp.swapPerm_apply_of_notMem (hgs g List.mem_cons_self)]
      exact ih fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')
  exact haux L.gates hv

/-- If no gate in `L` is a SWAP gate, then `L.swapPerm = 1`. -/
theorem swapPerm_eq_one_of_forall_not_isSwap {L : Layer n}
    (h : ∀ g ∈ L.gates, g.isSwap = false) :
    L.swapPerm = 1 := by
  have haux : ∀ gs : List (GateOp n), (∀ g ∈ gs, g.isSwap = false) → swapPermList gs = 1 := by
    intro gs hgs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      have h1 : g.swapPerm = 1 := by
        have := hgs g List.mem_cons_self
        cases g <;> simp_all [GateOp.isSwap, GateOp.swapPerm]
      simp [swapPermList, h1, ih fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')]
  exact haux L.gates h

/-- Appending gate lists composes `swapPerm` in execution order. -/
theorem swapPerm_mk_append {L₁ L₂ : Layer n}
    (h : (L₁.gates ++ L₂.gates).Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires) :
    (Layer.mk (L₁.gates ++ L₂.gates) h).swapPerm = L₂.swapPerm * L₁.swapPerm := by
  have haux : ∀ gs₁ gs₂ : List (GateOp n),
      swapPermList (gs₁ ++ gs₂) = swapPermList gs₂ * swapPermList gs₁ := by
    intro gs₁ gs₂
    induction gs₁ with
    | nil => simp [swapPermList]
    | cons g gs ih => simp [swapPermList, ih, mul_assoc]
  exact haux L₁.gates L₂.gates

/-- The matrix product of a list of gate operations (first gate acts first). -/
noncomputable def listMatrix : List (GateOp n) → Matrix.unitaryGroup (Fin n → Bool) ℂ
  | [] => 1
  | g :: gs => listMatrix gs * g.matrix

/-- The empty gate list realizes the identity unitary. -/
@[simp]
theorem listMatrix_nil : listMatrix ([] : List (GateOp n)) = 1 := by rfl

/-- Prepending a gate multiplies its matrix on the right (execution order). -/
@[simp]
theorem listMatrix_cons (g : GateOp n) (gs : List (GateOp n)) :
    listMatrix (g :: gs) = listMatrix gs * g.matrix := by rfl

/-- `L.matrix` equals `listMatrix L.gates`. -/
theorem matrix_eq_listMatrix (L : Layer n) : L.matrix = listMatrix L.gates := by
  have h : ∀ gs : List (GateOp n),
      Cslib.Quantum.Circuit.matrix (gs.map GateOp.toPlacedGate) = listMatrix gs := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, Cslib.Quantum.Circuit.matrix_cons, listMatrix, ih, GateOp.matrix]
  exact h L.gates

/-- `listMatrix` is multiplicative over list concatenation (reverse execution order). -/
theorem listMatrix_append (gs₁ gs₂ : List (GateOp n)) :
    listMatrix (gs₁ ++ gs₂) = listMatrix gs₂ * listMatrix gs₁ := by
  induction gs₁ with
  | nil => simp [listMatrix]
  | cons g gs ih => simp [listMatrix, ih, mul_assoc]

/-- Two lists of pairwise-disjoint gates that are permutations of each other have the same unitary
matrix. -/
theorem listMatrix_eq_of_perm {gs₁ gs₂ : List (GateOp n)}
    (hdisj : gs₁.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires)
    (hperm : gs₁.Perm gs₂) :
    listMatrix gs₁ = listMatrix gs₂ := by
  induction hperm with
  | nil => rfl
  | cons g _ ih =>
    simp only [listMatrix, ih (List.pairwise_cons.mp hdisj).2]
  | swap g₁ g₂ gs =>
    have h12 : Disjoint g₂.wires g₁.wires :=
      (List.pairwise_cons.mp hdisj).1 g₁ List.mem_cons_self
    simp only [listMatrix, mul_assoc]
    rw [GateOp.matrix_comm_of_disjoint h12.symm]
  | trans hp₁ hp₂ ih₁ ih₂ =>
    have hdisj₂ : ∀ {a b : List (GateOp n)},
        a.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires) → a.Perm b →
        b.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires) := by
      intro a b ha hab
      exact hab.pairwise_iff (fun {_ _} hd ↦ hd.symm) |>.mp ha
    exact (ih₁ hdisj).trans (ih₂ (hdisj₂ hdisj hp₁))

/-- A list of SWAP gates realizes `permUnitary` of its `swapPermList`. -/
theorem listMatrix_eq_permUnitary_of_swap {gs : List (GateOp n)}
    (hswap : ∀ g ∈ gs, g.isSwap = true) :
    listMatrix gs = permUnitary (swapPermList gs) := by
  induction gs with
  | nil => simp [listMatrix, swapPermList]
  | cons g gs ih =>
    simp only [listMatrix, swapPermList, permUnitary_mul]
    rw [ih (fun g' hg' ↦ hswap g' (List.mem_cons_of_mem _ hg')),
      GateOp.matrix_of_isSwap (hswap g List.mem_cons_self)]

/-- Factoring a layer into its non-SWAP gates followed by its SWAP permutation. -/
theorem matrix_eq_permUnitary_mul_nonSwap (L : Layer n) :
    L.matrix = permUnitary L.swapPerm * listMatrix L.nonSwapGates := by
  rw [matrix_eq_listMatrix]
  have hperm : L.gates.Perm (L.nonSwapGates ++ L.swapGates) := by
    have hsplit : ∀ gs : List (GateOp n),
        gs.Perm (gs.filter (fun g ↦ !g.isSwap) ++ gs.filter GateOp.isSwap) := by
      intro gs
      induction gs with
      | nil => exact List.Perm.nil
      | cons g gs ih =>
        cases hg : g.isSwap
        · simp only [List.filter_cons, hg, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
            List.cons_append]
          exact ih.cons g
        · simp only [List.filter_cons, hg, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
          exact (ih.cons g).trans List.perm_middle.symm
    exact hsplit L.gates
  rw [listMatrix_eq_of_perm L.pairwise_disjoint hperm, listMatrix_append]
  have hsw : ∀ g ∈ L.swapGates, g.isSwap = true := fun g hg ↦ (List.mem_filter.mp hg).2
  rw [listMatrix_eq_permUnitary_of_swap hsw]
  have hsp : swapPermList L.swapGates = L.swapPerm := by
    have haux : ∀ gs : List (GateOp n),
        swapPermList (gs.filter GateOp.isSwap) = swapPermList gs := by
      intro gs
      induction gs with
      | nil => rfl
      | cons g gs ih =>
        cases hg : g.isSwap
        · have h1 : g.swapPerm = 1 := by
            cases g <;> simp_all [GateOp.isSwap, GateOp.swapPerm]
          simp [hg, swapPermList, h1, ih]
        · simp [hg, swapPermList, ih]
    exact haux L.gates
  rw [hsp]

/-- Every SWAP layer realizes `permUnitary L.swapPerm`. -/
theorem matrix_of_isSwapLayer {L : Layer n} (h : L.IsSwapLayer) :
    L.matrix = permUnitary L.swapPerm := by
  rw [matrix_eq_listMatrix]
  exact listMatrix_eq_permUnitary_of_swap h

/-- Any `G`-compliant SWAP layer induces a `MatchingStep G` with the same permutation. -/
def toMatchingStep {G : SimpleGraph (Fin n)} (L : Layer n)
    (hswap : L.IsSwapLayer) (hcomp : L.IsCompliant G) : MatchingStep G where
  perm := L.swapPerm
  mul_self := by
    have haux : ∀ (gs : List (GateOp n)),
        gs.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires) →
        (∀ g ∈ gs, g.isSwap = true) →
        swapPermList gs * swapPermList gs = 1 ∧
        ∀ v, swapPermList gs v ≠ v → ∃ g ∈ gs, v ∈ g.wires := by
      intro gs
      induction gs with
      | nil =>
        intro _ _
        exact ⟨mul_one 1, fun _ h ↦ absurd rfl h⟩
      | cons g gs ih =>
        intro hpw hsw
        rcases List.pairwise_cons.mp hpw with ⟨hg_disj, hgs_pw⟩
        obtain ⟨hgs_inv, hgs_sup⟩ := ih hgs_pw (fun g' hg' ↦ hsw g' (List.mem_cons_of_mem _ hg'))
        have hg_inv : g.swapPerm * g.swapPerm = 1 := by
          cases g <;> simp [GateOp.swapPerm]
        have hcomm : swapPermList gs * g.swapPerm = g.swapPerm * swapPermList gs := by
          ext v
          simp only [Equiv.Perm.mul_apply]
          by_cases hv : v ∈ g.wires
          · have hgs_v : swapPermList gs v = v := by
              by_contra hne
              rcases hgs_sup v hne with ⟨g', hg', hvg'⟩
              exact Finset.disjoint_left.mp (hg_disj g' hg') hv hvg'
            have hgv : g.swapPerm v ∈ g.wires := by
              cases g with
              | single _ _ => exact hv
              | two _ _ _ _ => exact hv
              | swap p q _ =>
                simp only [GateOp.wires, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
                rcases hv with rfl | rfl <;> simp [GateOp.swapPerm]
            have hgs_gv : swapPermList gs (g.swapPerm v) = g.swapPerm v := by
              by_contra hne
              rcases hgs_sup _ hne with ⟨g', hg', hvg'⟩
              exact Finset.disjoint_left.mp (hg_disj g' hg') hgv hvg'
            rw [hgs_v, hgs_gv]
          · have hgv : g.swapPerm v = v := GateOp.swapPerm_apply_of_notMem hv
            have hg_gsv : g.swapPerm (swapPermList gs v) = swapPermList gs v := by
              by_cases hfix : swapPermList gs v = v
              · rw [hfix, hgv]
              · apply GateOp.swapPerm_apply_of_notMem
                intro hmem
                have hmv : swapPermList gs (swapPermList gs v) ≠ swapPermList gs v := by
                  have := DFunLike.congr_fun hgs_inv v
                  simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_one, id_eq] at this
                  rw [this]; exact Ne.symm hfix
                rcases hgs_sup _ hmv with ⟨g', hg', hvg'⟩
                exact Finset.disjoint_left.mp (hg_disj g' hg') hmem hvg'
            rw [hgv, hg_gsv]
        refine ⟨?_, ?_⟩
        · calc (swapPermList gs * g.swapPerm) * (swapPermList gs * g.swapPerm)
              = swapPermList gs * (g.swapPerm * swapPermList gs) * g.swapPerm := by group
            _ = swapPermList gs * (swapPermList gs * g.swapPerm) * g.swapPerm := by rw [← hcomm]
            _ = (swapPermList gs * swapPermList gs) * (g.swapPerm * g.swapPerm) := by group
            _ = 1 := by rw [hgs_inv, hg_inv, mul_one]
        · intro v hv
          simp only [swapPermList, Equiv.Perm.mul_apply] at hv
          by_cases hgv : g.swapPerm v = v
          · rw [hgv] at hv
            rcases hgs_sup v hv with ⟨g', hg', hvg'⟩
            exact ⟨g', List.mem_cons_of_mem _ hg', hvg'⟩
          · refine ⟨g, List.mem_cons_self, ?_⟩
            by_contra hnot
            exact hgv (GateOp.swapPerm_apply_of_notMem hnot)
    exact (haux L.gates L.pairwise_disjoint hswap).1
  adj_of_ne := by
    have haux : ∀ (gs : List (GateOp n)),
        gs.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires) →
        (∀ g ∈ gs, g.isSwap = true) →
        (∀ g ∈ gs, g.IsCompliant G) →
        ∀ v, swapPermList gs v ≠ v → G.Adj v (swapPermList gs v) := by
      intro gs
      induction gs with
      | nil => intro _ _ _ _ h; exact absurd rfl h
      | cons g gs ih =>
        intro hpw hsw hcp v hv
        rcases List.pairwise_cons.mp hpw with ⟨hg_disj, hgs_pw⟩
        simp only [swapPermList, Equiv.Perm.mul_apply] at hv ⊢
        by_cases hgv : g.swapPerm v = v
        · rw [hgv] at hv ⊢
          exact ih hgs_pw (fun g' hg' ↦ hsw g' (List.mem_cons_of_mem _ hg'))
            (fun g' hg' ↦ hcp g' (List.mem_cons_of_mem _ hg')) v hv
        · have hv_mem : v ∈ g.wires := by
            by_contra hnot; exact hgv (GateOp.swapPerm_apply_of_notMem hnot)
          have hgv_mem : g.swapPerm v ∈ g.wires := by
            cases g with
            | single _ _ => exact hv_mem
            | two _ _ _ _ => exact hv_mem
            | swap p q _ =>
              simp only [GateOp.wires, Finset.mem_insert, Finset.mem_singleton] at hv_mem ⊢
              rcases hv_mem with rfl | rfl <;> simp [GateOp.swapPerm]
          have hfix_gs : swapPermList gs (g.swapPerm v) = g.swapPerm v := by
            have hsup : ∀ gs' : List (GateOp n),
                (∀ g' ∈ gs', Disjoint g.wires g'.wires) →
                ∀ w ∈ g.wires, swapPermList gs' w = w := by
              intro gs'
              induction gs' with
              | nil => intro _ _ _; rfl
              | cons g' gs'' ih' =>
                intro hd w hw
                simp only [swapPermList, Equiv.Perm.mul_apply]
                have hw' : w ∉ g'.wires :=
                  Finset.disjoint_left.mp (hd g' List.mem_cons_self) hw
                rw [GateOp.swapPerm_apply_of_notMem hw']
                exact ih' (fun x hx ↦ hd x (List.mem_cons_of_mem _ hx)) w hw
            exact hsup gs hg_disj (g.swapPerm v) hgv_mem
          rw [hfix_gs]
          have hgc := hcp g List.mem_cons_self
          cases g with
          | single _ _ => simp [GateOp.swapPerm] at hgv
          | two _ _ _ _ => simp [GateOp.swapPerm] at hgv
          | swap p q _ =>
            simp only [GateOp.IsCompliant] at hgc
            simp only [GateOp.wires, Finset.mem_insert, Finset.mem_singleton] at hv_mem
            rcases hv_mem with rfl | rfl
            · simpa [GateOp.swapPerm] using hgc
            · simpa [GateOp.swapPerm] using hgc.symm
    exact haux L.gates L.pairwise_disjoint hswap hcomp

/-- Convert a `MatchingStep G` into a `G`-compliant SWAP layer realizing the same permutation. -/
def ofMatchingStep {G : SimpleGraph (Fin n)} (m : MatchingStep G) : Layer n where
  gates :=
    ((List.finRange n).filter fun u ↦ decide (u < m.perm u)).pmap
      (fun u hu ↦ GateOp.swap u (m.perm u) (ne_of_lt hu))
      (fun u hu ↦ of_decide_eq_true (List.mem_filter.mp hu).2)
  pairwise_disjoint := by
    have hnodup : ((List.finRange n).filter fun u ↦ decide (u < m.perm u)).Nodup :=
      (List.nodup_finRange n).filter _
    rw [List.pairwise_pmap]
    refine hnodup.imp_of_mem ?_
    intro u v hu hv huv _ _
    have hult : u < m.perm u := of_decide_eq_true (List.mem_filter.mp hu).2
    have hvlt : v < m.perm v := of_decide_eq_true (List.mem_filter.mp hv).2
    rw [Finset.disjoint_left]
    intro x hxu hxv
    simp only [GateOp.wires, Finset.mem_insert, Finset.mem_singleton] at hxu hxv
    rcases hxu with hx1 | hx1 <;> rcases hxv with hx2 | hx2
    · exact huv (hx1.symm.trans hx2)
    · have h1 : u = m.perm v := hx1.symm.trans hx2
      have h2 : v = m.perm u := by rw [h1, m.perm_perm]
      omega
    · have h1 : v = m.perm u := hx2.symm.trans hx1
      have h2 : u = m.perm v := by rw [h1, m.perm_perm]
      omega
    · exact huv (m.perm.injective (hx1.symm.trans hx2))

/-- `ofMatchingStep m` is a SWAP layer. -/
theorem ofMatchingStep_isSwapLayer {G : SimpleGraph (Fin n)} (m : MatchingStep G) :
    (ofMatchingStep m).IsSwapLayer := by
  intro g hg
  simp only [ofMatchingStep, List.mem_pmap] at hg
  rcases hg with ⟨_, _, rfl⟩
  rfl

/-- `ofMatchingStep m` is `G`-compliant. -/
theorem ofMatchingStep_isCompliant {G : SimpleGraph (Fin n)} (m : MatchingStep G) :
    (ofMatchingStep m).IsCompliant G := by
  intro g hg
  simp only [ofMatchingStep, List.mem_pmap] at hg
  rcases hg with ⟨u, hu, rfl⟩
  have hlt : u < m.perm u := of_decide_eq_true (List.mem_filter.mp hu).2
  exact m.adj_of_ne u (ne_of_gt hlt)

/-- `ofMatchingStep m` realizes the exact permutation `m.perm`. -/
theorem ofMatchingStep_swapPerm {G : SimpleGraph (Fin n)} (m : MatchingStep G) :
    (ofMatchingStep m).swapPerm = m.perm := by
  have haux : ∀ (l : List (Fin n)) (hlt : ∀ u ∈ l, u < m.perm u), l.Nodup →
      ∀ v : Fin n,
        swapPermList (l.pmap (fun u hu ↦ GateOp.swap u (m.perm u) (ne_of_lt hu)) hlt) v =
          if v ∈ l ∨ m.perm v ∈ l then m.perm v else v := by
    intro l
    induction l with
    | nil => intro _ _ v; simp [swapPermList]
    | cons u us ih =>
      intro hlt hnd v
      rcases List.nodup_cons.mp hnd with ⟨hu_not, hus_nd⟩
      have hu_lt : u < m.perm u := hlt u List.mem_cons_self
      have hus_lt : ∀ w ∈ us, w < m.perm w := fun w hw ↦ hlt w (List.mem_cons_of_mem _ hw)
      simp only [List.pmap, swapPermList, Equiv.Perm.mul_apply, GateOp.swapPerm]
      rw [ih hus_lt hus_nd]
      by_cases hvu : v = u
      · subst hvu
        rw [Equiv.swap_apply_left]
        have h1 : m.perm v ∉ us := fun hm ↦ by
          have := hus_lt (m.perm v) hm
          rw [m.perm_perm] at this
          exact absurd (lt_trans hu_lt this) (lt_irrefl _)
        simp [h1, hu_not, m.perm_perm]
      · by_cases hvmu : v = m.perm u
        · subst hvmu
          rw [Equiv.swap_apply_right]
          have h1 : m.perm u ∉ us := fun hm ↦ by
            have := hus_lt (m.perm u) hm
            rw [m.perm_perm] at this
            exact absurd (lt_trans hu_lt this) (lt_irrefl _)
          simp [h1, hu_not, m.perm_perm]
        · rw [Equiv.swap_apply_of_ne_of_ne hvu hvmu]
          have hne_mp : m.perm v ≠ u := fun h ↦ hvmu (by rw [← h, m.perm_perm])
          simp [hvu, hne_mp]
  apply Equiv.ext
  intro v
  have hlt : ∀ u ∈ (List.finRange n).filter (fun u ↦ decide (u < m.perm u)), u < m.perm u :=
    fun u hu ↦ of_decide_eq_true (List.mem_filter.mp hu).2
  have hnd : ((List.finRange n).filter fun u ↦ decide (u < m.perm u)).Nodup :=
    (List.nodup_finRange n).filter _
  unfold swapPerm ofMatchingStep
  dsimp only
  rw [haux _ hlt hnd v]
  by_cases hfix : m.perm v = v
  · rw [ite_eq_right]
    · exact hfix.symm
    · simp [hfix]
  · rw [ite_eq_left]
    rcases lt_or_gt_of_ne hfix with hgt | hlt'
    · right
      exact List.mem_filter.mpr
        ⟨List.mem_finRange _, decide_eq_true (by rw [m.perm_perm]; exact hgt)⟩
    · left
      exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hlt'⟩

/-- The unitary matrix of `ofMatchingStep m` equals `permUnitary m.perm`. -/
theorem ofMatchingStep_matrix {G : SimpleGraph (Fin n)} (m : MatchingStep G) :
    (ofMatchingStep m).matrix = permUnitary m.perm := by
  rw [matrix_of_isSwapLayer (ofMatchingStep_isSwapLayer m), ofMatchingStep_swapPerm]

end Layer

/-- A layered `n`-qubit quantum circuit: a list of parallel layers executed from head to tail. -/
abbrev LayeredCircuit (n : ℕ) := List (Layer n)

namespace LayeredCircuit

variable {n : ℕ}

/-- The depth `d(C)` of a layered circuit is its number of layers. -/
def depth (C : LayeredCircuit n) : ℕ :=
  C.length

/-- The empty circuit has depth `0`. -/
@[simp]
theorem depth_nil : depth ([] : LayeredCircuit n) = 0 := by rfl

/-- Prepending a layer increases depth by `1`. -/
@[simp]
theorem depth_cons (L : Layer n) (C : LayeredCircuit n) : depth (L :: C) = depth C + 1 := by rfl

/-- Concatenating two circuits adds their depths. -/
@[simp]
theorem depth_append (C₁ C₂ : LayeredCircuit n) : depth (C₁ ++ C₂) = depth C₁ + depth C₂ :=
  List.length_append

/-- Flatten a layered circuit into a `Cslib.Quantum.Circuit n`. -/
noncomputable def toCslibCircuit (C : LayeredCircuit n) : Cslib.Quantum.Circuit n :=
  C.flatMap Layer.toCslibCircuit

/-- The overall unitary matrix of a layered circuit. -/
noncomputable def matrix (C : LayeredCircuit n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  C.toCslibCircuit.matrix

/-- The action of a layered circuit on `n`-qubit quantum states `Cslib.Quantum.Qubits n`. -/
noncomputable def eval (C : LayeredCircuit n) :
    Cslib.Quantum.Qubits n ≃ₗᵢ[ℂ] Cslib.Quantum.Qubits n :=
  C.toCslibCircuit.eval

/-- `eval C` is the linear isometry induced by `matrix C`. -/
theorem eval_eq_unitaryEquiv (C : LayeredCircuit n) :
    eval C = Cslib.Quantum.unitaryEquiv (matrix C) := by rfl

/-- The empty circuit realizes the identity unitary. -/
@[simp]
theorem matrix_nil : matrix ([] : LayeredCircuit n) = 1 := by
  simp [matrix, toCslibCircuit]

/-- Prepending a layer multiplies unitaries in execution order (first layer acts first). -/
@[simp]
theorem matrix_cons (L : Layer n) (C : LayeredCircuit n) :
    matrix (L :: C) = matrix C * L.matrix := by
  change Cslib.Quantum.Circuit.matrix (L.toCslibCircuit ++ C.toCslibCircuit) =
    matrix C * L.matrix
  simp [matrix, Cslib.Quantum.Circuit.matrix_append, Layer.matrix]

/-- Concatenating two layered circuits multiplies their unitaries. -/
@[simp]
theorem matrix_append (C₁ C₂ : LayeredCircuit n) :
    matrix (C₁ ++ C₂) = matrix C₂ * matrix C₁ := by
  simp [matrix, toCslibCircuit]

/-- A layered circuit is `G`-compliant if every layer is `G`-compliant. -/
def IsCompliant (G : SimpleGraph (Fin n)) (C : LayeredCircuit n) : Prop :=
  ∀ L ∈ C, L.IsCompliant G

/-- The empty circuit is `G`-compliant. -/
@[simp]
theorem isCompliant_nil (G : SimpleGraph (Fin n)) : IsCompliant G ([] : LayeredCircuit n) :=
  fun _ h ↦ nomatch h

/-- `L :: C` is `G`-compliant iff `L` and `C` are both `G`-compliant. -/
theorem isCompliant_cons {G : SimpleGraph (Fin n)} {L : Layer n} {C : LayeredCircuit n} :
    IsCompliant G (L :: C) ↔ L.IsCompliant G ∧ IsCompliant G C := by
  simp [IsCompliant]

/-- `C₁ ++ C₂` is `G`-compliant iff `C₁` and `C₂` are both `G`-compliant. -/
theorem isCompliant_append {G : SimpleGraph (Fin n)} {C₁ C₂ : LayeredCircuit n} :
    IsCompliant G (C₁ ++ C₂) ↔ IsCompliant G C₁ ∧ IsCompliant G C₂ := by
  simp [IsCompliant, or_imp, forall_and]

/-- Construct circuit compliance from per-layer compliance. -/
theorem isCompliant_of_forall {G : SimpleGraph (Fin n)} {C : LayeredCircuit n}
    (h : ∀ L ∈ C, L.IsCompliant G) : IsCompliant G C :=
  h

/-- A layered circuit is a SWAP circuit if every layer consists solely of SWAP gates. -/
def IsSwapCircuit (C : LayeredCircuit n) : Prop :=
  ∀ L ∈ C, L.IsSwapLayer

/-- The empty circuit is a SWAP circuit. -/
@[simp]
theorem isSwapCircuit_nil : IsSwapCircuit ([] : LayeredCircuit n) :=
  fun _ h ↦ nomatch h

/-- `L :: C` is a SWAP circuit iff `L` is a SWAP layer and `C` is a SWAP circuit. -/
theorem isSwapCircuit_cons {L : Layer n} {C : LayeredCircuit n} :
    IsSwapCircuit (L :: C) ↔ L.IsSwapLayer ∧ IsSwapCircuit C := by
  simp [IsSwapCircuit]

/-- `C₁ ++ C₂` is a SWAP circuit iff `C₁` and `C₂` are both SWAP circuits. -/
theorem isSwapCircuit_append {C₁ C₂ : LayeredCircuit n} :
    IsSwapCircuit (C₁ ++ C₂) ↔ IsSwapCircuit C₁ ∧ IsSwapCircuit C₂ := by
  simp [IsSwapCircuit, or_imp, forall_and]

/-- The total qubit permutation induced by all SWAP gates in a circuit `C`. -/
def swapPerm : LayeredCircuit n → Equiv.Perm (Fin n)
  | [] => 1
  | L :: C => swapPerm C * L.swapPerm

/-- The empty circuit induces the identity SWAP permutation. -/
@[simp]
theorem swapPerm_nil : swapPerm ([] : LayeredCircuit n) = 1 := by rfl

/-- Prepending a layer composes SWAP permutations in execution order. -/
@[simp]
theorem swapPerm_cons (L : Layer n) (C : LayeredCircuit n) :
    swapPerm (L :: C) = swapPerm C * L.swapPerm := by rfl

/-- Concatenating two circuits composes their SWAP permutations. -/
@[simp]
theorem swapPerm_append (C₁ C₂ : LayeredCircuit n) :
    swapPerm (C₁ ++ C₂) = swapPerm C₂ * swapPerm C₁ := by
  induction C₁ with
  | nil => simp
  | cons L C ih => simp [ih, mul_assoc]

/-- Every SWAP circuit realizes `permUnitary C.swapPerm`. -/
theorem matrix_of_isSwapCircuit {C : LayeredCircuit n} (h : IsSwapCircuit C) :
    matrix C = permUnitary (swapPerm C) := by
  induction C with
  | nil => simp
  | cons L C ih =>
    rw [matrix_cons, swapPerm_cons, permUnitary_mul,
      ih (fun L' hL' ↦ h L' (List.mem_cons_of_mem _ hL')),
      Layer.matrix_of_isSwapLayer (h L List.mem_cons_self)]

/-- Convert a routing protocol `p` on `G` into a `G`-compliant SWAP circuit of the same depth. -/
def ofRoutingProtocol {G : SimpleGraph (Fin n)} (p : RoutingProtocol G) : LayeredCircuit n :=
  p.map Layer.ofMatchingStep

/-- `ofRoutingProtocol p` has depth `p.length`. -/
@[simp]
theorem depth_ofRoutingProtocol {G : SimpleGraph (Fin n)} (p : RoutingProtocol G) :
    depth (ofRoutingProtocol p) = p.length :=
  List.length_map _

/-- `ofRoutingProtocol p` is `G`-compliant. -/
theorem isCompliant_ofRoutingProtocol {G : SimpleGraph (Fin n)} (p : RoutingProtocol G) :
    IsCompliant G (ofRoutingProtocol p) := by
  intro L hL
  rcases List.mem_map.mp hL with ⟨m, _, rfl⟩
  exact Layer.ofMatchingStep_isCompliant m

/-- `ofRoutingProtocol p` is a SWAP circuit. -/
theorem isSwapCircuit_ofRoutingProtocol {G : SimpleGraph (Fin n)} (p : RoutingProtocol G) :
    IsSwapCircuit (ofRoutingProtocol p) := by
  intro L hL
  rcases List.mem_map.mp hL with ⟨m, _, rfl⟩
  exact Layer.ofMatchingStep_isSwapLayer m

/-- `ofRoutingProtocol p` induces the exact permutation `RoutingProtocol.perm p`. -/
@[simp]
theorem swapPerm_ofRoutingProtocol {G : SimpleGraph (Fin n)} (p : RoutingProtocol G) :
    swapPerm (ofRoutingProtocol p) = RoutingProtocol.perm p := by
  induction p with
  | nil => simp [ofRoutingProtocol]
  | cons m ms ih =>
    change swapPerm (Layer.ofMatchingStep m :: ofRoutingProtocol ms) =
      RoutingProtocol.perm (m :: ms)
    rw [swapPerm_cons, ih, Layer.ofMatchingStep_swapPerm, RoutingProtocol.perm_cons]

/-- `ofRoutingProtocol p` realizes `permUnitary (RoutingProtocol.perm p)`. -/
theorem matrix_ofRoutingProtocol {G : SimpleGraph (Fin n)} (p : RoutingProtocol G) :
    matrix (ofRoutingProtocol p) = permUnitary (RoutingProtocol.perm p) := by
  rw [matrix_of_isSwapCircuit (isSwapCircuit_ofRoutingProtocol p), swapPerm_ofRoutingProtocol]

/-- Convert a `G`-compliant SWAP circuit into a routing protocol on `G` of the same length. -/
def toRoutingProtocol {G : SimpleGraph (Fin n)} :
    (C : LayeredCircuit n) → IsSwapCircuit C → IsCompliant G C → RoutingProtocol G
  | [], _, _ => []
  | L :: C, hsw, hcp =>
    L.toMatchingStep (hsw L List.mem_cons_self) (hcp L List.mem_cons_self) ::
      toRoutingProtocol C
        (fun L' hL' ↦ hsw L' (List.mem_cons_of_mem _ hL'))
        (fun L' hL' ↦ hcp L' (List.mem_cons_of_mem _ hL'))

/-- `toRoutingProtocol` preserves depth/length. -/
theorem length_toRoutingProtocol {G : SimpleGraph (Fin n)} (C : LayeredCircuit n)
    (hsw : IsSwapCircuit C) (hcp : IsCompliant G C) :
    (toRoutingProtocol C hsw hcp).length = depth C := by
  induction C with
  | nil => rfl
  | cons L C ih =>
    simp only [toRoutingProtocol, depth, List.length_cons]
    congr 1
    exact ih _ _

/-- `toRoutingProtocol` preserves the realized permutation. -/
theorem perm_toRoutingProtocol {G : SimpleGraph (Fin n)} (C : LayeredCircuit n)
    (hsw : IsSwapCircuit C) (hcp : IsCompliant G C) :
    RoutingProtocol.perm (toRoutingProtocol C hsw hcp) = swapPerm C := by
  induction C with
  | nil => simp [toRoutingProtocol]
  | cons L C ih =>
    simp only [toRoutingProtocol, RoutingProtocol.perm_cons, swapPerm_cons]
    exact congrArg (· * L.swapPerm) (ih _ _)

/-- **Equation (20)** (`eq:circuit-routing-correspondence`): a `G`-compliant SWAP circuit of depth
`d` realizing `permUnitary π` exists if and only if a `d`-round routing protocol on `G` realizing
`π` exists. -/
theorem exists_compliant_swapCircuit_iff_exists_routingProtocol {G : SimpleGraph (Fin n)}
    (π : Equiv.Perm (Fin n)) (d : ℕ) :
    (∃ C : LayeredCircuit n,
        depth C = d ∧ IsCompliant G C ∧ IsSwapCircuit C ∧ matrix C = permUnitary π) ↔
      (∃ p : RoutingProtocol G, p.length = d ∧ RoutingProtocol.perm p = π) := by
  constructor
  · rintro ⟨C, hd, hcp, hsw, hmat⟩
    refine ⟨toRoutingProtocol C hsw hcp, by rw [length_toRoutingProtocol, hd], ?_⟩
    rw [perm_toRoutingProtocol]
    rw [matrix_of_isSwapCircuit hsw] at hmat
    exact permUnitary_injective hmat
  · rintro ⟨p, hl, hp⟩
    refine ⟨ofRoutingProtocol p, by rw [depth_ofRoutingProtocol, hl],
      isCompliant_ofRoutingProtocol p, isSwapCircuit_ofRoutingProtocol p, ?_⟩
    rw [matrix_ofRoutingProtocol, hp]

/-- Build a depth-1 unconstrained SWAP layer from any involution `σ` on `Fin n`. -/
def ofInvolution (σ : Equiv.Perm (Fin n)) (hσ : IsInvolution σ) : Layer n :=
  let m : MatchingStep (⊤ : SimpleGraph (Fin n)) :=
    { perm := σ
      mul_self := isInvolution_iff_mul_self.mp hσ
      adj_of_ne := fun _ h ↦ h.symm }
  Layer.ofMatchingStep m

/-- `ofInvolution` is a SWAP layer. -/
theorem ofInvolution_isSwapLayer (σ : Equiv.Perm (Fin n)) (hσ : IsInvolution σ) :
    (ofInvolution σ hσ).IsSwapLayer :=
  Layer.ofMatchingStep_isSwapLayer _

/-- `ofInvolution` realizes the involution `σ`. -/
theorem ofInvolution_swapPerm (σ : Equiv.Perm (Fin n)) (hσ : IsInvolution σ) :
    (ofInvolution σ hσ).swapPerm = σ :=
  Layer.ofMatchingStep_swapPerm _

/-- Every pair `u < σ u` of an involution `σ` appears as a SWAP gate in `ofInvolution σ hσ`. -/
theorem ofInvolution_mem_gates_of_lt {σ : Equiv.Perm (Fin n)} (hσ : IsInvolution σ)
    {u : Fin n} (hlt : u < σ u) :
    GateOp.swap u (σ u) (ne_of_lt hlt) ∈ (ofInvolution σ hσ).gates := by
  simp only [ofInvolution, Layer.ofMatchingStep, List.mem_pmap, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨u, hlt, rfl⟩

end LayeredCircuit

end Papers.arxiv_2402_02403

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cunningham, Jérémie Roland,
   "Eigenpath traversal by Poisson-distributed phase randomisation", arXiv:2406.03972,
   https://arxiv.org/abs/2406.03972, DOI: https://doi.org/10.4230/LIPIcs.TQC.2024.7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03972.QSP
public import Papers.arxiv_2406_03972.JacobiAnger
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Optimal Block-Encoding Hamiltonian Simulation (Proposition 11)

This module proves **Proposition 11** (`\label{optimalHamiltonianSimulation}`, `main.tex:489-493`)
unconditionally under standard Lean axioms by combining:

1. **Genuine `(m + 2)`-ancilla query-count circuit model** (`UsesBlockEncodingQueries`): counts
   exact calls to (possibly ancilla-controlled) `U_H` and `U_Hᴴ` interleaved with arbitrary
   system-independent ancilla-only unitaries `I_ι ⊗ A`.
2. **Real QSP + Even/Odd LCU synthesis** (`R` queries on `m + 2` ancillas): realizes a
   block-encoding `W` of `(1 / 2) e^{-i t H}` to precision `η ≤ δ / (4 (e - 1))` by sharing the
   first `R - 1` uncontrolled `U_H`/`U_Hᴴ` steps across both parity branches and using a single
   ancilla-controlled `U_H`/`U_Hᴴ` step for the `R`-th call.
3. **One-step Oblivious Amplitude Amplification (OAA)** (`3 * R` queries on the same `m + 2`
   ancillas): `V = -(W (2Π - I) Wᴴ (2Π - I) W)` realizes `3 A - 4 A Aᴴ A`, achieving
   `‖e^{-i t H} - ⟨0^{m+2}| V |0^{m+2}⟩‖ ≤ 2 η + 6 η² + 4 η³ ≤ δ` for every `0 < δ ≤ 2`
   (and `0` queries via `V = 1` for `δ > 2`).

## Main definitions

* `Papers.arxiv_2406_03972.liftControlledBlockEncoding`: Ancilla-controlled call to `U_H` on
  `ι × (Fin (m + 2) → Bool)`.
* `Papers.arxiv_2406_03972.UsesBlockEncodingQueries`: Exact query-complexity circuit model.

## Main results

* `Papers.arxiv_2406_03972.proposition_optimalHamiltonianSimulation` (Proposition 11,
  `main.tex:489-493`)
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
open Polynomial

namespace Papers.arxiv_2406_03972

section CircuitModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extract the base `m` ancilla bits from `Fin (m + 2) → Bool`. -/
@[expose] public def aBase (m : ℕ) (a : Fin (m + 2) → Bool) : Fin m → Bool :=
  fun j => a ⟨j.val, by omega⟩

/-- First extra ancilla bit `b₁` (Real QSP conjugate-averaging register). -/
@[expose] public def aB1 (m : ℕ) (a : Fin (m + 2) → Bool) : Bool :=
  a ⟨m, by omega⟩

/-- Second extra ancilla bit `b₂` (Even/Odd LCU register). -/
@[expose] public def aB2 (m : ℕ) (a : Fin (m + 2) → Bool) : Bool :=
  a ⟨m + 1, by omega⟩

/-- Pack `(a₀, b₁, b₂)` back into `Fin (m + 2) → Bool`. -/
@[expose] public def aPack (m : ℕ) (a₀ : Fin m → Bool) (b₁ b₂ : Bool) : Fin (m + 2) → Bool :=
  fun j =>
    if h : j.val < m then a₀ ⟨j.val, h⟩
    else if j.val = m then b₁
    else b₂

private lemma aBase_aPack (m : ℕ) (a₀ : Fin m → Bool) (b₁ b₂ : Bool) :
    aBase m (aPack m a₀ b₁ b₂) = a₀ := by
  funext j; simp [aBase, aPack, j.isLt]

private lemma aB1_aPack (m : ℕ) (a₀ : Fin m → Bool) (b₁ b₂ : Bool) :
    aB1 m (aPack m a₀ b₁ b₂) = b₁ := by
  simp [aB1, aPack]

private lemma aB2_aPack (m : ℕ) (a₀ : Fin m → Bool) (b₁ b₂ : Bool) :
    aB2 m (aPack m a₀ b₁ b₂) = b₂ := by
  simp [aB2, aPack]

private lemma aPack_decompose (m : ℕ) (a : Fin (m + 2) → Bool) :
    aPack m (aBase m a) (aB1 m a) (aB2 m a) = a := by
  funext ⟨k, hk⟩
  dsimp only [aPack, aBase, aB1, aB2]
  split_ifs with h1 h2
  · rfl
  · subst h2; rfl
  · have : k = m + 1 := by omega
    subst this; rfl

private lemma aPack_zero (m : ℕ) :
    aPack m (fun _ => false) false false = (fun _ => false) := by
  funext j; simp [aPack]

/-- Equivalence `(Fin (m + 2) → Bool) ≃ (Fin m → Bool) × Bool × Bool`. -/
private def ancillaEquiv (m : ℕ) : (Fin (m + 2) → Bool) ≃ (Fin m → Bool) × Bool × Bool where
  toFun a := (aBase m a, aB1 m a, aB2 m a)
  invFun t := aPack m t.1 t.2.1 t.2.2
  left_inv := aPack_decompose m
  right_inv := fun ⟨a₀, b₁, b₂⟩ => by
    simp [aBase_aPack, aB1_aPack, aB2_aPack]

/-- Block-diagonal operator on `ι × (Fin (m + 2) → Bool)` applying `B b₁ b₂` on `ι × (Fin m → Bool)`
conditioned on the two extra ancilla qubits `(b₁, b₂)`. -/
@[expose] public def blockDiag2Qubit (m : ℕ)
    (B : Bool → Bool → Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ) :
    Matrix (ι × (Fin (m + 2) → Bool)) (ι × (Fin (m + 2) → Bool)) ℂ :=
  Matrix.of fun p q =>
    if aB1 m p.2 = aB1 m q.2 ∧ aB2 m p.2 = aB2 m q.2 then
      B (aB1 m p.2) (aB2 m p.2) (p.1, aBase m p.2) (q.1, aBase m q.2)
    else 0

omit [DecidableEq ι] in
private lemma blockDiag2Qubit_mul (m : ℕ)
    (B₁ B₂ : Bool → Bool → Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ) :
    blockDiag2Qubit m B₁ * blockDiag2Qubit m B₂ =
      blockDiag2Qubit m (fun b₁ b₂ => B₁ b₁ b₂ * B₂ b₁ b₂) := by
  ext ⟨i, a⟩ ⟨j, c⟩
  simp only [Matrix.mul_apply, blockDiag2Qubit, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hac : aB1 m a = aB1 m c ∧ aB2 m a = aB2 m c
  · simp only [eq_true hac, ite_true]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Equiv.sum_comp (ancillaEquiv m).symm]
    simp only [ancillaEquiv, Equiv.coe_fn_symm_mk, aBase_aPack, aB1_aPack, aB2_aPack,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₀ _ => ?_
    rw [Finset.sum_eq_single (aB1 m a)]
    · rw [Finset.sum_eq_single (aB2 m a)]
      · simp [hac.1, hac.2]
      · intro b₂ _ hb₂
        have h : aB2 m a ≠ b₂ := hb₂.symm
        simp only [h, and_false, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b₁ _ hb₁
      refine Finset.sum_eq_zero fun b₂ _ => ?_
      have h : aB1 m a ≠ b₁ := hb₁.symm
      simp only [h, false_and, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hac, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : aB1 m a = aB1 m r ∧ aB2 m a = aB2 m r
    · have h2 : ¬ (aB1 m r = aB1 m c ∧ aB2 m r = aB2 m c) := fun h =>
        hac ⟨h1.1.trans h.1, h1.2.trans h.2⟩
      simp [h1, h2]
    · simp [h1]

omit [Fintype ι] [DecidableEq ι] in
private lemma blockDiag2Qubit_conjTranspose (m : ℕ)
    (B : Bool → Bool → Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ) :
    (blockDiag2Qubit m B)ᴴ = blockDiag2Qubit m (fun b₁ b₂ => (B b₁ b₂)ᴴ) := by
  ext ⟨i, a⟩ ⟨j, c⟩
  simp only [Matrix.conjTranspose_apply, blockDiag2Qubit, Matrix.of_apply]
  by_cases hac : aB1 m a = aB1 m c ∧ aB2 m a = aB2 m c
  · rw [hac.1, hac.2]
    simp only [and_self, ↓reduceIte]
  · have hca : ¬ (aB1 m c = aB1 m a ∧ aB2 m c = aB2 m a) := fun h => hac ⟨h.1.symm, h.2.symm⟩
    simp only [hac, hca, ↓reduceIte, star_zero]

omit [Fintype ι] in
private lemma blockDiag2Qubit_one (m : ℕ) :
    blockDiag2Qubit (ι := ι) m (fun _ _ => 1) = 1 := by
  ext ⟨i, a⟩ ⟨j, c⟩
  simp only [blockDiag2Qubit, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hac : aB1 m a = aB1 m c ∧ aB2 m a = aB2 m c
  · simp only [hac, and_self, ↓reduceIte]
    have hiff : (i = j ∧ aBase m a = aBase m c) ↔ (i = j ∧ a = c) := by
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by rw [h]⟩
      rw [← aPack_decompose m a, ← aPack_decompose m c, h, hac.1, hac.2]
    by_cases h : i = j ∧ a = c
    · simp only [h, and_self, ↓reduceIte]
    · simp only [h, mt hiff.mp h, ↓reduceIte]
  · simp only [hac, ↓reduceIte]
    have hne : ¬ (i = j ∧ a = c) := fun h => hac ⟨by rw [h.2], by rw [h.2]⟩
    simp [hne]

/-- Single (possibly ancilla-controlled) call to `U` on `ι × (Fin (m + 2) → Bool)`. -/
@[expose] public def liftControlledBlockEncoding (m : ℕ)
    (U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ)
    (ctrl : Bool → Bool → Bool) :
    Matrix (ι × (Fin (m + 2) → Bool)) (ι × (Fin (m + 2) → Bool)) ℂ :=
  blockDiag2Qubit m fun b₁ b₂ => if ctrl b₁ b₂ then U else 1

omit [Fintype ι] in
private lemma liftControlledBlockEncoding_conjTranspose (m : ℕ)
    (U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ)
    (ctrl : Bool → Bool → Bool) :
    (liftControlledBlockEncoding m U ctrl)ᴴ = liftControlledBlockEncoding m Uᴴ ctrl := by
  unfold liftControlledBlockEncoding
  rw [blockDiag2Qubit_conjTranspose]
  congr 1; funext b₁ b₂; split_ifs <;> simp

private lemma liftControlledBlockEncoding_mem_unitaryGroup {m : ℕ}
    {U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι × (Fin m → Bool)) ℂ) (ctrl : Bool → Bool → Bool) :
    liftControlledBlockEncoding m U ctrl ∈ Matrix.unitaryGroup (ι × (Fin (m + 2) → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    liftControlledBlockEncoding_conjTranspose]
  unfold liftControlledBlockEncoding
  rw [blockDiag2Qubit_mul]
  have h1 : (fun b₁ b₂ => (if ctrl b₁ b₂ then U else 1) * (if ctrl b₁ b₂ then Uᴴ else 1)) =
      fun _ _ => 1 := by
    funext b₁ b₂
    split_ifs
    · exact Matrix.mem_unitaryGroup_iff.mp hU
    · exact Matrix.mul_one 1
  rw [h1, blockDiag2Qubit_one]

/-- Exact quantum-circuit query model (`main.tex:489-493`):
`UsesBlockEncodingQueries m U q W` means `W` on `ι × (Fin (m + 2) → Bool)` is constructed from
system-independent ancilla-only unitaries `I_ι ⊗ A_j` and exactly `q` calls to (possibly
ancilla-controlled) `U` or `Uᴴ`. -/
public inductive UsesBlockEncodingQueries (m : ℕ)
    (U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ) :
    ℕ → Matrix (ι × (Fin (m + 2) → Bool)) (ι × (Fin (m + 2) → Bool)) ℂ → Prop
  | ancillaOnly (A : Matrix (Fin (m + 2) → Bool) (Fin (m + 2) → Bool) ℂ)
      (hA : A ∈ Matrix.unitaryGroup (Fin (m + 2) → Bool) ℂ) :
      UsesBlockEncodingQueries m U 0 ((1 : Matrix ι ι ℂ) ⊗ₖ A)
  | callU {q : ℕ} {W : Matrix (ι × (Fin (m + 2) → Bool)) (ι × (Fin (m + 2) → Bool)) ℂ}
      (ctrl : Bool → Bool → Bool) :
      UsesBlockEncodingQueries m U q W →
      UsesBlockEncodingQueries m U (q + 1) (W * liftControlledBlockEncoding m U ctrl)
  | callUAdj {q : ℕ} {W : Matrix (ι × (Fin (m + 2) → Bool)) (ι × (Fin (m + 2) → Bool)) ℂ}
      (ctrl : Bool → Bool → Bool) :
      UsesBlockEncodingQueries m U q W →
      UsesBlockEncodingQueries m U (q + 1) (W * liftControlledBlockEncoding m Uᴴ ctrl)
  | mulAncilla {q : ℕ} {W : Matrix (ι × (Fin (m + 2) → Bool)) (ι × (Fin (m + 2) → Bool)) ℂ}
      (A : Matrix (Fin (m + 2) → Bool) (Fin (m + 2) → Bool) ℂ)
      (hA : A ∈ Matrix.unitaryGroup (Fin (m + 2) → Bool) ℂ) :
      UsesBlockEncodingQueries m U q W →
      UsesBlockEncodingQueries m U q (W * ((1 : Matrix ι ι ℂ) ⊗ₖ A))

private lemma one_kronecker_mem_unitaryGroup {m : ℕ}
    {A : Matrix (Fin (m + 2) → Bool) (Fin (m + 2) → Bool) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin (m + 2) → Bool) ℂ) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ A) ∈ Matrix.unitaryGroup (ι × (Fin (m + 2) → Bool)) ℂ := by
  have hAA : A * Aᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hA
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hAA,
    Matrix.one_kronecker_one]

/-- Every circuit built by `UsesBlockEncodingQueries` from a unitary `U` is itself unitary. -/
public theorem UsesBlockEncodingQueries.mem_unitaryGroup {m q : ℕ}
    {U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι × (Fin m → Bool)) ℂ)
    {W : Matrix (ι × (Fin (m + 2) → Bool)) (ι × (Fin (m + 2) → Bool)) ℂ}
    (hW : UsesBlockEncodingQueries m U q W) :
    W ∈ Matrix.unitaryGroup (ι × (Fin (m + 2) → Bool)) ℂ := by
  induction hW with
  | ancillaOnly A hA => exact one_kronecker_mem_unitaryGroup hA
  | callU ctrl _ ih =>
    exact Submonoid.mul_mem _ ih (liftControlledBlockEncoding_mem_unitaryGroup hU ctrl)
  | callUAdj ctrl _ ih =>
    have hU' : Uᴴ ∈ Matrix.unitaryGroup _ ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hU
    exact Submonoid.mul_mem _ ih (liftControlledBlockEncoding_mem_unitaryGroup hU' ctrl)
  | mulAncilla A hA _ ih =>
    exact Submonoid.mul_mem _ ih (one_kronecker_mem_unitaryGroup hA)

private lemma UsesBlockEncodingQueries.mul {m q₁ q₂ : ℕ}
    {U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ}
    {W₁ W₂ : Matrix (ι × (Fin (m + 2) → Bool)) (ι × (Fin (m + 2) → Bool)) ℂ}
    (h₁ : UsesBlockEncodingQueries m U q₁ W₁) (h₂ : UsesBlockEncodingQueries m U q₂ W₂) :
    UsesBlockEncodingQueries m U (q₁ + q₂) (W₁ * W₂) := by
  induction h₂ with
  | ancillaOnly A hA =>
    simpa using UsesBlockEncodingQueries.mulAncilla A hA h₁
  | callU ctrl _ ih =>
    rw [← Nat.add_assoc, ← Matrix.mul_assoc]
    exact UsesBlockEncodingQueries.callU ctrl ih
  | callUAdj ctrl _ ih =>
    rw [← Nat.add_assoc, ← Matrix.mul_assoc]
    exact UsesBlockEncodingQueries.callUAdj ctrl ih
  | mulAncilla A hA _ ih =>
    rw [← Matrix.mul_assoc]
    exact UsesBlockEncodingQueries.mulAncilla A hA ih

private lemma UsesBlockEncodingQueries.conjTranspose {m q : ℕ}
    {U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ}
    {W : Matrix (ι × (Fin (m + 2) → Bool)) (ι × (Fin (m + 2) → Bool)) ℂ}
    (hW : UsesBlockEncodingQueries m U q W) :
    UsesBlockEncodingQueries m U q Wᴴ := by
  have h1 : UsesBlockEncodingQueries m U 0 (1 : Matrix (ι × (Fin (m + 2) → Bool)) _ ℂ) := by
    rw [← Matrix.one_kronecker_one]
    exact UsesBlockEncodingQueries.ancillaOnly 1 (Submonoid.one_mem _)
  induction hW with
  | ancillaOnly A hA =>
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    have hA' : Aᴴ ∈ Matrix.unitaryGroup _ ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hA
    exact UsesBlockEncodingQueries.ancillaOnly Aᴴ hA'
  | callU ctrl _ ih =>
    rw [Matrix.conjTranspose_mul, liftControlledBlockEncoding_conjTranspose]
    have hc : UsesBlockEncodingQueries m U 1 (liftControlledBlockEncoding m Uᴴ ctrl) := by
      simpa [Matrix.one_mul] using UsesBlockEncodingQueries.callUAdj ctrl h1
    simpa [Nat.add_comm] using hc.mul ih
  | callUAdj ctrl _ ih =>
    rw [Matrix.conjTranspose_mul, liftControlledBlockEncoding_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    have hc : UsesBlockEncodingQueries m U 1 (liftControlledBlockEncoding m U ctrl) := by
      simpa [Matrix.one_mul] using UsesBlockEncodingQueries.callU ctrl h1
    simpa [Nat.add_comm] using hc.mul ih
  | mulAncilla A hA _ ih =>
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    have hA' : Aᴴ ∈ Matrix.unitaryGroup _ ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hA
    simpa using (UsesBlockEncodingQueries.ancillaOnly Aᴴ hA').mul ih

/-- Any diagonal phase operator on `Fin (m + 2) → Bool` lifted as `blockDiag2Qubit` is an
ancilla-only unitary (`0` queries). -/
private lemma blockDiag2Qubit_ancillaDiag_queries (m : ℕ)
    (U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ)
    (d : (Fin m → Bool) → Bool → Bool → ℂ)
    (hd : ∀ a₀ b₁ b₂, d a₀ b₁ b₂ * star (d a₀ b₁ b₂) = 1) :
    UsesBlockEncodingQueries m U 0
      (blockDiag2Qubit (ι := ι) m fun b₁ b₂ => Matrix.diagonal fun p : ι × (Fin m → Bool) =>
        d p.2 b₁ b₂) := by
  let A : Matrix (Fin (m + 2) → Bool) (Fin (m + 2) → Bool) ℂ :=
    Matrix.diagonal fun a => d (aBase m a) (aB1 m a) (aB2 m a)
  have hA : A ∈ Matrix.unitaryGroup (Fin (m + 2) → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    dsimp only [A]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext a c
    by_cases hac : a = c
    · subst hac
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
      exact hd _ _ _
    · simp [hac]
  have heq : blockDiag2Qubit (ι := ι) m (fun b₁ b₂ => Matrix.diagonal fun p : ι × (Fin m → Bool) =>
        d p.2 b₁ b₂) = (1 : Matrix ι ι ℂ) ⊗ₖ A := by
    ext ⟨i, a⟩ ⟨j, c⟩
    simp only [blockDiag2Qubit, Matrix.of_apply, Matrix.diagonal_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, A, Prod.mk.injEq]
    by_cases hac : aB1 m a = aB1 m c ∧ aB2 m a = aB2 m c
    · simp only [hac, and_self, ↓reduceIte]
      have hiff : aBase m a = aBase m c ↔ a = c :=
        ⟨fun h => by rw [← aPack_decompose m a, ← aPack_decompose m c, h, hac.1, hac.2],
         fun h => by rw [h]⟩
      by_cases hi : i = j <;> by_cases ha : a = c <;> simp [hi, ha, hiff]
    · simp only [hac, ↓reduceIte]
      have ha : a ≠ c := fun h => hac ⟨by rw [h], by rw [h]⟩
      simp [ha]
  rw [heq]
  exact UsesBlockEncodingQueries.ancillaOnly A hA

private lemma qsvtUnitary_cast_eq {m d₁ d₂ : ℕ} (h : d₁ = d₂)
    (U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ)
    (Φ₁ : Fin (d₁ + 1) → ℝ) (Φ₂ : Fin (d₂ + 1) → ℝ)
    (hΦ : ∀ (i : ℕ) (hi : i < d₁ + 1), Φ₁ ⟨i, hi⟩ = Φ₂ ⟨i, h ▸ hi⟩) :
    qsvtUnitary m U d₁ Φ₁ = qsvtUnitary m U d₂ Φ₂ := by
  subst h
  congr 1
  funext k
  exact hΦ k.val k.isLt

/-- Joint 2-qubit Real-QSP + Even/Odd LCU block-diagonal unitary uses exactly `R` queries when
`dEven, dOdd` satisfy `{dEven, dOdd} = {R, R - 1}` (`R ≥ 1`). -/
private lemma joint_qsvt_blockDiag_queries {m R dEven dOdd : ℕ} (hR : 1 ≤ R)
    (hdE_def : dEven = if R % 2 = 0 then R else R - 1)
    (hdO_def : dOdd = if R % 2 = 1 then R else R - 1)
    (U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ)
    (Φe : Fin (dEven + 1) → ℝ)
    (Φo : Fin (dOdd + 1) → ℝ) :
    UsesBlockEncodingQueries m U R
      (blockDiag2Qubit m fun b₁ b₂ =>
        match b₂ with
        | false => qsvtUnitary m U dEven (if b₁ then fun k => -Φe k else Φe)
        | true => qsvtUnitary m U dOdd (if b₁ then fun k => -Φo k else Φo)) := by
  have hlen_ge : R - 1 ≤ dEven ∧ R - 1 ≤ dOdd := by
    rw [hdE_def, hdO_def]; split_ifs <;> omega
  -- Helper for an arbitrary step `k` with optional `b₂`-control
  have hstep_queries : ∀ (k : ℕ) (ctrl : Bool → Bool → Bool) (φ : Bool → Bool → ℝ),
      UsesBlockEncodingQueries m U 1
        (blockDiag2Qubit m fun b₁ b₂ =>
          if ctrl b₁ b₂ then
            (Complex.I • (ancillaPhaseRot ι m (-(Real.pi / 4)) *
              (if k % 2 = 0 then U else Uᴴ) *
              ancillaPhaseRot ι m (-(Real.pi / 4)))) *
            ancillaPhaseRot ι m (φ b₁ b₂)
          else 1) := by
    intro k ctrl φ
    have hpre : UsesBlockEncodingQueries m U 0
        (blockDiag2Qubit (ι := ι) m fun b₁ b₂ =>
          if ctrl b₁ b₂ then Complex.I • ancillaPhaseRot ι m (-(Real.pi / 4)) else 1) := by
      let dPre : (Fin m → Bool) → Bool → Bool → ℂ := fun a₀ b₁ b₂ =>
        if ctrl b₁ b₂ then
          Complex.I * (if a₀ = (fun _ => false)
            then Complex.exp (Complex.I * (-(Real.pi / 4) : ℝ))
            else Complex.exp (-Complex.I * (-(Real.pi / 4) : ℝ)))
        else 1
      have heq : (fun b₁ b₂ =>
          if ctrl b₁ b₂ then Complex.I • ancillaPhaseRot ι m (-(Real.pi / 4)) else 1) =
          fun b₁ b₂ => Matrix.diagonal fun p : ι × (Fin m → Bool) => dPre p.2 b₁ b₂ := by
        funext b₁ b₂; ext p q
        by_cases hc : ctrl b₁ b₂ <;> by_cases hpq : p = q <;>
          simp [dPre, ancillaPhaseRot_eq_diagonal, hc, hpq, Matrix.one_apply]
      rw [heq]
      refine blockDiag2Qubit_ancillaDiag_queries m U dPre fun a₀ b₁ b₂ => ?_
      dsimp only [dPre]
      have hexp_star : ∀ θ : ℝ,
          Complex.exp (Complex.I * (θ : ℂ)) * star (Complex.exp (Complex.I * (θ : ℂ))) = 1 :=
        fun θ => by
          rw [Complex.star_def, ← Complex.exp_conj]
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
          simp
      have hexp_star' : ∀ θ : ℝ,
          Complex.exp (-Complex.I * (θ : ℂ)) * star (Complex.exp (-Complex.I * (θ : ℂ))) = 1 :=
        fun θ => by
          rw [Complex.star_def, ← Complex.exp_conj]
          simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg,
            ← Complex.exp_add]
          simp
      have hI : Complex.I * star Complex.I = 1 := by simp
      split_ifs
      · rw [star_mul]
        calc
          Complex.I * Complex.exp (Complex.I * ↑(-(Real.pi / 4))) *
              (star (Complex.exp (Complex.I * ↑(-(Real.pi / 4)))) * star Complex.I)
              = (Complex.I * star Complex.I) *
                (Complex.exp (Complex.I * ↑(-(Real.pi / 4))) *
                  star (Complex.exp (Complex.I * ↑(-(Real.pi / 4))))) := by ring
          _ = 1 := by rw [hI, hexp_star, mul_one]
      · rw [star_mul]
        calc
          Complex.I * Complex.exp (-Complex.I * ↑(-(Real.pi / 4))) *
              (star (Complex.exp (-Complex.I * ↑(-(Real.pi / 4)))) * star Complex.I)
              = (Complex.I * star Complex.I) *
                (Complex.exp (-Complex.I * ↑(-(Real.pi / 4))) *
                  star (Complex.exp (-Complex.I * ↑(-(Real.pi / 4))))) := by ring
          _ = 1 := by rw [hI, hexp_star', mul_one]
      · simp
    have hpost : UsesBlockEncodingQueries m U 0
        (blockDiag2Qubit (ι := ι) m fun b₁ b₂ =>
          if ctrl b₁ b₂ then
            ancillaPhaseRot ι m (-(Real.pi / 4)) * ancillaPhaseRot ι m (φ b₁ b₂)
          else 1) := by
      let dPost : (Fin m → Bool) → Bool → Bool → ℂ := fun a₀ b₁ b₂ =>
        if ctrl b₁ b₂ then
          (if a₀ = (fun _ => false)
            then Complex.exp (Complex.I * (-(Real.pi / 4) : ℝ))
            else Complex.exp (-Complex.I * (-(Real.pi / 4) : ℝ))) *
          (if a₀ = (fun _ => false)
            then Complex.exp (Complex.I * (φ b₁ b₂ : ℂ))
            else Complex.exp (-Complex.I * (φ b₁ b₂ : ℂ)))
        else 1
      have heq : (fun b₁ b₂ =>
          if ctrl b₁ b₂ then
            ancillaPhaseRot ι m (-(Real.pi / 4)) * ancillaPhaseRot ι m (φ b₁ b₂)
          else 1) =
          fun b₁ b₂ => Matrix.diagonal fun p : ι × (Fin m → Bool) => dPost p.2 b₁ b₂ := by
        funext b₁ b₂
        by_cases hc : ctrl b₁ b₂
        · simp [dPost, ancillaPhaseRot_eq_diagonal, hc, Matrix.diagonal_mul_diagonal]
        · ext p q; by_cases hpq : p = q <;> simp [dPost, hc, hpq, Matrix.one_apply]
      rw [heq]
      refine blockDiag2Qubit_ancillaDiag_queries m U dPost fun a₀ b₁ b₂ => ?_
      dsimp only [dPost]
      have hexp_star : ∀ θ : ℝ,
          Complex.exp (Complex.I * (θ : ℂ)) * star (Complex.exp (Complex.I * (θ : ℂ))) = 1 :=
        fun θ => by
          rw [Complex.star_def, ← Complex.exp_conj]
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
          simp
      have hexp_star' : ∀ θ : ℝ,
          Complex.exp (-Complex.I * (θ : ℂ)) * star (Complex.exp (-Complex.I * (θ : ℂ))) = 1 :=
        fun θ => by
          rw [Complex.star_def, ← Complex.exp_conj]
          simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg,
            ← Complex.exp_add]
          simp
      split_ifs
      · rw [star_mul]
        calc
          Complex.exp (Complex.I * ↑(-(Real.pi / 4))) * Complex.exp (Complex.I * ↑(φ b₁ b₂)) *
              (star (Complex.exp (Complex.I * ↑(φ b₁ b₂))) *
                star (Complex.exp (Complex.I * ↑(-(Real.pi / 4)))))
              = (Complex.exp (Complex.I * ↑(-(Real.pi / 4))) *
                  star (Complex.exp (Complex.I * ↑(-(Real.pi / 4))))) *
                (Complex.exp (Complex.I * ↑(φ b₁ b₂)) *
                  star (Complex.exp (Complex.I * ↑(φ b₁ b₂)))) := by ring
          _ = 1 := by rw [hexp_star, hexp_star, mul_one]
      · rw [star_mul]
        calc
          Complex.exp (-Complex.I * ↑(-(Real.pi / 4))) * Complex.exp (-Complex.I * ↑(φ b₁ b₂)) *
              (star (Complex.exp (-Complex.I * ↑(φ b₁ b₂))) *
                star (Complex.exp (-Complex.I * ↑(-(Real.pi / 4)))))
              = (Complex.exp (-Complex.I * ↑(-(Real.pi / 4))) *
                  star (Complex.exp (-Complex.I * ↑(-(Real.pi / 4))))) *
                (Complex.exp (-Complex.I * ↑(φ b₁ b₂)) *
                  star (Complex.exp (-Complex.I * ↑(φ b₁ b₂)))) := by ring
          _ = 1 := by rw [hexp_star', hexp_star', mul_one]
      · simp
    have hmid : UsesBlockEncodingQueries m U 1
        (liftControlledBlockEncoding m (if k % 2 = 0 then U else Uᴴ) ctrl) := by
      have h1 : UsesBlockEncodingQueries m U 0 (1 : Matrix (ι × (Fin (m + 2) → Bool)) _ ℂ) := by
        rw [← Matrix.one_kronecker_one]
        exact UsesBlockEncodingQueries.ancillaOnly 1 (Submonoid.one_mem _)
      split_ifs
      · simpa [Matrix.one_mul] using UsesBlockEncodingQueries.callU ctrl h1
      · simpa [Matrix.one_mul] using UsesBlockEncodingQueries.callUAdj ctrl h1
    have hprod := (hpre.mul hmid).mul hpost
    have hmul_eq :
        blockDiag2Qubit m (fun b₁ b₂ =>
            if ctrl b₁ b₂ then Complex.I • ancillaPhaseRot ι m (-(Real.pi / 4)) else 1) *
          liftControlledBlockEncoding m (if k % 2 = 0 then U else Uᴴ) ctrl *
          blockDiag2Qubit m (fun b₁ b₂ =>
            if ctrl b₁ b₂ then
              ancillaPhaseRot ι m (-(Real.pi / 4)) * ancillaPhaseRot ι m (φ b₁ b₂)
            else 1) =
        blockDiag2Qubit m fun b₁ b₂ =>
          if ctrl b₁ b₂ then
            (Complex.I • (ancillaPhaseRot ι m (-(Real.pi / 4)) *
              (if k % 2 = 0 then U else Uᴴ) *
              ancillaPhaseRot ι m (-(Real.pi / 4)))) *
            ancillaPhaseRot ι m (φ b₁ b₂)
          else 1 := by
      unfold liftControlledBlockEncoding
      rw [blockDiag2Qubit_mul, blockDiag2Qubit_mul]
      congr 1; funext b₁ b₂
      by_cases hc : ctrl b₁ b₂
      · simp only [hc, ↓reduceIte, Matrix.smul_mul, Matrix.mul_assoc]
      · simp [hc]
    simpa [hmul_eq] using hprod
  -- First `R - 1` shared steps (by induction on `j ≤ R - 1`)
  have hshared : ∀ (j : ℕ) (hj : j ≤ R - 1),
      UsesBlockEncodingQueries m U j
        (blockDiag2Qubit m fun b₁ b₂ =>
          match b₂ with
          | false => qsvtUnitary m U j
              (fun i => (if b₁ then (-1 : ℝ) else 1) * Φe ⟨i.val, by omega⟩)
          | true => qsvtUnitary m U j
              (fun i => (if b₁ then (-1 : ℝ) else 1) * Φo ⟨i.val, by omega⟩)) := by
    intro j
    induction j with
    | zero =>
      intro _
      let dInit : (Fin m → Bool) → Bool → Bool → ℂ := fun a₀ b₁ b₂ =>
        let φ := (if b₁ then (-1 : ℝ) else 1) *
          (if b₂ then Φo ⟨0, by omega⟩ else Φe ⟨0, by omega⟩)
        if a₀ = (fun _ => false) then Complex.exp (Complex.I * (φ : ℂ))
        else Complex.exp (-Complex.I * (φ : ℂ))
      have heq : (fun b₁ b₂ =>
          match b₂ with
          | false => qsvtUnitary m U 0
              (fun i => (if b₁ then (-1 : ℝ) else 1) * Φe ⟨i.val, by omega⟩)
          | true => qsvtUnitary m U 0
              (fun i => (if b₁ then (-1 : ℝ) else 1) * Φo ⟨i.val, by omega⟩)) =
          fun b₁ b₂ => Matrix.diagonal fun p : ι × (Fin m → Bool) => dInit p.2 b₁ b₂ := by
        funext b₁ b₂; cases b₂ <;> simp [dInit, qsvtUnitary_zero, ancillaPhaseRot_eq_diagonal]
      rw [heq]
      refine blockDiag2Qubit_ancillaDiag_queries m U dInit fun a₀ b₁ b₂ => ?_
      dsimp only [dInit]
      split_ifs <;> simp [← Complex.exp_conj, ← Complex.exp_add]
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      let φ : Bool → Bool → ℝ := fun b₁ b₂ =>
        (if b₁ then (-1 : ℝ) else 1) *
          (if b₂ then Φo ⟨j + 1, by omega⟩ else Φe ⟨j + 1, by omega⟩)
      have hst := hstep_queries j (fun _ _ => true) φ
      have hprod := hprev.mul hst
      rw [blockDiag2Qubit_mul] at hprod
      convert hprod using 2
      funext b₁ b₂
      cases b₂ <;> simp [qsvtUnitary_succ, φ, Matrix.mul_assoc]
  -- Add the final `b₂`-controlled step (step `R - 1`) to reach `R` queries
  have hbase := hshared (R - 1) le_rfl
  by_cases hReven : R % 2 = 0
  · have hdE : dEven = R := by rw [hdE_def]; simp [hReven]
    have hdO : dOdd = R - 1 := by
      rw [hdO_def]; simp [show R % 2 ≠ 1 by omega]
    have hstepR := hstep_queries (R - 1) (fun _ b₂ => !b₂)
      (fun b₁ _ => (if b₁ then (-1 : ℝ) else 1) * Φe ⟨R, by omega⟩)
    have htot := hbase.mul hstepR
    rw [blockDiag2Qubit_mul] at htot
    convert htot using 1
    · omega
    · congr 1
      funext b₁ b₂
      cases b₂
      · simp only [Bool.not_false, ↓reduceIte]
        have hR_eq : dEven = (R - 1) + 1 := by omega
        have hq : qsvtUnitary m U dEven (if b₁ then fun k => -Φe k else Φe) =
            qsvtUnitary m U ((R - 1) + 1)
              (fun i => (if b₁ then (-1 : ℝ) else 1) * Φe ⟨i.val, by omega⟩) :=
          qsvtUnitary_cast_eq hR_eq U _ _ fun i hi => by cases b₁ <;> simp
        have hfin : (⟨R - 1 + 1, by omega⟩ : Fin (dEven + 1)) = ⟨R, by omega⟩ :=
          Fin.ext (by change R - 1 + 1 = R; omega)
        rw [hq]
        simp [qsvtUnitary_succ, Matrix.mul_assoc, hfin]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Matrix.mul_one]
        exact qsvtUnitary_cast_eq hdO U _ _ fun i hi => by cases b₁ <;> simp
  · have hdE : dEven = R - 1 := by rw [hdE_def]; simp [hReven]
    have hdO : dOdd = R := by rw [hdO_def]; simp [show R % 2 = 1 by omega]
    have hstepR := hstep_queries (R - 1) (fun _ b₂ => b₂)
      (fun b₁ _ => (if b₁ then (-1 : ℝ) else 1) * Φo ⟨R, by omega⟩)
    have htot := hbase.mul hstepR
    rw [blockDiag2Qubit_mul] at htot
    convert htot using 1
    · omega
    · congr 1
      funext b₁ b₂
      cases b₂
      · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_one]
        exact qsvtUnitary_cast_eq hdE U _ _ fun i hi => by cases b₁ <;> simp
      · simp only [↓reduceIte]
        have hR_eq : dOdd = (R - 1) + 1 := by omega
        have hq : qsvtUnitary m U dOdd (if b₁ then fun k => -Φo k else Φo) =
            qsvtUnitary m U ((R - 1) + 1)
              (fun i => (if b₁ then (-1 : ℝ) else 1) * Φo ⟨i.val, by omega⟩) :=
          qsvtUnitary_cast_eq hR_eq U _ _ fun i hi => by cases b₁ <;> simp
        have hfin : (⟨R - 1 + 1, by omega⟩ : Fin (dOdd + 1)) = ⟨R, by omega⟩ :=
          Fin.ext (by change R - 1 + 1 = R; omega)
        rw [hq]
        simp [qsvtUnitary_succ, Matrix.mul_assoc, hfin]

/-- 2-qubit ancilla-only LCU preparation & unpreparation matrices on `Fin (m + 2) → Bool`. -/
private noncomputable def lcu2Unprep (m : ℕ) :
    Matrix (Fin (m + 2) → Bool) (Fin (m + 2) → Bool) ℂ :=
  Matrix.of fun a c =>
    if aBase m a = aBase m c then
      ((1 / 2 : ℝ) : ℂ) *
        (if aB1 m a && aB1 m c then -1 else 1) *
        (if aB2 m a && aB2 m c then -1 else 1)
    else 0

private noncomputable def lcu2Prep (m : ℕ) :
    Matrix (Fin (m + 2) → Bool) (Fin (m + 2) → Bool) ℂ :=
  Matrix.of fun a c =>
    if aBase m a = aBase m c then
      ((1 / 2 : ℝ) : ℂ) *
        (if aB1 m a && aB1 m c then -1 else 1) *
        (if aB2 m a then -Complex.I else 1) *
        (if aB2 m a && aB2 m c then -1 else 1)
    else 0

private lemma lcu2Unprep_mem_unitaryGroup (m : ℕ) :
    lcu2Unprep m ∈ Matrix.unitaryGroup (Fin (m + 2) → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, lcu2Unprep, Matrix.of_apply,
    Matrix.one_apply]
  rw [← Equiv.sum_comp (ancillaEquiv m).symm]
  simp only [ancillaEquiv, Equiv.coe_fn_symm_mk, aBase_aPack, aB1_aPack, aB2_aPack,
    Fintype.sum_prod_type]
  by_cases hbase : aBase m a = aBase m c
  · rw [Finset.sum_eq_single (aBase m a)]
    · simp only [↓reduceIte, hbase.symm, Fintype.sum_bool]
      have hiff : a = c ↔ (aB1 m a = aB1 m c ∧ aB2 m a = aB2 m c) :=
        ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩,
         fun h => by rw [← aPack_decompose m a, ← aPack_decompose m c, hbase, h.1, h.2]⟩
      cases h1 : aB1 m a <;> cases h2 : aB2 m a <;> cases h3 : aB1 m c <;> cases h4 : aB2 m c <;>
        simp [hiff, h1, h2, h3, h4] <;> norm_num
    · intro a₀ _ ha₀; simp [Ne.symm ha₀]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hne : a ≠ c := fun h => hbase (by rw [h])
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun a₀ _ => Finset.sum_eq_zero fun b₁ _ =>
      Finset.sum_eq_zero fun b₂ _ => ?_
    by_cases h1 : aBase m a = a₀
    · have h2 : aBase m c ≠ a₀ := fun h => hbase (h1.trans h.symm)
      simp [h1, h2]
    · simp [h1]

private lemma lcu2Prep_mem_unitaryGroup (m : ℕ) :
    lcu2Prep m ∈ Matrix.unitaryGroup (Fin (m + 2) → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, lcu2Prep, Matrix.of_apply,
    Matrix.one_apply]
  rw [← Equiv.sum_comp (ancillaEquiv m).symm]
  simp only [ancillaEquiv, Equiv.coe_fn_symm_mk, aBase_aPack, aB1_aPack, aB2_aPack,
    Fintype.sum_prod_type]
  by_cases hbase : aBase m a = aBase m c
  · rw [Finset.sum_eq_single (aBase m a)]
    · simp only [↓reduceIte, hbase.symm, Fintype.sum_bool]
      have hiff : a = c ↔ (aB1 m a = aB1 m c ∧ aB2 m a = aB2 m c) :=
        ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩,
         fun h => by rw [← aPack_decompose m a, ← aPack_decompose m c, hbase, h.1, h.2]⟩
      cases h1 : aB1 m a <;> cases h2 : aB2 m a <;> cases h3 : aB1 m c <;> cases h4 : aB2 m c <;>
        simp [hiff, h1, h2, h3, h4] <;> ring_nf <;> simp [Complex.I_sq]
    · intro a₀ _ ha₀; simp [Ne.symm ha₀]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hne : a ≠ c := fun h => hbase (by rw [h])
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun a₀ _ => Finset.sum_eq_zero fun b₁ _ =>
      Finset.sum_eq_zero fun b₂ _ => ?_
    by_cases h1 : aBase m a = a₀
    · have h2 : aBase m c ≠ a₀ := fun h => hbase (h1.trans h.symm)
      simp [h1, h2]
    · simp [h1]

/-- Exact top-left block of `P_unprep * blockDiag2Qubit m B * P_prep`. -/
private lemma topLeftBlock_lcu2 (m : ℕ)
    (B : Bool → Bool → Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ) :
    topLeftBlock (m + 2)
      (((1 : Matrix ι ι ℂ) ⊗ₖ lcu2Unprep m) * blockDiag2Qubit m B *
        ((1 : Matrix ι ι ℂ) ⊗ₖ lcu2Prep m)) =
    (1 / 4 : ℂ) • (topLeftBlock m (B false false) + topLeftBlock m (B true false) -
      Complex.I • (topLeftBlock m (B false true) + topLeftBlock m (B true true))) := by
  have hz_base : aBase m (fun _ => false) = (fun _ => false) := rfl
  have hz_b1 : aB1 m (fun _ => false) = false := rfl
  have hz_b2 : aB2 m (fun _ => false) = false := rfl
  ext i j
  simp only [topLeftBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, smul_eq_mul]
  -- Simplify left factor `(1 ⊗ lcu2Unprep) * blockDiag2Qubit` at row `(i, 0)`
  have hleft : ∀ (k : ι) (r : Fin (m + 2) → Bool),
      (∑ p : ι, ∑ a : Fin (m + 2) → Bool,
        (if i = p then (1 : ℂ) else 0) * lcu2Unprep m (fun _ => false) a *
          blockDiag2Qubit m B (p, a) (k, r)) =
      ((1 / 2 : ℝ) : ℂ) * B (aB1 m r) (aB2 m r) (i, fun _ => false) (k, aBase m r) := fun k r => by
    rw [Finset.sum_eq_single i]
    · rw [← Equiv.sum_comp (ancillaEquiv m).symm]
      simp only [ancillaEquiv, Equiv.coe_fn_symm_mk, aBase_aPack, aB1_aPack, aB2_aPack,
        Fintype.sum_prod_type, ↓reduceIte, one_mul, lcu2Unprep, blockDiag2Qubit, Matrix.of_apply,
        hz_base, hz_b1, hz_b2, Bool.false_and, Bool.false_eq_true, mul_one]
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single (aB1 m r)]
        · rw [Finset.sum_eq_single (aB2 m r)]
          · simp
          · intro b₂ _ hb₂; simp [hb₂]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro b₁ _ hb₁; refine Finset.sum_eq_zero fun b₂ _ => ?_; simp [hb₁]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a₀ _ ha₀; refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
        simp [Ne.symm ha₀]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro p _ hp; refine Finset.sum_eq_zero fun a _ => ?_; simp [Ne.symm hp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hleft]
  rw [Finset.sum_eq_single j]
  · rw [← Equiv.sum_comp (ancillaEquiv m).symm]
    simp only [ancillaEquiv, Equiv.coe_fn_symm_mk, aBase_aPack, aB1_aPack, aB2_aPack,
      Fintype.sum_prod_type, ↓reduceIte, one_mul, lcu2Prep, Matrix.of_apply,
      hz_base, hz_b1, hz_b2, Bool.and_false, Bool.false_eq_true, mul_one]
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp only [↓reduceIte, Fintype.sum_bool]
      push_cast; ring
    · intro a₀ _ ha₀; refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
      simp [ha₀]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk; refine Finset.sum_eq_zero fun r _ => ?_; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact 1-step Oblivious Amplitude Amplification (OAA) top-left block identity:
if `W` is unitary on `ι × (Fin k → Bool)` and `R_Π = 2 Π - I = I_ι ⊗ diag(1 on 0^k, -1 else)`,
then `topLeftBlock k (-(W * R_Π * Wᴴ * R_Π * W)) = 3 A - 4 A Aᴴ A` where `A = topLeftBlock k W`. -/
private lemma oaa_topLeftBlock {k : ℕ}
    {W : Matrix (ι × (Fin k → Bool)) (ι × (Fin k → Bool)) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (ι × (Fin k → Bool)) ℂ) :
    let reflAnc : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
      Matrix.diagonal fun a => if a = (fun _ => false) then (1 : ℂ) else -1
    let A := topLeftBlock k W
    topLeftBlock k ((-1 : ℂ) • (W * ((1 : Matrix ι ι ℂ) ⊗ₖ reflAnc) * Wᴴ *
      ((1 : Matrix ι ι ℂ) ⊗ₖ reflAnc) * W)) =
    (3 : ℂ) • A - (4 : ℂ) • (A * Aᴴ * A) := by
  dsimp only
  let z0 : Fin k → Bool := fun _ => false
  let projAnc : Matrix (ι × (Fin k → Bool)) (ι × (Fin k → Bool)) ℂ :=
    Matrix.diagonal fun p => if p.2 = z0 then (1 : ℂ) else 0
  have hR_eq : ((1 : Matrix ι ι ℂ) ⊗ₖ
      Matrix.diagonal fun a : Fin k → Bool => if a = z0 then (1 : ℂ) else -1) =
      (2 : ℂ) • projAnc - 1 := by
    ext ⟨i, a⟩ ⟨j, c⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, projAnc, Prod.mk.injEq]
    by_cases hi : i = j
    · subst hi
      by_cases ha : a = c
      · subst ha; by_cases hz : a = z0 <;> simp [hz]; norm_num
      · simp [ha]
    · simp [hi]
  have hWW' : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have hW'W : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have htop_P : ∀ X : Matrix (ι × (Fin k → Bool)) (ι × (Fin k → Bool)) ℂ,
      topLeftBlock k (X * projAnc * W) = topLeftBlock k X * topLeftBlock k W := fun X => by
    ext i j
    simp only [topLeftBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, projAnc,
      Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single z0]
    · rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single z0]
        · simp [z0]
        · intro a _ ha; simp [ha]
        · intro h; exact (h (Finset.mem_univ z0)).elim
      · intro r' _ hr'; refine Finset.sum_eq_zero fun a _ => ?_; simp [hr']
      · intro h; exact (h (Finset.mem_univ r)).elim
    · intro a _ ha
      have h0 : ∑ x : ι, ∑ y : Fin k → Bool,
          X (i, z0) (x, y) *
            (if (x, y) = (r, a) then if y = z0 then (1 : ℂ) else 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        by_cases hxy : (x, y) = (r, a)
        · have hy : y = a := (Prod.mk.inj hxy).2
          simp [hy, ha]
        · simp [hxy]
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ z0)).elim
  have htop_P' : ∀ X : Matrix (ι × (Fin k → Bool)) (ι × (Fin k → Bool)) ℂ,
      topLeftBlock k (W * projAnc * X) = topLeftBlock k W * topLeftBlock k X := fun X => by
    ext i j
    simp only [topLeftBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, projAnc,
      Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single z0]
    · rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single z0]
        · simp [z0]
        · intro a _ ha; simp [ha]
        · intro h; exact (h (Finset.mem_univ z0)).elim
      · intro r' _ hr'; refine Finset.sum_eq_zero fun a _ => ?_; simp [hr']
      · intro h; exact (h (Finset.mem_univ r)).elim
    · intro a _ ha
      have h0 : ∑ x : ι, ∑ y : Fin k → Bool,
          W (i, z0) (x, y) *
            (if (x, y) = (r, a) then if y = z0 then (1 : ℂ) else 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        by_cases hxy : (x, y) = (r, a)
        · have hy : y = a := (Prod.mk.inj hxy).2
          simp [hy, ha]
        · simp [hxy]
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ z0)).elim
  have htop_leftP : ∀ X : Matrix (ι × (Fin k → Bool)) (ι × (Fin k → Bool)) ℂ,
      topLeftBlock k (projAnc * X) = topLeftBlock k X := fun X => by
    ext i j
    simp only [topLeftBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, projAnc,
      Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single z0]
      · simp [z0]
      · intro a _ ha
        have h : (fun (_ : Fin k) => false) ≠ a := ha.symm
        simp [h]
      · intro h; exact (h (Finset.mem_univ z0)).elim
    · intro r _ hr; refine Finset.sum_eq_zero fun a _ => ?_; simp [Ne.symm hr]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have htop_rightP : ∀ X : Matrix (ι × (Fin k → Bool)) (ι × (Fin k → Bool)) ℂ,
      topLeftBlock k (X * projAnc) = topLeftBlock k X := fun X => by
    ext i j
    simp only [topLeftBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, projAnc,
      Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single z0]
      · simp [z0]
      · intro a _ ha; simp [ha]
      · intro h; exact (h (Finset.mem_univ z0)).elim
    · intro r _ hr; refine Finset.sum_eq_zero fun a _ => ?_; simp [hr]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have htop_smul : ∀ (c : ℂ) (X : Matrix (ι × (Fin k → Bool)) (ι × (Fin k → Bool)) ℂ),
      topLeftBlock k (c • X) = c • topLeftBlock k X := topLeftBlock_smul k
  have htop_add : ∀ (X Y : Matrix (ι × (Fin k → Bool)) (ι × (Fin k → Bool)) ℂ),
      topLeftBlock k (X + Y) = topLeftBlock k X + topLeftBlock k Y := topLeftBlock_add k
  have htop_sub : ∀ (X Y : Matrix (ι × (Fin k → Bool)) (ι × (Fin k → Bool)) ℂ),
      topLeftBlock k (X - Y) = topLeftBlock k X - topLeftBlock k Y := topLeftBlock_sub k
  have hexpand :
      W * ((2 : ℂ) • projAnc - 1) * Wᴴ * ((2 : ℂ) • projAnc - 1) * W =
      (4 : ℂ) • (W * projAnc * Wᴴ * projAnc * W) - (2 : ℂ) • (W * projAnc) -
        (2 : ℂ) • (projAnc * W) + W := by
    have h1 : W * ((2 : ℂ) • projAnc - 1) * Wᴴ = (2 : ℂ) • (W * projAnc * Wᴴ) - 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hWW']
    have h2 : (W * projAnc * Wᴴ) * W = W * projAnc := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hW'W, Matrix.mul_one]
    calc
      W * ((2 : ℂ) • projAnc - 1) * Wᴴ * ((2 : ℂ) • projAnc - 1) * W
          = (W * ((2 : ℂ) • projAnc - 1) * Wᴴ) * (((2 : ℂ) • projAnc - 1) * W) := by
            simp only [Matrix.mul_assoc]
      _ = ((2 : ℂ) • (W * projAnc * Wᴴ) - 1) * ((2 : ℂ) • (projAnc * W) - W) := by
            rw [h1]
            congr 1
            rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = (4 : ℂ) • (W * projAnc * Wᴴ * projAnc * W) - (2 : ℂ) • ((W * projAnc * Wᴴ) * W) -
            (2 : ℂ) • (projAnc * W) + W := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul, smul_smul]
            have h4 : (2 : ℂ) * (2 : ℂ) = 4 := by norm_num
            rw [h4]
            simp only [Matrix.mul_assoc]
            abel
      _ = (4 : ℂ) • (W * projAnc * Wᴴ * projAnc * W) - (2 : ℂ) • (W * projAnc) -
            (2 : ℂ) • (projAnc * W) + W := by
            rw [h2]
  rw [hR_eq, hexpand, htop_smul, htop_add, htop_sub, htop_sub, htop_smul, htop_smul, htop_smul,
    htop_P, htop_P', topLeftBlock_conjTranspose, htop_rightP, htop_leftP]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- Scalar OAA error bound: if `|u| = 1` and `a = (1/2) u + e` with `‖e‖ ≤ η`, then
`‖u - (3 a - 4 a (star a) a)‖ ≤ 2 η + 6 η² + 4 η³`. -/
private lemma oaa_scalar_error {u a : ℂ} {η : ℝ} (hu : ‖u‖ = 1)
    (he : ‖a - (1 / 2 : ℂ) * u‖ ≤ η) :
    ‖u - (3 * a - 4 * (a * star a * a))‖ ≤ 2 * η + 6 * η ^ 2 + 4 * η ^ 3 := by
  set e : ℂ := a - (1 / 2 : ℂ) * u
  have ha : a = (1 / 2 : ℂ) * u + e := by dsimp only [e]; ring
  have hu_star : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  have hstar_a : star a = (1 / 2 : ℂ) * star u + star e := by
    rw [ha, star_add, star_mul', show star (1 / 2 : ℂ) = 1 / 2 by simp]
  have hid : u - (3 * a - 4 * (a * star a * a)) =
      (u ^ 2 * star e - e) +
      2 * (2 * u * (e * star e) + star u * e ^ 2) +
      4 * (e * star e * e) := by
    rw [hstar_a, ha]
    linear_combination ((1 / 2 : ℂ) * u + 2 * e) * hu_star
  rw [hid]
  have hη : 0 ≤ η := le_trans (norm_nonneg e) he
  have hne : ‖star e‖ ≤ η := by rw [norm_star]; exact he
  have hnu : ‖star u‖ = 1 := by rw [norm_star]; exact hu
  have h1 : ‖u ^ 2 * star e - e‖ ≤ 2 * η := by
    calc
      ‖u ^ 2 * star e - e‖ ≤ ‖u ^ 2 * star e‖ + ‖e‖ := norm_sub_le _ _
      _ = ‖u‖ ^ 2 * ‖star e‖ + ‖e‖ := by rw [norm_mul, norm_pow]
      _ ≤ 1 ^ 2 * η + η := by rw [hu]; linarith
      _ = 2 * η := by ring
  have h2 : ‖2 * (2 * u * (e * star e) + star u * e ^ 2)‖ ≤ 6 * η ^ 2 := by
    have hA : ‖2 * u * (e * star e)‖ ≤ 2 * η ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp, hu, mul_one, norm_star]
      nlinarith [norm_nonneg e]
    have hB : ‖star u * e ^ 2‖ ≤ η ^ 2 := by
      rw [norm_mul, hnu, one_mul, norm_pow]
      nlinarith [norm_nonneg e]
    calc
      ‖2 * (2 * u * (e * star e) + star u * e ^ 2)‖
          = 2 * ‖2 * u * (e * star e) + star u * e ^ 2‖ := by
            rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
      _ ≤ 2 * (‖2 * u * (e * star e)‖ + ‖star u * e ^ 2‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) zero_le_two
      _ ≤ 6 * η ^ 2 := by linarith
  have h3 : ‖4 * (e * star e * e)‖ ≤ 4 * η ^ 3 := by
    rw [norm_mul, norm_mul, norm_mul, show ‖(4 : ℂ)‖ = 4 by simp, norm_star]
    have hsq : ‖e‖ * ‖e‖ ≤ η ^ 2 := by nlinarith [norm_nonneg e]
    have hcu : ‖e‖ * ‖e‖ * ‖e‖ ≤ η ^ 3 := by
      calc
        ‖e‖ * ‖e‖ * ‖e‖ ≤ η ^ 2 * η := mul_le_mul hsq he (norm_nonneg e) (sq_nonneg η)
        _ = η ^ 3 := by ring
    linarith
  have htri : ‖(u ^ 2 * star e - e) + 2 * (2 * u * (e * star e) + star u * e ^ 2)‖ ≤
      ‖u ^ 2 * star e - e‖ + ‖2 * (2 * u * (e * star e) + star u * e ^ 2)‖ :=
    norm_add_le _ _
  calc
    ‖(u ^ 2 * star e - e) + 2 * (2 * u * (e * star e) + star u * e ^ 2) +
        4 * (e * star e * e)‖
        ≤ ‖(u ^ 2 * star e - e) + 2 * (2 * u * (e * star e) + star u * e ^ 2)‖ +
          ‖4 * (e * star e * e)‖ := norm_add_le _ _
    _ ≤ ‖u ^ 2 * star e - e‖ + ‖2 * (2 * u * (e * star e) + star u * e ^ 2)‖ +
          ‖4 * (e * star e * e)‖ := by linarith
    _ ≤ 2 * η + 6 * η ^ 2 + 4 * η ^ 3 := by linarith

/-- **Proposition 11** (`\label{optimalHamiltonianSimulation}`, `main.tex:489-493`, Theorem 4 of
Cunningham–Roland):
Given an `(α, m, 0)`-block-encoding `U_H` of a Hermitian operator `H`, for every evolution time
`t : ℝ` and error tolerance `δ > 0`, there exists a `(1, m + 2, δ)`-block-encoding `V` of
`e^{-i t H}` realized by a circuit making at most
`3 * ⌈ (e / 2) * α * |t| + log(2 c / δ) ⌉` calls to (ancilla-controlled) `U_H, U_Hᴴ`, where
`c = 4 (√(2π) e^{1/13})⁻¹` (`simConst`). -/
public theorem proposition_optimalHamiltonianSimulation {m : ℕ} {α t δ : ℝ}
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {U_H : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ}
    (hBE : IsBlockEncoding α m 0 H U_H) (hδ : 0 < δ) :
    ∃ (q : ℕ) (V : Matrix (ι × (Fin (m + 2) → Bool)) (ι × (Fin (m + 2) → Bool)) ℂ),
      q ≤ 3 * Nat.ceil ((Real.exp 1 / 2) * α * |t| + Real.log (2 * simConst / δ)) ∧
      UsesBlockEncodingQueries m U_H q V ∧
      IsBlockEncoding 1 (m + 2) δ (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) V := by
  rcases hBE with ⟨hα, hU_unit, hdiff0⟩
  -- Case 1: `δ ≥ 2` — trivial identity unitary `V = 1` uses `0` queries!
  by_cases hδ2 : 2 < δ
  · refine ⟨0, 1, Nat.zero_le _, ?_, ?_⟩
    · rw [← Matrix.one_kronecker_one]
      exact UsesBlockEncodingQueries.ancillaOnly 1 (Submonoid.one_mem _)
    · refine ⟨zero_lt_one, Submonoid.one_mem _, ?_⟩
      have htop1 : topLeftBlock (m + 2) (1 : Matrix (ι × (Fin (m + 2) → Bool)) _ ℂ) = 1 :=
        topLeftBlock_one (m + 2)
      rw [Complex.ofReal_one, one_smul, htop1]
      have hexp_le : ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)‖ ≤ 1 := by
        have hu := matrixExp_hermitian_mem_unitaryGroup hH t
        have h1 := l2_opNorm_unitary_mul _ hu (1 : Matrix ι ι ℂ)
        rw [Matrix.mul_one] at h1
        rw [h1]; exact Matrix.l2_opNorm_one_le
      calc
        ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) - 1‖
            ≤ ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)‖ + ‖(1 : Matrix ι ι ℂ)‖ :=
              norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hexp_le Matrix.l2_opNorm_one_le
        _ ≤ δ := by linarith
  -- Case 2: `0 < δ ≤ 2` — QSVT + Even/Odd LCU (`R` queries) + 1-step OAA (`3 R` queries)!
  push Not at hδ2
  set R : ℕ := Nat.ceil ((Real.exp 1 / 2) * α * |t| + Real.log (2 * simConst / δ))
  have hc_gt1 : 1 < simConst := simConst_gt_one
  have hlog_pos : 0 < Real.log (2 * simConst / δ) :=
    Real.log_pos ((one_lt_div hδ).mpr (by linarith))
  have hR_ge : (Real.exp 1 / 2) * α * |t| + Real.log (2 * simConst / δ) ≤ (R : ℝ) :=
    Nat.le_ceil _
  have hR1 : 1 ≤ R := by
    have hpos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le (by positivity) hR_ge
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
  set τ : ℝ := α * t
  have hτ_abs : |τ| = α * |t| := by
    dsimp only [τ]; rw [abs_mul, abs_of_pos hα]
  have hR_ge_τ : (Real.exp 1 / 2) * |τ| + Real.log (2 * simConst / δ) ≤ (R : ℝ) := by
    rw [hτ_abs]; linarith
  -- Scaled real Chebyshev–Bessel polynomials bounded by `1` on `[-1, 1]`
  set δ₀ : ℝ := δ / (4 * (Real.exp 1 - 1))
  have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; exact div_pos hδ (by linarith)
  have hscale_pos : 0 < 1 + δ₀ := by linarith
  let Pe : Polynomial ℝ := Polynomial.C (1 + δ₀)⁻¹ * jacobiAngerEven R τ
  let Po : Polynomial ℝ := Polynomial.C (1 + δ₀)⁻¹ * jacobiAngerOdd R τ
  set dEven := if R % 2 = 0 then R else R - 1
  set dOdd := if R % 2 = 1 then R else R - 1
  have hPe_dp := jacobiAngerEven_degree_parity R τ
  have hPo_dp := jacobiAngerOdd_degree_parity hR1 τ
  have hPe_deg : ∀ k, dEven < k → Pe.coeff k = 0 := fun k hk => by
    dsimp only [Pe]; rw [Polynomial.coeff_C_mul, hPe_dp.1 k hk, mul_zero]
  have hPe_par : HasParity Pe dEven := fun k hk => by
    dsimp only [Pe]; rw [Polynomial.coeff_C_mul, hPe_dp.2 k hk, mul_zero]
  have hPo_deg : ∀ k, dOdd < k → Po.coeff k = 0 := fun k hk => by
    dsimp only [Po]; rw [Polynomial.coeff_C_mul, hPo_dp.1 k hk, mul_zero]
  have hPo_par : HasParity Po dOdd := fun k hk => by
    dsimp only [Po]; rw [Polynomial.coeff_C_mul, hPo_dp.2 k hk, mul_zero]
  have happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ)) -
        ((((jacobiAngerEven R τ).eval x : ℝ) : ℂ) -
          Complex.I * (((jacobiAngerOdd R τ).eval x : ℝ) : ℂ))‖ ≤ δ₀ := fun x hx =>
    jacobiAnger_truncation_bound hδ hR1 hR_ge_τ hx
  have hPe_bnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Pe.eval x| ≤ 1 := fun x hx => by
    dsimp only [Pe]
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos (inv_pos.mpr hscale_pos),
      inv_mul_le_iff₀ hscale_pos, mul_one]
    have hre : |(Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ)) -
        ((((jacobiAngerEven R τ).eval x : ℝ) : ℂ) -
          Complex.I * (((jacobiAngerOdd R τ).eval x : ℝ) : ℂ))).re| ≤ δ₀ :=
      (Complex.abs_re_le_norm _).trans (happrox x hx)
    have hre_exp : (Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ))).re = Real.cos (τ * x) := by
      rw [show -Complex.I * (τ : ℂ) * (x : ℂ) = ((-(τ * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hre_eq : (Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ)) -
        ((((jacobiAngerEven R τ).eval x : ℝ) : ℂ) -
          Complex.I * (((jacobiAngerOdd R τ).eval x : ℝ) : ℂ))).re =
        Real.cos (τ * x) - (jacobiAngerEven R τ).eval x := by
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, hre_exp]
      ring
    rw [hre_eq] at hre
    have hcos := Real.abs_cos_le_one (τ * x)
    rw [abs_le] at hre hcos ⊢
    constructor <;> linarith
  have hPo_bnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Po.eval x| ≤ 1 := fun x hx => by
    dsimp only [Po]
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos (inv_pos.mpr hscale_pos),
      inv_mul_le_iff₀ hscale_pos, mul_one]
    have him : |(Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ)) -
        ((((jacobiAngerEven R τ).eval x : ℝ) : ℂ) -
          Complex.I * (((jacobiAngerOdd R τ).eval x : ℝ) : ℂ))).im| ≤ δ₀ :=
      (Complex.abs_im_le_norm _).trans (happrox x hx)
    have him_exp : (Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ))).im = -Real.sin (τ * x) := by
      rw [show -Complex.I * (τ : ℂ) * (x : ℂ) = ((-(τ * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    have him_eq : (Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ)) -
        ((((jacobiAngerEven R τ).eval x : ℝ) : ℂ) -
          Complex.I * (((jacobiAngerOdd R τ).eval x : ℝ) : ℂ))).im =
        -Real.sin (τ * x) + (jacobiAngerOdd R τ).eval x := by
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, him_exp]
      ring
    rw [him_eq] at him
    have hsin := Real.abs_sin_le_one (τ * x)
    rw [abs_le] at him hsin ⊢
    constructor <;> linarith
  -- Obtain Real QSP phase factors `Φe`, `Φo`
  obtain ⟨Φe, hΦe⟩ := exists_real_qsp_phases hPe_deg hPe_par hPe_bnd
  obtain ⟨Φo, hΦo⟩ := exists_real_qsp_phases hPo_deg hPo_par hPo_bnd
  -- Build the `R`-query LCU unitary `W` on `ι × (Fin (m + 2) → Bool)`
  let B : Bool → Bool → Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ := fun b₁ b₂ =>
    match b₂ with
    | false => qsvtUnitary m U_H dEven (if b₁ then fun k => -Φe k else Φe)
    | true => qsvtUnitary m U_H dOdd (if b₁ then fun k => -Φo k else Φo)
  let M := blockDiag2Qubit m B
  let W := ((1 : Matrix ι ι ℂ) ⊗ₖ lcu2Unprep m) * M * ((1 : Matrix ι ι ℂ) ⊗ₖ lcu2Prep m)
  have hM_q : UsesBlockEncodingQueries m U_H R M :=
    joint_qsvt_blockDiag_queries hR1 rfl rfl U_H Φe Φo
  have hW_q : UsesBlockEncodingQueries m U_H R W := by
    have h1 := (UsesBlockEncodingQueries.ancillaOnly (ι := ι) (U := U_H) (lcu2Unprep m)
      (lcu2Unprep_mem_unitaryGroup m)).mul hM_q
    rw [Nat.zero_add] at h1
    exact UsesBlockEncodingQueries.mulAncilla (lcu2Prep m) (lcu2Prep_mem_unitaryGroup m) h1
  have hW_unit : W ∈ Matrix.unitaryGroup (ι × (Fin (m + 2) → Bool)) ℂ :=
    hW_q.mem_unitaryGroup hU_unit
  -- Build the `3 R`-query 1-step OAA unitary `V`
  let reflAnc : Matrix (Fin (m + 2) → Bool) (Fin (m + 2) → Bool) ℂ :=
    Matrix.diagonal fun a => if a = (fun _ => false) then (1 : ℂ) else -1
  have hreflAnc_unit : reflAnc ∈ Matrix.unitaryGroup (Fin (m + 2) → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    dsimp only [reflAnc]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext a c
    by_cases hac : a = c
    · subst hac; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
      split_ifs <;> simp
    · simp [hac]
  let neg1 : Matrix (Fin (m + 2) → Bool) (Fin (m + 2) → Bool) ℂ := (-1 : ℂ) • 1
  have hneg1_unit : neg1 ∈ Matrix.unitaryGroup (Fin (m + 2) → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp [neg1]
  let V : Matrix (ι × (Fin (m + 2) → Bool)) (ι × (Fin (m + 2) → Bool)) ℂ :=
    (-1 : ℂ) • (W * ((1 : Matrix ι ι ℂ) ⊗ₖ reflAnc) * Wᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ reflAnc) * W)
  have hV_q : UsesBlockEncodingQueries m U_H (3 * R) V := by
    have h0 : UsesBlockEncodingQueries m U_H 0 ((1 : Matrix ι ι ℂ) ⊗ₖ neg1) :=
      UsesBlockEncodingQueries.ancillaOnly neg1 hneg1_unit
    have h1 := UsesBlockEncodingQueries.mulAncilla reflAnc hreflAnc_unit hW_q
    have h2 := h1.mul hW_q.conjTranspose
    have h3 := UsesBlockEncodingQueries.mulAncilla reflAnc hreflAnc_unit h2
    have h4 := h3.mul hW_q
    have h5 := h0.mul h4
    have hV_eq : V = ((1 : Matrix ι ι ℂ) ⊗ₖ neg1) *
        (W * ((1 : Matrix ι ι ℂ) ⊗ₖ reflAnc) * Wᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ reflAnc) * W) := by
      dsimp only [V, neg1]
      rw [Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.smul_mul, Matrix.one_mul]
    rw [hV_eq, show 3 * R = 0 + (R + R + R) by omega]
    exact h5
  have hV_unit : V ∈ Matrix.unitaryGroup (ι × (Fin (m + 2) → Bool)) ℂ :=
    hV_q.mem_unitaryGroup hU_unit
  -- Compute the spectral decomposition of `topLeftBlock (m + 2) W` and `topLeftBlock (m + 2) V`
  let U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_e : U ∈ Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary.prop
  have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_e
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_e
  have heig_le1 : ∀ i : ι, hH.eigenvalues i / α ∈ Set.Icc (-1 : ℝ) 1 := fun i => by
    have htop_eq : (α : ℂ) • topLeftBlock m U_H = H :=
      (sub_eq_zero.mp (norm_le_zero_iff.mp hdiff0)).symm
    have hH_norm : ‖H‖ ≤ α := by
      rw [← htop_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
      exact mul_le_of_le_one_right (le_of_lt hα) (l2_opNorm_topLeftBlock_le_one hU_unit)
    have hle := (l2_opNorm_hermitian_le_iff hH (le_of_lt hα)).mp hH_norm i
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hα, div_le_one hα]
    exact hle
  let dA : ι → ℂ := fun i =>
    (1 / 2 : ℂ) * (((Pe.eval (hH.eigenvalues i / α) : ℝ) : ℂ) -
      Complex.I * ((Po.eval (hH.eigenvalues i / α) : ℝ) : ℂ))
  have hA_spec : topLeftBlock (m + 2) W = U * Matrix.diagonal dA * Uᴴ := by
    dsimp only [W, M]
    rw [topLeftBlock_lcu2]
    dsimp only [B]
    have hBE' : IsBlockEncoding α m 0 H U_H := ⟨hα, hU_unit, hdiff0⟩
    rw [qsvtUnitary_topLeftBlock hH hBE', qsvtUnitary_topLeftBlock hH hBE',
      qsvtUnitary_topLeftBlock hH hBE', qsvtUnitary_topLeftBlock hH hBE']
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcomb : ∀ (f₁ f₂ f₃ f₄ : ι → ℂ),
        (1 / 4 : ℂ) • (U * Matrix.diagonal f₁ * Uᴴ + U * Matrix.diagonal f₂ * Uᴴ -
          Complex.I • (U * Matrix.diagonal f₃ * Uᴴ + U * Matrix.diagonal f₄ * Uᴴ)) =
        U * Matrix.diagonal (fun i =>
          (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (f₁ i + f₂ i) -
            Complex.I * ((1 / 2 : ℂ) * (f₃ i + f₄ i)))) * Uᴴ := fun f₁ f₂ f₃ f₄ => by
      have h12 : U * Matrix.diagonal f₁ * Uᴴ + U * Matrix.diagonal f₂ * Uᴴ =
          U * (Matrix.diagonal f₁ + Matrix.diagonal f₂) * Uᴴ := by
        rw [← Matrix.add_mul, ← Matrix.mul_add]
      have h34 : U * Matrix.diagonal f₃ * Uᴴ + U * Matrix.diagonal f₄ * Uᴴ =
          U * (Matrix.diagonal f₃ + Matrix.diagonal f₄) * Uᴴ := by
        rw [← Matrix.add_mul, ← Matrix.mul_add]
      rw [h12, h34, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub,
        ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.diagonal_apply_eq, smul_eq_mul]; ring
      · simp [hij]
    rw [hcomb]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, dA]
      rw [hΦe _ (heig_le1 i), hΦo _ (heig_le1 i)]
    · simp [hij]
  have hV_spec : topLeftBlock (m + 2) V =
      U * Matrix.diagonal (fun i => 3 * dA i - 4 * (dA i * star (dA i) * dA i)) * Uᴴ := by
    dsimp only [V]
    rw [oaa_topLeftBlock hW_unit, hA_spec]
    have hA' : (U * Matrix.diagonal dA * Uᴴ)ᴴ =
        U * Matrix.diagonal (fun i => star (dA i)) * Uᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      rfl
    rw [hA']
    have hAAA : (U * Matrix.diagonal dA * Uᴴ) *
        (U * Matrix.diagonal (fun i => star (dA i)) * Uᴴ) * (U * Matrix.diagonal dA * Uᴴ) =
        U * Matrix.diagonal (fun i => dA i * star (dA i) * dA i) * Uᴴ := by
      calc
        U * Matrix.diagonal dA * Uᴴ * (U * Matrix.diagonal (fun i => star (dA i)) * Uᴴ) *
            (U * Matrix.diagonal dA * Uᴴ)
            = U * (Matrix.diagonal dA * (Uᴴ * U) * Matrix.diagonal (fun i => star (dA i)) *
                (Uᴴ * U) * Matrix.diagonal dA) * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal dA * Matrix.diagonal (fun i => star (dA i)) *
                Matrix.diagonal dA) * Uᴴ := by rw [hU'U, Matrix.mul_one, Matrix.mul_one]
        _ = U * Matrix.diagonal (fun i => dA i * star (dA i) * dA i) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    rw [hAAA, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← Matrix.diagonal_sub]
    rfl
  -- Bound the spectral error `‖e^{-i t H} - topLeftBlock (m + 2) V‖ ≤ δ`!
  refine ⟨3 * R, V, le_rfl, hV_q, zero_lt_one, hV_unit, ?_⟩
  rw [Complex.ofReal_one, one_smul, matrixExp_hermitian_spectral hH t, hV_spec]
  have hdiff_spec :
      U * Matrix.diagonal
          (fun i => Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ))) * Uᴴ -
        U * Matrix.diagonal (fun i => 3 * dA i - 4 * (dA i * star (dA i) * dA i)) * Uᴴ =
      U * Matrix.diagonal (fun i =>
        Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ)) -
          (3 * dA i - 4 * (dA i * star (dA i) * dA i))) * Uᴴ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiff_spec, l2_opNorm_conj_unitary U hU_e]
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (le_of_lt hδ) fun v => ?_
  -- Diagonal norm bound: `‖diag(g) v‖ ≤ δ * ‖v‖` when `∀ i, ‖g i‖ ≤ δ`
  have hdiag_bnd : ∀ i : ι,
      ‖Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ)) -
        (3 * dA i - 4 * (dA i * star (dA i) * dA i))‖ ≤ δ := fun i => by
    let x : ℝ := hH.eigenvalues i / α
    have hx : x ∈ Set.Icc (-1 : ℝ) 1 := heig_le1 i
    let u : ℂ := Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ))
    have hu_eq : u = Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ)) := by
      dsimp only [u, τ, x]; congr 1
      have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hα)
      push_cast; field_simp [hα_ne]
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [show -Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ) =
        ((-(t * hH.eigenvalues i) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have he_bnd : ‖dA i - (1 / 2 : ℂ) * u‖ ≤ δ₀ := by
      set Pval : ℂ := (((jacobiAngerEven R τ).eval x : ℝ) : ℂ) -
        Complex.I * (((jacobiAngerOdd R τ).eval x : ℝ) : ℂ)
      have hdA_eq : dA i = (1 / 2 : ℂ) * (((1 + δ₀)⁻¹ : ℝ) : ℂ) * Pval := by
        dsimp only [dA, Pe, Po, Pval, x]
        simp only [Polynomial.eval_mul, Polynomial.eval_C]
        push_cast; ring
      have hdiff_eq : dA i - (1 / 2 : ℂ) * u =
          ((1 / (2 * (1 + δ₀)) : ℝ) : ℂ) * ((Pval - u) - (δ₀ : ℂ) * u) := by
        rw [hdA_eq]
        have hs_ne : (1 + (δ₀ : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt hscale_pos
        push_cast; field_simp [hs_ne]; ring
      rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 1 / (2 * (1 + δ₀)))]
      have hPu : ‖Pval - u‖ ≤ δ₀ := by
        rw [norm_sub_rev, hu_eq]; exact happrox x hx
      have htri : ‖(Pval - u) - (δ₀ : ℂ) * u‖ ≤ 2 * δ₀ := by
        calc
          ‖(Pval - u) - (δ₀ : ℂ) * u‖ ≤ ‖Pval - u‖ + ‖(δ₀ : ℂ) * u‖ := norm_sub_le _ _
          _ = ‖Pval - u‖ + δ₀ := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ₀_pos, hu_norm,
                  mul_one]
          _ ≤ 2 * δ₀ := by linarith
      calc
        1 / (2 * (1 + δ₀)) * ‖(Pval - u) - (δ₀ : ℂ) * u‖
            ≤ 1 / (2 * (1 + δ₀)) * (2 * δ₀) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
        _ = δ₀ / (1 + δ₀) := by field_simp [ne_of_gt hscale_pos]
        _ ≤ δ₀ := div_le_self (le_of_lt hδ₀_pos) (by linarith)
    have hoaa := oaa_scalar_error hu_norm he_bnd
    -- `δ₀ = δ / (4 (e - 1)) ≤ 4 δ / 27 ≤ 8 / 27 < 1 / 3` ⇒
    -- `2 δ₀ + 6 δ₀² + 4 δ₀³ ≤ (160 / 243) δ ≤ δ`!
    have h4e : (27 / 4 : ℝ) ≤ 4 * (Real.exp 1 - 1) := by linarith [Real.exp_one_gt_d9]
    have hδ₀_le : δ₀ ≤ 4 * δ / 27 := by
      dsimp only [δ₀]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have hδ₀_small : δ₀ ≤ 1 / 3 := by linarith
    have hpoly_le : 2 * δ₀ + 6 * δ₀ ^ 2 + 4 * δ₀ ^ 3 ≤ δ := by
      have h1 : 2 + 6 * δ₀ + 4 * δ₀ ^ 2 ≤ 40 / 9 := by nlinarith
      calc
        2 * δ₀ + 6 * δ₀ ^ 2 + 4 * δ₀ ^ 3 = δ₀ * (2 + 6 * δ₀ + 4 * δ₀ ^ 2) := by ring
        _ ≤ (4 * δ / 27) * (40 / 9) := mul_le_mul hδ₀_le h1 (by positivity) (by positivity)
        _ ≤ δ := by linarith
    exact hoaa.trans hpoly_le
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal (fun i : ι =>
      Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ)) -
        (3 * dA i - 4 * (dA i * star (dA i) * dA i)))) v‖ ^ 2 ≤ (δ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [norm_nonneg (Complex.exp (-Complex.I * (t : ℂ) *
        (hH.eigenvalues i : ℂ)) - (3 * dA i - 4 * (dA i * star (dA i) * dA i)))]) (hdiag_bnd i))
      (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg (le_of_lt hδ) (norm_nonneg v))

end CircuitModel

end Papers.arxiv_2406_03972


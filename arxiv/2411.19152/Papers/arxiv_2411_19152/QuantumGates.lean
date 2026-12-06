module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Mahtab Yaghubi Rad,
   Alice Barthe, Vedran Dunjko, "Universal approximation of continuous functions with minimal
   quantum circuits", arXiv:2411.19152, https://arxiv.org/abs/2411.19152, DOI:
   https://doi.org/10.1103/t49h-jmty. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19152.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary 1-Qubit and 2-Qubit Quantum Gate Decomposition Toolkit

This module provides a self-contained elementary quantum circuit model (`ElemGate q` of 1-qubit
`U(2)` gates and 2-qubit `U(4)` gates acting on `q` qubits) together with exact unitary gate
decompositions used in `BernsteinCircuit.lean` (`th.dru_multi_fixed`):

- **Bitstring indexing** (`bitsEquiv q : Fin (2 ^ q) ≃ (Fin q → Fin 2)`), `setBit`, `flipBit`,
  and `regVal`.
- **Unitary matrix semantics** (`elemGateMatrix`, `evalGateList`, `adjGateList`), proving every
  gate list defines a unitary matrix in `U(2^q)`.
- **Standard 2-qubit gates**: `ctrlGate`, `cnotGate`, and Sleator–Weinfurter's 5-gate Toffoli
  decomposition `toffoliGates`.
- **Grover–Rudolph state preparation** (`groverRudolphGates`) via uniformly controlled `R_y`
  rotations (`ucrYGates`) in `≤ 3 * 2^b` elementary gates.

Linear-depth multi-controlled `X` and rotation gates (`mcxGates`, `mcRotGates`) are built on
top of these primitives in `MultiControlledGates.lean`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix
open Complex

namespace Papers.arxiv_2411_19152

/-! ### Binary Bit-Vector Representation -/

private lemma div_two_lt_pow {q n : ℕ} (hn : n < 2 ^ (q + 1)) : n / 2 < 2 ^ q := by
  rw [pow_succ'] at hn
  omega

/-- Binary bit-vector representation `Fin (2 ^ q) ≃ (Fin q → Fin 2)`, ordering qubits from
least significant (`0`) to most significant (`q - 1`). -/
def bitsEquiv : (q : ℕ) → Fin (2 ^ q) ≃ (Fin q → Fin 2)
  | 0 =>
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ 0
      left_inv := fun s ↦ (Fin.eq_zero s).symm
      right_inv := fun f ↦ funext (fun i ↦ Fin.elim0 i) }
  | q + 1 =>
    { toFun := fun s i ↦
        Fin.cases ⟨s.1 % 2, Nat.mod_lt _ (by norm_num)⟩
          (fun j ↦ bitsEquiv q ⟨s.1 / 2, div_two_lt_pow s.2⟩ j) i
      invFun := fun f ↦
        let tail : Fin (2 ^ q) := (bitsEquiv q).symm (Fin.tail f)
        ⟨2 * tail.1 + (f 0).1, by
          rw [pow_succ']
          have h1 := tail.2
          have h2 := (f 0).2
          omega⟩
      left_inv := fun s ↦ by
        have htail : Fin.tail (fun i : Fin (q + 1) ↦
            Fin.cases (motive := fun _ ↦ Fin 2)
              ⟨s.1 % 2, Nat.mod_lt _ (by norm_num)⟩
              (fun j ↦ bitsEquiv q ⟨s.1 / 2, div_two_lt_pow s.2⟩ j) i) =
            bitsEquiv q ⟨s.1 / 2, div_two_lt_pow s.2⟩ := by
          ext j; rfl
        apply Fin.ext
        dsimp only
        rw [htail, Equiv.symm_apply_apply]
        dsimp only [Fin.cases_zero]
        omega
      right_inv := fun f ↦ by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · dsimp only [Fin.cases_zero]
          have h2 := (f 0).2
          omega
        · have hdiv : (2 * ((bitsEquiv q).symm (Fin.tail f)).1 + (f 0).1) / 2 =
              ((bitsEquiv q).symm (Fin.tail f)).1 := by
            have h2 := (f 0).2
            omega
          have hlt : 2 * ((bitsEquiv q).symm (Fin.tail f)).1 + (f 0).1 < 2 ^ (q + 1) := by
            rw [pow_succ']
            have h1 := ((bitsEquiv q).symm (Fin.tail f)).2
            have h2 := (f 0).2
            omega
          have hfin : (⟨(2 * ((bitsEquiv q).symm (Fin.tail f)).1 + (f 0).1) / 2,
              div_two_lt_pow hlt⟩ : Fin (2 ^ q)) = (bitsEquiv q).symm (Fin.tail f) :=
            Fin.ext hdiv
          dsimp only [Fin.cases_succ]
          rw [hfin, Equiv.apply_symm_apply]
          rfl }

@[simp]
theorem bitsEquiv_zero (q : ℕ) (i : Fin q) : bitsEquiv q 0 i = 0 := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · apply Fin.ext
      dsimp only [bitsEquiv, Equiv.coe_fn_mk, Fin.cases_zero]
      simp
    · dsimp only [bitsEquiv, Equiv.coe_fn_mk, Fin.cases_succ]
      have h0 : (⟨(0 : Fin (2 ^ (q + 1))).1 / 2, div_two_lt_pow (0 : Fin (2 ^ (q + 1))).2⟩ :
          Fin (2 ^ q)) = 0 := by
        ext; simp
      rw [h0]
      exact ih j

@[simp]
theorem bitsEquiv_symm_zero (q : ℕ) : (bitsEquiv q).symm (fun _ ↦ 0) = 0 := by
  apply (bitsEquiv q).injective
  ext i
  rw [Equiv.apply_symm_apply, bitsEquiv_zero]

/-- Set bit `i` of `s : Fin (2 ^ q)` to `b : Fin 2`. -/
def setBit {q : ℕ} (s : Fin (2 ^ q)) (i : Fin q) (b : Fin 2) : Fin (2 ^ q) :=
  (bitsEquiv q).symm (Function.update (bitsEquiv q s) i b)

/-- Flip bit `i` of `s : Fin (2 ^ q)`. -/
def flipBit {q : ℕ} (s : Fin (2 ^ q)) (i : Fin q) : Fin (2 ^ q) :=
  setBit s i (1 - bitsEquiv q s i)

@[simp]
theorem bitsEquiv_setBit_self {q : ℕ} (s : Fin (2 ^ q)) (i : Fin q) (b : Fin 2) :
    bitsEquiv q (setBit s i b) i = b := by
  simp [setBit]

@[simp]
theorem bitsEquiv_setBit_of_ne {q : ℕ} (s : Fin (2 ^ q)) {i j : Fin q} (hij : j ≠ i)
    (b : Fin 2) : bitsEquiv q (setBit s i b) j = bitsEquiv q s j := by
  simp [setBit, Function.update_of_ne hij]

@[simp]
theorem bitsEquiv_flipBit_self {q : ℕ} (s : Fin (2 ^ q)) (i : Fin q) :
    bitsEquiv q (flipBit s i) i = 1 - bitsEquiv q s i :=
  bitsEquiv_setBit_self s i _

@[simp]
theorem bitsEquiv_flipBit_of_ne {q : ℕ} (s : Fin (2 ^ q)) {i j : Fin q} (hij : j ≠ i) :
    bitsEquiv q (flipBit s i) j = bitsEquiv q s j :=
  bitsEquiv_setBit_of_ne s hij _

@[simp]
theorem setBit_self {q : ℕ} (s : Fin (2 ^ q)) (i : Fin q) :
    setBit s i (bitsEquiv q s i) = s := by
  apply (bitsEquiv q).injective
  simp [setBit]

theorem fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

@[simp]
theorem flipBit_flipBit {q : ℕ} (s : Fin (2 ^ q)) (i : Fin q) :
    flipBit (flipBit s i) i = s := by
  apply (bitsEquiv q).injective
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [bitsEquiv_flipBit_self]
    rcases fin2_cases (bitsEquiv q s j) with h | h <;> simp [h]
  · simp [hj]

theorem setBit_flipBit_comm {q : ℕ} (s : Fin (2 ^ q)) {i j : Fin q} (hij : i ≠ j)
    (b : Fin 2) : setBit (flipBit s j) i b = flipBit (setBit s i b) j := by
  apply (bitsEquiv q).injective
  ext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Ne.symm hij]
    · simp [hki, hkj]

theorem flipBit_comm {q : ℕ} (s : Fin (2 ^ q)) {i j : Fin q} (hij : i ≠ j) :
    flipBit (flipBit s j) i = flipBit (flipBit s i) j := by
  apply (bitsEquiv q).injective
  ext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Ne.symm hij]
    · simp [hki, hkj]

/-- Integer value `∈ Fin (2 ^ b)` read from qubit register `regs : Fin b → Fin q` in `s`. -/
def regVal {q b : ℕ} (regs : Fin b → Fin q) (s : Fin (2 ^ q)) : Fin (2 ^ b) :=
  (bitsEquiv b).symm (fun d ↦ bitsEquiv q s (regs d))

@[simp]
theorem bitsEquiv_regVal {q b : ℕ} (regs : Fin b → Fin q) (s : Fin (2 ^ q)) (d : Fin b) :
    bitsEquiv b (regVal regs s) d = bitsEquiv q s (regs d) := by
  simp [regVal]

private def pairEquiv : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
  left_inv p := by ext <;> simp <;> omega
  right_inv k := by ext; simp; omega

/-! ### Elementary Quantum Gates and Matrix Semantics -/

/-- An elementary quantum gate acting on `q` qubits: either a single-qubit unitary `U ∈ U(2)`
on qubit `target`, or a two-qubit unitary `V ∈ U(4)` on distinct qubits `(q₁, q₂)`. -/
inductive ElemGate (q : ℕ) where
  | single (target : Fin q) (U : Matrix.unitaryGroup (Fin 2) ℂ)
  | two (q₁ q₂ : Fin q) (hne : q₁ ≠ q₂) (V : Matrix.unitaryGroup (Fin 4) ℂ)

private noncomputable def singleGateMatrix {q : ℕ} (target : Fin q)
    (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ :=
  Matrix.of (fun r c : Fin (2 ^ q) ↦
    if ∀ i : Fin q, i ≠ target → bitsEquiv q r i = bitsEquiv q c i then
      U (bitsEquiv q r target) (bitsEquiv q c target)
    else 0)

private noncomputable def twoGateMatrix {q : ℕ} (q₁ q₂ : Fin q)
    (V : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ :=
  Matrix.of (fun r c : Fin (2 ^ q) ↦
    if ∀ i : Fin q, i ≠ q₁ → i ≠ q₂ → bitsEquiv q r i = bitsEquiv q c i then
      V (pairEquiv (bitsEquiv q r q₁, bitsEquiv q r q₂))
        (pairEquiv (bitsEquiv q c q₁, bitsEquiv q c q₂))
    else 0)

/-- `2^q × 2^q` matrix semantics of an elementary quantum gate. -/
noncomputable def elemGateMatrix {q : ℕ} : ElemGate q → Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ
  | .single target U => singleGateMatrix target (U : Matrix (Fin 2) (Fin 2) ℂ)
  | .two q₁ q₂ _ V => twoGateMatrix q₁ q₂ (V : Matrix (Fin 4) (Fin 4) ℂ)

/-- Unitary matrix realized by a list of elementary gates (rightmost gate applied first). -/
noncomputable def evalGateList {q : ℕ} (gs : List (ElemGate q)) :
    Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ :=
  (gs.map elemGateMatrix).prod

@[simp]
theorem evalGateList_nil {q : ℕ} : evalGateList ([] : List (ElemGate q)) = 1 := by
  simp [evalGateList]

@[simp]
theorem evalGateList_cons {q : ℕ} (g : ElemGate q) (gs : List (ElemGate q)) :
    evalGateList (g :: gs) = elemGateMatrix g * evalGateList gs := by
  simp [evalGateList]

@[simp]
theorem evalGateList_append {q : ℕ} (gs₁ gs₂ : List (ElemGate q)) :
    evalGateList (gs₁ ++ gs₂) = evalGateList gs₁ * evalGateList gs₂ := by
  simp [evalGateList, List.prod_append]

private lemma singleGateMatrix_conjTranspose {q : ℕ} (target : Fin q)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (singleGateMatrix target U)ᴴ = singleGateMatrix target Uᴴ := by
  ext r c
  simp only [Matrix.conjTranspose_apply, singleGateMatrix, Matrix.of_apply]
  by_cases h : ∀ i : Fin q, i ≠ target → bitsEquiv q r i = bitsEquiv q c i
  · have h' : ∀ i : Fin q, i ≠ target → bitsEquiv q c i = bitsEquiv q r i :=
      fun i hi ↦ (h i hi).symm
    simp only [eq_true h, eq_true h', ↓reduceIte]
  · have h' : ¬ ∀ i : Fin q, i ≠ target → bitsEquiv q c i = bitsEquiv q r i :=
      fun hc ↦ h fun i hi ↦ (hc i hi).symm
    simp only [eq_false h, eq_false h', ↓reduceIte, star_zero]

private lemma singleGateMatrix_mul {q : ℕ} (target : Fin q)
    (U W : Matrix (Fin 2) (Fin 2) ℂ) :
    singleGateMatrix target U * singleGateMatrix target W = singleGateMatrix target (U * W) := by
  ext r c
  rw [Matrix.mul_apply]
  by_cases h : ∀ i : Fin q, i ≠ target → bitsEquiv q r i = bitsEquiv q c i
  · simp only [singleGateMatrix, Matrix.of_apply, eq_true h, ↓reduceIte]
    have hsum : ∑ k : Fin (2 ^ q),
        (if ∀ i : Fin q, i ≠ target → bitsEquiv q r i = bitsEquiv q k i then
          U (bitsEquiv q r target) (bitsEquiv q k target) else 0) *
        (if ∀ i : Fin q, i ≠ target → bitsEquiv q k i = bitsEquiv q c i then
          W (bitsEquiv q k target) (bitsEquiv q c target) else 0) =
        ∑ b : Fin 2, U (bitsEquiv q r target) b * W b (bitsEquiv q c target) := by
      let f : Fin 2 → Fin (2 ^ q) := fun b ↦ setBit r target b
      have hf_inj : Function.Injective f := fun b₁ b₂ hb ↦ by
        have := congr_arg (fun s ↦ bitsEquiv q s target) hb
        simpa [f] using this
      rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun b₁ _ b₂ _ hb ↦ hf_inj hb)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have h1 : ∀ i : Fin q, i ≠ target → bitsEquiv q r i = bitsEquiv q (f b) i :=
          fun i hi ↦ (bitsEquiv_setBit_of_ne r hi b).symm
        have h2 : ∀ i : Fin q, i ≠ target → bitsEquiv q (f b) i = bitsEquiv q c i :=
          fun i hi ↦ (h1 i hi).symm.trans (h i hi)
        simp [f, eq_true h1, eq_true h2]
      · intro k _ hk
        have hnot : ¬ ∀ i : Fin q, i ≠ target → bitsEquiv q r i = bitsEquiv q k i := by
          intro heq
          apply hk
          rw [Finset.mem_image]
          refine ⟨bitsEquiv q k target, Finset.mem_univ _, ?_⟩
          apply (bitsEquiv q).injective
          ext i
          by_cases hi : i = target
          · subst hi; simp [f]
          · simp [f, hi, heq i hi]
        simp [eq_false hnot]
    rw [hsum, Matrix.mul_apply]
  · simp only [singleGateMatrix, Matrix.of_apply, eq_false h, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : ∀ i : Fin q, i ≠ target → bitsEquiv q r i = bitsEquiv q k i
    · have h2 : ¬ ∀ i : Fin q, i ≠ target → bitsEquiv q k i = bitsEquiv q c i :=
        fun hk ↦ h fun i hi ↦ (h1 i hi).trans (hk i hi)
      simp [eq_false h2]
    · simp [eq_false h1]

private lemma singleGateMatrix_one {q : ℕ} (target : Fin q) :
    singleGateMatrix target (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext r c
  simp only [singleGateMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : r = c
  · subst h; simp
  · have hne : ∃ i : Fin q, bitsEquiv q r i ≠ bitsEquiv q c i := by
      by_contra hall
      push Not at hall
      exact h ((bitsEquiv q).injective (funext hall))
    obtain ⟨i, hi⟩ := hne
    by_cases hit : i = target
    · subst hit; split_ifs <;> simp_all
    · have hnot : ¬ ∀ j : Fin q, j ≠ target → bitsEquiv q r j = bitsEquiv q c j :=
        fun hall ↦ hi (hall i hit)
      simp [eq_false hnot, h]

private lemma singleGateMatrix_mem_unitaryGroup {q : ℕ} (target : Fin q)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    singleGateMatrix target U ∈ Matrix.unitaryGroup (Fin (2 ^ q)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, singleGateMatrix_conjTranspose,
    singleGateMatrix_mul]
  have hmul : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU
  rw [hmul, singleGateMatrix_one]

private lemma twoGateMatrix_conjTranspose {q : ℕ} (q₁ q₂ : Fin q)
    (V : Matrix (Fin 4) (Fin 4) ℂ) :
    (twoGateMatrix q₁ q₂ V)ᴴ = twoGateMatrix q₁ q₂ Vᴴ := by
  ext r c
  simp only [Matrix.conjTranspose_apply, twoGateMatrix, Matrix.of_apply]
  by_cases h : ∀ i : Fin q, i ≠ q₁ → i ≠ q₂ → bitsEquiv q r i = bitsEquiv q c i
  · have h' : ∀ i : Fin q, i ≠ q₁ → i ≠ q₂ → bitsEquiv q c i = bitsEquiv q r i :=
      fun i h1 h2 ↦ (h i h1 h2).symm
    simp only [eq_true h, eq_true h', ↓reduceIte]
  · have h' : ¬ ∀ i : Fin q, i ≠ q₁ → i ≠ q₂ → bitsEquiv q c i = bitsEquiv q r i :=
      fun hc ↦ h fun i h1 h2 ↦ (hc i h1 h2).symm
    simp only [eq_false h, eq_false h', ↓reduceIte, star_zero]

private lemma twoGateMatrix_mul {q : ℕ} {q₁ q₂ : Fin q} (hne : q₁ ≠ q₂)
    (V W : Matrix (Fin 4) (Fin 4) ℂ) :
    twoGateMatrix q₁ q₂ V * twoGateMatrix q₁ q₂ W = twoGateMatrix q₁ q₂ (V * W) := by
  ext r c
  rw [Matrix.mul_apply]
  by_cases h : ∀ i : Fin q, i ≠ q₁ → i ≠ q₂ → bitsEquiv q r i = bitsEquiv q c i
  · simp only [twoGateMatrix, Matrix.of_apply, eq_true h, ↓reduceIte]
    let f : Fin 4 → Fin (2 ^ q) := fun idx ↦
      let p := pairEquiv.symm idx
      setBit (setBit r q₁ p.1) q₂ p.2
    have hf_inj : Function.Injective f := fun idx₁ idx₂ hidx ↦ by
      have hq1 : bitsEquiv q (f idx₁) q₁ = bitsEquiv q (f idx₂) q₁ :=
        congr_arg (fun s ↦ bitsEquiv q s q₁) hidx
      have hq2 : bitsEquiv q (f idx₁) q₂ = bitsEquiv q (f idx₂) q₂ :=
        congr_arg (fun s ↦ bitsEquiv q s q₂) hidx
      simp only [f, bitsEquiv_setBit_of_ne _ hne, bitsEquiv_setBit_self] at hq1 hq2
      apply pairEquiv.symm.injective
      ext <;> simp [hq1, hq2]
    have hsum : ∑ k : Fin (2 ^ q),
        (if ∀ i : Fin q, i ≠ q₁ → i ≠ q₂ → bitsEquiv q r i = bitsEquiv q k i then
          V (pairEquiv (bitsEquiv q r q₁, bitsEquiv q r q₂))
            (pairEquiv (bitsEquiv q k q₁, bitsEquiv q k q₂)) else 0) *
        (if ∀ i : Fin q, i ≠ q₁ → i ≠ q₂ → bitsEquiv q k i = bitsEquiv q c i then
          W (pairEquiv (bitsEquiv q k q₁, bitsEquiv q k q₂))
            (pairEquiv (bitsEquiv q c q₁, bitsEquiv q c q₂)) else 0) =
        ∑ idx : Fin 4,
          V (pairEquiv (bitsEquiv q r q₁, bitsEquiv q r q₂)) idx *
            W idx (pairEquiv (bitsEquiv q c q₁, bitsEquiv q c q₂)) := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun x _ y _ hxy ↦ hf_inj hxy)]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        have h1 : ∀ i : Fin q, i ≠ q₁ → i ≠ q₂ → bitsEquiv q r i = bitsEquiv q (f idx) i :=
          fun i hi1 hi2 ↦ by simp [f, hi1, hi2]
        have h2 : ∀ i : Fin q, i ≠ q₁ → i ≠ q₂ → bitsEquiv q (f idx) i = bitsEquiv q c i :=
          fun i hi1 hi2 ↦ (h1 i hi1 hi2).symm.trans (h i hi1 hi2)
        have hp : pairEquiv (bitsEquiv q (f idx) q₁, bitsEquiv q (f idx) q₂) = idx := by
          simp [f, hne]
        simp only [eq_true h1, eq_true h2, ↓reduceIte, hp]
      · intro k _ hk
        have hnot : ¬ ∀ i : Fin q, i ≠ q₁ → i ≠ q₂ → bitsEquiv q r i = bitsEquiv q k i := by
          intro heq
          apply hk
          rw [Finset.mem_image]
          refine ⟨pairEquiv (bitsEquiv q k q₁, bitsEquiv q k q₂), Finset.mem_univ _, ?_⟩
          apply (bitsEquiv q).injective
          ext i
          simp only [f, Equiv.symm_apply_apply]
          by_cases hi2 : i = q₂
          · subst hi2; simp
          · by_cases hi1 : i = q₁
            · subst hi1; simp [hi2]
            · simp [hi1, hi2, heq i hi1 hi2]
        simp [eq_false hnot]
    rw [hsum, Matrix.mul_apply]
  · simp only [twoGateMatrix, Matrix.of_apply, eq_false h, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : ∀ i : Fin q, i ≠ q₁ → i ≠ q₂ → bitsEquiv q r i = bitsEquiv q k i
    · have h2 : ¬ ∀ i : Fin q, i ≠ q₁ → i ≠ q₂ → bitsEquiv q k i = bitsEquiv q c i :=
        fun hk ↦ h fun i hi1 hi2 ↦ (h1 i hi1 hi2).trans (hk i hi1 hi2)
      simp [eq_false h2]
    · simp [eq_false h1]

private lemma twoGateMatrix_one {q : ℕ} (q₁ q₂ : Fin q) :
    twoGateMatrix q₁ q₂ (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
  ext r c
  simp only [twoGateMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : r = c
  · subst h; simp
  · have hne : ∃ i : Fin q, bitsEquiv q r i ≠ bitsEquiv q c i := by
      by_contra hall
      push Not at hall
      exact h ((bitsEquiv q).injective (funext hall))
    obtain ⟨i, hi⟩ := hne
    by_cases hi1 : i = q₁
    · subst hi1
      have hpair : pairEquiv (bitsEquiv q r i, bitsEquiv q r q₂) ≠
          pairEquiv (bitsEquiv q c i, bitsEquiv q c q₂) := fun hp ↦
        hi (congr_arg Prod.fst (pairEquiv.injective hp))
      split_ifs <;> simp_all
    · by_cases hi2 : i = q₂
      · subst hi2
        have hpair : pairEquiv (bitsEquiv q r q₁, bitsEquiv q r i) ≠
            pairEquiv (bitsEquiv q c q₁, bitsEquiv q c i) := fun hp ↦
          hi (congr_arg Prod.snd (pairEquiv.injective hp))
        split_ifs <;> simp_all
      · have hnot : ¬ ∀ j : Fin q, j ≠ q₁ → j ≠ q₂ → bitsEquiv q r j = bitsEquiv q c j :=
          fun hall ↦ hi (hall i hi1 hi2)
        simp [eq_false hnot, h]

private lemma twoGateMatrix_mem_unitaryGroup {q : ℕ} {q₁ q₂ : Fin q} (hne : q₁ ≠ q₂)
    {V : Matrix (Fin 4) (Fin 4) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    twoGateMatrix q₁ q₂ V ∈ Matrix.unitaryGroup (Fin (2 ^ q)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, twoGateMatrix_conjTranspose,
    twoGateMatrix_mul hne]
  have hmul : V * Vᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hV
  rw [hmul, twoGateMatrix_one]

/-- Every elementary gate matrix lies in `U(2^q)`. -/
theorem elemGateMatrix_mem_unitaryGroup {q : ℕ} (g : ElemGate q) :
    elemGateMatrix g ∈ Matrix.unitaryGroup (Fin (2 ^ q)) ℂ := by
  cases g with
  | single target U => exact singleGateMatrix_mem_unitaryGroup target U.2
  | two q₁ q₂ hne V => exact twoGateMatrix_mem_unitaryGroup hne V.2

/-- Every product of elementary gates lies in `U(2^q)`. -/
theorem evalGateList_mem_unitaryGroup {q : ℕ} (gs : List (ElemGate q)) :
    evalGateList gs ∈ Matrix.unitaryGroup (Fin (2 ^ q)) ℂ := by
  induction gs with
  | nil => rw [evalGateList_nil]; exact one_mem _
  | cons g gs ih => rw [evalGateList_cons]; exact mul_mem (elemGateMatrix_mem_unitaryGroup g) ih

/-- Gatewise adjoint of an elementary gate. -/
def adjGate {q : ℕ} : ElemGate q → ElemGate q
  | .single target U => .single target ⟨(U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ, by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem U.2⟩
  | .two q₁ q₂ hne V => .two q₁ q₂ hne ⟨(V : Matrix (Fin 4) (Fin 4) ℂ)ᴴ, by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem V.2⟩

/-- Adjoint (reversed conjugate-transpose) of a gate list. -/
def adjGateList {q : ℕ} (gs : List (ElemGate q)) : List (ElemGate q) :=
  (gs.map adjGate).reverse

@[simp]
theorem adjGateList_length {q : ℕ} (gs : List (ElemGate q)) :
    (adjGateList gs).length = gs.length := by
  simp [adjGateList]

private lemma elemGateMatrix_adjGate {q : ℕ} (g : ElemGate q) :
    elemGateMatrix (adjGate g) = (elemGateMatrix g)ᴴ := by
  cases g with
  | single target U => exact (singleGateMatrix_conjTranspose target U).symm
  | two q₁ q₂ hne V => exact (twoGateMatrix_conjTranspose q₁ q₂ V).symm

/-- `evalGateList (adjGateList gs) = (evalGateList gs)ᴴ`. -/
theorem evalGateList_adjGateList {q : ℕ} (gs : List (ElemGate q)) :
    evalGateList (adjGateList gs) = (evalGateList gs)ᴴ := by
  induction gs with
  | nil => simp [adjGateList, evalGateList]
  | cons g gs ih =>
    simp only [adjGateList, List.map_cons, List.reverse_cons]
    rw [evalGateList_append, evalGateList_cons, evalGateList_nil, Matrix.mul_one]
    change evalGateList (adjGateList gs) * elemGateMatrix (adjGate g) =
      (elemGateMatrix g * evalGateList gs)ᴴ
    rw [ih, elemGateMatrix_adjGate, Matrix.conjTranspose_mul]

private theorem singleGateMatrix_mulVec {q : ℕ} (target : Fin q)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin (2 ^ q) → ℂ) (r : Fin (2 ^ q)) :
    ((singleGateMatrix target U).mulVec v) r =
      ∑ b : Fin 2, U (bitsEquiv q r target) b * v (setBit r target b) := by
  change ∑ c : Fin (2 ^ q), singleGateMatrix target U r c * v c = _
  let f : Fin 2 → Fin (2 ^ q) := fun b ↦ setBit r target b
  have hf_inj : Function.Injective f := fun b₁ b₂ hb ↦ by
    have := congr_arg (fun s ↦ bitsEquiv q s target) hb
    simpa [f] using this
  rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun b₁ _ b₂ _ hb ↦ hf_inj hb)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h1 : ∀ i : Fin q, i ≠ target → bitsEquiv q r i = bitsEquiv q (f b) i :=
      fun i hi ↦ (bitsEquiv_setBit_of_ne r hi b).symm
    simp [singleGateMatrix, f, eq_true h1]
  · intro c _ hc
    have hnot : ¬ ∀ i : Fin q, i ≠ target → bitsEquiv q r i = bitsEquiv q c i := by
      intro heq
      apply hc
      rw [Finset.mem_image]
      refine ⟨bitsEquiv q c target, Finset.mem_univ _, ?_⟩
      apply (bitsEquiv q).injective
      ext i
      by_cases hi : i = target
      · subst hi; simp [f]
      · simp [f, hi, heq i hi]
    simp [singleGateMatrix, eq_false hnot]

/-- Action of a single-qubit elementary gate on a state vector. -/
theorem singleGate_mulVec {q : ℕ} (target : Fin q)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (v : Fin (2 ^ q) → ℂ) (r : Fin (2 ^ q)) :
    ((elemGateMatrix (ElemGate.single target U)).mulVec v) r =
      ∑ b : Fin 2, (U : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q r target) b *
        v (setBit r target b) :=
  singleGateMatrix_mulVec target U v r

/-! ### Standard 1- and 2-Qubit Gates (`CNOT`, Controlled-`U`, Toffoli) -/

/-- `pauliX` as an element of `U(2)`. -/
noncomputable def pauliXU : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨pauliX, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX_apply]⟩

/-- `rotY θ` as an element of `U(2)`. -/
noncomputable def rotYU (θ : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨rotY θ, rotY_mem_unitaryGroup θ⟩

/-- `rotZ θ` as an element of `U(2)`. -/
noncomputable def rotZU (θ : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨rotZ θ, rotZ_mem_unitaryGroup θ⟩

@[simp]
theorem rotYU_coe (θ : ℝ) : (rotYU θ : Matrix (Fin 2) (Fin 2) ℂ) = rotY θ := by rfl

@[simp]
theorem rotZU_coe (θ : ℝ) : (rotZU θ : Matrix (Fin 2) (Fin 2) ℂ) = rotZ θ := by rfl

private noncomputable def sqrtX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 + I) / 2 else (1 - I) / 2)

private lemma sqrtX_sq : sqrtX * sqrtX = pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sqrtX, pauliX_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [Complex.I_sq]

private noncomputable def sqrtX_u : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨sqrtX, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sqrtX, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_add, map_sub,
        map_one, map_ofNat, Complex.conj_I] <;>
      ring_nf <;> norm_num [Complex.I_sq]⟩

theorem pauliX_mul_rotY_mul_pauliX (θ : ℝ) :
    pauliX * rotY θ * pauliX = rotY (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX_apply, Real.cos_neg, Real.sin_neg]

theorem pauliX_mul_rotZ_mul_pauliX (θ : ℝ) :
    pauliX * rotZ θ * pauliX = rotZ (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX_apply, Complex.exp_neg]

theorem pauliX_mulVec {q : ℕ} (target : Fin q) (v : Fin (2 ^ q) → ℂ) (r : Fin (2 ^ q)) :
    ((elemGateMatrix (ElemGate.single target pauliXU)).mulVec v) r = v (flipBit r target) := by
  change ((singleGateMatrix target pauliX).mulVec v) r = _
  rw [singleGateMatrix_mulVec, Fin.sum_univ_two]
  rcases fin2_cases (bitsEquiv q r target) with h | h
  · have hf : flipBit r target = setBit r target 1 := by
      apply (bitsEquiv q).injective; ext i
      by_cases hi : i = target
      · subst hi; simp [h]
      · simp [hi]
    simp [pauliX_apply, h, hf]
  · have hf : flipBit r target = setBit r target 0 := by
      apply (bitsEquiv q).injective; ext i
      by_cases hi : i = target
      · subst hi; simp [h]
      · simp [hi]
    simp [pauliX_apply, h, hf]

private noncomputable def ctrl4 (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of (fun a b : Fin 4 ↦
    let pa := pairEquiv.symm a
    let pb := pairEquiv.symm b
    if pa.1 = pb.1 then
      if pa.1 = 1 then U pa.2 pb.2
      else if pa.2 = pb.2 then 1 else 0
    else 0)

private lemma ctrl4_mem_unitaryGroup {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ctrl4 U ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have hUm : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU
  have h00 := congr_fun (congr_fun hUm 0) 0
  have h01 := congr_fun (congr_fun hUm 0) 1
  have h10 := congr_fun (congr_fun hUm 1) 0
  have h11 := congr_fun (congr_fun hUm 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply,
    Complex.star_def, Fin.isValue, ↓reduceIte, Fin.reduceEq] at h00 h01 h10 h11
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [ctrl4, pairEquiv, Matrix.mul_apply, Fin.sum_univ_four, h00, h01, h10, h11]

/-- 2-qubit controlled-`U` gate on control `c` and target `t`. -/
noncomputable def ctrlGate {q : ℕ} (c t : Fin q) (hne : c ≠ t)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) : ElemGate q :=
  ElemGate.two c t hne ⟨ctrl4 U, ctrl4_mem_unitaryGroup U.2⟩

/-- 2-qubit CNOT gate on control `c` and target `t`. -/
noncomputable def cnotGate {q : ℕ} (c t : Fin q) (hne : c ≠ t) : ElemGate q :=
  ctrlGate c t hne pauliXU

theorem ctrlGate_mulVec {q : ℕ} {c t : Fin q} (hne : c ≠ t)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (v : Fin (2 ^ q) → ℂ) (r : Fin (2 ^ q)) :
    ((elemGateMatrix (ctrlGate c t hne U)).mulVec v) r =
      if bitsEquiv q r c = 1 then
        ∑ b : Fin 2, (U : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q r t) b * v (setBit r t b)
      else v r := by
  change ((twoGateMatrix c t (ctrl4 U)).mulVec v) r = _
  rw [Matrix.mulVec]
  change ∑ k : Fin (2 ^ q), twoGateMatrix c t (ctrl4 U) r k * v k = _
  by_cases hc : bitsEquiv q r c = 1
  · simp only [hc, ↓reduceIte]
    let f : Fin 2 → Fin (2 ^ q) := fun b ↦ setBit r t b
    have hf_inj : Function.Injective f := fun b₁ b₂ hb ↦ by
      have := congr_arg (fun s ↦ bitsEquiv q s t) hb
      simpa [f] using this
    rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun b₁ _ b₂ _ hb ↦ hf_inj hb)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have h1 : ∀ i : Fin q, i ≠ c → i ≠ t → bitsEquiv q r i = bitsEquiv q (f b) i :=
        fun i _ hit ↦ (bitsEquiv_setBit_of_ne r hit b).symm
      have hfc : bitsEquiv q (f b) c = 1 := by
        simpa [f, bitsEquiv_setBit_of_ne r hne b] using hc
      have hft : bitsEquiv q (f b) t = b := by simp [f]
      simp only [twoGateMatrix, Matrix.of_apply, eq_true h1, ↓reduceIte]
      simp [ctrl4, hc, hfc, hft, f]
    · intro k _ hk
      by_cases hall : ∀ i : Fin q, i ≠ c → i ≠ t → bitsEquiv q r i = bitsEquiv q k i
      · by_cases hkc : bitsEquiv q k c = 1
        · exfalso
          apply hk
          rw [Finset.mem_image]
          refine ⟨bitsEquiv q k t, Finset.mem_univ _, ?_⟩
          apply (bitsEquiv q).injective
          ext i
          by_cases hit : i = t
          · subst hit; simp [f]
          · by_cases hic : i = c
            · subst hic; simp [f, hne, hc, hkc]
            · simp [f, hit, hall i hic hit]
        · have hne_c : bitsEquiv q r c ≠ bitsEquiv q k c := by rw [hc]; exact Ne.symm hkc
          simp only [twoGateMatrix, Matrix.of_apply, eq_true hall, ↓reduceIte]
          simp [ctrl4, hne_c]
      · simp [twoGateMatrix, eq_false hall]
  · simp only [hc, ↓reduceIte]
    rw [Finset.sum_eq_single r]
    · have h0 : bitsEquiv q r c = 0 := by
        rcases fin2_cases (bitsEquiv q r c) with h | h <;> simp_all
      simp [twoGateMatrix, ctrl4, h0]
    · intro k _ hkr
      by_cases hall : ∀ i : Fin q, i ≠ c → i ≠ t → bitsEquiv q r i = bitsEquiv q k i
      · have h0 : bitsEquiv q r c = 0 := by
          rcases fin2_cases (bitsEquiv q r c) with h | h <;> simp_all
        by_cases hkc : bitsEquiv q r c = bitsEquiv q k c
        · by_cases hkt : bitsEquiv q r t = bitsEquiv q k t
          · exfalso
            apply hkr
            apply (bitsEquiv q).injective
            funext i
            by_cases hic : i = c
            · subst hic; exact hkc.symm
            · by_cases hit : i = t
              · subst hit; exact hkt.symm
              · exact (hall i hic hit).symm
          · simp only [twoGateMatrix, Matrix.of_apply, eq_true hall, ↓reduceIte]
            simp [ctrl4, h0, hkc.symm, hkt]
        · simp only [twoGateMatrix, Matrix.of_apply, eq_true hall, ↓reduceIte]
          simp [ctrl4, hkc]
      · simp [twoGateMatrix, eq_false hall]
    · intro hm; exact absurd (Finset.mem_univ r) hm

theorem cnotGate_mulVec {q : ℕ} {c t : Fin q} (hne : c ≠ t)
    (v : Fin (2 ^ q) → ℂ) (r : Fin (2 ^ q)) :
    ((elemGateMatrix (cnotGate c t hne)).mulVec v) r =
      v (if bitsEquiv q r c = 1 then flipBit r t else r) := by
  dsimp only [cnotGate]
  rw [ctrlGate_mulVec]
  split_ifs with hc
  · rw [Fin.sum_univ_two]
    rcases fin2_cases (bitsEquiv q r t) with ht | ht
    · have hf : flipBit r t = setBit r t 1 := by
        apply (bitsEquiv q).injective; ext i
        by_cases hi : i = t
        · subst hi; simp [ht]
        · simp [hi]
      simp [pauliXU, pauliX_apply, ht, hf]
    · have hf : flipBit r t = setBit r t 0 := by
        apply (bitsEquiv q).injective; ext i
        by_cases hi : i = t
        · subst hi; simp [ht]
        · simp [hi]
      simp [pauliXU, pauliX_apply, ht, hf]
  · rfl

private noncomputable def sqrtX_adj_u : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨sqrtXᴴ, by rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem sqrtX_u.2⟩

/-- Sleator–Weinfurter 5-gate 2-qubit decomposition of the Toffoli (`CCX`) gate. -/
noncomputable def toffoliGates {q : ℕ} (c₁ c₂ tgt : Fin q)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ tgt) (h2t : c₂ ≠ tgt) : List (ElemGate q) :=
  [ ctrlGate c₂ tgt h2t sqrtX_u,
    cnotGate c₁ c₂ h12,
    ctrlGate c₂ tgt h2t sqrtX_adj_u,
    cnotGate c₁ c₂ h12,
    ctrlGate c₁ tgt h1t sqrtX_u ]

theorem toffoliGates_length {q : ℕ} (c₁ c₂ tgt : Fin q)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ tgt) (h2t : c₂ ≠ tgt) :
    (toffoliGates c₁ c₂ tgt h12 h1t h2t).length = 5 := by
  simp [toffoliGates]

theorem toffoliGates_mulVec {q : ℕ} (c₁ c₂ tgt : Fin q)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ tgt) (h2t : c₂ ≠ tgt)
    (v : Fin (2 ^ q) → ℂ) (r : Fin (2 ^ q)) :
    ((evalGateList (toffoliGates c₁ c₂ tgt h12 h1t h2t)).mulVec v) r =
      v (if bitsEquiv q r c₁ = 1 ∧ bitsEquiv q r c₂ = 1 then flipBit r tgt else r) := by
  simp only [toffoliGates, evalGateList_cons, evalGateList_nil, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]
  rw [ctrlGate_mulVec]
  have h1b : ∀ b : Fin 2, bitsEquiv q (setBit r tgt b) c₁ = bitsEquiv q r c₁ :=
    fun b ↦ bitsEquiv_setBit_of_ne r h1t b
  have h2b : ∀ b : Fin 2, bitsEquiv q (setBit r tgt b) c₂ = bitsEquiv q r c₂ :=
    fun b ↦ bitsEquiv_setBit_of_ne r h2t b
  by_cases hc2 : bitsEquiv q r c₂ = 1
  · simp only [hc2, ↓reduceIte, and_true]
    by_cases hc1 : bitsEquiv q r c₁ = 1
    · simp only [hc1, ↓reduceIte]
      have hfc2 : ∀ b : Fin 2, bitsEquiv q (flipBit (setBit r tgt b) c₂) c₂ = 0 := fun b ↦ by
        simp [h2b b, hc2]
      have h12' : ∀ b : Fin 2, bitsEquiv q (flipBit (setBit r tgt b) c₂) c₁ = 1 := fun b ↦ by
        simp [bitsEquiv_flipBit_of_ne _ h12, h1b b, hc1]
      have h_step : ∀ b : Fin 2,
          ((elemGateMatrix (cnotGate c₁ c₂ h12)).mulVec
            ((elemGateMatrix (ctrlGate c₂ tgt h2t sqrtX_adj_u)).mulVec
              ((elemGateMatrix (cnotGate c₁ c₂ h12)).mulVec
                ((elemGateMatrix (ctrlGate c₁ tgt h1t sqrtX_u)).mulVec v))))
            (setBit r tgt b) =
            ∑ b' : Fin 2, sqrtX b b' * v (setBit r tgt b') := fun b ↦ by
        rw [cnotGate_mulVec, h1b b]
        simp only [eq_true hc1, ↓reduceIte]
        rw [ctrlGate_mulVec, hfc2 b]
        simp only [Fin.isValue, zero_ne_one, ↓reduceIte, cnotGate_mulVec, h12' b,
          flipBit_flipBit, ctrlGate_mulVec, h1b, hc1, bitsEquiv_setBit_self]
        have hset : ∀ b' : Fin 2, setBit (setBit r tgt b) tgt b' = setBit r tgt b' :=
          fun b' ↦ by simp [setBit, Function.update_idem]
        simp [sqrtX_u, hset]
      simp_rw [h_step]
      have hsum : ∑ b : Fin 2, (sqrtX_u : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q r tgt) b *
          ∑ b' : Fin 2, sqrtX b b' * v (setBit r tgt b') =
          ∑ b' : Fin 2, (sqrtX * sqrtX) (bitsEquiv q r tgt) b' * v (setBit r tgt b') := by
        simp only [sqrtX_u, Fin.sum_univ_two, Matrix.mul_apply]
        ring
      rw [hsum, sqrtX_sq, Fin.sum_univ_two]
      rcases fin2_cases (bitsEquiv q r tgt) with ht | ht
      · have hf : flipBit r tgt = setBit r tgt 1 := by
          apply (bitsEquiv q).injective; ext i
          by_cases hi : i = tgt <;> simp [hi, ht]
        simp [pauliX_apply, ht, hf]
      · have hf : flipBit r tgt = setBit r tgt 0 := by
          apply (bitsEquiv q).injective; ext i
          by_cases hi : i = tgt <;> simp [hi, ht]
        simp [pauliX_apply, ht, hf]
    · simp only [hc1, ↓reduceIte]
      have h_step : ∀ b : Fin 2,
          ((elemGateMatrix (cnotGate c₁ c₂ h12)).mulVec
            ((elemGateMatrix (ctrlGate c₂ tgt h2t sqrtX_adj_u)).mulVec
              ((elemGateMatrix (cnotGate c₁ c₂ h12)).mulVec
                ((elemGateMatrix (ctrlGate c₁ tgt h1t sqrtX_u)).mulVec v))))
            (setBit r tgt b) =
            ∑ b' : Fin 2, sqrtXᴴ b b' * v (setBit r tgt b') := fun b ↦ by
        rw [cnotGate_mulVec, h1b b]
        simp only [eq_false hc1, ↓reduceIte]
        rw [ctrlGate_mulVec, h2b b]
        simp only [eq_true hc2, ↓reduceIte]
        rw [bitsEquiv_setBit_self]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        have hset : setBit (setBit r tgt b) tgt b' = setBit r tgt b' := by
          simp [setBit, Function.update_idem]
        rw [hset, cnotGate_mulVec, h1b b']
        simp only [eq_false hc1, ↓reduceIte]
        rw [ctrlGate_mulVec, h1b b']
        simp only [eq_false hc1, ↓reduceIte]
        rfl
      simp_rw [h_step]
      have hsum : ∑ b : Fin 2, (sqrtX_u : Matrix (Fin 2) (Fin 2) ℂ) (bitsEquiv q r tgt) b *
          ∑ b' : Fin 2, sqrtXᴴ b b' * v (setBit r tgt b') =
          ∑ b' : Fin 2, (sqrtX * sqrtXᴴ) (bitsEquiv q r tgt) b' * v (setBit r tgt b') := by
        simp only [sqrtX_u, Fin.sum_univ_two, Matrix.mul_apply]
        ring
      have hmul_one : sqrtX * sqrtXᴴ = 1 := by
        rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp sqrtX_u.2
      rw [hsum, hmul_one, Fin.sum_univ_two]
      rcases fin2_cases (bitsEquiv q r tgt) with ht | ht <;>
        · rw [ht]; simp only [Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
            one_mul, zero_mul, add_zero, zero_add]; rw [← ht, setBit_self]
  · simp only [hc2, ↓reduceIte, and_false, cnotGate_mulVec]
    by_cases hc1 : bitsEquiv q r c₁ = 1
    · simp only [hc1, ↓reduceIte]
      have hfc2 : bitsEquiv q (flipBit r c₂) c₂ = 1 := by
        have h0 : bitsEquiv q r c₂ = 0 := by
          rcases fin2_cases (bitsEquiv q r c₂) with h | h <;> simp_all
        simp [h0]
      have hfc1 : ∀ b : Fin 2, bitsEquiv q (setBit (flipBit r c₂) tgt b) c₁ = 1 := fun b ↦ by
        simp [bitsEquiv_setBit_of_ne _ h1t, bitsEquiv_flipBit_of_ne _ h12, hc1]
      have hfc1' : ∀ b : Fin 2,
          bitsEquiv q (flipBit (setBit (flipBit r c₂) tgt b) c₂) c₁ = 1 :=
        fun b ↦ by simp [bitsEquiv_flipBit_of_ne _ h12, hfc1 b]
      rw [ctrlGate_mulVec]
      simp only [eq_true hfc2, ↓reduceIte]
      have h_step : ∀ b : Fin 2,
          ((elemGateMatrix (cnotGate c₁ c₂ h12)).mulVec
            ((elemGateMatrix (ctrlGate c₁ tgt h1t sqrtX_u)).mulVec v))
            (setBit (flipBit r c₂) tgt b) =
            ∑ b' : Fin 2, sqrtX b b' * v (setBit r tgt b') := fun b ↦ by
        rw [cnotGate_mulVec]
        simp only [eq_true (hfc1 b), ↓reduceIte]
        rw [ctrlGate_mulVec]
        simp only [eq_true (hfc1' b), ↓reduceIte]
        rw [setBit_flipBit_comm r h2t.symm b, flipBit_flipBit, bitsEquiv_setBit_self]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        have hset : setBit (setBit r tgt b) tgt b' = setBit r tgt b' := by
          simp [setBit, Function.update_idem]
        simp [sqrtX_u, hset]
      simp_rw [h_step]
      have hsum : ∑ b : Fin 2, sqrtXᴴ (bitsEquiv q (flipBit r c₂) tgt) b *
          ∑ b' : Fin 2, sqrtX b b' * v (setBit r tgt b') =
          ∑ b' : Fin 2, (sqrtXᴴ * sqrtX) (bitsEquiv q r tgt) b' * v (setBit r tgt b') := by
        rw [bitsEquiv_flipBit_of_ne r h2t.symm]
        simp only [Fin.sum_univ_two, Matrix.mul_apply]
        ring
      have hmul_one : sqrtXᴴ * sqrtX = 1 := by
        rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp sqrtX_u.2
      dsimp only [sqrtX_adj_u]
      rw [hsum, hmul_one, Fin.sum_univ_two]
      rcases fin2_cases (bitsEquiv q r tgt) with ht | ht <;>
        · rw [ht]; simp only [Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
            one_mul, zero_mul, add_zero, zero_add]; rw [← ht, setBit_self]
    · simp only [eq_false hc1, ↓reduceIte]
      rw [ctrlGate_mulVec]; simp only [eq_false hc2, ↓reduceIte]
      rw [cnotGate_mulVec]; simp only [eq_false hc1, ↓reduceIte]
      rw [ctrlGate_mulVec]; simp only [eq_false hc1, ↓reduceIte]

/-! ### Uniformly Controlled `R_y` Rotations and Grover–Rudolph State Preparation -/

private noncomputable def ucrYGates {q : ℕ} : (d : ℕ) → (ctrls : Fin d → Fin q) →
    (target : Fin q) → (∀ i, ctrls i ≠ target) → ((Fin d → Fin 2) → ℝ) → List (ElemGate q)
  | 0, _, target, _, α => [ElemGate.single target (rotYU (α Fin.elim0))]
  | d + 1, ctrls, target, hct, α =>
    let c0 := ctrls 0
    let rest := Fin.tail ctrls
    let hrest : ∀ i, rest i ≠ target := fun i ↦ hct i.succ
    let hc0 : c0 ≠ target := hct 0
    let α₀ : (Fin d → Fin 2) → ℝ := fun v ↦ α (Fin.cons 0 v)
    let α₁ : (Fin d → Fin 2) → ℝ := fun v ↦ α (Fin.cons 1 v)
    let a : (Fin d → Fin 2) → ℝ := fun v ↦ (α₀ v + α₁ v) / 2
    let b : (Fin d → Fin 2) → ℝ := fun v ↦ (α₀ v - α₁ v) / 2
    [cnotGate c0 target hc0] ++ ucrYGates d rest target hrest b ++
      [cnotGate c0 target hc0] ++ ucrYGates d rest target hrest a

private lemma ucrYGates_length {q : ℕ} (d : ℕ) (ctrls : Fin d → Fin q) (target : Fin q)
    (hct : ∀ i, ctrls i ≠ target) (α : (Fin d → Fin 2) → ℝ) :
    (ucrYGates d ctrls target hct α).length + 2 ≤ 3 * 2 ^ d := by
  induction d with
  | zero => simp [ucrYGates]
  | succ d ih =>
    simp only [ucrYGates, List.length_append, List.length_singleton]
    have h1 := ih (Fin.tail ctrls) (fun i ↦ hct i.succ)
      (fun v ↦ (α (Fin.cons 0 v) - α (Fin.cons 1 v)) / 2)
    have h2 := ih (Fin.tail ctrls) (fun i ↦ hct i.succ)
      (fun v ↦ (α (Fin.cons 0 v) + α (Fin.cons 1 v)) / 2)
    rw [pow_succ']
    omega

private lemma ucrYGates_mulVec {q : ℕ} (d : ℕ) (ctrls : Fin d → Fin q) (target : Fin q)
    (hct : ∀ i, ctrls i ≠ target) (hc_inj : Function.Injective ctrls)
    (α : (Fin d → Fin 2) → ℝ) (v : Fin (2 ^ q) → ℂ) (r : Fin (2 ^ q)) :
    ((evalGateList (ucrYGates d ctrls target hct α)).mulVec v) r =
      ∑ t : Fin 2, rotY (α (fun i ↦ bitsEquiv q r (ctrls i))) (bitsEquiv q r target) t *
        v (setBit r target t) := by
  induction d generalizing v r with
  | zero =>
    simp only [ucrYGates, evalGateList_cons, evalGateList_nil, Matrix.mul_one]
    change ((singleGateMatrix target (rotY (α Fin.elim0))).mulVec v) r = _
    rw [singleGateMatrix_mulVec]
    have hα : (fun i : Fin 0 ↦ bitsEquiv q r (ctrls i)) = Fin.elim0 :=
      funext fun i ↦ Fin.elim0 i
    rw [hα]
  | succ d ih =>
    have hc_tail_inj : Function.Injective (Fin.tail ctrls) :=
      hc_inj.comp (Fin.succ_injective (n := d))
    let c0 := ctrls 0
    let rest := Fin.tail ctrls
    let hrest : ∀ i, rest i ≠ target := fun i ↦ hct i.succ
    let hc0 : c0 ≠ target := hct 0
    let α₀ : (Fin d → Fin 2) → ℝ := fun u ↦ α (Fin.cons 0 u)
    let α₁ : (Fin d → Fin 2) → ℝ := fun u ↦ α (Fin.cons 1 u)
    let a : (Fin d → Fin 2) → ℝ := fun u ↦ (α₀ u + α₁ u) / 2
    let b : (Fin d → Fin 2) → ℝ := fun u ↦ (α₀ u - α₁ u) / 2
    change ((evalGateList ([cnotGate c0 target hc0] ++ ucrYGates d rest target hrest b ++
      [cnotGate c0 target hc0] ++ ucrYGates d rest target hrest a)).mulVec v) r = _
    simp only [evalGateList_append, evalGateList_cons, evalGateList_nil,
      Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    let f_rest : Fin d → Fin 2 := fun i ↦ bitsEquiv q r (rest i)
    have hrest_set : ∀ t : Fin 2, (fun i : Fin d ↦ bitsEquiv q (setBit r target t) (rest i)) =
        f_rest := fun t ↦ funext fun i ↦ bitsEquiv_setBit_of_ne r (hrest i) t
    have hrest_flip : (fun i : Fin d ↦ bitsEquiv q (flipBit r target) (rest i)) = f_rest :=
      funext fun i ↦ bitsEquiv_flipBit_of_ne r (hrest i)
    have h_inner_x : ∀ (u : Fin (2 ^ q) → ℂ) (s : Fin (2 ^ q)),
        ((elemGateMatrix (cnotGate c0 target hc0)).mulVec
            ((evalGateList (ucrYGates d rest target hrest a)).mulVec u)) s =
          if bitsEquiv q s c0 = 1 then
            ∑ t : Fin 2, rotY (a (fun i ↦ bitsEquiv q s (rest i)))
              (bitsEquiv q (flipBit s target) target) t * u (setBit (flipBit s target) target t)
          else
            ∑ t : Fin 2, rotY (a (fun i ↦ bitsEquiv q s (rest i)))
              (bitsEquiv q s target) t * u (setBit s target t) := fun u s ↦ by
      rw [cnotGate_mulVec]
      split_ifs with hs
      · rw [ih rest hrest hc_tail_inj a u (flipBit s target)]
        have hf_flip : (fun i : Fin d ↦ bitsEquiv q (flipBit s target) (rest i)) =
            fun i : Fin d ↦ bitsEquiv q s (rest i) :=
          funext fun i ↦ bitsEquiv_flipBit_of_ne s (hrest i)
        rw [hf_flip]
      · exact ih rest hrest hc_tail_inj a u s
    rw [cnotGate_mulVec]
    by_cases hrc0 : bitsEquiv q r c0 = 1
    · simp only [eq_true hrc0, ↓reduceIte]
      rw [ih rest hrest hc_tail_inj b _ (flipBit r target), hrest_flip]
      have hsub : ∀ t : Fin 2, bitsEquiv q (setBit (flipBit r target) target t) c0 = 1 :=
        fun t ↦ by simpa [bitsEquiv_setBit_of_ne _ hc0, bitsEquiv_flipBit_of_ne _ hc0] using hrc0
      have h_eq : ∀ t : Fin 2,
          ((elemGateMatrix (cnotGate c0 target hc0)).mulVec
              ((evalGateList (ucrYGates d rest target hrest a)).mulVec v))
            (setBit (flipBit r target) target t) =
            ∑ t' : Fin 2, rotY (a f_rest) (1 - t) t' * v (setBit r target t') := fun t ↦ by
        rw [h_inner_x v (setBit (flipBit r target) target t)]
        simp only [eq_true (hsub t), ↓reduceIte]
        have hf_eq : (fun i : Fin d ↦ bitsEquiv q (setBit (flipBit r target) target t) (rest i)) =
            f_rest := funext fun i ↦ by simp [f_rest, bitsEquiv_setBit_of_ne _ (hrest i),
              bitsEquiv_flipBit_of_ne _ (hrest i)]
        have hbit : bitsEquiv q (flipBit (setBit (flipBit r target) target t) target) target =
            1 - t := by simp
        have hset : ∀ t' : Fin 2,
            setBit (flipBit (setBit (flipBit r target) target t) target) target t' =
              setBit r target t' := fun t' ↦ by
          apply (bitsEquiv q).injective; ext i
          by_cases hi : i = target
          · subst hi; simp
          · simp [hi]
        simp only [hf_eq, hbit, hset]
      simp_rw [h_eq]
      have hmat : ∀ (row col : Fin 2),
          ∑ t : Fin 2, rotY (b f_rest) (1 - row) t *
            rotY (a f_rest) (1 - t) col =
            (pauliX * rotY (b f_rest) * pauliX * rotY (a f_rest)) row col := by
        intro row col
        fin_cases row <;> fin_cases col <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX_apply] <;> ring
      have hprod : pauliX * rotY (b f_rest) * pauliX * rotY (a f_rest) = rotY (α₁ f_rest) := by
        rw [pauliX_mul_rotY_mul_pauliX, ← rotY_add]
        congr 1; dsimp [a, b]; ring
      have hcons : (fun i : Fin (d + 1) ↦ bitsEquiv q r (ctrls i)) = Fin.cons 1 f_rest := by
        funext i
        refine Fin.cases ?_ (fun j ↦ rfl) i
        dsimp only [c0] at hrc0
        exact hrc0
      rw [hcons, bitsEquiv_flipBit_self]
      change ∑ t : Fin 2, rotY (b f_rest) (1 - bitsEquiv q r target) t *
          ∑ t' : Fin 2, rotY (a f_rest) (1 - t) t' * v (setBit r target t') =
        ∑ t' : Fin 2, rotY (α₁ f_rest) (bitsEquiv q r target) t' * v (setBit r target t')
      have h0 := hmat (bitsEquiv q r target) 0
      have h1 := hmat (bitsEquiv q r target) 1
      rw [hprod] at h0 h1
      simp only [Fin.sum_univ_two] at h0 h1 ⊢
      rw [← h0, ← h1]
      ring
    · simp only [eq_false hrc0, ↓reduceIte]
      have hrc0_0 : bitsEquiv q r c0 = 0 := by
        rcases fin2_cases (bitsEquiv q r c0) with h | h <;> simp_all
      rw [ih rest hrest hc_tail_inj b _ r]
      have hsub : ∀ t : Fin 2, bitsEquiv q (setBit r target t) c0 = 0 :=
        fun t ↦ by simp [bitsEquiv_setBit_of_ne _ hc0, hrc0_0]
      have h_eq : ∀ t : Fin 2,
          ((elemGateMatrix (cnotGate c0 target hc0)).mulVec
              ((evalGateList (ucrYGates d rest target hrest a)).mulVec v)) (setBit r target t) =
            ∑ t' : Fin 2, rotY (a f_rest) t t' * v (setBit r target t') := fun t ↦ by
        rw [h_inner_x v (setBit r target t)]
        simp only [hsub t, Fin.isValue, zero_ne_one, ↓reduceIte, hrest_set t,
          bitsEquiv_setBit_self]
        refine Finset.sum_congr rfl fun t' _ ↦ ?_
        simp [setBit, Function.update_idem]
      simp_rw [h_eq]
      have hcons : (fun i : Fin (d + 1) ↦ bitsEquiv q r (ctrls i)) = Fin.cons 0 f_rest := by
        funext i
        refine Fin.cases ?_ (fun j ↦ rfl) i
        dsimp only [c0] at hrc0_0
        exact hrc0_0
      rw [hcons]
      have hprod : rotY (b f_rest) * rotY (a f_rest) = rotY (α₀ f_rest) := by
        rw [← rotY_add]; congr 1; dsimp [a, b]; ring
      change ∑ t : Fin 2, rotY (b f_rest) (bitsEquiv q r target) t *
          ∑ t' : Fin 2, rotY (a f_rest) t t' * v (setBit r target t') =
        ∑ t' : Fin 2, rotY (α₀ f_rest) (bitsEquiv q r target) t' * v (setBit r target t')
      rw [← hprod]
      simp only [Fin.sum_univ_two, Matrix.mul_apply]
      ring

/-- Grover–Rudolph state-preparation gate list on `b` distinct qubits `regs` for probability
distribution `p : Fin (2 ^ b) → ℝ`. -/
noncomputable def groverRudolphGates {q : ℕ} : (b : ℕ) → (regs : Fin b → Fin q) →
    (Function.Injective regs) → (Fin (2 ^ b) → ℝ) → List (ElemGate q)
  | 0, _, _, _ => []
  | b + 1, regs, hinj, p =>
    let q_marg : Fin (2 ^ b) → ℝ := fun a ↦
      p ⟨2 * a.1, by rw [pow_succ']; omega⟩ + p ⟨2 * a.1 + 1, by rw [pow_succ']; omega⟩
    let ang : (Fin b → Fin 2) → ℝ := fun u ↦
      let a := (bitsEquiv b).symm u
      let w0 := p ⟨2 * a.1, by rw [pow_succ']; omega⟩
      let qa := q_marg a
      if qa = 0 then 0 else -Real.arccos (Real.sqrt (w0 / qa))
    let rest := Fin.tail regs
    let hrest_inj : Function.Injective rest := hinj.comp (Fin.succ_injective (n := b))
    let hne : ∀ i : Fin b, rest i ≠ regs 0 := fun i h ↦ Fin.succ_ne_zero i (hinj h)
    ucrYGates b rest (regs 0) hne ang ++ groverRudolphGates b rest hrest_inj q_marg

@[simp]
theorem groverRudolphGates_zero {q : ℕ} (regs : Fin 0 → Fin q)
    (hinj : Function.Injective regs) (p : Fin (2 ^ 0) → ℝ) :
    groverRudolphGates 0 regs hinj p = [] := by simp [groverRudolphGates]

theorem groverRudolphGates_length {q : ℕ} (b : ℕ) (regs : Fin b → Fin q)
    (hinj : Function.Injective regs) (p : Fin (2 ^ b) → ℝ) :
    (groverRudolphGates b regs hinj p).length ≤ 3 * 2 ^ b := by
  induction b with
  | zero => simp [groverRudolphGates]
  | succ b ih =>
    simp only [groverRudolphGates, List.length_append]
    calc _ ≤ 3 * 2 ^ b + 3 * 2 ^ b := add_le_add
          (le_trans (Nat.le_add_right _ 2) (ucrYGates_length _ _ _ _ _)) (ih _ _ _)
      _ = 3 * 2 ^ (b + 1) := by rw [pow_succ']; ring

private lemma groverRudolph_angle_eval {w0 w1 : ℝ} (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) :
    let q := w0 + w1
    let θ := if q = 0 then 0 else -Real.arccos (Real.sqrt (w0 / q))
    (Real.sqrt q * Real.cos θ = Real.sqrt w0) ∧
      (Real.sqrt q * (-Real.sin θ) = Real.sqrt w1) := by
  dsimp only
  by_cases hq : w0 + w1 = 0
  · have hw0_0 : w0 = 0 := by linarith
    have hw1_0 : w1 = 0 := by linarith
    simp [hw0_0, hw1_0]
  · have hq_pos : 0 < w0 + w1 := by positivity
    simp only [hq, ↓reduceIte]
    have hratio_nn : 0 ≤ w0 / (w0 + w1) := by positivity
    have hratio_le : w0 / (w0 + w1) ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
    have hsq_le : Real.sqrt (w0 / (w0 + w1)) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hratio_le
    have hcos : Real.cos (-Real.arccos (Real.sqrt (w0 / (w0 + w1)))) =
        Real.sqrt (w0 / (w0 + w1)) := by
      rw [Real.cos_neg, Real.cos_arccos (by linarith [Real.sqrt_nonneg (w0 / (w0 + w1))]) hsq_le]
    have hsin_nn : 0 ≤ -Real.sin (-Real.arccos (Real.sqrt (w0 / (w0 + w1)))) := by
      rw [Real.sin_neg, neg_neg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have hsin_sq : (-Real.sin (-Real.arccos (Real.sqrt (w0 / (w0 + w1))))) ^ 2 =
        w1 / (w0 + w1) := by
      have h1 : (-Real.sin (-Real.arccos (Real.sqrt (w0 / (w0 + w1))))) ^ 2 =
          1 - Real.cos (-Real.arccos (Real.sqrt (w0 / (w0 + w1)))) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (-Real.arccos (Real.sqrt (w0 / (w0 + w1))))]
      rw [h1, hcos, Real.sq_sqrt hratio_nn]
      field_simp [hq_pos.ne']
      ring
    have hsin : -Real.sin (-Real.arccos (Real.sqrt (w0 / (w0 + w1)))) =
        Real.sqrt (w1 / (w0 + w1)) := by
      rw [← Real.sqrt_sq hsin_nn, hsin_sq]
    constructor
    · rw [hcos, ← Real.sqrt_mul hq_pos.le, mul_div_cancel₀ _ hq_pos.ne']
    · rw [hsin, ← Real.sqrt_mul hq_pos.le, mul_div_cancel₀ _ hq_pos.ne']

theorem groverRudolphGates_mulVec_basis {q : ℕ} (b : ℕ) (regs : Fin b → Fin q)
    (hinj : Function.Injective regs) (p : Fin (2 ^ b) → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hsum : ∑ a : Fin (2 ^ b), p a = 1) (v : Fin (2 ^ q) → ℂ)
    (hv : ∀ s, v s ≠ 0 → ∀ i : Fin b, bitsEquiv q s (regs i) = 0) (r : Fin (2 ^ q)) :
    ((evalGateList (groverRudolphGates b regs hinj p)).mulVec v) r =
      (Real.sqrt (p (regVal regs r)) : ℂ) *
        v ((bitsEquiv q).symm (fun k ↦ if k ∈ Set.range regs then 0 else bitsEquiv q r k)) := by
  induction b generalizing v r with
  | zero =>
    simp only [groverRudolphGates, evalGateList_nil, Matrix.one_mulVec]
    have hreg : regVal regs r = 0 := Fin.ext (by have := (regVal regs r).2; simp at this; omega)
    have hp0 : p 0 = 1 := by simpa using hsum
    have hset : (bitsEquiv q).symm (fun k ↦ if k ∈ Set.range regs then 0 else bitsEquiv q r k) =
        r := by
      apply (bitsEquiv q).injective
      ext k
      simp [Set.range_eq_empty]
    rw [hreg, hp0, Real.sqrt_one, Complex.ofReal_one, one_mul, hset]
  | succ b ih =>
    simp only [groverRudolphGates, evalGateList_append, ← Matrix.mulVec_mulVec]
    let q_marg : Fin (2 ^ b) → ℝ := fun a ↦
      p ⟨2 * a.1, by rw [pow_succ']; omega⟩ + p ⟨2 * a.1 + 1, by rw [pow_succ']; omega⟩
    let rest := Fin.tail regs
    have hrest_inj : Function.Injective rest := hinj.comp (Fin.succ_injective (n := b))
    have hne : ∀ i : Fin b, rest i ≠ regs 0 := fun i h ↦ Fin.succ_ne_zero i (hinj h)
    have hq_nn : ∀ a : Fin (2 ^ b), 0 ≤ q_marg a := fun a ↦ add_nonneg (hp _) (hp _)
    have hq_sum : ∑ a : Fin (2 ^ b), q_marg a = 1 := by
      let e2 : Fin (2 ^ b) × Fin 2 ≃ Fin (2 ^ (b + 1)) :=
        { toFun := fun ⟨a, t⟩ ↦ ⟨2 * a.1 + t.1, by rw [pow_succ']; omega⟩
          invFun := fun s ↦ (⟨s.1 / 2, by rw [pow_succ'] at s; omega⟩,
            ⟨s.1 % 2, Nat.mod_lt _ (by norm_num)⟩)
          left_inv := fun ⟨a, t⟩ ↦ by ext <;> simp <;> omega
          right_inv := fun s ↦ by ext; simp; omega }
      rw [← hsum, ← Equiv.sum_comp e2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [q_marg, Fin.sum_univ_two, e2]
    have hv_rest : ∀ s, v s ≠ 0 → ∀ i : Fin b, bitsEquiv q s (rest i) = 0 :=
      fun s hs i ↦ hv s hs i.succ
    let w := (evalGateList (groverRudolphGates b rest hrest_inj q_marg)).mulVec v
    rw [ucrYGates_mulVec b rest (regs 0) hne hrest_inj _ w r]
    have hw_eval : ∀ s' : Fin (2 ^ q),
        w s' = (Real.sqrt (q_marg (regVal rest s')) : ℂ) *
          v ((bitsEquiv q).symm (fun k ↦ if k ∈ Set.range rest then 0 else bitsEquiv q s' k)) :=
      fun s' ↦ ih rest hrest_inj q_marg hq_nn hq_sum v hv_rest s'
    have hw1 : w (setBit r (regs 0) 1) = 0 := by
      rw [hw_eval]
      let z1 := (bitsEquiv q).symm
        (fun k ↦ if k ∈ Set.range rest then 0 else bitsEquiv q (setBit r (regs 0) 1) k)
      have hz1_0 : bitsEquiv q z1 (regs 0) = 1 := by
        have hnot : ¬ ∃ i : Fin b, rest i = regs 0 := fun ⟨i, hi⟩ ↦ hne i hi
        simp [z1, hnot]
      have hv0 : v z1 = 0 := by
        by_contra hne_v
        have := hv z1 hne_v 0
        rw [hz1_0] at this
        exact one_ne_zero (congr_arg Fin.val this)
      change (Real.sqrt (q_marg (regVal rest (setBit r (regs 0) 1))) : ℂ) * v z1 = 0
      rw [hv0, mul_zero]
    rw [Fin.sum_univ_two, hw1, mul_zero, add_zero, hw_eval]
    have hreg_rest : regVal rest (setBit r (regs 0) 0) = regVal rest r := by
      apply (bitsEquiv b).injective; ext i
      simp [regVal, bitsEquiv_setBit_of_ne r (hne i)]
    have hz0 : (bitsEquiv q).symm
        (fun k ↦ if k ∈ Set.range rest then 0 else bitsEquiv q (setBit r (regs 0) 0) k) =
        (bitsEquiv q).symm (fun k ↦ if k ∈ Set.range regs then 0 else bitsEquiv q r k) := by
      apply (bitsEquiv q).injective
      ext k
      simp only [Equiv.apply_symm_apply]
      by_cases hk0 : k = regs 0
      · subst hk0
        have hnot : ¬ ∃ i : Fin b, rest i = regs 0 := fun ⟨i, hi⟩ ↦ hne i hi
        simp [hnot]
      · have hiff : k ∈ Set.range rest ↔ k ∈ Set.range regs := by
          constructor
          · rintro ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩
          · rintro ⟨i, hi⟩
            refine Fin.cases (fun h ↦ absurd h.symm hk0) (fun j h ↦ ⟨j, h⟩) i hi
        by_cases hk_rest : k ∈ Set.range rest
        · have hk_regs := hiff.mp hk_rest
          simp [hk_rest, hk_regs]
        · have hk_regs : k ∉ Set.range regs := fun h ↦ hk_rest (hiff.mpr h)
          simp [hk_rest, hk_regs, bitsEquiv_setBit_of_ne r hk0]
    rw [hreg_rest, hz0]
    let a : Fin (2 ^ b) := regVal rest r
    have hpair := groverRudolph_angle_eval
      (hp ⟨2 * a.1, by rw [pow_succ']; omega⟩)
      (hp ⟨2 * a.1 + 1, by rw [pow_succ']; omega⟩)
    dsimp only at hpair
    have hang_eq : (fun i ↦ bitsEquiv q r (rest i)) = bitsEquiv b a := by
      ext i; simp [a]
    have hreg_bit : ∀ (bit : Fin 2), bitsEquiv q r (regs 0) = bit →
        regVal regs r = ⟨2 * a.1 + bit.1,
          by rw [pow_succ']; have := a.2; have := bit.2; omega⟩ := by
      intro bit hbit
      apply (bitsEquiv (b + 1)).injective
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [bitsEquiv_regVal, hbit]
        apply Fin.ext
        dsimp only [bitsEquiv, Equiv.coe_fn_mk, Fin.cases_zero]
        have := bit.2
        omega
      · simp only [bitsEquiv_regVal]
        have hdiv : (2 * a.1 + bit.1) / 2 = a.1 := by have := bit.2; omega
        have hlt : 2 * a.1 + bit.1 < 2 ^ (b + 1) := by
          rw [pow_succ']; have := a.2; have := bit.2; omega
        have hfin : (⟨(2 * a.1 + bit.1) / 2, div_two_lt_pow hlt⟩ : Fin (2 ^ b)) = a :=
          Fin.ext hdiv
        dsimp only [bitsEquiv, Equiv.coe_fn_mk, Fin.cases_succ]
        rw [hfin]
        exact congr_fun hang_eq j
    rcases fin2_cases (bitsEquiv q r (regs 0)) with hbit | hbit
    · have h00 : rotY (if q_marg a = 0 then 0
          else -Real.arccos (Real.sqrt (p ⟨2 * a.1, by rw [pow_succ']; omega⟩ / q_marg a))) 0 0 =
          (Real.cos (if q_marg a = 0 then 0 else -Real.arccos
            (Real.sqrt (p ⟨2 * a.1, by rw [pow_succ']; omega⟩ / q_marg a))) : ℂ) :=
        rotY_apply_00 _
      rw [hreg_bit 0 hbit, hbit]
      simp only [hang_eq, Equiv.symm_apply_apply]
      rw [h00, ← mul_assoc, ← Complex.ofReal_mul]
      have hmul_c : Real.cos (if q_marg a = 0 then 0 else -Real.arccos
          (Real.sqrt (p ⟨2 * a.1, by rw [pow_succ']; omega⟩ / q_marg a))) *
          Real.sqrt (q_marg (regVal rest r)) =
          Real.sqrt (p ⟨2 * a.1 + (0 : Fin 2).1, by rw [pow_succ']; omega⟩) := by
        rw [mul_comm]
        exact hpair.1
      rw [hmul_c]
    · have h10 : rotY (if q_marg a = 0 then 0
          else -Real.arccos (Real.sqrt (p ⟨2 * a.1, by rw [pow_succ']; omega⟩ / q_marg a))) 1 0 =
          -(Real.sin (if q_marg a = 0 then 0 else -Real.arccos
            (Real.sqrt (p ⟨2 * a.1, by rw [pow_succ']; omega⟩ / q_marg a))) : ℂ) :=
        rotY_apply_10 _
      rw [hreg_bit 1 hbit, hbit]
      simp only [hang_eq, Equiv.symm_apply_apply]
      rw [h10, ← Complex.ofReal_neg, ← mul_assoc, ← Complex.ofReal_mul]
      have hmul_s : -Real.sin (if q_marg a = 0 then 0 else -Real.arccos
          (Real.sqrt (p ⟨2 * a.1, by rw [pow_succ']; omega⟩ / q_marg a))) *
          Real.sqrt (q_marg (regVal rest r)) =
          Real.sqrt (p ⟨2 * a.1 + (1 : Fin 2).1, by rw [pow_succ']; omega⟩) := by
        rw [mul_comm]
        exact hpair.2
      rw [hmul_s]

end Papers.arxiv_2411_19152

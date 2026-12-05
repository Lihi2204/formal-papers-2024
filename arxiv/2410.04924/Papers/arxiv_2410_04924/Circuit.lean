module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningxiang Chen, Meng Li, Xiaoming Sun,
   "Quantum Walk Search on Complete Multipartite Graph with Multiple Marked Vertices",
   arXiv:2410.04924, https://arxiv.org/abs/2410.04924. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04924.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quantum Circuit Implementation Identities (Section 6)

This module formalizes the binary-register encoding and quantum circuit decompositions of Section 6
of Chen, Li, and Sun (`arXiv:2410.04924`, `main.tex:966-1067`):

## Main definitions

- `dartEncodeEquiv`: bijection `(completeEquipartiteGraph M N).Dart ≃ (Fin M × Fin N) ×
  (Fin (M - 1) × Fin N)` encoding neighbor-subset indices by skipping the current subset
  (`main.tex:982-987`).
- `encodedShiftPerm`, `encodedShiftMatrix`: encoded shift permutation and matrix
  (`main.tex:992-996`).
- `encodedCoinBlock`: `(M - 1)N × (M - 1)N` coin block `C_0(α)` (`main.tex:1024-1028`).
- `hadamardTensor`, `zeroPhaseGate`: `k`-qubit Hadamard transform `H^{⊗ k}` and controlled-phase
  gate `(1 - e^{-iα}) |0⟩⟨0| - I` on `Fin k → Bool`.
- `ancillaOracle`, `rzGate`, `ancillaQueryCircuit`: ancilla-based phase-kickback implementation of
  `Q(β)` (`main.tex:1053-1060`).

## Main results

- `dartEncodeEquiv_symm`: exact shift formula in the skipped-subset encoding.
- `shiftMatrix_reindex_dartEncodeEquiv`: `S` conjugates to `encodedShiftMatrix`.
- `coinMatrix_reindex_dartEncodeEquiv`: `C(α)` conjugates to `I ⊗ C_0(α)`.
- `hadamardTensor_mul_self`, `hadamardTensor_mem_unitaryGroup`, `hadamardTensor_coin_conj`:
  `H^{⊗ k} ((1 - e^{-iα}) |0⟩⟨0| - I) H^{⊗ k} = (1 - e^{-iα}) |s⟩⟨s| - I`.
- `ancillaQueryCircuit_mem_unitaryGroup`, `ancillaQueryCircuit_apply_zero`: exact ancilla
  phase-kickback and uncomputation identity `Q_anc (I ⊗ R_z(β)) Q_anc (|ψ⟩ ⊗ |0⟩) =
  (Q(β)|ψ⟩) ⊗ |0⟩`.
-/

public section

namespace Papers.arxiv_2410_04924

open Complex SimpleGraph
open scoped BigOperators Matrix Kronecker

section RegisterEncoding

/-- Bijection between darts of `completeEquipartiteGraph M N` and encoded position-coin register
pairs `(q_u, p_u), (q'_v, p_v)` where the subset containing `u` is skipped in the coin register
(`main.tex:982-987`). -/
def dartEncodeEquiv (M N : ℕ) :
    (completeEquipartiteGraph M N).Dart ≃ (Fin M × Fin N) × (Fin (M - 1) × Fin N) where
  toFun d :=
    let q_u := d.fst.1
    let p_u := d.fst.2
    let q_v := d.snd.1
    let p_v := d.snd.2
    have hne : q_u.val ≠ q_v.val := fun h ↦ d.adj (Fin.ext h)
    let q_enc : Fin (M - 1) :=
      if h : q_v.val < q_u.val then ⟨q_v.val, by omega⟩ else ⟨q_v.val - 1, by omega⟩
    ((q_u, p_u), (q_enc, p_v))
  invFun x :=
    let q_u := x.1.1
    let p_u := x.1.2
    let q_v := x.2.1
    let p_v := x.2.2
    let q_dec : Fin M :=
      if h : q_v.val < q_u.val then ⟨q_v.val, by omega⟩ else ⟨q_v.val + 1, by omega⟩
    have hadj : (completeEquipartiteGraph M N).Adj (q_u, p_u) (q_dec, p_v) := by
      change q_u ≠ q_dec
      intro hEq
      have hval := congrArg Fin.val hEq
      dsimp only [q_dec] at hval
      by_cases h : q_v.val < q_u.val
      · simp only [h, ↓reduceDIte] at hval; omega
      · simp only [h, ↓reduceDIte] at hval; omega
    ⟨((q_u, p_u), (q_dec, p_v)), hadj⟩
  left_inv d := by
    rcases d with ⟨⟨⟨⟨q_u, hqu⟩, p_u⟩, ⟨⟨q_v, hqv⟩, p_v⟩⟩, hadj⟩
    have hne : q_u ≠ q_v := fun h ↦ hadj (Fin.ext h)
    apply Dart.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · apply Fin.ext
        by_cases h : q_v < q_u
        · simp [h]
        · have hlt : ¬(q_v - 1 < q_u) := by omega
          simp [h, hlt]; omega
      · rfl
  right_inv x := by
    rcases x with ⟨⟨⟨q_u, hqu⟩, p_u⟩, ⟨⟨q_v, hqv⟩, p_v⟩⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · apply Fin.ext
        by_cases h : q_v < q_u
        · simp [h]
        · have hlt : ¬(q_v + 1 < q_u) := by omega
          simp [h, hlt]
      · rfl

theorem dartEncodeEquiv_fst (M N : ℕ) (d : (completeEquipartiteGraph M N).Dart) :
    (dartEncodeEquiv M N d).1 = d.fst := by
  rfl

theorem dartEncodeEquiv_symm_fst (M N : ℕ)
    (x : (Fin M × Fin N) × (Fin (M - 1) × Fin N)) :
    ((dartEncodeEquiv M N).symm x).fst = x.1 := by
  rfl

/-- Shift permutation on encoded position-coin register states (`main.tex:992-996`). -/
def encodedShiftPerm (M N : ℕ) :
    Equiv.Perm ((Fin M × Fin N) × (Fin (M - 1) × Fin N)) where
  toFun x :=
    let q_u := x.1.1
    let p_u := x.1.2
    let q_v := x.2.1
    let p_v := x.2.2
    if h : q_u.val ≤ q_v.val then
      ((⟨q_v.val + 1, by omega⟩, p_v), (⟨q_u.val, by omega⟩, p_u))
    else
      ((⟨q_v.val, by omega⟩, p_v), (⟨q_u.val - 1, by omega⟩, p_u))
  invFun x :=
    let q_u := x.1.1
    let p_u := x.1.2
    let q_v := x.2.1
    let p_v := x.2.2
    if h : q_u.val ≤ q_v.val then
      ((⟨q_v.val + 1, by omega⟩, p_v), (⟨q_u.val, by omega⟩, p_u))
    else
      ((⟨q_v.val, by omega⟩, p_v), (⟨q_u.val - 1, by omega⟩, p_u))
  left_inv x := by
    rcases x with ⟨⟨⟨q_u, hqu⟩, p_u⟩, ⟨⟨q_v, hqv⟩, p_v⟩⟩
    by_cases h : q_u ≤ q_v
    · have h2 : ¬(q_v + 1 ≤ q_u) := by omega
      simp [h, h2]
    · have h2 : q_v ≤ q_u - 1 := by omega
      simp [h, h2]; omega
  right_inv x := by
    rcases x with ⟨⟨⟨q_u, hqu⟩, p_u⟩, ⟨⟨q_v, hqv⟩, p_v⟩⟩
    by_cases h : q_u ≤ q_v
    · have h2 : ¬(q_v + 1 ≤ q_u) := by omega
      simp [h, h2]
    · have h2 : q_v ≤ q_u - 1 := by omega
      simp [h, h2]; omega

theorem encodedShiftPerm_involutive (M N : ℕ)
    (x : (Fin M × Fin N) × (Fin (M - 1) × Fin N)) :
    encodedShiftPerm M N (encodedShiftPerm M N x) = x :=
  (encodedShiftPerm M N).left_inv x

theorem dartEncodeEquiv_symm_dart (M N : ℕ) (d : (completeEquipartiteGraph M N).Dart) :
    dartEncodeEquiv M N d.symm = encodedShiftPerm M N (dartEncodeEquiv M N d) := by
  rcases d with ⟨⟨⟨⟨q_u, hqu⟩, p_u⟩, ⟨⟨q_v, hqv⟩, p_v⟩⟩, hadj⟩
  have hne : q_u ≠ q_v := fun h ↦ hadj (Fin.ext h)
  dsimp only [dartEncodeEquiv, encodedShiftPerm, Equiv.coe_fn_mk, Dart.symm]
  by_cases h : q_v < q_u
  · have h1 : ¬(q_u < q_v) := by omega
    have h2 : ¬(q_u ≤ q_v) := by omega
    simp [h, h1, h2]
  · have h1 : q_u < q_v := by omega
    have h2 : q_u ≤ q_v - 1 := by omega
    simp [h, h1, h2]; omega

/-- Encoded shift matrix on `(Fin M × Fin N) × (Fin (M - 1) × Fin N)`. -/
def encodedShiftMatrix (M N : ℕ) :
    Matrix ((Fin M × Fin N) × (Fin (M - 1) × Fin N))
      ((Fin M × Fin N) × (Fin (M - 1) × Fin N)) ℂ :=
  Matrix.of fun a b ↦ if a = encodedShiftPerm M N b then 1 else 0

theorem shiftMatrix_reindex_dartEncodeEquiv (M N : ℕ) :
    Matrix.reindex (dartEncodeEquiv M N) (dartEncodeEquiv M N)
        (shiftMatrix (completeEquipartiteGraph M N)) =
      encodedShiftMatrix M N := by
  ext a b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, shiftMatrix_apply]
  unfold encodedShiftMatrix
  rw [Matrix.of_apply]
  have hiff : (dartEncodeEquiv M N).symm a = ((dartEncodeEquiv M N).symm b).symm ↔
      a = encodedShiftPerm M N b := by
    constructor
    · intro h
      have h' := congrArg (dartEncodeEquiv M N) h
      rw [Equiv.apply_symm_apply, dartEncodeEquiv_symm_dart, Equiv.apply_symm_apply] at h'
      exact h'
    · intro h
      apply (dartEncodeEquiv M N).injective
      rw [Equiv.apply_symm_apply, dartEncodeEquiv_symm_dart, Equiv.apply_symm_apply]
      exact h
  by_cases h : a = encodedShiftPerm M N b
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]

/-- The `(M - 1)N × (M - 1)N` coin-register block `C_0(α) = (1 - e^{-iα}) |s⟩⟨s| - I`
(`main.tex:1024-1028`). -/
noncomputable def encodedCoinBlock (M N : ℕ) (α : ℝ) :
    Matrix (Fin (M - 1) × Fin N) (Fin (M - 1) × Fin N) ℂ :=
  (1 - Complex.exp (-Complex.I * (α : ℂ))) •
      Matrix.of (fun _ _ ↦ ((((M - 1) * N : ℕ) : ℂ))⁻¹) - 1

/-- Reindexing `coinMatrix` by `dartEncodeEquiv` yields the exact tensor product `I ⊗ C_0(α)`
(`main.tex:1024-1028`). -/
theorem coinMatrix_reindex_dartEncodeEquiv (M N : ℕ) (α : ℝ) :
    Matrix.reindex (dartEncodeEquiv M N) (dartEncodeEquiv M N)
        (coinMatrix (completeEquipartiteGraph M N) α) =
      (1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) ⊗ₖ encodedCoinBlock M N α := by
  ext a b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, coinMatrix_apply, Matrix.kronecker_apply,
    Matrix.one_apply, dartEncodeEquiv_symm_fst, dartEncodeEquiv_symm_fst,
    SimpleGraph.degree_completeEquipartiteGraph]
  unfold encodedCoinBlock
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h1 : a.1 = b.1
  · rw [ite_eq_left h1, ite_eq_left h1, one_mul]
    have hiff : (dartEncodeEquiv M N).symm a = (dartEncodeEquiv M N).symm b ↔ a.2 = b.2 := by
      rw [Equiv.apply_eq_iff_eq]
      exact ⟨fun h ↦ congrArg Prod.snd h, fun h2 ↦ Prod.ext h1 h2⟩
    by_cases h2 : a.2 = b.2
    · rw [ite_eq_left (hiff.mpr h2), ite_eq_left h2]
    · rw [ite_eq_right (fun h ↦ h2 (hiff.mp h)), ite_eq_right h2]
  · have hne : (dartEncodeEquiv M N).symm a ≠ (dartEncodeEquiv M N).symm b := fun h ↦
      h1 (congrArg Prod.fst ((dartEncodeEquiv M N).symm.injective h))
    rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right hne, mul_zero, sub_zero, zero_mul]

end RegisterEncoding

section HadamardDecomposition

/-- The `k`-qubit Hadamard transform `H^{⊗ k}` acting on `Fin k → Bool`. -/
noncomputable def hadamardTensor (k : ℕ) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  Matrix.of fun x y ↦
    (((Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ))⁻¹ *
      (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin k ↦ x i && y i).card

/-- The controlled phase shift `(1 - e^{-iα}) |0⟩⟨0| - I` on `k` qubits (`main.tex:1026`). -/
noncomputable def zeroPhaseGate (k : ℕ) (α : ℝ) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  (1 - Complex.exp (-Complex.I * (α : ℂ))) •
      Matrix.of (fun x y : Fin k → Bool ↦
        if x = (fun _ ↦ false) ∧ y = (fun _ ↦ false) then (1 : ℂ) else 0) - 1

theorem star_hadamardTensor (k : ℕ) : star (hadamardTensor k) = hadamardTensor k := by
  ext x y
  rw [Matrix.star_apply]
  unfold hadamardTensor
  rw [Matrix.of_apply, Matrix.of_apply, star_mul', star_pow, star_neg, star_one,
    Complex.star_def, map_inv₀, Complex.conj_ofReal, mul_comm]
  have hcard : (Finset.univ.filter fun i : Fin k ↦ y i && x i).card =
      (Finset.univ.filter fun i : Fin k ↦ x i && y i).card := by
    congr 1; ext i; simp [Bool.and_comm]
  rw [hcard, mul_comm]

private lemma sum_neg_one_pow_xor (k : ℕ) (x z : Fin k → Bool) :
    (∑ y : Fin k → Bool,
      (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin k ↦ x i && y i).card *
      (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin k ↦ y i && z i).card) =
    if x = z then ((2 ^ k : ℕ) : ℂ) else 0 := by
  have hterm : ∀ y : Fin k → Bool,
      (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin k ↦ x i && y i).card *
      (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin k ↦ y i && z i).card =
      ∏ i : Fin k, if y i then (if x i = z i then (1 : ℂ) else -1) else 1 := by
    intro y
    have hpow : ∀ f : Fin k → Bool,
        (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin k ↦ f i = true).card =
        ∏ i : Fin k, if f i then (-1 : ℂ) else 1 := fun f ↦ by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hpow (fun i ↦ x i && y i), hpow (fun i ↦ y i && z i), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases x i <;> cases y i <;> cases z i <;> norm_num
  simp_rw [hterm]
  have hps : (∑ y : Fin k → Bool,
      ∏ i : Fin k, if y i = true then (if x i = z i then (1 : ℂ) else -1) else 1) =
      ∏ i : Fin k, ∑ b : Bool, if b = true then (if x i = z i then (1 : ℂ) else -1) else 1 :=
    (Fintype.prod_sum fun (i : Fin k) (b : Bool) ↦
      if b = true then (if x i = z i then (1 : ℂ) else -1) else 1).symm
  rw [hps]
  have hfactor : ∀ i : Fin k,
      (∑ b : Bool, if b then (if x i = z i then (1 : ℂ) else -1) else 1) =
      if x i = z i then 2 else 0 := fun i ↦ by
    rw [Fintype.sum_bool]
    by_cases h : x i = z i <;> simp [h]; norm_num
  simp_rw [hfactor]
  by_cases hxz : x = z
  · subst hxz
    simp [Finset.prod_const]
  · rw [ite_eq_right hxz]
    have hex : ∃ i : Fin k, x i ≠ z i := by
      by_contra hall
      push Not at hall
      exact hxz (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem hadamardTensor_mul_self (k : ℕ) : hadamardTensor k * hadamardTensor k = 1 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  unfold hadamardTensor
  simp only [Matrix.of_apply]
  have hpull :
      (∑ y : Fin k → Bool,
        (((Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ))⁻¹ *
          (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin k ↦ x i && y i).card *
        ((((Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ))⁻¹ *
          (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin k ↦ y i && z i).card)) =
      (((2 ^ k : ℕ) : ℂ))⁻¹ *
        ∑ y : Fin k → Bool,
          (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin k ↦ x i && y i).card *
          (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin k ↦ y i && z i).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hsq : (((Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ))⁻¹ *
        (((Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ))⁻¹ = (((2 ^ k : ℕ) : ℂ))⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
        Complex.ofReal_natCast]
    calc _ = ((((Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ))⁻¹ *
              (((Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ))⁻¹) *
            ((-1 : ℂ) ^ (Finset.univ.filter fun i : Fin k ↦ x i && y i).card *
              (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin k ↦ y i && z i).card) := by ring
      _ = _ := by rw [hsq]
  rw [hpull, sum_neg_one_pow_xor]
  have hne : ((2 ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  by_cases hxz : x = z
  · rw [ite_eq_left hxz, ite_eq_left hxz, inv_mul_cancel₀ hne]
  · rw [ite_eq_right hxz, ite_eq_right hxz, mul_zero]

theorem hadamardTensor_mem_unitaryGroup (k : ℕ) :
    hadamardTensor k ∈ Matrix.unitaryGroup (Fin k → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_hadamardTensor, hadamardTensor_mul_self]

/-- Exact Hadamard conjugation identity `H^{⊗ k} ((1 - e^{-iα}) |0⟩⟨0| - I) H^{⊗ k} =
(1 - e^{-iα}) |s⟩⟨s| - I` (`main.tex:1025-1028`). -/
theorem hadamardTensor_coin_conj (k : ℕ) (α : ℝ) :
    hadamardTensor k * zeroPhaseGate k α * hadamardTensor k =
      (1 - Complex.exp (-Complex.I * (α : ℂ))) •
        Matrix.of (fun _ _ : Fin k → Bool ↦ (((2 ^ k : ℕ) : ℂ))⁻¹) - 1 := by
  unfold zeroPhaseGate
  set P₀ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
    Matrix.of fun x y ↦ if x = (fun _ ↦ false) ∧ y = (fun _ ↦ false) then (1 : ℂ) else 0
  have hP : hadamardTensor k * P₀ * hadamardTensor k =
      Matrix.of fun _ _ ↦ (((2 ^ k : ℕ) : ℂ))⁻¹ := by
    ext x y
    rw [Matrix.mul_apply, Matrix.of_apply]
    have hinner : ∀ w : Fin k → Bool,
        (hadamardTensor k * P₀) x w =
          if w = (fun _ ↦ false) then hadamardTensor k x (fun _ ↦ false) else 0 := fun w ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single (fun _ ↦ false)]
      · dsimp only [P₀]; rw [Matrix.of_apply]
        by_cases hw : w = (fun _ ↦ false)
        · rw [ite_eq_left hw, ite_eq_left ⟨rfl, hw⟩, mul_one]
        · rw [ite_eq_right hw, ite_eq_right (fun h ↦ hw h.2), mul_zero]
      · intro z _ hz
        dsimp only [P₀]; rw [Matrix.of_apply, ite_eq_right (fun h ↦ hz h.1), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · rw [ite_eq_left rfl]
      unfold hadamardTensor
      simp only [Matrix.of_apply, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        Finset.filter_false, Finset.card_empty, pow_zero, mul_one]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
        Complex.ofReal_natCast]
    · intro w _ hw; rw [ite_eq_right hw, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hadamardTensor_mul_self, hP]

end HadamardDecomposition

section AncillaQueryCircuit

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The reversible oracle `Q` that flips the ancilla qubit iff the position vertex is marked
(`main.tex:1051-1060`). -/
def ancillaOracle (isMarked : V → Bool) : Matrix (G.Dart × Bool) (G.Dart × Bool) ℂ :=
  Matrix.of fun x y ↦ if x.1 = y.1 ∧ x.2 = xor y.2 (isMarked y.1.fst) then 1 else 0

/-- Single-qubit phase rotation `R_z(β) = diag(1, e^{iβ})` (`main.tex:1056-1058`). -/
noncomputable def rzGate (β : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if b then Complex.exp (Complex.I * (β : ℂ)) else 1

/-- Ancilla phase-kickback circuit `Q_anc (I ⊗ R_z(β)) Q_anc` implementing `Q(β)`
(`main.tex:1053-1060`). -/
noncomputable def ancillaQueryCircuit (isMarked : V → Bool) (β : ℝ) :
    Matrix (G.Dart × Bool) (G.Dart × Bool) ℂ :=
  ancillaOracle G isMarked *
    ((1 : Matrix G.Dart G.Dart ℂ) ⊗ₖ rzGate β) *
    ancillaOracle G isMarked

omit [Fintype V] [DecidableRel G.Adj] in
theorem star_ancillaOracle (isMarked : V → Bool) :
    star (ancillaOracle G isMarked) = ancillaOracle G isMarked := by
  ext x y
  rw [Matrix.star_apply]
  unfold ancillaOracle
  rw [Matrix.of_apply, Matrix.of_apply]
  have hiff : y.1 = x.1 ∧ y.2 = xor x.2 (isMarked x.1.fst) ↔
      x.1 = y.1 ∧ x.2 = xor y.2 (isMarked y.1.fst) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1.symm, ?_⟩ <;>
      cases hx : x.2 <;> cases hy : y.2 <;> cases hm : isMarked y.1.fst <;>
      simp_all
  by_cases h : x.1 = y.1 ∧ x.2 = xor y.2 (isMarked y.1.fst)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, star_one]
  · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h, star_zero]

theorem ancillaOracle_mul_self (isMarked : V → Bool) :
    ancillaOracle G isMarked * ancillaOracle G isMarked = 1 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  unfold ancillaOracle
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single (x.1, xor x.2 (isMarked x.1.fst))]
  · have h1 : x.1 = x.1 ∧ x.2 = xor (xor x.2 (isMarked x.1.fst)) (isMarked x.1.fst) := by
      refine ⟨rfl, ?_⟩
      cases x.2 <;> cases isMarked x.1.fst <;> rfl
    rw [ite_eq_left h1, one_mul]
    have h2 : (x.1 = z.1 ∧ xor x.2 (isMarked x.1.fst) = xor z.2 (isMarked z.1.fst)) ↔ x = z := by
      constructor
      · rintro ⟨hd, hb⟩
        rw [hd] at hb
        apply Prod.ext hd
        cases hx : x.2 <;> cases hz : z.2 <;> cases hm : isMarked z.1.fst <;> simp_all
      · rintro rfl; exact ⟨rfl, rfl⟩
    by_cases hxz : x = z
    · rw [ite_eq_left (h2.mpr hxz), ite_eq_left hxz]
    · rw [ite_eq_right (fun h ↦ hxz (h2.mp h)), ite_eq_right hxz]
  · intro y _ hy
    have hne : ¬(x.1 = y.1 ∧ x.2 = xor y.2 (isMarked y.1.fst)) := by
      rintro ⟨hd, hb⟩
      apply hy
      exact Prod.ext hd.symm (by
        dsimp only; rw [hb, ← hd]; cases y.2 <;> cases isMarked x.1.fst <;> rfl)
    rw [ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ancillaOracle_mem_unitaryGroup (isMarked : V → Bool) :
    ancillaOracle G isMarked ∈ Matrix.unitaryGroup (G.Dart × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_ancillaOracle, ancillaOracle_mul_self]

theorem rzGate_mem_unitaryGroup (β : ℝ) :
    rzGate β ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  unfold rzGate
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Fintype.sum_bool]
  cases a <;> cases b <;>
    simp [Matrix.star_apply, ← Complex.exp_conj, Complex.conj_I, ← Complex.exp_add]

theorem ancillaQueryCircuit_mem_unitaryGroup (isMarked : V → Bool) (β : ℝ) :
    ancillaQueryCircuit G isMarked β ∈ Matrix.unitaryGroup (G.Dart × Bool) ℂ := by
  unfold ancillaQueryCircuit
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (ancillaOracle_mem_unitaryGroup G isMarked) ?_)
    (ancillaOracle_mem_unitaryGroup G isMarked)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, mul_one]
  have hrz : rzGate β * (rzGate β)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (rzGate_mem_unitaryGroup β)
  rw [hrz, Matrix.one_kronecker_one]

/-- Exact entry evaluation of the ancilla phase-kickback circuit (`main.tex:1053-1060`). -/
theorem ancillaQueryCircuit_apply (isMarked : V → Bool) (β : ℝ)
    (x y : G.Dart × Bool) :
    ancillaQueryCircuit G isMarked β x y =
      if x = y then
        (if xor x.2 (isMarked x.1.fst) then Complex.exp (Complex.I * (β : ℂ)) else 1)
      else 0 := by
  unfold ancillaQueryCircuit
  rw [Matrix.mul_apply]
  have hleft : ∀ w : G.Dart × Bool,
      (ancillaOracle G isMarked * ((1 : Matrix G.Dart G.Dart ℂ) ⊗ₖ rzGate β)) x w =
        if w.1 = x.1 ∧ w.2 = xor x.2 (isMarked x.1.fst) then
          (if w.2 then Complex.exp (Complex.I * (β : ℂ)) else 1)
        else 0 := fun w ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single w]
    · rw [Matrix.kronecker_apply, Matrix.one_apply, ite_eq_left rfl, one_mul]
      unfold ancillaOracle rzGate
      rw [Matrix.of_apply, Matrix.diagonal_apply_eq]
      have hiff : (x.1 = w.1 ∧ x.2 = xor w.2 (isMarked w.1.fst)) ↔
          (w.1 = x.1 ∧ w.2 = xor x.2 (isMarked x.1.fst)) := by
        constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1.symm, ?_⟩ <;>
          cases hx : x.2 <;> cases hw : w.2 <;> cases hm : isMarked x.1.fst <;> simp_all
      by_cases hw : w.1 = x.1 ∧ w.2 = xor x.2 (isMarked x.1.fst)
      · rw [ite_eq_left (hiff.mpr hw), ite_eq_left hw, one_mul]
      · rw [ite_eq_right (fun h ↦ hw (hiff.mp h)), ite_eq_right hw, zero_mul]
    · intro z _ hz
      rw [Matrix.kronecker_apply, Matrix.one_apply]
      unfold rzGate
      by_cases h1 : z.1 = w.1
      · have h2 : z.2 ≠ w.2 := fun h2 ↦ hz (Prod.ext h1 h2)
        rw [Matrix.diagonal_apply_ne _ h2, mul_zero, mul_zero]
      · rw [ite_eq_right h1, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hleft]
  rw [Finset.sum_eq_single (x.1, xor x.2 (isMarked x.1.fst))]
  · rw [ite_eq_left ⟨rfl, rfl⟩]
    unfold ancillaOracle
    rw [Matrix.of_apply]
    have hiff : (x.1 = y.1 ∧ xor x.2 (isMarked x.1.fst) = xor y.2 (isMarked y.1.fst)) ↔ x = y := by
      constructor
      · rintro ⟨hd, hb⟩
        rw [hd] at hb
        apply Prod.ext hd
        cases hx : x.2 <;> cases hy : y.2 <;> cases hm : isMarked y.1.fst <;> simp_all
      · rintro rfl; exact ⟨rfl, rfl⟩
    by_cases hxy : x = y
    · rw [ite_eq_left (hiff.mpr hxy), ite_eq_left hxy, mul_one]
    · rw [ite_eq_right (fun h ↦ hxy (hiff.mp h)), ite_eq_right hxy, mul_zero]
  · intro w _ hw
    have hne : ¬(w.1 = x.1 ∧ w.2 = xor x.2 (isMarked x.1.fst)) := fun h ↦
      hw (Prod.ext h.1 h.2)
    rw [ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- On any product state `|ψ⟩ ⊗ |0⟩` with ancilla initialized to `false`, the circuit
`Q_anc (I ⊗ R_z(β)) Q_anc` applies `Q(β)` to the dart register and resets the ancilla cleanly to
`|0⟩` (`main.tex:1053-1060`). -/
theorem ancillaQueryCircuit_apply_zero (isMarked : V → Bool) (β : ℝ)
    (ψ : G.Dart → ℂ) (d : G.Dart) (b : Bool) :
    (ancillaQueryCircuit G isMarked β *ᵥ fun x : G.Dart × Bool ↦
        if x.2 = false then ψ x.1 else 0) (d, b) =
      if b = false then (queryMatrix G isMarked β *ᵥ ψ) d else 0 := by
  rw [Matrix.mulVec, dotProduct]
  simp_rw [ancillaQueryCircuit_apply]
  rw [Finset.sum_eq_single (d, b)]
  · rw [ite_eq_left rfl]
    cases b
    · simp only [↓reduceIte, Bool.false_xor]
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single d]
      · rw [queryMatrix_apply, ite_eq_left rfl]
      · intro x _ hx; rw [queryMatrix_apply, ite_eq_right (Ne.symm hx), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp
  · intro y _ hy; rw [ite_eq_right (Ne.symm hy), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end AncillaQueryCircuit

end Papers.arxiv_2410_04924

end

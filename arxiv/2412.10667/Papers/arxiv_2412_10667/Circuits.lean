module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kalev, Itay Hen, "A simple quantum
   simulation algorithm with near-optimal precision scaling", arXiv:2412.10667,
   https://arxiv.org/abs/2412.10667, DOI: https://doi.org/10.1088/2058-9565/ae075a. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Papers.arxiv_2412_10667.PhaseApprox
public import Papers.arxiv_2412_10667.PMR
public import Papers.arxiv_2412_10667.LCU
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pauli-Z Parity-Ladder Circuit and Reversible Binary Search

This module formalizes Section 3.3.2 (Eq. (28) and Fig. 3: `2 m`-CNOT + 1-ancilla parity-ladder
implementation of `e^{-i θ Z_b}`), Section 3.3.3 (computing `\ell_{\min}` and `\ell_{\max}` in
`O(\kappa)` operations), and Appendix C (reversible binary search circuit and counterexample to
the printed "smallest index" prose on line 641) of Amir Kalev and Itay Hen,
*A simple quantum simulation algorithm with near-optimal precision scaling* (`arXiv:2412.10667`).

## Main definitions

* `cnotToAncilla`, `parityLadderPerm`, `ancillaPhaseZ`, `parityLadderCircuit`: CNOT-ladder
  implementation of `e^{-i θ Z_b}` using `2 m` CNOTs and one ancilla qubit (Section 3.3.2, Fig. 3).
* `binarySearchLoop`, `binarySearchFn`, `binarySearchPerm`, `binarySearchUnitary`: `\kappa`-step
  MSB-to-LSB reversible binary search circuit (Appendix C).

## Main results

* `exp_pauliZPow`, `exp_pauliZSum`: exact diagonal formula (Eq. (28)) and factorization for
  exponentials of Pauli-`Z` strings and their real linear combinations.
* `parityLadderPerm_eq_list_prod`, `parityLadder_pauliZPow_circuit`: the `2 m`-CNOT parity-ladder
  circuit with one `|0⟩` ancilla implements `e^{-i θ Z_b}` exactly (Fig. 3).
* `binarySearchFn_spec`: proves that Appendix C's MSB-to-LSB circuit computes the **largest**
  `x_* ∈ [0, 2^κ - 1]` with `f(x_*) ≤ s` (when `f` is nondecreasing and `f(0) ≤ s`).
* `counterexample_binarySearch_not_smallest`: compiling counterexample (`κ = 2`,
  `f = ![0, 2, 5, 7]`, `s = 3`) disproving the printed "smallest" wording on line 641.
* `binarySearchFn_prefixCount_max`, `binarySearchFn_prefixCount_min`: exact `O(κ)` computation
  of `lMax` and `lMin` for `activeIntervals k s` (Section 3.3.3).
-/

namespace Papers.arxiv_2412_10667

public section

open Complex Finset Matrix Cslib.Quantum Cslib.BitString
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### Pauli-Z string exponential and `2 m`-CNOT parity-ladder circuit (Section 3.3.2, Fig. 3) -/

/-- Exact diagonal formula for `e^{-i θ Z_b}` (Section 3.3.2, Eq. (28)):
`e^{-i θ Z_b} = ∑_z e^{-i θ (-1)^{b · z}} |z⟩⟨z|`. -/
theorem exp_pauliZPow {m : ℕ} (b : Fin m → Bool) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • pauliZPow b) =
      Matrix.diagonal fun z : Fin m → Bool ↦
        Complex.exp (-Complex.I * (θ : ℂ) * (signVal (b ⬝ᵥ z) : ℂ)) := by
  have hdiag : (-Complex.I * (θ : ℂ)) • pauliZPow b =
      Matrix.diagonal fun z : Fin m → Bool ↦
        -Complex.I * (θ : ℂ) * (signVal (b ⬝ᵥ z) : ℂ) := by
    ext y z
    rw [Matrix.smul_apply, pauliZPow_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with h
    · subst h; rfl
    · simp
  rw [hdiag, Matrix.exp_diagonal]
  congr 1
  ext z
  have hpi : ∀ (v : (Fin m → Bool) → ℂ),
      NormedSpace.exp v z = Complex.exp (v z) := by
    intro v
    rw [Complex.exp_eq_exp_ℂ]
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) v
    have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (v z)
    have h1z : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • v z ^ n) (NormedSpace.exp v z) := by
      have hcont : Continuous (fun f : (Fin m → Bool) → ℂ ↦ f z) := continuous_apply z
      have hmap := h1.map (Pi.evalAddMonoidHom (fun _ : Fin m → Bool ↦ ℂ) z) hcont
      exact hmap.congr_fun fun n ↦ by simp [Pi.smul_apply, Pi.pow_apply]
    exact h1z.unique h2
  exact hpi _

/-- Factorization of `e^{-i θ ∑_k J_k Z_{b_k}}` into commuting Pauli-Z string exponentials
(Section 3.3.2, line 341). -/
theorem exp_pauliZSum {m L : ℕ} (J : Fin L → ℝ) (b : Fin L → Fin m → Bool) (θ : ℝ) :
    NormedSpace.exp
        ((-Complex.I * (θ : ℂ)) • ∑ k : Fin L, ((J k : ℝ) : ℂ) • pauliZPow (b k)) =
      ((List.finRange L).map fun k ↦
        NormedSpace.exp ((-Complex.I * ((θ * J k : ℝ) : ℂ)) • pauliZPow (b k))).prod := by
  have hdiag (k : Fin L) :
      ((J k : ℝ) : ℂ) • pauliZPow (b k) =
        Matrix.diagonal fun z : Fin m → Bool ↦ ((J k : ℝ) : ℂ) * (signVal (b k ⬝ᵥ z) : ℂ) := by
    ext y z
    rw [Matrix.smul_apply, pauliZPow_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with h
    · subst h; rfl
    · simp
  have hsum_diag :
      (-Complex.I * (θ : ℂ)) • ∑ k : Fin L, ((J k : ℝ) : ℂ) • pauliZPow (b k) =
        Matrix.diagonal fun z : Fin m → Bool ↦
          ∑ k : Fin L, -Complex.I * ((θ * J k : ℝ) : ℂ) * (signVal (b k ⬝ᵥ z) : ℂ) := by
    ext y z
    rw [Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_apply, smul_eq_mul, Finset.mul_sum]
    split_ifs with hyz
    · subst hyz
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hdiag k, Matrix.diagonal_apply_eq]; push_cast; ring
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hdiag k, Matrix.diagonal_apply_ne _ hyz, mul_zero]
  rw [hsum_diag, Matrix.exp_diagonal]
  simp_rw [exp_pauliZPow]
  have hprod_diag :
      ((List.finRange L).map fun k ↦
          Matrix.diagonal fun z : Fin m → Bool ↦
            Complex.exp (-Complex.I * ((θ * J k : ℝ) : ℂ) * (signVal (b k ⬝ᵥ z) : ℂ))).prod =
        Matrix.diagonal fun z : Fin m → Bool ↦
          ∏ k : Fin L,
            Complex.exp (-Complex.I * ((θ * J k : ℝ) : ℂ) * (signVal (b k ⬝ᵥ z) : ℂ)) := by
    have haux : ∀ (l : List (Fin L)) (f : Fin L → (Fin m → Bool) → ℂ),
        (l.map fun k ↦ Matrix.diagonal (f k)).prod =
          Matrix.diagonal fun z ↦ (l.map fun k ↦ f k z).prod := by
      intro l f
      induction l with
      | nil => simp [Matrix.diagonal_one]
      | cons a tl ih =>
        rw [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
        rfl
    rw [haux]
    apply congrArg Matrix.diagonal
    ext z
    have hfin : ∀ (l : List (Fin L)), l.Nodup →
        (l.map fun k ↦
          Complex.exp (-Complex.I * ((θ * J k : ℝ) : ℂ) * (signVal (b k ⬝ᵥ z) : ℂ))).prod =
        ∏ k ∈ l.toFinset,
          Complex.exp (-Complex.I * ((θ * J k : ℝ) : ℂ) * (signVal (b k ⬝ᵥ z) : ℂ)) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        have hnot : a ∉ tl := (List.nodup_cons.mp hl).1
        have htl : tl.Nodup := (List.nodup_cons.mp hl).2
        rw [List.map_cons, List.prod_cons, ih htl, List.toFinset_cons,
          Finset.prod_insert (by simpa using hnot)]
    rw [hfin (List.finRange L) (List.nodup_finRange L), List.toFinset_finRange]
  rw [hprod_diag]
  congr 1
  ext z
  have hpi : NormedSpace.exp
      (fun z : Fin m → Bool ↦
        ∑ k : Fin L, -Complex.I * ((θ * J k : ℝ) : ℂ) * (signVal (b k ⬝ᵥ z) : ℂ)) z =
      Complex.exp (∑ k : Fin L, -Complex.I * ((θ * J k : ℝ) : ℂ) * (signVal (b k ⬝ᵥ z) : ℂ)) := by
    rw [Complex.exp_eq_exp_ℂ]
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
      (fun z : Fin m → Bool ↦
        ∑ k : Fin L, -Complex.I * ((θ * J k : ℝ) : ℂ) * (signVal (b k ⬝ᵥ z) : ℂ))
    have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
      (∑ k : Fin L, -Complex.I * ((θ * J k : ℝ) : ℂ) * (signVal (b k ⬝ᵥ z) : ℂ))
    have h1z := h1.map (Pi.evalAddMonoidHom (fun _ : Fin m → Bool ↦ ℂ) z) (continuous_apply z)
    exact (h1z.congr_fun fun n ↦ by simp [Pi.smul_apply, Pi.pow_apply]).unique h2
  rw [hpi, Complex.exp_sum]

/-- Single CNOT gate controlled on system qubit `j : Fin m` targeting the ancilla qubit `Bool`. -/
def cnotToAncilla {m : ℕ} (j : Fin m) : Equiv.Perm (Bool × (Fin m → Bool)) where
  toFun p := (xor p.1 (p.2 j), p.2)
  invFun p := (xor p.1 (p.2 j), p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Parity-ladder permutation `(a, z) ↦ (a ⊕ (b · z), z)` on ancilla `Bool` and `m` qubits. -/
def parityLadderPerm {m : ℕ} (b : Fin m → Bool) : Equiv.Perm (Bool × (Fin m → Bool)) where
  toFun p := (xor p.1 (b ⬝ᵥ p.2), p.2)
  invFun p := (xor p.1 (b ⬝ᵥ p.2), p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- The parity-ladder permutation factors as the product of at most `m` CNOT gates targeting the
ancilla (one per qubit `j` with `b j = true`; Section 3.3.2, Fig. 3). -/
theorem parityLadderPerm_eq_list_prod {m : ℕ} (b : Fin m → Bool) :
    let gates : List (Equiv.Perm (Bool × (Fin m → Bool))) :=
      ((List.finRange m).filter fun j ↦ b j).map cnotToAncilla
    gates.length ≤ m ∧ gates.prod = parityLadderPerm b := by
  refine ⟨?_, ?_⟩
  · simp only [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  · ext ⟨a, z⟩
    · have hlist : ∀ (l : List (Fin m)) (x : Bool),
          (((l.filter fun j ↦ b j).map cnotToAncilla).prod (x, z)).1 =
            xor x (l.foldr (fun j acc ↦ xor (b j && z j) acc) false) ∧
          (((l.filter fun j ↦ b j).map cnotToAncilla).prod (x, z)).2 = z := by
        intro l
        induction l with
        | nil => intro x; simp
        | cons j tl ih =>
          intro x
          by_cases hbj : b j = true
          · simp only [List.filter_cons, hbj, ↓reduceIte, List.map_cons, List.prod_cons,
              Equiv.Perm.mul_apply, List.foldr_cons, Bool.true_and]
            obtain ⟨h1, h2⟩ := ih x
            simp only [cnotToAncilla, Equiv.coe_fn_mk, h1, h2]
            exact ⟨by cases x <;> cases z j <;> cases
              List.foldr (fun j acc ↦ (b j && z j) ^^ acc) false tl <;> rfl, trivial⟩
          · have hbf : b j = false := Bool.eq_false_iff.mpr hbj
            simp only [List.filter_cons, hbf, Bool.false_eq_true, ↓reduceIte, List.foldr_cons,
              Bool.false_and, Bool.false_xor]
            exact ih x
      have hdot : b ⬝ᵥ z = (List.finRange m).foldr (fun j acc ↦ xor (b j && z j) acc) false := by
        have hfold : ∀ (l : List (Fin m)), l.Nodup →
            l.foldr (fun j acc ↦ xor (b j && z j) acc) false =
              ∑ j ∈ l.toFinset, (b j && z j) := by
          intro l hl
          induction l with
          | nil => simp; rfl
          | cons j tl ih =>
            have hnot : j ∉ tl := (List.nodup_cons.mp hl).1
            have htl : tl.Nodup := (List.nodup_cons.mp hl).2
            rw [List.foldr_cons, ih htl, List.toFinset_cons,
              Finset.sum_insert (by simpa using hnot)]
            rfl
        have h1 := hfold (List.finRange m) (List.nodup_finRange m)
        rw [List.toFinset_finRange] at h1
        rw [h1]
        rfl
      have hres := (hlist (List.finRange m) a).1
      rw [hres, ← hdot]; rfl
    · have hlist2 : ∀ (l : List (Fin m)) (x : Bool),
          (((l.filter fun j ↦ b j).map cnotToAncilla).prod (x, z)).2 = z := by
        intro l
        induction l with
        | nil => intro x; simp
        | cons j tl ih =>
          intro x
          by_cases hbj : b j = true
          · simp only [List.filter_cons, hbj, ↓reduceIte, List.map_cons, List.prod_cons,
              Equiv.Perm.mul_apply]
            exact ih x
          · have hbf : b j = false := Bool.eq_false_iff.mpr hbj
            simp only [List.filter_cons, hbf, Bool.false_eq_true, ↓reduceIte]
            exact ih x
      exact congrFun (hlist2 (List.finRange m) a) _

/-- Single-qubit ancilla `Z`-rotation `e^{-i θ Z} ⊗ I` acting on ancilla `Bool` and `m` qubits. -/
noncomputable def ancillaPhaseZ {m : ℕ} (θ : ℝ) :
    Matrix (Bool × (Fin m → Bool)) (Bool × (Fin m → Bool)) ℂ :=
  Matrix.diagonal fun p ↦ Complex.exp (-Complex.I * (θ : ℂ) * (signVal p.1 : ℂ))

/-- Full `2 m`-CNOT parity-ladder circuit `L_b (e^{-i θ Z} ⊗ I) L_b` (Section 3.3.2, Fig. 3). -/
noncomputable def parityLadderCircuit {m : ℕ} (b : Fin m → Bool) (θ : ℝ) :
    Matrix (Bool × (Fin m → Bool)) (Bool × (Fin m → Bool)) ℂ :=
  permMatrix (parityLadderPerm b) * ancillaPhaseZ θ * permMatrix (parityLadderPerm b)

/-- **Exactness of the `2 m`-CNOT + 1-ancilla parity-ladder circuit** (Section 3.3.2, Fig. 3):
`parityLadderCircuit b θ` is unitary and its `(false, false)` ancilla block equals
`e^{-i θ Z_b}` (mapping `|0⟩|z⟩ ↦ |0⟩ (e^{-i θ Z_b} |z⟩)`). -/
theorem parityLadder_pauliZPow_circuit {m : ℕ} (b : Fin m → Bool) (θ : ℝ) :
    parityLadderCircuit b θ ∈ Matrix.unitaryGroup (Bool × (Fin m → Bool)) ℂ ∧
      ancillaBlock false (parityLadderCircuit b θ) =
        NormedSpace.exp ((-Complex.I * (θ : ℂ)) • pauliZPow b) := by
  constructor
  · unfold parityLadderCircuit ancillaPhaseZ
    have hL := permMatrix_mem_unitaryGroup (parityLadderPerm b)
    have hZ : Matrix.diagonal
        (fun p : Bool × (Fin m → Bool) ↦
          Complex.exp (-Complex.I * (θ : ℂ) * (signVal p.1 : ℂ))) ∈
        Matrix.unitaryGroup (Bool × (Fin m → Bool)) ℂ := by
      have hfn : (fun p : Bool × (Fin m → Bool) ↦
            Complex.exp (-Complex.I * (θ : ℂ) * (signVal p.1 : ℂ))) =
          (fun p ↦ Complex.exp (Complex.I * ((-(θ * signVal p.1) : ℝ) : ℂ))) := by
        ext p; congr 1; push_cast; ring
      rw [hfn]
      exact diagonal_exp_mem_unitaryGroup _
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hL hZ) hL
  · rw [exp_pauliZPow]
    unfold parityLadderCircuit ancillaPhaseZ
    rw [Matrix.mul_assoc, diagonal_mul_permMatrix, ← Matrix.mul_assoc, ← permMatrix_mul]
    have hsq : parityLadderPerm b * parityLadderPerm b = 1 := by
      ext ⟨a, z⟩ <;> simp [parityLadderPerm]
    rw [hsq, permMatrix_one, Matrix.one_mul]
    ext y z
    rw [ancillaBlock_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2 h2
    · simp [parityLadderPerm]
    · exact (h2 (congrArg Prod.snd h1)).elim
    · exact (h1 (Prod.ext rfl h2)).elim
    · rfl

/-! ### Reversible binary search circuit (Appendix C and Section 3.3.3) -/

/-- `r` remaining MSB-to-LSB bit-setting steps of Appendix C's binary search circuit. -/
def binarySearchLoop (f : ℕ → ℕ) (s : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | r + 1, acc =>
      binarySearchLoop f s r (if f (acc + 2 ^ r) ≤ s then acc + 2 ^ r else acc)

/-- Output `x_*` of Appendix C's `\kappa`-step MSB-to-LSB binary search circuit on input `s`. -/
def binarySearchFn (κ : ℕ) (f : ℕ → ℕ) (s : ℕ) : ℕ :=
  binarySearchLoop f s κ 0

theorem binarySearchLoop_lt (f : ℕ → ℕ) (s : ℕ) :
    ∀ (r acc : ℕ), acc ≤ binarySearchLoop f s r acc ∧ binarySearchLoop f s r acc < acc + 2 ^ r
  | 0, acc => by simp [binarySearchLoop]
  | r + 1, acc => by
    unfold binarySearchLoop
    split_ifs with h
    · obtain ⟨h1, h2⟩ := binarySearchLoop_lt f s r (acc + 2 ^ r)
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; omega
      omega
    · obtain ⟨h1, h2⟩ := binarySearchLoop_lt f s r acc
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; omega
      omega

theorem binarySearchFn_lt (κ : ℕ) (f : ℕ → ℕ) (s : ℕ) :
    binarySearchFn κ f s < 2 ^ κ := by
  simpa [binarySearchFn] using (binarySearchLoop_lt f s κ 0).2

private theorem binarySearchLoop_spec {f : ℕ → ℕ} (hf : Monotone f) (s : ℕ) :
    ∀ (r acc : ℕ), f acc ≤ s →
      f (binarySearchLoop f s r acc) ≤ s ∧
        ∀ x : ℕ, x < acc + 2 ^ r → f x ≤ s → x ≤ binarySearchLoop f s r acc
  | 0, acc, hacc => by
    simp only [binarySearchLoop, pow_zero]
    exact ⟨hacc, fun x hx _ ↦ by omega⟩
  | r + 1, acc, hacc => by
    unfold binarySearchLoop
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; omega
    split_ifs with hmid
    · obtain ⟨h1, h2⟩ := binarySearchLoop_spec hf s r (acc + 2 ^ r) hmid
      exact ⟨h1, fun x hx hfx ↦ h2 x (by omega) hfx⟩
    · obtain ⟨h1, h2⟩ := binarySearchLoop_spec hf s r acc hacc
      refine ⟨h1, fun x hx hfx ↦ ?_⟩
      have hxlt : x < acc + 2 ^ r := by
        by_contra hge
        push Not at hge
        exact hmid ((hf hge).trans hfx)
      exact h2 x hxlt hfx

/-- **Repaired Appendix C specification**: for monotonically nondecreasing `f : ℕ → ℕ` with
`f 0 ≤ s`, the `\kappa`-step MSB-to-LSB binary search circuit computes the **largest** index
`x_* ∈ [0, 2^κ - 1]` satisfying `f(x_*) ≤ s` (not the smallest). -/
theorem binarySearchFn_spec {f : ℕ → ℕ} (hf : Monotone f) {s : ℕ} (h0 : f 0 ≤ s) (κ : ℕ) :
    binarySearchFn κ f s < 2 ^ κ ∧
      f (binarySearchFn κ f s) ≤ s ∧
      ∀ x : ℕ, x < 2 ^ κ → f x ≤ s → x ≤ binarySearchFn κ f s := by
  obtain ⟨h1, h2⟩ := binarySearchLoop_spec hf s κ 0 h0
  exact ⟨binarySearchFn_lt κ f s, h1, fun x hx hfx ↦ h2 x (by simpa using hx) hfx⟩

/-- Self-inverse permutation `|s⟩|y⟩ ↦ |s⟩|y ⊕ binarySearchFn κ f s⟩` implementing the reversible
binary search oracle on `Fin S × Fin (2 ^ κ)` (Appendix C). -/
def binarySearchPerm (S κ : ℕ) (f : ℕ → ℕ) : Equiv.Perm (Fin S × Fin (2 ^ κ)) where
  toFun p :=
    (p.1, ⟨p.2.1 ^^^ binarySearchFn κ f p.1.1,
      Nat.xor_lt_two_pow p.2.2 (binarySearchFn_lt κ f p.1.1)⟩)
  invFun p :=
    (p.1, ⟨p.2.1 ^^^ binarySearchFn κ f p.1.1,
      Nat.xor_lt_two_pow p.2.2 (binarySearchFn_lt κ f p.1.1)⟩)
  left_inv p := Prod.ext rfl (Fin.ext (by
    change (p.2.1 ^^^ binarySearchFn κ f p.1.1) ^^^ binarySearchFn κ f p.1.1 = p.2.1
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]))
  right_inv p := Prod.ext rfl (Fin.ext (by
    change (p.2.1 ^^^ binarySearchFn κ f p.1.1) ^^^ binarySearchFn κ f p.1.1 = p.2.1
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]))

/-- Unitary matrix of Appendix C's reversible binary search circuit (`|s⟩|0⟩ ↦ |s⟩|x_*⟩`). -/
def binarySearchUnitary (S κ : ℕ) (f : ℕ → ℕ) :
    Matrix (Fin S × Fin (2 ^ κ)) (Fin S × Fin (2 ^ κ)) ℂ :=
  permMatrix (binarySearchPerm S κ f)

theorem binarySearchUnitary_mem_unitaryGroup (S κ : ℕ) (f : ℕ → ℕ) :
    binarySearchUnitary S κ f ∈ Matrix.unitaryGroup (Fin S × Fin (2 ^ κ)) ℂ :=
  permMatrix_mem_unitaryGroup _

theorem binarySearchUnitary_action (S κ : ℕ) (f : ℕ → ℕ) (s : Fin S) :
    binarySearchUnitary S κ f *ᵥ
        Pi.single (s, (⟨0, pow_pos (by norm_num) κ⟩ : Fin (2 ^ κ))) (1 : ℂ) =
      Pi.single (s, (⟨binarySearchFn κ f s.1, binarySearchFn_lt κ f s.1⟩ : Fin (2 ^ κ))) 1 := by
  unfold binarySearchUnitary
  rw [permMatrix_mulVec_single]
  congr 1
  ext
  · rfl
  · simp [binarySearchPerm]

/-- **Counterexample to the "smallest index" wording in Appendix C** (line 641):
for `κ = 2` (`K = 4`), `f = ![0, 2, 5, 7]`, and `s = 3`, the circuit computes `x_* = 1` (the
largest index with `f x ≤ 3`), whereas `0 < 1` is strictly smaller and also satisfies `f 0 ≤ 3`. -/
theorem counterexample_binarySearch_not_smallest :
    let f : ℕ → ℕ := fun x ↦ if x = 0 then 0 else if x = 1 then 2 else if x = 2 then 5 else 7
    Monotone f ∧ f 0 ≤ 3 ∧ binarySearchFn 2 f 3 = 1 ∧ f 1 ≤ 3 ∧ 0 < binarySearchFn 2 f 3 := by
  intro f
  have hmono : Monotone f := by
    intro a b hab
    dsimp only [f]
    split_ifs <;> omega
  have hval : binarySearchFn 2 f 3 = 1 := by decide
  refine ⟨hmono, by decide, hval, by decide, by rw [hval]; norm_num⟩

/-- **Exact `O(κ)` computation of `lMax` via reversible binary search** (Section 3.3.3):
with `K = 2 ^ κ` and `f(l) = \Sigma_l({\bf k}_q)`, `binarySearchFn κ f s` returns the unique
maximum element `lMax ∈ activeIntervals k s`. -/
theorem binarySearchFn_prefixCount_max {κ q : ℕ} (k : Fin q → Fin (2 ^ κ)) (s : Fin (q + 1)) :
    let f : ℕ → ℕ := fun l ↦ if h : l < 2 ^ κ + 1 then prefixCount k ⟨l, h⟩ else q
    let lMax : Fin (2 ^ κ) := ⟨binarySearchFn κ f s.1, binarySearchFn_lt κ f s.1⟩
    lMax ∈ activeIntervals k s ∧ ∀ l ∈ activeIntervals k s, l ≤ lMax := by
  intro f lMax
  have hmono : Monotone f := by
    intro a b hab
    dsimp only [f]
    split_ifs with ha hb hb
    · exact prefixCount_mono k (show (⟨a, ha⟩ : Fin (2 ^ κ + 1)) ≤ ⟨b, hb⟩ from hab)
    · exact prefixCount_le_q k ⟨a, ha⟩
    · omega
    · exact le_rfl
  have hf0 : f 0 ≤ s.1 := by
    have : f 0 = prefixCount k 0 := by dsimp only [f]; simp
    rw [this, prefixCount_zero]; exact Nat.zero_le _
  obtain ⟨hlt, hle, hmax⟩ := binarySearchFn_spec hmono hf0 κ
  have hf_at (n : ℕ) (hn : n < 2 ^ κ + 1) : f n = prefixCount k ⟨n, hn⟩ := by
    dsimp only [f]; simp [hn]
  have hact : lMax ∈ activeIntervals k s := by
    rw [mem_activeIntervals]
    refine ⟨?_, ?_⟩
    · have hf_eq : f lMax.1 = prefixCount k lMax.castSucc :=
        hf_at lMax.1 (by dsimp only [lMax]; omega)
      rwa [← hf_eq]
    · by_cases htop : lMax.1 + 1 < 2 ^ κ
      · by_contra hnot
        push Not at hnot
        have hf_succ : f (lMax.1 + 1) ≤ s.1 := by
          rw [hf_at (lMax.1 + 1) (by omega)]
          have heq : (⟨lMax.1 + 1, by omega⟩ : Fin (2 ^ κ + 1)) = lMax.succ := rfl
          rw [heq]; omega
        have hle' := hmax (lMax.1 + 1) htop hf_succ
        dsimp only [lMax] at hle'
        omega
      · have hlast : lMax.succ = Fin.last (2 ^ κ) := by
          ext; change lMax.1 + 1 = 2 ^ κ; omega
        rw [hlast, prefixCount_last]
        exact Nat.le_of_lt_succ s.2
  refine ⟨hact, fun l hl ↦ ?_⟩
  rw [mem_activeIntervals] at hl
  have hfl : f l.1 ≤ s.1 := by
    rw [hf_at l.1 (by omega)]
    exact hl.1
  exact hmax l.1 l.2 hfl

/-- **Exact `O(κ)` computation of `lMin` via reversible binary search** (Section 3.3.3):
with `K = 2 ^ κ` and `f(l) = \Sigma_l({\bf k}_q)`, setting `lMin = 0` for `s = 0` and
`lMin = binarySearchFn κ f (s - 1)` for `s > 0` returns the unique minimum element
`lMin ∈ activeIntervals k s`. -/
theorem binarySearchFn_prefixCount_min {κ q : ℕ} (k : Fin q → Fin (2 ^ κ)) (s : Fin (q + 1)) :
    let f : ℕ → ℕ := fun l ↦ if h : l < 2 ^ κ + 1 then prefixCount k ⟨l, h⟩ else q
    let lMin : Fin (2 ^ κ) :=
      if s.1 = 0 then ⟨0, pow_pos (by norm_num) κ⟩
      else ⟨binarySearchFn κ f (s.1 - 1), binarySearchFn_lt κ f (s.1 - 1)⟩
    lMin ∈ activeIntervals k s ∧ ∀ l ∈ activeIntervals k s, lMin ≤ l := by
  intro f lMin
  by_cases hs0 : s.1 = 0
  · have hlMin : lMin = ⟨0, pow_pos (by norm_num) κ⟩ := by dsimp only [lMin]; simp [hs0]
    rw [hlMin]
    refine ⟨?_, fun l _ ↦ Nat.zero_le l.1⟩
    rw [mem_activeIntervals]
    refine ⟨?_, by rw [hs0]; exact Nat.zero_le _⟩
    have h0 : (⟨0, pow_pos (by norm_num) κ⟩ : Fin (2 ^ κ)).castSucc = 0 := rfl
    rw [h0, prefixCount_zero]; omega
  · have hlMin : lMin = ⟨binarySearchFn κ f (s.1 - 1), binarySearchFn_lt κ f (s.1 - 1)⟩ := by
      dsimp only [lMin]; simp [hs0]
    rw [hlMin]
    have hmono : Monotone f := by
      intro a b hab
      dsimp only [f]
      split_ifs with ha hb hb
      · exact prefixCount_mono k (show (⟨a, ha⟩ : Fin (2 ^ κ + 1)) ≤ ⟨b, hb⟩ from hab)
      · exact prefixCount_le_q k ⟨a, ha⟩
      · omega
      · exact le_rfl
    have hf0 : f 0 ≤ s.1 - 1 := by
      have : f 0 = prefixCount k 0 := by dsimp only [f]; simp
      rw [this, prefixCount_zero]; exact Nat.zero_le _
    obtain ⟨hlt, hle, hmax⟩ := binarySearchFn_spec hmono hf0 κ
    have hf_at (n : ℕ) (hn : n < 2 ^ κ + 1) : f n = prefixCount k ⟨n, hn⟩ := by
      dsimp only [f]; simp [hn]
    have hlt_s : prefixCount k
        (⟨binarySearchFn κ f (s.1 - 1), hlt⟩ : Fin (2 ^ κ)).castSucc < s.1 := by
      have hf_eq : f (binarySearchFn κ f (s.1 - 1)) =
          prefixCount k (⟨binarySearchFn κ f (s.1 - 1), hlt⟩ : Fin (2 ^ κ)).castSucc :=
        hf_at _ (by omega)
      omega
    have hact : (⟨binarySearchFn κ f (s.1 - 1), hlt⟩ : Fin (2 ^ κ)) ∈ activeIntervals k s := by
      rw [mem_activeIntervals]
      refine ⟨hlt_s.le, ?_⟩
      by_cases htop : binarySearchFn κ f (s.1 - 1) + 1 < 2 ^ κ
      · by_contra hnot
        push Not at hnot
        have hf_succ : f (binarySearchFn κ f (s.1 - 1) + 1) ≤ s.1 - 1 := by
          rw [hf_at _ (by omega)]
          have heq : (⟨binarySearchFn κ f (s.1 - 1) + 1, by omega⟩ : Fin (2 ^ κ + 1)) =
              (⟨binarySearchFn κ f (s.1 - 1), hlt⟩ : Fin (2 ^ κ)).succ := rfl
          rw [heq]; omega
        have := hmax (binarySearchFn κ f (s.1 - 1) + 1) htop hf_succ
        omega
      · have hlast : (⟨binarySearchFn κ f (s.1 - 1), hlt⟩ : Fin (2 ^ κ)).succ =
            Fin.last (2 ^ κ) := by
          ext; change binarySearchFn κ f (s.1 - 1) + 1 = 2 ^ κ; omega
        rw [hlast, prefixCount_last]
        exact Nat.le_of_lt_succ s.2
    refine ⟨hact, fun l hl ↦ ?_⟩
    rw [mem_activeIntervals] at hl
    by_contra hlt_l
    push Not at hlt_l
    have hle_step : l.succ ≤ (⟨binarySearchFn κ f (s.1 - 1), hlt⟩ : Fin (2 ^ κ)).castSucc := by
      change l.1 + 1 ≤ binarySearchFn κ f (s.1 - 1)
      have : l.1 < binarySearchFn κ f (s.1 - 1) := hlt_l
      omega
    have hmono_l := prefixCount_mono k hle_step
    omega

end

end Papers.arxiv_2412_10667

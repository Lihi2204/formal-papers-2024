module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Nüßlein, Leo Sünkel, Jonas Stein,
   Tobias Rohe, Daniëlle Schuman, Claudia Linnhoff-Popien, Sebastian Feld, "Reducing QAOA
   Circuit Depth by Factoring out Semi-Symmetries", arXiv:2411.08824,
   https://arxiv.org/abs/2411.08824. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for QUBO Hamiltonians and Semi-Symmetries

Core mathematical definitions and API lemmas for the formalization of
*Reducing QAOA Circuit Depth by Factoring out Semi-Symmetries* (`arXiv:2411.08824`).

## Main definitions

* `Papers.arxiv_2411_08824.boolToReal`: coercion of a Boolean bit into `{0, 1} ⊆ ℝ`.
* `Papers.arxiv_2411_08824.quboEnergy`: QUBO Hamiltonian `H(x) = ∑_{i ≤ j} x_i x_j Q_{i,j}`
  (Section II.A, Eq. (1), `main.tex:98`).
* `Papers.arxiv_2411_08824.IsOptimalSolution`: global minimality of a binary vector for `H`.
* `Papers.arxiv_2411_08824.couplingCount`: number of nonzero off-diagonal couplings `i < j`.
* `Papers.arxiv_2411_08824.HasBitFlipSymmetry`: bit-flip symmetry `H(1 - x) = H(x)`
  (Section III.A, `main.tex:175`).
* `Papers.arxiv_2411_08824.IsQubitPermSymmetric`: qubit-permutation symmetry
  `∀ k, Q i k = Q j k` (Section III.B, `main.tex:192`).
* `Papers.arxiv_2411_08824.IsConflicting`: conflicting qubits (Section IV, Definition 1,
  `main.tex:212-214`).
* `Papers.arxiv_2411_08824.IsSemiSymmetric`: semi-symmetric conflicting qubits
  (Section IV, Definition 2, `main.tex:283-289`).

## Main results

* `quboEnergy_eq_dotProduct_upperTri`: equivalence of Eq. (1) with the quadratic form
  `xᵀ (upperTri Q) x`.
* `quboEnergy_setBit_true_sub_false`: exact energy change when flipping a single qubit.
* `quboEnergy_setPair_true_true_sub_false_false`: exact energy change for a pair of qubits.
* `exists_optimalSolution`: every QUBO instance attains its global minimum.
* `isSemiSymmetric_iff_card_commonCouplings`: characterization of semi-symmetry via the
  cardinality of `commonCouplings Q i j`.
-/

public section

namespace Papers.arxiv_2411_08824

open Matrix

/-- Conversion of a Boolean bit to `0` or `1` in `ℝ`. -/
def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

@[simp]
theorem boolToReal_false : boolToReal false = 0 := by rfl

@[simp]
theorem boolToReal_true : boolToReal true = 1 := by rfl

/-- Squaring a `{0, 1}`-valued bit leaves it unchanged. -/
@[simp]
theorem boolToReal_mul_self (b : Bool) : boolToReal b * boolToReal b = boolToReal b := by
  cases b <;> simp [boolToReal]

/-- Complementing a Boolean bit corresponds to `1 - x` in `ℝ`. -/
theorem boolToReal_not (b : Bool) : boolToReal (!b) = 1 - boolToReal b := by
  cases b <;> simp [boolToReal]

/-- Every Boolean bit maps to a nonnegative real number. -/
theorem boolToReal_nonneg (b : Bool) : 0 ≤ boolToReal b := by
  cases b <;> simp [boolToReal]

/-- Every Boolean bit maps to a real number at most `1`. -/
theorem boolToReal_le_one (b : Bool) : boolToReal b ≤ 1 := by
  cases b <;> simp [boolToReal]

/-- The absolute value of `boolToReal b` equals `boolToReal b`. -/
theorem abs_boolToReal (b : Bool) : |boolToReal b| = boolToReal b := by
  cases b <;> simp [boolToReal]

/-- Upper-triangular part of a real `n × n` matrix, keeping entries with `i ≤ j` and zeroing
entries strictly below the diagonal. -/
def upperTri {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then Q i j else 0

/-- Entry formula for `upperTri Q`. -/
theorem upperTri_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    upperTri Q i j = if i ≤ j then Q i j else 0 := by rfl

/-- The QUBO Hamiltonian `H(x) = ∑_{i ≤ j} x_i x_j Q_{i,j}` for a real `n × n` QUBO matrix `Q`
and binary vector `x : Fin n → Bool` (Section II.A, Eq. (1), `main.tex:98`). -/
def quboEnergy {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j),
    boolToReal (x i) * boolToReal (x j) * Q i j

/-- Eq. (1) equals the quadratic form `xᵀ (upperTri Q) x`. -/
theorem quboEnergy_eq_dotProduct_upperTri {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) :
    quboEnergy Q x =
      dotProduct (fun i ↦ boolToReal (x i))
        (upperTri Q *ᵥ (fun i ↦ boolToReal (x i))) := by
  unfold quboEnergy
  simp only [dotProduct, Matrix.mulVec, upperTri_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Alternative expression for `quboEnergy` summing over all `(i, j)` with an `i ≤ j` indicator. -/
theorem quboEnergy_eq_sum_ite {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    quboEnergy Q x =
      ∑ i : Fin n, ∑ j : Fin n,
        if i ≤ j then boolToReal (x i) * boolToReal (x j) * Q i j else 0 := by
  unfold quboEnergy
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]

/-- Split `quboEnergy` into diagonal (linear) terms and strictly upper-triangular (quadratic)
terms. -/
theorem quboEnergy_eq_diag_add_offDiag {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) :
    quboEnergy Q x =
      (∑ i : Fin n, boolToReal (x i) * Q i i) +
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then boolToReal (x i) * boolToReal (x j) * Q i j else 0 := by
  rw [quboEnergy_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit :
      (∑ j : Fin n, if i ≤ j then boolToReal (x i) * boolToReal (x j) * Q i j else 0) =
      (if i ≤ i then boolToReal (x i) * boolToReal (x i) * Q i i else 0) +
      ∑ j ∈ Finset.univ.erase i,
        if i ≤ j then boolToReal (x i) * boolToReal (x j) * Q i j else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [hsplit]
  have hdiag : (if i ≤ i then boolToReal (x i) * boolToReal (x i) * Q i i else 0) =
      boolToReal (x i) * Q i i := by
    simp [boolToReal_mul_self]
  rw [hdiag]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [lt_irrefl, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : j ≠ i := Finset.ne_of_mem_erase hj
  have hiff : i ≤ j ↔ i < j := ⟨fun h ↦ lt_of_le_of_ne h hne.symm, fun h ↦ le_of_lt h⟩
  simp [hiff]

/-- Set qubit `i` of a binary vector `x` to value `b`. -/
def setBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) : Fin n → Bool :=
  Function.update x i b

@[simp]
theorem setBit_self {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    setBit x i b i = b := by
  exact Function.update_self i b x

@[simp]
theorem setBit_of_ne {n : ℕ} (x : Fin n → Bool) {i k : Fin n} (b : Bool) (h : k ≠ i) :
    setBit x i b k = x k := by
  exact Function.update_of_ne h b x

/-- Set qubits `i` and `j` of a binary vector `x` to `(b₁, b₂)` (matching the paper's notation
`x^{(i=b₁, j=b₂)}`). When `i ≠ j`, the two updates commute. -/
def setPair {n : ℕ} (x : Fin n → Bool) (i j : Fin n) (b₁ b₂ : Bool) : Fin n → Bool :=
  Function.update (Function.update x i b₁) j b₂

@[simp]
theorem setPair_fst {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (h : i ≠ j) (b₁ b₂ : Bool) :
    setPair x i j b₁ b₂ i = b₁ := by
  simp [setPair, Function.update_of_ne h]

@[simp]
theorem setPair_snd {n : ℕ} (x : Fin n → Bool) (i j : Fin n) (b₁ b₂ : Bool) :
    setPair x i j b₁ b₂ j = b₂ := by
  simp [setPair]

@[simp]
theorem setPair_other {n : ℕ} (x : Fin n → Bool) {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j)
    (b₁ b₂ : Bool) :
    setPair x i j b₁ b₂ k = x k := by
  simp [setPair, Function.update_of_ne hj, Function.update_of_ne hi]

/-- `setPair` expressed as two nested `setBit` updates. -/
theorem setPair_eq_setBit_setBit {n : ℕ} (x : Fin n → Bool) (i j : Fin n) (b₁ b₂ : Bool) :
    setPair x i j b₁ b₂ = setBit (setBit x i b₁) j b₂ := by rfl

/-- Updating two distinct coordinates commutes. -/
theorem setPair_comm {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (h : i ≠ j) (b₁ b₂ : Bool) :
    setPair x i j b₁ b₂ = setPair x j i b₂ b₁ := by
  funext k
  by_cases hki : k = i
  · subst hki; simp [setPair, h]
  · by_cases hkj : k = j
    · subst hkj; simp [setPair, h.symm]
    · simp [setPair, hki, hkj]

/-- Setting a pair `(i, j)` to its existing values leaves `x` unchanged. -/
theorem setPair_eq_self {n : ℕ} (x : Fin n → Bool) (i j : Fin n) :
    setPair x i j (x i) (x j) = x := by
  simp [setPair]

/-- Exact energy difference when setting a single qubit `i` from `false` to `true` in a symmetric
QUBO matrix `Q`. -/
theorem quboEnergy_setBit_true_sub_false {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (x : Fin n → Bool) (i : Fin n) :
    quboEnergy Q (setBit x i true) - quboEnergy Q (setBit x i false) =
      Q i i + ∑ k ∈ Finset.univ.erase i, Q i k * boolToReal (x k) := by
  rw [quboEnergy_eq_diag_add_offDiag, quboEnergy_eq_diag_add_offDiag]
  have hdiag :
      (∑ u : Fin n, boolToReal (setBit x i true u) * Q u u) -
      (∑ u : Fin n, boolToReal (setBit x i false u) * Q u u) = Q i i := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest :
        ∑ u ∈ Finset.univ.erase i,
          (boolToReal (setBit x i true u) * Q u u -
            boolToReal (setBit x i false u) * Q u u) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hne : u ≠ i := Finset.ne_of_mem_erase hu
      simp [setBit_of_ne _ _ hne]
    simp [hrest]
  have hoff :
      (∑ u : Fin n, ∑ v : Fin n,
        if u < v then boolToReal (setBit x i true u) * boolToReal (setBit x i true v) * Q u v
        else 0) -
      (∑ u : Fin n, ∑ v : Fin n,
        if u < v then boolToReal (setBit x i false u) * boolToReal (setBit x i false v) * Q u v
        else 0) =
      ∑ k ∈ Finset.univ.erase i, Q i k * boolToReal (x k) := by
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ u : Fin n,
        (∑ v : Fin n,
          if u < v then boolToReal (setBit x i true u) * boolToReal (setBit x i true v) * Q u v
          else 0) -
        (∑ v : Fin n,
          if u < v then boolToReal (setBit x i false u) * boolToReal (setBit x i false v) * Q u v
          else 0) =
        ∑ v : Fin n,
          if u < v then
            (boolToReal (setBit x i true u) * boolToReal (setBit x i true v) -
             boolToReal (setBit x i false u) * boolToReal (setBit x i false v)) * Q u v
          else 0 := fun u ↦ by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> ring
    simp_rw [hinner]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hi_row :
        (∑ v : Fin n,
          if i < v then
            (boolToReal (setBit x i true i) * boolToReal (setBit x i true v) -
             boolToReal (setBit x i false i) * boolToReal (setBit x i false v)) * Q i v
          else 0) =
        ∑ k ∈ Finset.univ.erase i, if i < k then Q i k * boolToReal (x k) else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [lt_irrefl, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ i := Finset.ne_of_mem_erase hk
      split_ifs
      · simp [setBit_of_ne _ _ hne, mul_comm]
      · rfl
    have hother_rows :
        (∑ u ∈ Finset.univ.erase i, ∑ v : Fin n,
          if u < v then
            (boolToReal (setBit x i true u) * boolToReal (setBit x i true v) -
             boolToReal (setBit x i false u) * boolToReal (setBit x i false v)) * Q u v
          else 0) =
        ∑ k ∈ Finset.univ.erase i, if k < i then Q i k * boolToReal (x k) else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hne : u ≠ i := Finset.ne_of_mem_erase hu
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest :
          ∑ v ∈ Finset.univ.erase i,
            (if u < v then
              (boolToReal (setBit x i true u) * boolToReal (setBit x i true v) -
               boolToReal (setBit x i false u) * boolToReal (setBit x i false v)) * Q u v
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hnv : v ≠ i := Finset.ne_of_mem_erase hv
        split_ifs
        · simp [setBit_of_ne _ _ hne, setBit_of_ne _ _ hnv]
        · rfl
      rw [hrest, add_zero]
      split_ifs
      · have hsym : Q u i = Q i u := hQ.apply i u
        simp [setBit_of_ne _ _ hne, hsym, mul_comm]
      · rfl
    rw [hi_row, hother_rows, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : k ≠ i := Finset.ne_of_mem_erase hk
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, not_lt.mpr (le_of_lt hlt)]
    · simp [hgt, not_lt.mpr (le_of_lt hgt)]
  linarith

/-- Energy difference between `x^{(i=1, j=0)}` and `x^{(i=0, j=0)}` for symmetric `Q` and
`i ≠ j`. -/
theorem quboEnergy_setPair_true_false_sub {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (x : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    quboEnergy Q (setPair x i j true false) - quboEnergy Q (setPair x i j false false) =
      Q i i + ∑ k ∈ (Finset.univ.erase i).erase j, Q i k * boolToReal (x k) := by
  have h1 : setPair x i j true false = setBit (setBit x j false) i true := by
    rw [setPair_comm x hij, setPair_eq_setBit_setBit]
  have h2 : setPair x i j false false = setBit (setBit x j false) i false := by
    rw [setPair_comm x hij, setPair_eq_setBit_setBit]
  rw [h1, h2, quboEnergy_setBit_true_sub_false hQ]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  simp only [setBit_self, boolToReal_false, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  simp [setBit_of_ne _ _ hkj]

/-- Energy difference between `x^{(i=0, j=1)}` and `x^{(i=0, j=0)}` for symmetric `Q` and
`i ≠ j`. -/
theorem quboEnergy_setPair_false_true_sub {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (x : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    quboEnergy Q (setPair x i j false true) - quboEnergy Q (setPair x i j false false) =
      Q j j + ∑ k ∈ (Finset.univ.erase i).erase j, Q j k * boolToReal (x k) := by
  rw [setPair_comm x hij false true, setPair_comm x hij false false,
    quboEnergy_setPair_true_false_sub hQ x hij.symm]
  congr 1
  rw [Finset.erase_right_comm]

/-- Energy difference between `x^{(i=1, j=1)}` and `x^{(i=0, j=1)}` for symmetric `Q` and
`i ≠ j`. -/
theorem quboEnergy_setPair_true_true_sub_false_true {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (x : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    quboEnergy Q (setPair x i j true true) - quboEnergy Q (setPair x i j false true) =
      Q i i + Q i j + ∑ k ∈ (Finset.univ.erase i).erase j, Q i k * boolToReal (x k) := by
  have h1 : setPair x i j true true = setBit (setBit x j true) i true := by
    rw [setPair_comm x hij, setPair_eq_setBit_setBit]
  have h2 : setPair x i j false true = setBit (setBit x j true) i false := by
    rw [setPair_comm x hij, setPair_eq_setBit_setBit]
  rw [h1, h2, quboEnergy_setBit_true_sub_false hQ]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  simp only [setBit_self, boolToReal_true, mul_one]
  have hsum :
      (∑ k ∈ (Finset.univ.erase i).erase j, Q i k * boolToReal (setBit x j true k)) =
      ∑ k ∈ (Finset.univ.erase i).erase j, Q i k * boolToReal (x k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [setBit_of_ne _ _ (Finset.mem_erase.mp hk).1]
  rw [hsum]
  ring

/-- Energy difference between `x^{(i=1, j=1)}` and `x^{(i=1, j=0)}` for symmetric `Q` and
`i ≠ j`. -/
theorem quboEnergy_setPair_true_true_sub_true_false {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (x : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    quboEnergy Q (setPair x i j true true) - quboEnergy Q (setPair x i j true false) =
      Q j j + Q i j + ∑ k ∈ (Finset.univ.erase i).erase j, Q j k * boolToReal (x k) := by
  have hsym : Q j i = Q i j := hQ.apply i j
  rw [setPair_comm x hij true true, setPair_comm x hij true false,
    quboEnergy_setPair_true_true_sub_false_true hQ x hij.symm, hsym, Finset.erase_right_comm]

/-- Energy difference between `x^{(i=1, j=1)}` and `x^{(i=0, j=0)}` for symmetric `Q` and
`i ≠ j`. -/
theorem quboEnergy_setPair_true_true_sub_false_false {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (x : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    quboEnergy Q (setPair x i j true true) - quboEnergy Q (setPair x i j false false) =
      Q i i + Q j j + Q i j +
        ∑ k ∈ (Finset.univ.erase i).erase j, (Q i k + Q j k) * boolToReal (x k) := by
  have h1 := quboEnergy_setPair_true_true_sub_false_true hQ x hij
  have h2 := quboEnergy_setPair_false_true_sub hQ x hij
  have hsum :
      (∑ k ∈ (Finset.univ.erase i).erase j, (Q i k + Q j k) * boolToReal (x k)) =
      (∑ k ∈ (Finset.univ.erase i).erase j, Q i k * boolToReal (x k)) +
      (∑ k ∈ (Finset.univ.erase i).erase j, Q j k * boolToReal (x k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Global optimality of a binary vector `x` for the QUBO Hamiltonian `quboEnergy Q`. -/
def IsOptimalSolution {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) : Prop :=
  ∀ y : Fin n → Bool, quboEnergy Q x ≤ quboEnergy Q y

/-- Characterization of `IsOptimalSolution`. -/
theorem isOptimalSolution_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → Bool} :
    IsOptimalSolution Q x ↔ ∀ y : Fin n → Bool, quboEnergy Q x ≤ quboEnergy Q y := by rfl

/-- Every finite QUBO instance admits a global optimal solution. -/
theorem exists_optimalSolution {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ∃ x : Fin n → Bool, IsOptimalSolution Q x := by
  have hne : (Finset.univ : Finset (Fin n → Bool)).Nonempty :=
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ (quboEnergy Q) hne
  exact ⟨x, fun y ↦ hx y (Finset.mem_univ y)⟩

/-- Number of nonzero off-diagonal couplings `{i < j | Q i j ≠ 0}` in a QUBO matrix `Q`
(denoted `C` in Section I and `# Couplings` in Sections IV–V). -/
noncomputable def couplingCount {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2 ∧ Q p.1 p.2 ≠ 0)).card

/-- Cardinality characterization of `couplingCount`. -/
theorem couplingCount_eq_card {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    [DecidablePred fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ Q p.1 p.2 ≠ 0] :
    couplingCount Q =
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2 ∧ Q p.1 p.2 ≠ 0)).card := by
  classical
  unfold couplingCount
  congr 1
  ext p
  simp

/-- Two QUBO matrices with identical off-diagonal nonzero supports have equal `couplingCount`. -/
theorem couplingCount_congr {n : ℕ} {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j : Fin n, i < j → (Q₁ i j ≠ 0 ↔ Q₂ i j ≠ 0)) :
    couplingCount Q₁ = couplingCount Q₂ := by
  classical
  rw [couplingCount_eq_card, couplingCount_eq_card]
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right (h i j)

/-- Number of two-qubit CNOT gates `2 * C * p` in a `p`-layer QAOA circuit for a QUBO with `C`
nonzero couplings (Section I, `main.tex:89`). -/
def cnotCount (C p : ℕ) : ℕ :=
  2 * C * p

/-- Explicit formula for `cnotCount`. -/
theorem cnotCount_eq (C p : ℕ) : cnotCount C p = 2 * C * p := by rfl

/-- Bounding a binary-weighted sum by the sum of absolute weights. -/
theorem abs_sum_mul_boolToReal_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (x : ι → Bool) :
    |∑ k ∈ s, c k * boolToReal (x k)| ≤ ∑ k ∈ s, |c k| := by
  calc
    |∑ k ∈ s, c k * boolToReal (x k)| ≤ ∑ k ∈ s, |c k * boolToReal (x k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ s, |c k| * boolToReal (x k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [abs_mul, abs_boolToReal]
    _ ≤ ∑ k ∈ s, |c k| := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      calc
        |c k| * boolToReal (x k) ≤ |c k| * 1 :=
          mul_le_mul_of_nonneg_left (boolToReal_le_one _) (abs_nonneg _)
        _ = |c k| := mul_one _

/-- Upper-triangular `ℓ₁` weight `∑_{i ≤ j} |Q_{i,j}|` of a QUBO matrix `Q` (penalty value `z`
in the Proposition, `main.tex:356`). -/
def totalAbsWeight {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), |Q i j|

/-- Single-entry bound `|Q i j| ≤ totalAbsWeight Q` for a symmetric matrix `Q`. -/
theorem abs_entry_le_totalAbsWeight {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (i j : Fin n) : |Q i j| ≤ totalAbsWeight Q := by
  unfold totalAbsWeight
  rcases le_total i j with hij | hji
  · calc
      |Q i j| ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ i ≤ v), |Q i v| :=
        Finset.single_le_sum (f := fun v ↦ |Q i v|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
      _ ≤ ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u ≤ v), |Q u v| :=
        Finset.single_le_sum
          (f := fun u ↦ ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u ≤ v), |Q u v|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  · rw [hQ.apply j i]
    calc
      |Q j i| ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ j ≤ v), |Q j v| :=
        Finset.single_le_sum (f := fun v ↦ |Q j v|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hji⟩)
      _ ≤ ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u ≤ v), |Q u v| :=
        Finset.single_le_sum
          (f := fun u ↦ ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u ≤ v), |Q u v|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)

/-- Full-matrix `ℓ₁` weight `∑_{i, j} |Q_{i,j}|` of a QUBO matrix `Q`. -/
def fullAbsWeight {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |Q i j|

/-- The upper-triangular `ℓ₁` weight `totalAbsWeight Q` is always nonnegative. -/
theorem totalAbsWeight_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ totalAbsWeight Q := by
  unfold totalAbsWeight
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The upper-triangular `ℓ₁` weight is at most the full-matrix `ℓ₁` weight. -/
theorem totalAbsWeight_le_fullAbsWeight {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    totalAbsWeight Q ≤ fullAbsWeight Q := by
  unfold totalAbsWeight fullAbsWeight
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _

/-- For a symmetric matrix `Q`, the sum of `|Q i k|` over `k ≠ i` is bounded above by the
upper-triangular total weight `totalAbsWeight Q`. -/
theorem sum_abs_offDiag_le_totalAbsWeight {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (i : Fin n) :
    ∑ k ∈ Finset.univ.erase i, |Q i k| ≤ totalAbsWeight Q := by
  have hpair :
      (∑ k ∈ Finset.univ.erase i, |Q i k|) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k), |Q i k|) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), |Q k i|) := by
    have hsplit : Finset.univ.erase i =
        Finset.univ.filter (fun k : Fin n ↦ i < k) ∪
        Finset.univ.filter (fun k : Fin n ↦ k < i) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      constructor
      · intro h; exact (lt_or_gt_of_ne h).symm
      · rintro (h | h)
        · exact ne_of_gt h
        · exact ne_of_lt h
    have hdisj : Disjoint (Finset.univ.filter (fun k : Fin n ↦ i < k))
        (Finset.univ.filter (fun k : Fin n ↦ k < i)) := by
      rw [Finset.disjoint_filter]
      intro k _ h1 h2
      exact lt_asymm h1 h2
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hQ.apply k i]
  rw [hpair]
  unfold totalAbsWeight
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 :
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k), |Q i k|) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), |Q i j| := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact le_of_lt hk
  have h2 :
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), |Q k i|) ≤
      ∑ u ∈ Finset.univ.erase i,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ u ≤ j), |Q u j| := by
    calc
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), |Q k i|)
          ≤ ∑ u ∈ Finset.univ.filter (fun k : Fin n ↦ k < i),
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ u ≤ j), |Q u j| := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            have hlt : u < i := (Finset.mem_filter.mp hu).2
            exact Finset.single_le_sum (f := fun j ↦ |Q u j|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_of_lt hlt⟩)
      _ ≤ ∑ u ∈ Finset.univ.erase i,
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ u ≤ j), |Q u j| := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact Finset.mem_erase.mpr ⟨ne_of_lt hu, Finset.mem_univ u⟩
  linarith

/-- If a symmetric matrix `Q` has a nonzero entry, then `totalAbsWeight Q > 0`. -/
theorem totalAbsWeight_pos_of_ne_zero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {i j : Fin n} (hne : Q i j ≠ 0) :
    0 < totalAbsWeight Q :=
  lt_of_lt_of_le (abs_pos.mpr hne) (abs_entry_le_totalAbsWeight hQ i j)

/-- A QUBO matrix `Q` has bit-flip symmetry if complementing every bit preserves energy:
`H(1 - x) = H(x)` for all `x` (Section III.A, `main.tex:175`). -/
def HasBitFlipSymmetry {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → Bool, quboEnergy Q (fun i ↦ !(x i)) = quboEnergy Q x

/-- Characterization of `HasBitFlipSymmetry`. -/
theorem hasBitFlipSymmetry_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    HasBitFlipSymmetry Q ↔ ∀ x : Fin n → Bool, quboEnergy Q (fun i ↦ !(x i)) = quboEnergy Q x := by
  rfl

/-- Qubits `i` and `j` are qubit-permutation-symmetric if they share identical couplings to every
qubit `k` (Section III.B, `main.tex:190-193`). -/
def IsQubitPermSymmetric {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : Prop :=
  ∀ k : Fin n, Q i k = Q j k

/-- Characterization of `IsQubitPermSymmetric`. -/
theorem isQubitPermSymmetric_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n} :
    IsQubitPermSymmetric Q i j ↔ ∀ k : Fin n, Q i k = Q j k := by rfl

/-- Definition 1 (Conflicting qubits, Section IV, `main.tex:212-214`):
distinct qubits `i` and `j` are conflicting iff setting both to `1` yields strictly higher energy
than setting `(i, j)` to `(1, 0)`, `(0, 1)`, or `(0, 0)`, for every assignment to the remaining
qubits. -/
def IsConflicting {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ x : Fin n → Bool,
    quboEnergy Q (setPair x i j true false) < quboEnergy Q (setPair x i j true true) ∧
    quboEnergy Q (setPair x i j false true) < quboEnergy Q (setPair x i j true true) ∧
    quboEnergy Q (setPair x i j false false) < quboEnergy Q (setPair x i j true true)

/-- Characterization of `IsConflicting`. -/
theorem isConflicting_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n} :
    IsConflicting Q i j ↔
      i ≠ j ∧ ∀ x : Fin n → Bool,
        quboEnergy Q (setPair x i j true false) < quboEnergy Q (setPair x i j true true) ∧
        quboEnergy Q (setPair x i j false true) < quboEnergy Q (setPair x i j true true) ∧
        quboEnergy Q (setPair x i j false false) < quboEnergy Q (setPair x i j true true) := by rfl

/-- The conflicting-qubits relation is symmetric in `i` and `j`. -/
theorem IsConflicting.symm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n}
    (h : IsConflicting Q i j) : IsConflicting Q j i := by
  refine ⟨h.1.symm, fun x ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2 x
  rw [setPair_comm x h.1 true true] at h1 h2 h3
  rw [setPair_comm x h.1 true false] at h1
  rw [setPair_comm x h.1 false true] at h2
  rw [setPair_comm x h.1 false false] at h3
  exact ⟨h2, h1, h3⟩

/-- A binary vector `x` is valid with respect to a pair `(i, j)` if `x i = false` or `x j = false`
(Section IV.B, `main.tex:353`). -/
def IsValidForPair {n : ℕ} (i j : Fin n) (x : Fin n → Bool) : Prop :=
  x i = false ∨ x j = false

/-- Characterization of `IsValidForPair`. -/
theorem isValidForPair_iff {n : ℕ} {i j : Fin n} {x : Fin n → Bool} :
    IsValidForPair i j x ↔ x i = false ∨ x j = false := by rfl

/-- A binary vector `x` is a valid solution for `Q` if it violates no conflicting qubit pair
(Section IV.B, `main.tex:353`). -/
def IsValidSolution {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, IsConflicting Q i j → IsValidForPair i j x

/-- Characterization of `IsValidSolution`. -/
theorem isValidSolution_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → Bool} :
    IsValidSolution Q x ↔ ∀ i j : Fin n, IsConflicting Q i j → IsValidForPair i j x := by rfl

/-- The set of other qubits `k ∉ {i, j}` to which `i` and `j` have identical nonzero couplings. -/
noncomputable def commonCouplings {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j ∧ Q i k = Q j k ∧ Q i k ≠ 0)

/-- Membership characterization for `commonCouplings Q i j`. -/
theorem mem_commonCouplings {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {i j k : Fin n} :
    k ∈ commonCouplings Q i j ↔ k ≠ i ∧ k ≠ j ∧ Q i k = Q j k ∧ Q i k ≠ 0 := by
  classical
  simp [commonCouplings]

/-- `commonCouplings Q i j` is symmetric in `i` and `j`. -/
theorem commonCouplings_comm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    commonCouplings Q i j = commonCouplings Q j i := by
  ext k
  simp only [mem_commonCouplings]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2, h1, h3.symm, h3 ▸ h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2, h1, h3.symm, h3 ▸ h4⟩

/-- Definition 2 (Semi-symmetry, Section IV, `main.tex:283-289`):
conflicting qubits `(i, j)` are semi-symmetric iff there exists a subset `U ⊆ {1..n} \ {i, j}`
of size at least `3` such that `Q i k = Q j k ≠ 0` for all `k ∈ U`. -/
def IsSemiSymmetric {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : Prop :=
  IsConflicting Q i j ∧
    ∃ U : Finset (Fin n),
      i ∉ U ∧ j ∉ U ∧ 3 ≤ U.card ∧ ∀ k ∈ U, Q i k = Q j k ∧ Q i k ≠ 0

/-- Semi-symmetry of `(i, j)` is equivalent to `(i, j)` being conflicting and having at least `3`
elements in `commonCouplings Q i j`. -/
theorem isSemiSymmetric_iff_card_commonCouplings {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    IsSemiSymmetric Q i j ↔ IsConflicting Q i j ∧ 3 ≤ (commonCouplings Q i j).card := by
  constructor
  · rintro ⟨hc, U, hiU, hjU, hcard, hU⟩
    refine ⟨hc, hcard.trans (Finset.card_le_card fun k hk ↦ ?_)⟩
    rw [mem_commonCouplings]
    exact ⟨fun h ↦ hiU (h ▸ hk), fun h ↦ hjU (h ▸ hk), (hU k hk).1, (hU k hk).2⟩
  · rintro ⟨hc, hcard⟩
    refine ⟨hc, commonCouplings Q i j, ?_, ?_, hcard, fun k hk ↦ ?_⟩
    · intro hi; exact (mem_commonCouplings.mp hi).1 rfl
    · intro hj; exact (mem_commonCouplings.mp hj).2.1 rfl
    · exact ⟨(mem_commonCouplings.mp hk).2.2.1, (mem_commonCouplings.mp hk).2.2.2⟩

end Papers.arxiv_2411_08824

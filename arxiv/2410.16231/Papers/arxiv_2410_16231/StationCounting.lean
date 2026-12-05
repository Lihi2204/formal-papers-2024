module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Radvand, Alireza Talebpour, Homa
   Khosravian, "A Quantum Optimization Algorithm for Optimal Electric Vehicle Charging Station
   Placement for Intercity Trips", arXiv:2410.16231 (v3), https://arxiv.org/abs/2410.16231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumGates
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2410_16231.OracleCircuit
public import Papers.arxiv_2410_16231.QuantumGates

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Phase Estimation Station Counting, Integer Comparator, and Diffuser Circuit

Formalizes Section 6.2 (`Station Counting`, `main.tex` lines 387–441) and the gate-level Grover
diffuser circuit of Tina Radvand, Alireza Talebpour, and Homa Khosravian, *"A Quantum
Optimization Algorithm for Optimal Electric Vehicle Charging Station Placement for Intercity
Trips"* (`arXiv:2410.16231v3`), under standard Lean axioms.

## Main declarations

- **Tensor-power phase gate and eigenphase equation**: `allDyadicPhase`, `allDyadicPhase_apply`,
  `allDyadicPhase_ket_prod`, `allDyadicPhase_ket_stationCount`, `allDyadicPhase_ket_qftPhase`,
  `allDyadicPhase_pow_ket`.
- **Exact QPE station counter and logarithmic active-qubit bound**: `bitVecToNat`, `natToBitVec`,
  `bitVecEquivFin`, `prodRegState`, `norm_prodRegState`, `liftLeftRegUnitary`,
  `liftSubRegUnitary`, `qftAncillaUnitary`, `controlledDyadicPhaseGate`,
  `controlledPhaseCascade`, `qpeStationCountUnitary`, `qpeStationCountUnitary_prodRegState`,
  `qpeStationCountUnitary_regKet`, `qpeStationCountUnitary_symm_regKet`,
  `natToBitVec_stationCount_eq_false_of_clog_le`, `activeAncilla_stationCount_le_clog`.
- **Reversible integer comparator**: `integerComparatorPerm`, `integerComparatorUnitary`,
  `integerComparatorUnitary_symm`, `integerComparatorUnitary_stationCount`,
  `integerComparator_active_input_le_clog`.
- **Diffuser eigenbasis and gate-level circuit**: `allPauliX`, `diffuserCoreUnitary`,
  `diffuserCircuitUnitary`, `diffuserCoreUnitary_apply`,
  `diffuserCoreUnitary_eq_neg_reflect_ket_false`, `groverDiffuser_eq_neg_of_inner_eq_zero`,
  `reflectUniform_uniformSuperposition`, `reflectUniform_eq24_counterexample`,
  `bornProb_neg_state`.

## Source correspondence

- `main.tex`, Section 6.2 (`Station Counting`, lines 387–441) and Appendix C (`app:hamming_proof`):
  - Hamming-weight QPE circuit (`fig:H`, lines 390–408): `allDyadicPhase`,
    `qpeStationCountUnitary`, `activeAncilla_stationCount_le_clog`.
  - Integer comparator (`IntegerComparator`, lines 410–415): `integerComparatorUnitary`.
  - Diffuser eigenbasis & circuit: `diffuserCoreUnitary`, `diffuserCircuitUnitary`,
    `groverDiffuser_eq_neg_of_inner_eq_zero`. (`reflectUniform_eq24_counterexample` is retained
    as a general reflection fact originally motivated by a `v1`-only piecewise formula removed in
    `v3`.)
-/

public section

namespace Papers.arxiv_2410_16231

open scoped BigOperators InnerProductSpace
open QuantumInformation

/-! ### Section 1: Tensor-Power Phase Gate $R_n^{\otimes n}$ and Eigenphase Equation
(`main.tex` lines 901–906, Eq. (30)) -/

private noncomputable def prefixDyadicPhase (n : ℕ) :
    ∀ k : ℕ, k ≤ n → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
  | 0, _ => LinearIsometryEquiv.refl ℂ (QubitSpace n)
  | k + 1, hk => (prefixDyadicPhase n k (Nat.le_of_succ_le hk)).trans (dyadicPhaseWire n ⟨k, hk⟩)

private lemma prefixDyadicPhase_apply (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (ψ : QubitSpace n) (S : Fin n → Bool),
      (prefixDyadicPhase n k hk ψ).ofLp S =
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
          if S j then Complex.exp (2 * Real.pi * Complex.I / (2 ^ n : ℂ)) else 1) * ψ.ofLp S
  | 0, _, ψ, S => by simp [prefixDyadicPhase]
  | k + 1, hk, ψ, S => by
    simp only [prefixDyadicPhase, LinearIsometryEquiv.trans_apply, dyadicPhaseWire_apply,
      prefixDyadicPhase_apply n k (Nat.le_of_succ_le hk)]
    have hsplit : Finset.univ.filter (fun j : Fin n ↦ j.val < k + 1) =
        insert (⟨k, hk⟩ : Fin n) (Finset.univ.filter (fun j : Fin n ↦ j.val < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hsplit, Finset.prod_insert (by simp)]; ring

/-- Tensor-power dyadic phase gate $R_n^{\otimes n}$ composed from single-wire `dyadicPhaseWire n i`
gates across all `n` wires of `QubitSpace n`. -/
noncomputable def allDyadicPhase (n : ℕ) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  prefixDyadicPhase n n le_rfl

/-- Coordinatewise diagonal action of $R_n^{\otimes n}$ on `QubitSpace n`. -/
@[simp]
theorem allDyadicPhase_apply (n : ℕ) (ψ : QubitSpace n) (S : Fin n → Bool) :
    (allDyadicPhase n ψ).ofLp S =
      (∏ j : Fin n, if S j then Complex.exp (2 * Real.pi * Complex.I / (2 ^ n : ℂ)) else 1) *
        ψ.ofLp S := by
  rw [allDyadicPhase, prefixDyadicPhase_apply]
  have hall : Finset.univ.filter (fun j : Fin n ↦ j.val < n) = Finset.univ := by ext j; simp
  rw [hall]

/-- Product-of-exponentials eigenphase action of $R_n^{\otimes n}$ on a computational basis ket
`|S⟩`. -/
theorem allDyadicPhase_ket_prod {n : ℕ} (S : Fin n → Bool) :
    allDyadicPhase n (ket S) =
      (∏ j : Fin n,
        Complex.exp (2 * Real.pi * Complex.I * (if S j then 1 else 0) / (2 ^ n : ℂ))) • ket S := by
  ext T
  rw [allDyadicPhase_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  by_cases hT : T = S
  · subst hT; congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_; cases T j <;> simp
  · simp [hT]

/-- Hamming-weight eigenphase action $R_n^{\otimes n}|S\rangle =
\exp(2\pi i \cdot \mathrm{stationCount}(S) / 2^n)|S\rangle$. -/
theorem allDyadicPhase_ket_stationCount {n : ℕ} (S : Fin n → Bool) :
    allDyadicPhase n (ket S) =
      Complex.exp (2 * Real.pi * Complex.I * (stationCount S : ℂ) / (2 ^ n : ℂ)) • ket S := by
  rw [allDyadicPhase_ket_prod, ← Complex.exp_sum]
  congr 2; rw [stationCount_eq_sum]; push_cast; rw [Finset.mul_sum, Finset.sum_div]

private lemma qftPhase_two_pow_eq (n : ℕ) (a b : ℕ) :
    QuantumQuery.qftPhase (2 ^ n) a b =
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (2 ^ n : ℂ)) := by
  rw [QuantumQuery.qftPhase_def]; congr 1; push_cast; ring

/-- Eigenphase action of $R_n^{\otimes n}$ on `ket S` expressed via `QuantumQuery.qftPhase`. -/
theorem allDyadicPhase_ket_qftPhase {n : ℕ} (S : Fin n → Bool) :
    allDyadicPhase n (ket S) = QuantumQuery.qftPhase (2 ^ n) (stationCount S) 1 • ket S := by
  have h1 := qftPhase_two_pow_eq n (stationCount S) 1
  simp only [Nat.cast_one, mul_one] at h1
  rw [allDyadicPhase_ket_stationCount, h1]

/-- Iterated eigenphase action $(R_n^{\otimes n})^y |S\rangle =
\mathrm{qftPhase}(2^n, \mathrm{stationCount}(S), y)|S\rangle$ for any $y \in \mathbb{N}$. -/
theorem allDyadicPhase_pow_ket {n : ℕ} (S : Fin n → Bool) (y : ℕ) :
    ((allDyadicPhase n) ^ y) (ket S) =
      QuantumQuery.qftPhase (2 ^ n) (stationCount S) y • ket S := by
  induction y with
  | zero => simp [QuantumQuery.qftPhase_zero_right]
  | succ y ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih, map_smul,
      allDyadicPhase_ket_qftPhase, smul_smul]
    congr 1
    have h1 := qftPhase_two_pow_eq n (stationCount S) 1
    simp only [Nat.cast_one] at h1
    rw [qftPhase_two_pow_eq, h1, qftPhase_two_pow_eq, ← Complex.exp_add]
    congr 1; push_cast; ring

/-! ### Section 2: Binary Encoding, Register Tensor Lifts, and Exact QPE Station Counter
(`main.tex` lines 906–922, Figure `\label{fig:ْْQPE}`) -/

/-- Little-endian natural-number value $\sum_{r=0}^{n-1} x_r 2^r$ of an `n`-bit Boolean vector. -/
def bitVecToNat {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ r : Fin n, (if x r then 1 else 0) * 2 ^ r.val

/-- Little-endian `n`-bit Boolean representation of `k : ℕ` via `Nat.testBit`. -/
def natToBitVec (n k : ℕ) : Fin n → Bool := fun r ↦ Nat.testBit k r.val

lemma bitVecToNat_def {n : ℕ} (x : Fin n → Bool) :
    bitVecToNat x = ∑ r : Fin n, (if x r then 1 else 0) * 2 ^ r.val := by rfl

@[simp]
lemma natToBitVec_apply (n k : ℕ) (r : Fin n) :
    natToBitVec n k r = Nat.testBit k r.val := by rfl

private lemma bitVecToNat_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    bitVecToNat x = (if x 0 then 1 else 0) + 2 * bitVecToNat (x ∘ Fin.succ) := by
  rw [bitVecToNat_def, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', bitVecToNat_def,
    Finset.mul_sum, Function.comp_apply]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; ring

/-- Every `n`-bit Boolean vector encodes a natural number strictly less than $2^n$. -/
theorem bitVecToNat_lt_two_pow {n : ℕ} (x : Fin n → Bool) : bitVecToNat x < 2 ^ n := by
  induction n with
  | zero => simp [bitVecToNat_def]
  | succ n ih =>
    rw [bitVecToNat_succ, pow_succ']
    have hlt := ih (x ∘ Fin.succ)
    cases x 0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-- Left-inverse property: decoding the bits of `bitVecToNat x` recovers `x`. -/
@[simp]
theorem natToBitVec_bitVecToNat {n : ℕ} (x : Fin n → Bool) :
    natToBitVec n (bitVecToNat x) = x := by
  induction n with
  | zero => ext r; exact Fin.elim0 r
  | succ n ih =>
    ext r; refine Fin.cases ?_ ?_ r
    · rw [natToBitVec_apply, Fin.val_zero, bitVecToNat_succ, Nat.testBit_zero]
      cases x 0 <;> simp [Nat.add_mul_mod_self_left]
    · intro j
      rw [natToBitVec_apply, Fin.val_succ, bitVecToNat_succ, Nat.testBit_succ]
      have hdiv : ((if x 0 then 1 else 0) + 2 * bitVecToNat (x ∘ Fin.succ)) / 2 =
          bitVecToNat (x ∘ Fin.succ) := by
        cases x 0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      rw [hdiv]; exact congrFun (ih (x ∘ Fin.succ)) j

/-- Right-inverse property: for `k < 2 ^ n`, `bitVecToNat (natToBitVec n k) = k`. -/
@[simp]
theorem bitVecToNat_natToBitVec {n k : ℕ} (hk : k < 2 ^ n) :
    bitVecToNat (natToBitVec n k) = k := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hk; subst hk; simp [bitVecToNat_def]
  | succ n ih =>
    rw [bitVecToNat_succ]
    have hsucc : natToBitVec (n + 1) k ∘ Fin.succ = natToBitVec n (k / 2) := by
      ext j; simp [Nat.testBit_succ]
    have hk2 : k / 2 < 2 ^ n := by rw [pow_succ'] at hk; omega
    rw [hsucc, ih hk2, natToBitVec_apply, Fin.val_zero, Nat.testBit_zero]
    by_cases hmod : k % 2 = 1 <;> simp only [hmod, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Canonical little-endian bijection between `n`-bit Boolean vectors and `Fin (2 ^ n)`. -/
def bitVecEquivFin (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun x := ⟨bitVecToNat x, bitVecToNat_lt_two_pow x⟩
  invFun m := natToBitVec n m.val
  left_inv x := natToBitVec_bitVecToNat x
  right_inv m := Fin.ext (bitVecToNat_natToBitVec m.isLt)

@[simp]
lemma bitVecEquivFin_val {n : ℕ} (x : Fin n → Bool) :
    (bitVecEquivFin n x).val = bitVecToNat x := by rfl

@[simp]
lemma bitVecEquivFin_symm_apply {n : ℕ} (m : Fin (2 ^ n)) :
    (bitVecEquivFin n).symm m = natToBitVec n m.val := by rfl

@[simp]
lemma bitVecToNat_false (n : ℕ) : bitVecToNat (fun _ : Fin n ↦ false) = 0 := by
  simp [bitVecToNat_def]

@[simp]
lemma natToBitVec_zero (n : ℕ) : natToBitVec n 0 = fun _ ↦ false := by ext r; simp

@[simp]
lemma bitVecEquivFin_false (n : ℕ) :
    bitVecEquivFin n (fun _ ↦ false) = ⟨0, Nat.two_pow_pos n⟩ := by ext; simp

lemma bitVecEquivFin_symm_zero (n : ℕ) :
    (bitVecEquivFin n).symm ⟨0, Nat.two_pow_pos n⟩ = fun _ ↦ false := by simp

@[simp]
lemma bitVecEquivFin_natToBitVec {n k : ℕ} (hk : k < 2 ^ n) :
    bitVecEquivFin n (natToBitVec n k) = ⟨k, hk⟩ := by ext; exact bitVecToNat_natToBitVec hk

/-- Every station placement on `Fin n` has station count strictly less than $2^n$. -/
theorem stationCount_lt_two_pow {n : ℕ} (S : Fin n → Bool) : stationCount S < 2 ^ n :=
  (stationCount_le_card S).trans_lt (by simpa using Nat.lt_two_pow_self (n := n))

/-- Tensor-product state $|\psi\rangle \otimes |\varphi\rangle \in \mathrm{RegSpace}(\alpha \oplus
\beta)$ of two multi-wire register states. -/
noncomputable def prodRegState {α β : Type*}
    (ψ : RegSpace α) (φ : RegSpace β) : RegSpace (α ⊕ β) :=
  WithLp.toLp 2 fun x ↦ ψ.ofLp (x ∘ Sum.inl) * φ.ofLp (x ∘ Sum.inr)

@[simp]
lemma prodRegState_apply {α β : Type*}
    (ψ : RegSpace α) (φ : RegSpace β) (x : α ⊕ β → Bool) :
    (prodRegState ψ φ).ofLp x = ψ.ofLp (x ∘ Sum.inl) * φ.ofLp (x ∘ Sum.inr) := by rfl

/-- Tensor product of computational basis kets equals the joint computational basis ket. -/
@[simp]
theorem prodRegState_regKet {α β : Type*} [Fintype α] [Fintype β]
    (a : α → Bool) (b : β → Bool) :
    prodRegState (regKet a) (regKet b) = regKet (Sum.elim a b) := by
  ext x; rw [prodRegState_apply, regKet_apply, regKet_apply, regKet_apply]
  have heq : (x = Sum.elim a b) ↔ (x ∘ Sum.inl = a ∧ x ∘ Sum.inr = b) :=
    ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
     fun ⟨hl, hr⟩ ↦ by ext w; cases w <;> [exact congrFun hl _; exact congrFun hr _]⟩
  by_cases h : x = Sum.elim a b
  · subst h; simp
  · by_cases hl : x ∘ Sum.inl = a
    · have hr : x ∘ Sum.inr ≠ b := fun hr ↦ h (heq.mpr ⟨hl, hr⟩)
      simp [h, hl, hr]
    · simp [h, hl]

private noncomputable def sliceLeft {α β : Type*}
    (Ψ : RegSpace (α ⊕ β)) (y : β → Bool) : RegSpace α :=
  WithLp.toLp 2 fun a ↦ Ψ.ofLp (Sum.elim a y)

private lemma sliceLeft_norm_sq_sum {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (Ψ : RegSpace (α ⊕ β)) :
    (∑ y : β → Bool, ‖sliceLeft Ψ y‖ ^ 2) = ‖Ψ‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow α β Bool).symm, Fintype.sum_prod_type_right]
  rfl

/-- Multiplicativity of the Euclidean norm on register tensor products `prodRegState ψ φ`. -/
@[simp]
theorem norm_prodRegState {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ψ : RegSpace α) (φ : RegSpace β) :
    ‖prodRegState ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  have hsq : ‖prodRegState ψ φ‖ ^ 2 = (‖ψ‖ * ‖φ‖) ^ 2 := by
    rw [← sliceLeft_norm_sq_sum (prodRegState ψ φ)]
    have hsl : ∀ y, ‖sliceLeft (prodRegState ψ φ) y‖ ^ 2 = ‖φ.ofLp y‖ ^ 2 * ‖ψ‖ ^ 2 := by
      intro y
      have heq : sliceLeft (prodRegState ψ φ) y = φ.ofLp y • ψ := by
        ext a; change ψ.ofLp a * φ.ofLp y = φ.ofLp y * ψ.ofLp a; ring
      rw [heq, norm_smul, mul_pow]
    simp_rw [hsl, ← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq]; ring
  nlinarith [norm_nonneg (prodRegState ψ φ), mul_nonneg (norm_nonneg ψ) (norm_nonneg φ)]

/-- Left additivity of `prodRegState`. -/
theorem prodRegState_add_left {α β : Type*}
    (ψ₁ ψ₂ : RegSpace α) (φ : RegSpace β) :
    prodRegState (ψ₁ + ψ₂) φ = prodRegState ψ₁ φ + prodRegState ψ₂ φ := by
  ext x; simp [add_mul]

/-- Left scalar-multiplication compatibility of `prodRegState`. -/
theorem prodRegState_smul_left {α β : Type*}
    (c : ℂ) (ψ : RegSpace α) (φ : RegSpace β) :
    prodRegState (c • ψ) φ = c • prodRegState ψ φ := by
  ext x; simp [mul_assoc]

/-- Right subtraction compatibility of `prodRegState`. -/
theorem prodRegState_sub_right {α β : Type*}
    (ψ : RegSpace α) (φ₁ φ₂ : RegSpace β) :
    prodRegState ψ (φ₁ - φ₂) = prodRegState ψ φ₁ - prodRegState ψ φ₂ := by
  ext x; simp [mul_sub]

/-- Right scalar-multiplication compatibility of `prodRegState`. -/
theorem prodRegState_smul_right {α β : Type*}
    (c : ℂ) (ψ : RegSpace α) (φ : RegSpace β) :
    prodRegState ψ (c • φ) = c • prodRegState ψ φ := by
  ext x; simp [mul_left_comm]

private noncomputable def liftLeftLinear {α β : Type*}
    (U : RegSpace α →ₗ[ℂ] RegSpace α) : RegSpace (α ⊕ β) →ₗ[ℂ] RegSpace (α ⊕ β) where
  toFun Ψ := WithLp.toLp 2 fun z ↦ (U (sliceLeft Ψ (z ∘ Sum.inr))).ofLp (z ∘ Sum.inl)
  map_add' Ψ₁ Ψ₂ := by
    ext z
    have hsl : sliceLeft (Ψ₁ + Ψ₂) (z ∘ Sum.inr) =
        sliceLeft Ψ₁ (z ∘ Sum.inr) + sliceLeft Ψ₂ (z ∘ Sum.inr) := by ext a; rfl
    simp [hsl, map_add]
  map_smul' c Ψ := by
    ext z
    have hsl : sliceLeft (c • Ψ) (z ∘ Sum.inr) = c • sliceLeft Ψ (z ∘ Sum.inr) := by ext a; rfl
    simp [hsl, map_smul]

private lemma sliceLeft_liftLeftLinear {α β : Type*}
    (U : RegSpace α →ₗ[ℂ] RegSpace α) (Ψ : RegSpace (α ⊕ β)) (y : β → Bool) :
    sliceLeft (liftLeftLinear U Ψ) y = U (sliceLeft Ψ y) := by ext a; rfl

/-- Tensor-product extension $U \otimes I_\beta$ of a unitary `U` on `RegSpace α` to
`RegSpace (α ⊕ β)`. -/
noncomputable def liftLeftRegUnitary {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (U : RegSpace α ≃ₗᵢ[ℂ] RegSpace α) : RegSpace (α ⊕ β) ≃ₗᵢ[ℂ] RegSpace (α ⊕ β) where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (liftLeftLinear U.toLinearMap) (liftLeftLinear U.symm.toLinearMap)
    (LinearMap.ext fun Ψ ↦ by
      ext z
      change (U (sliceLeft (liftLeftLinear U.symm.toLinearMap Ψ) (z ∘ Sum.inr))).ofLp
        (z ∘ Sum.inl) = Ψ.ofLp z
      have hsum : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by ext w; cases w <;> rfl
      rw [sliceLeft_liftLeftLinear]; simp [sliceLeft, hsum])
    (LinearMap.ext fun Ψ ↦ by
      ext z
      change (U.symm (sliceLeft (liftLeftLinear U.toLinearMap Ψ) (z ∘ Sum.inr))).ofLp
        (z ∘ Sum.inl) = Ψ.ofLp z
      have hsum : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by ext w; cases w <;> rfl
      rw [sliceLeft_liftLeftLinear]; simp [sliceLeft, hsum])
  norm_map' Ψ := by
    let Φ := liftLeftLinear U.toLinearMap Ψ
    change ‖Φ‖ = ‖Ψ‖
    have hsq : ‖Φ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      rw [← sliceLeft_norm_sq_sum Φ, ← sliceLeft_norm_sq_sum Ψ]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [sliceLeft_liftLeftLinear]
      change ‖U (sliceLeft Ψ y)‖ ^ 2 = ‖sliceLeft Ψ y‖ ^ 2; rw [LinearIsometryEquiv.norm_map]
    nlinarith [norm_nonneg Φ, norm_nonneg Ψ]

@[simp]
lemma liftLeftRegUnitary_apply {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (U : RegSpace α ≃ₗᵢ[ℂ] RegSpace α) (Ψ : RegSpace (α ⊕ β)) (z : α ⊕ β → Bool) :
    (liftLeftRegUnitary U Ψ).ofLp z =
      (U (WithLp.toLp 2 fun a ↦ Ψ.ofLp (Sum.elim a (z ∘ Sum.inr)))).ofLp (z ∘ Sum.inl) := by rfl

@[simp]
lemma liftLeftRegUnitary_symm {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (U : RegSpace α ≃ₗᵢ[ℂ] RegSpace α) :
    (liftLeftRegUnitary (β := β) U).symm = liftLeftRegUnitary U.symm := by rfl

@[simp]
theorem liftLeftRegUnitary_prodRegState {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (U : RegSpace α ≃ₗᵢ[ℂ] RegSpace α) (ψ : RegSpace α) (φ : RegSpace β) :
    liftLeftRegUnitary U (prodRegState ψ φ) = prodRegState (U ψ) φ := by
  ext z; rw [liftLeftRegUnitary_apply, prodRegState_apply]
  have hsl : (WithLp.toLp 2 fun a ↦ (prodRegState ψ φ).ofLp (Sum.elim a (z ∘ Sum.inr))) =
      φ.ofLp (z ∘ Sum.inr) • ψ := by
    ext a; change ψ.ofLp a * φ.ofLp (z ∘ Sum.inr) = φ.ofLp (z ∘ Sum.inr) * ψ.ofLp a; ring
  rw [hsl, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Action of `liftLeftRegUnitary U` on a joint computational basis ket `regKet (Sum.elim a b)`. -/
theorem liftLeftRegUnitary_regKet {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (U : RegSpace α ≃ₗᵢ[ℂ] RegSpace α)
    (a a' : α → Bool) (b : β → Bool) (hU : U (regKet a) = regKet a') :
    liftLeftRegUnitary U (regKet (Sum.elim a b)) = regKet (Sum.elim a' b) := by
  rw [← prodRegState_regKet, liftLeftRegUnitary_prodRegState, hU, prodRegState_regKet]

/-- Unitary identification of register spaces induced by a wire-index equivalence `e : γ ≃ δ`. -/
noncomputable def regCongrEquiv {γ δ : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] (e : γ ≃ δ) : RegSpace γ ≃ₗᵢ[ℂ] RegSpace δ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr e (Equiv.refl Bool))

@[simp]
lemma regCongrEquiv_apply {γ δ : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] (e : γ ≃ δ) (Ψ : RegSpace γ) (y : δ → Bool) :
    (regCongrEquiv e Ψ).ofLp y = Ψ.ofLp (y ∘ e) := by rfl

@[simp]
lemma regCongrEquiv_symm {γ δ : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] (e : γ ≃ δ) :
    (regCongrEquiv e).symm = regCongrEquiv e.symm := by
  rw [regCongrEquiv, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl

@[simp]
theorem regCongrEquiv_regKet {γ δ : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] (e : γ ≃ δ) (x : γ → Bool) :
    regCongrEquiv e (regKet x) = regKet (x ∘ e.symm) := by
  ext y; rw [regCongrEquiv_apply, regKet_apply, regKet_apply]
  have heq : (y ∘ e = x) ↔ (y = x ∘ e.symm) :=
    ⟨fun h ↦ by subst h; ext d; simp, fun h ↦ by subst h; ext c; simp⟩
  simp [heq]

/-- Extension of a subregister unitary `U : RegSpace α ≃ₗᵢ[ℂ] RegSpace α` to `RegSpace γ` along a
wire-splitting equivalence `e : γ ≃ α ⊕ β`. -/
noncomputable def liftSubRegUnitary {γ α β : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : γ ≃ α ⊕ β) (U : RegSpace α ≃ₗᵢ[ℂ] RegSpace α) : RegSpace γ ≃ₗᵢ[ℂ] RegSpace γ :=
  (regCongrEquiv e).trans ((liftLeftRegUnitary U).trans (regCongrEquiv e).symm)

lemma liftSubRegUnitary_def {γ α β : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : γ ≃ α ⊕ β) (U : RegSpace α ≃ₗᵢ[ℂ] RegSpace α) :
    liftSubRegUnitary e U =
      (regCongrEquiv e).trans ((liftLeftRegUnitary U).trans (regCongrEquiv e).symm) := by rfl

@[simp]
lemma liftSubRegUnitary_symm {γ α β : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : γ ≃ α ⊕ β) (U : RegSpace α ≃ₗᵢ[ℂ] RegSpace α) :
    (liftSubRegUnitary e U).symm = liftSubRegUnitary e U.symm := by
  ext Ψ x; simp [liftSubRegUnitary_def]

theorem liftSubRegUnitary_regKet {γ α β : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : γ ≃ α ⊕ β) (U : RegSpace α ≃ₗᵢ[ℂ] RegSpace α)
    (a a' : α → Bool) (b : β → Bool) (hU : U (regKet a) = regKet a') :
    liftSubRegUnitary e U (regKet (Sum.elim a b ∘ e)) = regKet (Sum.elim a' b ∘ e) := by
  have he1 : (Sum.elim a b ∘ e) ∘ e.symm = Sum.elim a b := by ext w; simp
  rw [liftSubRegUnitary_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    regCongrEquiv_regKet, he1, ← prodRegState_regKet, liftLeftRegUnitary_prodRegState, hU,
    prodRegState_regKet, regCongrEquiv_symm, regCongrEquiv_regKet]; simp

/-- Action of `liftSubRegUnitary e U` on a split register tensor-product state
`regCongrEquiv e.symm (prodRegState ψ φ)`. -/
@[simp]
theorem liftSubRegUnitary_symm_prodRegState {γ α β : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : γ ≃ α ⊕ β) (U : RegSpace α ≃ₗᵢ[ℂ] RegSpace α)
    (ψ : RegSpace α) (φ : RegSpace β) :
    liftSubRegUnitary e U (regCongrEquiv e.symm (prodRegState ψ φ)) =
      regCongrEquiv e.symm (prodRegState (U ψ) φ) := by
  rw [liftSubRegUnitary_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    ← regCongrEquiv_symm, LinearIsometryEquiv.apply_symm_apply, liftLeftRegUnitary_prodRegState]

/-- Quantum Fourier transform unitary lifted to `QubitSpace n` across `bitVecEquivFin n`. -/
noncomputable def qftQubitUnitary (n : ℕ) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitVecEquivFin n)).trans
    ((QuantumQuery.qftUnitary (Nat.one_le_two_pow (n := n))).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitVecEquivFin n)).symm)

@[simp]
lemma qftQubitUnitary_apply (n : ℕ) (ψ : QubitSpace n) (y : Fin n → Bool) :
    (qftQubitUnitary n ψ).ofLp y =
      (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) *
        ∑ x : Fin n → Bool,
          QuantumQuery.qftPhase (2 ^ n) (bitVecToNat x) (bitVecToNat y) * ψ.ofLp x := by
  rw [qftQubitUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]
  simp only [Equiv.piCongrLeft'_apply, Equiv.symm_symm, QuantumQuery.qftUnitary_apply]
  congr 1; rw [← (bitVecEquivFin n).sum_comp]; refine Finset.sum_congr rfl fun x _ ↦ ?_; simp

@[simp]
lemma qftQubitUnitary_symm_apply (n : ℕ) (ψ : QubitSpace n) (z : Fin n → Bool) :
    ((qftQubitUnitary n).symm ψ).ofLp z =
      (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) *
        ∑ y : Fin n → Bool,
          star (QuantumQuery.qftPhase (2 ^ n) (bitVecToNat z) (bitVecToNat y)) * ψ.ofLp y := by
  have hsymm : (qftQubitUnitary n).symm =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitVecEquivFin n)).trans
        ((QuantumQuery.qftUnitary (Nat.one_le_two_pow (n := n))).symm.trans
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitVecEquivFin n)).symm) := by
    ext v; simp [qftQubitUnitary]
  rw [hsymm, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]
  simp only [Equiv.piCongrLeft'_apply, Equiv.symm_symm, QuantumQuery.qftUnitary_symm_apply]
  congr 1; rw [← (bitVecEquivFin n).sum_comp]; refine Finset.sum_congr rfl fun y _ ↦ ?_; simp

theorem qftQubitUnitary_ket_false (n : ℕ) (y : Fin n → Bool) :
    (qftQubitUnitary n (ket (fun _ ↦ false))).ofLp y = (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) := by
  rw [qftQubitUnitary_apply]; simp [ket_apply, QuantumQuery.qftPhase_zero_left]

/-- Ancilla-register QFT unitary $I \otimes \mathrm{QFT}$ on `RegSpace (Fin n ⊕ Fin n)`. -/
noncomputable def qftAncillaUnitary (n : ℕ) :
    RegSpace (Fin n ⊕ Fin n) ≃ₗᵢ[ℂ] RegSpace (Fin n ⊕ Fin n) :=
  liftSubRegUnitary (Equiv.sumComm (Fin n) (Fin n)) (qftQubitUnitary n)

private noncomputable def diagRegLinear {α : Type*} (θ : (α → Bool) → ℝ) :
    RegSpace α →ₗ[ℂ] RegSpace α where
  toFun Ψ := WithLp.toLp 2 fun x ↦ Complex.exp (θ x * Complex.I) * Ψ.ofLp x
  map_add' _ _ := by ext x; simp [mul_add]
  map_smul' _ _ := by ext x; simp [mul_left_comm]

private noncomputable def diagRegUnitary {α : Type*} [Fintype α] [DecidableEq α]
    (θ : (α → Bool) → ℝ) : RegSpace α ≃ₗᵢ[ℂ] RegSpace α where
  toLinearEquiv := LinearEquiv.ofLinearMap (diagRegLinear θ) (diagRegLinear fun x ↦ -θ x)
    (LinearMap.ext fun Ψ ↦ by
      ext x; change Complex.exp (θ x * Complex.I) *
        (Complex.exp ((-θ x : ℝ) * Complex.I) * Ψ.ofLp x) = Ψ.ofLp x
      have hz : (θ x : ℂ) * Complex.I + ((-θ x : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [← mul_assoc, ← Complex.exp_add, hz, Complex.exp_zero, one_mul])
    (LinearMap.ext fun Ψ ↦ by
      ext x; change Complex.exp ((-θ x : ℝ) * Complex.I) *
        (Complex.exp (θ x * Complex.I) * Ψ.ofLp x) = Ψ.ofLp x
      have hz : ((-θ x : ℝ) : ℂ) * Complex.I + (θ x : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [← mul_assoc, ← Complex.exp_add, hz, Complex.exp_zero, one_mul])
  norm_map' Ψ := by
    let Φ := diagRegLinear θ Ψ; change ‖Φ‖ = ‖Ψ‖
    have hsq : ‖Φ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change ‖Complex.exp (θ x * Complex.I) * Ψ.ofLp x‖ ^ 2 = ‖Ψ.ofLp x‖ ^ 2
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    nlinarith [norm_nonneg Φ, norm_nonneg Ψ]

@[simp]
private lemma diagRegUnitary_apply {α : Type*} [Fintype α] [DecidableEq α]
    (θ : (α → Bool) → ℝ) (Ψ : RegSpace α) (x : α → Bool) :
    (diagRegUnitary θ Ψ).ofLp x = Complex.exp (θ x * Complex.I) * Ψ.ofLp x := rfl

/-- Two-qubit controlled-$R_{n - r}$ phase gate between station wire `j : Fin n` and ancilla wire
`r : Fin n` on `RegSpace (Fin n ⊕ Fin n)`. -/
noncomputable def controlledDyadicPhaseGate (n : ℕ) (j r : Fin n) :
    RegSpace (Fin n ⊕ Fin n) ≃ₗᵢ[ℂ] RegSpace (Fin n ⊕ Fin n) :=
  diagRegUnitary fun (x : Fin n ⊕ Fin n → Bool) ↦
    if x (.inl j) && x (.inr r) then 2 * Real.pi / (2 ^ (n - r.val) : ℝ) else 0

@[simp]
theorem controlledDyadicPhaseGate_apply (n : ℕ) (j r : Fin n)
    (Ψ : RegSpace (Fin n ⊕ Fin n)) (x : Fin n ⊕ Fin n → Bool) :
    (controlledDyadicPhaseGate n j r Ψ).ofLp x =
      (if x (.inl j) && x (.inr r) then
        Complex.exp (2 * Real.pi * Complex.I / (2 ^ (n - r.val) : ℂ)) else 1) * Ψ.ofLp x := by
  rw [controlledDyadicPhaseGate, diagRegUnitary_apply]
  cases x (.inl j) && x (.inr r)
  · simp
  · simp only [↓reduceIte]; congr 2; push_cast; ring

/-- Left-to-right sequential composition of a list of unitary operators on `H`. -/
def seqUnitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (gates : List (H ≃ₗᵢ[ℂ] H)) : H ≃ₗᵢ[ℂ] H :=
  gates.foldr LinearIsometryEquiv.trans (LinearIsometryEquiv.refl ℂ H)

@[simp]
lemma seqUnitary_nil {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    seqUnitary ([] : List (H ≃ₗᵢ[ℂ] H)) = LinearIsometryEquiv.refl ℂ H := by rfl

@[simp]
lemma seqUnitary_cons {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g : H ≃ₗᵢ[ℂ] H) (gs : List (H ≃ₗᵢ[ℂ] H)) :
    seqUnitary (g :: gs) = g.trans (seqUnitary gs) := by rfl

/-- Controlled-phase cascade composing all $n^2$ controlled-$R_{n - r}$ gates across station wires
`j : Fin n` and ancilla wires `r : Fin n`. -/
noncomputable def controlledPhaseCascade (n : ℕ) :
    RegSpace (Fin n ⊕ Fin n) ≃ₗᵢ[ℂ] RegSpace (Fin n ⊕ Fin n) :=
  seqUnitary ((Finset.univ : Finset (Fin n × Fin n)).toList.map
    fun p ↦ controlledDyadicPhaseGate n p.1 p.2)

private lemma seq_controlledDyadicPhase_apply (n : ℕ) :
    ∀ (L : List (Fin n × Fin n)) (Ψ : RegSpace (Fin n ⊕ Fin n)) (x : Fin n ⊕ Fin n → Bool),
      (seqUnitary (L.map fun p ↦ controlledDyadicPhaseGate n p.1 p.2) Ψ).ofLp x =
        (L.map fun p : Fin n × Fin n ↦
          if x (.inl p.1) && x (.inr p.2) then
            Complex.exp (2 * Real.pi * Complex.I / (2 ^ (n - p.2.val) : ℂ)) else 1).prod *
          Ψ.ofLp x
  | [], Ψ, x => by simp
  | p :: ps, Ψ, x => by
    simp only [List.map_cons, seqUnitary_cons, LinearIsometryEquiv.trans_apply,
      seq_controlledDyadicPhase_apply n ps, controlledDyadicPhaseGate_apply, List.prod_cons]; ring

/-- Coordinatewise action of `controlledPhaseCascade n`: multiplies basis configuration `(S, y)` by
`QuantumQuery.qftPhase (2 ^ n) (stationCount S) (bitVecToNat y)`. -/
@[simp]
theorem controlledPhaseCascade_apply (n : ℕ) (Ψ : RegSpace (Fin n ⊕ Fin n))
    (x : Fin n ⊕ Fin n → Bool) :
    (controlledPhaseCascade n Ψ).ofLp x =
      QuantumQuery.qftPhase (2 ^ n) (stationCount (x ∘ Sum.inl))
        (bitVecToNat (x ∘ Sum.inr)) * Ψ.ofLp x := by
  rw [controlledPhaseCascade, seq_controlledDyadicPhase_apply]; congr 1
  have hprod : ((Finset.univ : Finset (Fin n × Fin n)).toList.map fun p : Fin n × Fin n ↦
      if x (.inl p.1) && x (.inr p.2) then
        Complex.exp (2 * Real.pi * Complex.I / (2 ^ (n - p.2.val) : ℂ)) else 1).prod =
      ∏ p : Fin n × Fin n,
        if x (.inl p.1) && x (.inr p.2) then
          Complex.exp (2 * Real.pi * Complex.I / (2 ^ (n - p.2.val) : ℂ)) else 1 := by simp
  rw [hprod]
  have hterm : ∀ p : Fin n × Fin n,
      (if x (.inl p.1) && x (.inr p.2) then
        Complex.exp (2 * Real.pi * Complex.I / (2 ^ (n - p.2.val) : ℂ)) else 1) =
        Complex.exp (2 * Real.pi * Complex.I *
          ((if x (.inl p.1) then (1 : ℂ) else 0) *
            ((if x (.inr p.2) then (1 : ℂ) else 0) * (2 : ℂ) ^ p.2.val)) / (2 ^ n : ℂ)) := by
    intro ⟨j, r⟩
    cases hxj : x (.inl j) <;> cases hxr : x (.inr r)
    · simp
    · simp
    · simp
    · simp only [Bool.and_self, ↓reduceIte, one_mul]; congr 1
      have hpow : (2 : ℂ) ^ n = (2 : ℂ) ^ (n - r.val) * (2 : ℂ) ^ r.val := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt r.isLt)]
      have h2ne : (2 : ℂ) ^ r.val ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2sub : (2 : ℂ) ^ (n - r.val) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [hpow]; field_simp [h2ne, h2sub]
  simp_rw [hterm, ← Complex.exp_sum, qftPhase_two_pow_eq]; congr 1
  rw [Fintype.sum_prod_type, stationCount_eq_sum, bitVecToNat_def]
  push_cast; simp_rw [← Finset.sum_div, ← Finset.mul_sum]; dsimp only [Function.comp_apply]
  have hbilin : (∑ j : Fin n, ∑ r : Fin n,
      (if x (.inl j) then (1 : ℂ) else 0) *
        ((if x (.inr r) then (1 : ℂ) else 0) * (2 : ℂ) ^ r.val)) =
      (∑ j : Fin n, if x (.inl j) then (1 : ℂ) else 0) *
        ∑ r : Fin n, (if x (.inr r) then (1 : ℂ) else 0) * (2 : ℂ) ^ r.val := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
  rw [hbilin]; ring

/-- Controlled-$(R_n^{\otimes n})^y$ equivalence: `controlledPhaseCascade n` on `|S⟩ ⊗ |y⟩`
applies `(allDyadicPhase n) ^ (bitVecToNat y)` to `|S⟩`. -/
theorem controlledPhaseCascade_prodRegState_ket {n : ℕ} (S y : Fin n → Bool) :
    controlledPhaseCascade n (prodRegState (ket S) (ket y)) =
      prodRegState (((allDyadicPhase n) ^ (bitVecToNat y)) (ket S)) (ket y) := by
  rw [allDyadicPhase_pow_ket]; ext x
  rw [controlledPhaseCascade_apply, prodRegState_apply, prodRegState_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, ket_apply, ket_apply]
  by_cases hS : x ∘ Sum.inl = S <;> by_cases hy : x ∘ Sum.inr = y <;> simp [hS, hy]

/-- Exact Quantum Phase Estimation station-counting unitary $(\mathrm{QFT}_{\mathrm{anc}})^\dagger
\circ \mathrm{ControlledPhaseCascade} \circ \mathrm{QFT}_{\mathrm{anc}}$ on
`RegSpace (Fin n ⊕ Fin n)`. -/
noncomputable def qpeStationCountUnitary (n : ℕ) :
    RegSpace (Fin n ⊕ Fin n) ≃ₗᵢ[ℂ] RegSpace (Fin n ⊕ Fin n) :=
  (qftAncillaUnitary n).trans ((controlledPhaseCascade n).trans (qftAncillaUnitary n).symm)

private lemma qftAncilla_prodRegState {n : ℕ} (ψ φ : QubitSpace n) :
    qftAncillaUnitary n (prodRegState ψ φ) = prodRegState ψ (qftQubitUnitary n φ) := by
  ext x
  rw [qftAncillaUnitary, liftSubRegUnitary_def, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, regCongrEquiv_symm, regCongrEquiv_apply,
    liftLeftRegUnitary_apply, prodRegState_apply]
  have hslice : (WithLp.toLp 2 fun a : Fin n → Bool ↦
      (regCongrEquiv (Equiv.sumComm (Fin n) (Fin n)) (prodRegState ψ φ)).ofLp
        (Sum.elim a ((x ∘ (Equiv.sumComm (Fin n) (Fin n)).symm) ∘ Sum.inr))) =
      ψ.ofLp (x ∘ Sum.inl) • φ := by
    ext a; change ψ.ofLp (x ∘ Sum.inl) * φ.ofLp a = ψ.ofLp (x ∘ Sum.inl) * φ.ofLp a; rfl
  rw [hslice, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; rfl

/-- Zero-leakage exactness of the QPE station counter: on input `|S⟩ ⊗ |0^n⟩`,
`qpeStationCountUnitary n` outputs `|S⟩ ⊗ |natToBitVec n (stationCount S)⟩` with exact amplitude
`1`. -/
theorem qpeStationCountUnitary_prodRegState {n : ℕ} (S : Fin n → Bool) :
    qpeStationCountUnitary n (prodRegState (ket S) (ket (fun _ ↦ false))) =
      prodRegState (ket S) (ket (natToBitVec n (stationCount S))) := by
  rw [qpeStationCountUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    qftAncilla_prodRegState]
  have hmid : controlledPhaseCascade n
      (prodRegState (ket S) (qftQubitUnitary n (ket (fun _ ↦ false)))) =
      prodRegState (ket S)
        (WithLp.toLp 2 fun y : Fin n → Bool ↦
          (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) *
            QuantumQuery.qftPhase (2 ^ n) (stationCount S) (bitVecToNat y)) := by
    ext x; rw [controlledPhaseCascade_apply, prodRegState_apply, prodRegState_apply,
      qftQubitUnitary_ket_false, ket_apply]
    by_cases hS : x ∘ Sum.inl = S
    · subst hS; simp [mul_comm]
    · simp [hS]
  rw [hmid]; ext x
  rw [qftAncillaUnitary, liftSubRegUnitary_symm, liftSubRegUnitary_def,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, regCongrEquiv_symm,
    regCongrEquiv_apply, liftLeftRegUnitary_apply, prodRegState_apply]
  let φ_mid : QubitSpace n := WithLp.toLp 2 fun y : Fin n → Bool ↦
    (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) *
      QuantumQuery.qftPhase (2 ^ n) (stationCount S) (bitVecToNat y)
  have hslice : (WithLp.toLp 2 fun a : Fin n → Bool ↦
      (regCongrEquiv (Equiv.sumComm (Fin n) (Fin n)) (prodRegState (ket S) φ_mid)).ofLp
        (Sum.elim a ((x ∘ (Equiv.sumComm (Fin n) (Fin n)).symm) ∘ Sum.inr))) =
      (ket S).ofLp (x ∘ Sum.inl) • φ_mid := by
    ext a; change (ket S).ofLp (x ∘ Sum.inl) * φ_mid.ofLp a = _; rfl
  rw [hslice, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; congr 1
  change ((qftQubitUnitary n).symm φ_mid).ofLp (x ∘ Sum.inr) =
    (ket (natToBitVec n (stationCount S))).ofLp (x ∘ Sum.inr)
  rw [qftQubitUnitary_symm_apply, ket_apply]
  let z := x ∘ Sum.inr
  let j₂ : Fin (2 ^ n) := ⟨stationCount S, stationCount_lt_two_pow S⟩
  have hsum : (∑ y : Fin n → Bool,
      star (QuantumQuery.qftPhase (2 ^ n) (bitVecToNat z) (bitVecToNat y)) * φ_mid.ofLp y) =
      (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) *
        ∑ k : Fin (2 ^ n),
          star (QuantumQuery.qftPhase (2 ^ n) (bitVecEquivFin n z).val k.val) *
            QuantumQuery.qftPhase (2 ^ n) j₂.val k.val := by
    rw [Finset.mul_sum, ← (bitVecEquivFin n).sum_comp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change star (QuantumQuery.qftPhase (2 ^ n) (bitVecToNat z) (bitVecToNat y)) *
        ((((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) *
          QuantumQuery.qftPhase (2 ^ n) (stationCount S) (bitVecToNat y)) = _
    simp only [bitVecEquivFin_val, j₂]; ring
  rw [hsum, QuantumQuery.sum_qftPhase_delta (Nat.one_le_two_pow (n := n)) (bitVecEquivFin n z) j₂]
  have hj₂ : (bitVecEquivFin n z = j₂) ↔ (z = natToBitVec n (stationCount S)) := by
    rw [← (bitVecEquivFin n).eq_symm_apply, bitVecEquivFin_symm_apply]
  by_cases hz : z = natToBitVec n (stationCount S)
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd (hj₂.mpr hz) hne,
      ite_eq_left_iff.mpr fun hne ↦ absurd hz hne]
    have hpos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
    have hsq : ((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) * (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) * (2 ^ n : ℕ)) =
        1 := by
      rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
    simpa using congrArg (Complex.ofReal : ℝ → ℂ) hsq
  · rw [ite_eq_right_iff.mpr fun he ↦ absurd (hj₂.mp he) hz,
      ite_eq_right_iff.mpr fun he ↦ absurd he hz]; simp

/-- Identification of `ket x` (`QubitSpace n`) with `regKet x` (`RegSpace (Fin n)`). -/
lemma ket_eq_regKet {n : ℕ} (x : Fin n → Bool) : ket x = regKet x := by
  ext y; simp [ket_apply, regKet_apply]

/-- Unit norm of a computational basis ket `ket x` on `QubitSpace k`. -/
private lemma norm_ket_qubit {k : ℕ} (x : Fin k → Bool) : ‖ket x‖ = 1 := by
  rw [ket_eq_regKet, norm_regKet]

/-- Basis-ket form of `qpeStationCountUnitary_prodRegState` on `regKet`. -/
theorem qpeStationCountUnitary_regKet {n : ℕ} (S : Fin n → Bool) :
    qpeStationCountUnitary n (regKet (Sum.elim S (fun _ ↦ false))) =
      regKet (Sum.elim S (natToBitVec n (stationCount S))) := by
  rw [← prodRegState_regKet, ← prodRegState_regKet, ← ket_eq_regKet S,
    ← ket_eq_regKet (fun _ ↦ false), ← ket_eq_regKet (natToBitVec n (stationCount S)),
    qpeStationCountUnitary_prodRegState]

/-- Adjoint uncomputation of `qpeStationCountUnitary n` restoring the `n`-qubit count ancilla
to `0^n`. -/
@[simp]
theorem qpeStationCountUnitary_symm_regKet {n : ℕ} (S : Fin n → Bool) :
    (qpeStationCountUnitary n).symm
        (regKet (Sum.elim S (natToBitVec n (stationCount S)))) =
      regKet (Sum.elim S (fun _ ↦ false)) := by
  rw [← qpeStationCountUnitary_regKet S, LinearIsometryEquiv.symm_apply_apply]

/-- Any bounded natural number `c ≤ n` has zero bits at all indices `r ≥ ⌈log₂(n + 1)⌉`. -/
theorem natToBitVec_eq_false_of_clog_le {n c : ℕ} (hc : c ≤ n) {r : Fin n}
    (hr : Nat.clog 2 (n + 1) ≤ r.val) : natToBitVec n c r = false := by
  have hlt : c < 2 ^ r.val := calc
    c < n + 1 := Nat.lt_succ_of_le hc
    _ ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
    _ ≤ 2 ^ r.val := Nat.pow_le_pow_right (by decide) hr
  rw [natToBitVec_apply, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl

/-- Every ancilla bit at index `r ≥ ⌈log₂(n + 1)⌉` remains `false` after QPE station counting. -/
theorem natToBitVec_stationCount_eq_false_of_clog_le {n : ℕ} (S : Fin n → Bool) {r : Fin n}
    (hr : Nat.clog 2 (n + 1) ≤ r.val) :
    natToBitVec n (stationCount S) r = false :=
  natToBitVec_eq_false_of_clog_le ((stationCount_le_card S).trans (by simp)) hr

private lemma stationCount_natToBitVec_le_clog {n c : ℕ} (hc : c ≤ n) :
    stationCount (natToBitVec n c) ≤ Nat.clog 2 (n + 1) := by
  rw [stationCount_def]
  have hsub : (Finset.univ.filter fun r : Fin n ↦ natToBitVec n c r = true).image Fin.val ⊆
      Finset.range (Nat.clog 2 (n + 1)) := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
    rw [Finset.mem_filter] at hr; rw [Finset.mem_range]
    by_contra hge
    have hf := natToBitVec_eq_false_of_clog_le hc (not_lt.mp hge)
    rw [hf] at hr; exact absurd hr.2 Bool.false_ne_true
  have hinj : Set.InjOn (Fin.val : Fin n → ℕ)
      ↑(Finset.univ.filter fun r : Fin n ↦ natToBitVec n c r = true) :=
    fun _ _ _ _ h ↦ Fin.ext h
  calc (Finset.univ.filter fun r : Fin n ↦ natToBitVec n c r = true).card
      = ((Finset.univ.filter fun r : Fin n ↦ natToBitVec n c r = true).image Fin.val).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (Nat.clog 2 (n + 1))).card := Finset.card_le_card hsub
    _ = Nat.clog 2 (n + 1) := Finset.card_range _

/-- Logarithmic active-qubit bound: at most `⌈log₂(n + 1)⌉` ancilla qubits are set to `true` by
`qpeStationCountUnitary n`. -/
theorem activeAncilla_stationCount_le_clog {n : ℕ} (S : Fin n → Bool) :
    stationCount (natToBitVec n (stationCount S)) ≤ Nat.clog 2 (n + 1) :=
  stationCount_natToBitVec_le_clog ((stationCount_le_card S).trans (by simp))

/-! ### Section 3: Reversible Integer Comparator (`main.tex` lines 924–929, Eq. (31)) -/

private lemma integerComparatorAux_involutive (n τ : ℕ) :
    Function.Involutive (fun x : Fin n ⊕ Unit → Bool ↦
      Function.update x (.inr ()) (x (.inr ()) ^^ decide (bitVecToNat (x ∘ Sum.inl) < τ))) := by
  intro x
  have hinl : Function.update x (.inr ())
      (x (.inr ()) ^^ decide (bitVecToNat (x ∘ Sum.inl) < τ)) ∘ Sum.inl = x ∘ Sum.inl := by
    ext r; simp
  ext w; rcases w with r | ⟨⟩ <;> simp [hinl]

/-- Classical involutive permutation of the reversible integer comparator `< τ` on
`Fin n ⊕ Unit`. -/
def integerComparatorPerm (n τ : ℕ) : Equiv.Perm (Fin n ⊕ Unit → Bool) :=
  (integerComparatorAux_involutive n τ).toPerm

@[simp]
lemma integerComparatorPerm_apply (n τ : ℕ) (x : Fin n ⊕ Unit → Bool) :
    integerComparatorPerm n τ x =
      Function.update x (.inr ()) (x (.inr ()) ^^ decide (bitVecToNat (x ∘ Sum.inl) < τ)) := by
  simp [integerComparatorPerm]

@[simp]
lemma integerComparatorPerm_symm (n τ : ℕ) :
    (integerComparatorPerm n τ).symm = integerComparatorPerm n τ :=
  Function.Involutive.toPerm_symm (integerComparatorAux_involutive n τ)

/-- Reversible integer comparator unitary evaluating `bitVecToNat y < τ` into a single target
qubit on `RegSpace (Fin n ⊕ Unit)`. -/
noncomputable def integerComparatorUnitary (n τ : ℕ) :
    RegSpace (Fin n ⊕ Unit) ≃ₗᵢ[ℂ] RegSpace (Fin n ⊕ Unit) :=
  permRegUnitary (integerComparatorPerm n τ)

/-- Self-inverse symmetry of `integerComparatorUnitary n τ`. -/
@[simp]
theorem integerComparatorUnitary_symm (n τ : ℕ) :
    (integerComparatorUnitary n τ).symm = integerComparatorUnitary n τ := by
  rw [integerComparatorUnitary, permRegUnitary_symm, integerComparatorPerm_symm]

/-- Basis action of `integerComparatorUnitary n τ` on an arbitrary `n`-bit count register `y` and
target bit `b`. -/
@[simp]
theorem integerComparatorUnitary_regKet (n τ : ℕ) (y : Fin n → Bool) (b : Bool) :
    integerComparatorUnitary n τ (regKet (Sum.elim y (fun _ ↦ b))) =
      regKet (Sum.elim y (fun _ ↦ b ^^ decide (bitVecToNat y < τ))) := by
  rw [integerComparatorUnitary, permRegUnitary_regKet, integerComparatorPerm_apply]
  congr 1; ext w; rcases w with r | ⟨⟩
  · simp
  · simp; rfl

/-- Action of `integerComparatorUnitary n τ` on the QPE station-count basis state
`|natToBitVec n (stationCount S)⟩ |b⟩`. -/
theorem integerComparatorUnitary_stationCount {n : ℕ} (τ : ℕ) (S : Fin n → Bool) (b : Bool) :
    integerComparatorUnitary n τ
        (regKet (Sum.elim (natToBitVec n (stationCount S)) (fun _ ↦ b))) =
      regKet (Sum.elim (natToBitVec n (stationCount S))
        (fun _ ↦ b ^^ decide (stationCount S < τ))) := by
  rw [integerComparatorUnitary_regKet, bitVecToNat_natToBitVec (stationCount_lt_two_pow S)]

/-- Tensor-product form of the integer comparator on `|natToBitVec n (stationCount S)⟩ ⊗ |0⟩`. -/
theorem integerComparatorUnitary_stationCount_zero {n : ℕ} (τ : ℕ) (S : Fin n → Bool) :
    integerComparatorUnitary n τ
        (prodRegState (ket (natToBitVec n (stationCount S))) (regKet (fun _ ↦ false))) =
      prodRegState (ket (natToBitVec n (stationCount S)))
        (regKet (fun _ ↦ decide (stationCount S < τ))) := by
  rw [ket_eq_regKet, prodRegState_regKet, prodRegState_regKet,
    integerComparatorUnitary_stationCount, Bool.false_xor]

/-- Logarithmic active-input width of the integer comparator: for any count `c ≤ n`, at most
`⌈log₂(n + 1)⌉` input bits of `natToBitVec n c` are `true`, and `c` is determined by indices
`r.val < ⌈log₂(n + 1)⌉`. -/
theorem integerComparator_active_input_le_clog {n c : ℕ} (hc : c ≤ n) :
    stationCount (natToBitVec n c) ≤ Nat.clog 2 (n + 1) ∧
      (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < Nat.clog 2 (n + 1)),
        (if natToBitVec n c r then 1 else 0) * 2 ^ r.val) = c := by
  refine ⟨stationCount_natToBitVec_le_clog hc, ?_⟩
  have hlt2 : c < 2 ^ n := hc.trans_lt (Nat.lt_two_pow_self (n := n))
  refine Eq.trans ?_ (bitVecToNat_natToBitVec hlt2)
  rw [bitVecToNat_def]
  refine Finset.sum_subset
    (f := fun r : Fin n ↦ (if natToBitVec n c r then 1 else 0) * 2 ^ r.val)
    (Finset.subset_univ _) fun r _ hr ↦ ?_
  rw [Finset.mem_filter] at hr
  have hge : Nat.clog 2 (n + 1) ≤ r.val := not_lt.mp (fun h ↦ hr ⟨Finset.mem_univ r, h⟩)
  rw [natToBitVec_eq_false_of_clog_le hc hge]; simp

/-! ### Section 4: Diffuser Discrepancy, Eigenbasis Action, and Gate-Level Diffuser Circuit
(`main.tex` lines 951–971, Eq. (32) `\label{eq:24}`, Fig. 18 `\label{fig:diffuser}`) -/

/-- Parallel Pauli-$X$ unitary $X^{\otimes k}$ flipping all `k` wires of `QubitSpace k`. -/
noncomputable def allPauliX (k : ℕ) : QubitSpace k ≃ₗᵢ[ℂ] QubitSpace k :=
  permQubitUnitary (flipWiresPerm Finset.univ)

@[simp]
lemma allPauliX_apply (k : ℕ) (ψ : QubitSpace k) (x : Fin k → Bool) :
    (allPauliX k ψ).ofLp x = ψ.ofLp (fun i ↦ !x i) := by
  rw [allPauliX, permQubitUnitary_apply, flipWiresPerm_symm]
  exact congrArg ψ.ofLp (by funext i; simp)

private lemma ckxOp_apply (m : ℕ) (ψ : QubitSpace (m + 1)) (x : Fin (m + 1) → Bool) :
    (ckxOp m ψ).ofLp x =
      ψ.ofLp (if decide (∀ i : Fin m, x i.castSucc = true)
        then bitFlip (Fin.last m) x else x) := by
  rw [ckxOp_def, multiControlledX_apply, ctrlFlipEquiv_apply]
  have hc : ctrlCond (Finset.univ.image Fin.castSucc) ∅ x =
      decide (∀ i : Fin m, x i.castSucc = true) := by
    simp only [ctrlCond_def, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
  rw [hc]

/-- Inner seven-layer reflection block $X^{\otimes(m+1)} H_{\mathrm{last}} X_{\mathrm{last}}
\mathrm{MCX} X_{\mathrm{last}} H_{\mathrm{last}} X^{\otimes(m+1)}$ on `QubitSpace (m + 1)` using
`QuantumInformation.ckxOp m`. -/
noncomputable def diffuserCoreUnitary (m : ℕ) :
    QubitSpace (m + 1) ≃ₗᵢ[ℂ] QubitSpace (m + 1) :=
  seqUnitary
    [ allPauliX (m + 1),
      hadamardWire (Fin.last m),
      pauliXLinearIsometryEquiv (Fin.last m),
      ckxOp m,
      pauliXLinearIsometryEquiv (Fin.last m),
      hadamardWire (Fin.last m),
      allPauliX (m + 1) ]

/-- Gate-by-gate Grover diffuser circuit unitary on `QubitSpace (m + 1)` sandwiching
`diffuserCoreUnitary m` between two `allHadamard (m + 1)` layers. -/
noncomputable def diffuserCircuitUnitary (m : ℕ) :
    QubitSpace (m + 1) ≃ₗᵢ[ℂ] QubitSpace (m + 1) :=
  (allHadamard (m + 1)).trans ((diffuserCoreUnitary m).trans (allHadamard (m + 1)))

@[simp]
lemma diffuserCircuitUnitary_apply (m : ℕ) (ψ : QubitSpace (m + 1)) :
    diffuserCircuitUnitary m ψ =
      allHadamard (m + 1) (diffuserCoreUnitary m (allHadamard (m + 1) ψ)) := by rfl

private lemma hadamard_pauliX_hadamard_apply {k : ℕ} (i : Fin k) (φ : QubitSpace k)
    (y : Fin k → Bool) :
    (hadamardWire i (pauliXLinearIsometryEquiv i (hadamardWire i φ))).ofLp y =
      (if y i then -1 else 1) * φ.ofLp y := by
  have hc : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) * 2 = 1 := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcC : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) * 2 = 1 := by exact_mod_cast hc
  rw [hadamardWire_apply, pauliXLinearIsometryEquiv_apply, pauliXOp_apply, pauliXOp_apply,
    hadamardWire_apply, hadamardWire_apply]
  have hbf0 : bitFlip i (Function.update y i false) = Function.update y i true := by
    ext j; by_cases hj : j = i <;> simp [bitFlip_apply, hj]
  have hbf1 : bitFlip i (Function.update y i true) = Function.update y i false := by
    ext j; by_cases hj : j = i <;> simp [bitFlip_apply, hj]
  rw [hbf0, hbf1]; simp only [Function.update_self, Function.update_idem, ↓reduceIte,
    Bool.false_eq_true]
  cases hy : y i
  · have h0 : Function.update y i false = y := by ext j; by_cases hj : j = i <;> simp [hj, hy]
    rw [h0]
    calc ((Real.sqrt 2)⁻¹ : ℂ) *
          ((((Real.sqrt 2)⁻¹ : ℂ) * (φ.ofLp y + -1 * φ.ofLp (Function.update y i true))) +
            1 * (((Real.sqrt 2)⁻¹ : ℂ) * (φ.ofLp y + 1 * φ.ofLp (Function.update y i true)))) =
        (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) * 2) * φ.ofLp y := by ring
      _ = 1 * φ.ofLp y := by rw [hcC]
  · have h1 : Function.update y i true = y := by ext j; by_cases hj : j = i <;> simp [hj, hy]
    rw [h1]
    calc ((Real.sqrt 2)⁻¹ : ℂ) *
          ((((Real.sqrt 2)⁻¹ : ℂ) * (φ.ofLp (Function.update y i false) + -1 * φ.ofLp y)) +
            -1 * (((Real.sqrt 2)⁻¹ : ℂ) * (φ.ofLp (Function.update y i false) + 1 * φ.ofLp y))) =
        -((((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) * 2) * φ.ofLp y) := by ring
      _ = -1 * φ.ofLp y := by rw [hcC]; ring

/-- Exact coordinatewise action of `diffuserCoreUnitary m`: negates the amplitude at
$|0^{m+1}\rangle$ and leaves every nonzero computational basis amplitude unchanged. -/
theorem diffuserCoreUnitary_apply (m : ℕ) (ψ : QubitSpace (m + 1)) (x : Fin (m + 1) → Bool) :
    (diffuserCoreUnitary m ψ).ofLp x =
      if x = (fun _ ↦ false) then -ψ.ofLp x else ψ.ofLp x := by
  simp only [diffuserCoreUnitary, seqUnitary_cons, seqUnitary_nil,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_refl, id_eq]
  rw [allPauliX_apply]
  let φ := allPauliX (m + 1) ψ
  let y : Fin (m + 1) → Bool := fun i ↦ !x i
  let ctrl (z : Fin (m + 1) → Bool) : Bool := decide (∀ i : Fin m, z i.castSucc = true)
  have hmid : (pauliXLinearIsometryEquiv (Fin.last m)
      (ckxOp m (pauliXLinearIsometryEquiv (Fin.last m)
        (hadamardWire (Fin.last m) φ)))) =
      WithLp.toLp 2 fun z : Fin (m + 1) → Bool ↦
        if ctrl z then
          (pauliXLinearIsometryEquiv (Fin.last m) (hadamardWire (Fin.last m) φ)).ofLp z
        else (hadamardWire (Fin.last m) φ).ofLp z := by
    ext z
    rw [pauliXLinearIsometryEquiv_apply, pauliXOp_apply, ckxOp_apply,
      pauliXLinearIsometryEquiv_apply, pauliXOp_apply]
    have hctrl : decide (∀ i : Fin m, bitFlip (Fin.last m) z i.castSucc = true) = ctrl z := by
      simp [ctrl, bitFlip_apply, Fin.castSucc_ne_last]
    rw [hctrl]; dsimp only
    cases hc : ctrl z
    · simp [bitFlip_bitFlip]
    · simp [pauliXOp_apply, bitFlip_bitFlip]
  change (hadamardWire (Fin.last m)
    (pauliXLinearIsometryEquiv (Fin.last m)
      (ckxOp m (pauliXLinearIsometryEquiv (Fin.last m)
        (hadamardWire (Fin.last m) φ))))).ofLp y = _
  rw [hmid]
  have hctrl_upd : ∀ b : Bool, ctrl (Function.update y (Fin.last m) b) = ctrl y :=
    fun b ↦ by simp [ctrl, Fin.castSucc_ne_last]
  by_cases hc : ctrl y = true
  · have heq_last : (hadamardWire (Fin.last m)
        (WithLp.toLp 2 fun z : Fin (m + 1) → Bool ↦
          if ctrl z then
            (pauliXLinearIsometryEquiv (Fin.last m) (hadamardWire (Fin.last m) φ)).ofLp z
          else (hadamardWire (Fin.last m) φ).ofLp z)).ofLp y =
        (hadamardWire (Fin.last m)
          (pauliXLinearIsometryEquiv (Fin.last m) (hadamardWire (Fin.last m) φ))).ofLp y := by
      rw [hadamardWire_apply, hadamardWire_apply]; simp [hctrl_upd, hc]
    rw [heq_last, hadamard_pauliX_hadamard_apply]
    have hx_pre : ∀ i : Fin m, x i.castSucc = false := by
      simp only [ctrl, decide_eq_true_eq, y, Bool.not_eq_true'] at hc; exact hc
    cases hlast : x (Fin.last m)
    · have hx0 : x = fun _ ↦ false := by ext j; exact Fin.lastCases hlast hx_pre j
      have hy_last : y (Fin.last m) = true := by simp [y, hlast]
      rw [hy_last, hx0]; simp [φ, y, hx0]
    · have hxne : x ≠ fun _ ↦ false := fun h ↦ by
        have := congrFun h (Fin.last m); simp [hlast] at this
      have hy_last : y (Fin.last m) = false := by simp [y, hlast]
      rw [hy_last, ite_eq_right_iff.mpr fun h ↦ absurd h hxne]; simp [φ, y]
  · have hcf : ctrl y = false := Bool.eq_false_iff.mpr hc
    have heq_id : (hadamardWire (Fin.last m)
        (WithLp.toLp 2 fun z : Fin (m + 1) → Bool ↦
          if ctrl z then
            (pauliXLinearIsometryEquiv (Fin.last m) (hadamardWire (Fin.last m) φ)).ofLp z
          else (hadamardWire (Fin.last m) φ).ofLp z)).ofLp y =
        (hadamardWire (Fin.last m) (hadamardWire (Fin.last m) φ)).ofLp y := by
      rw [hadamardWire_apply, hadamardWire_apply]; simp [hctrl_upd, hcf]
    rw [heq_id, hadamardWire_involutive]
    have hxne : x ≠ fun _ ↦ false := fun h ↦ hc (by subst h; simp [ctrl, y])
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxne]; simp [φ, y]

/-- `diffuserCoreUnitary m` equals minus the reflection across $|0^{m+1}\rangle$. -/
theorem diffuserCoreUnitary_eq_neg_reflect_ket_false (m : ℕ) (ψ : QubitSpace (m + 1)) :
    diffuserCoreUnitary m ψ =
      -QuantumQuery.reflectUnitVec (ket (fun _ : Fin (m + 1) ↦ false))
        (by rw [ket_eq_regKet, norm_regKet]) ψ := by
  ext x
  rw [diffuserCoreUnitary_apply, WithLp.ofLp_neg, Pi.neg_apply,
    QuantumQuery.reflectUnitVec_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, inner_ket_left, ket_apply]
  by_cases hx : x = fun _ ↦ false
  · subst hx; simp; ring
  · simp [hx]

/-- Orthogonal-hyperplane action of `groverDiffuser n`: every state orthogonal to
`uniformSuperposition n` is mapped to its negation `-ψ`. -/
theorem groverDiffuser_eq_neg_of_inner_eq_zero {n : ℕ} {ψ : QubitSpace n}
    (h : ⟪uniformSuperposition n, ψ⟫_ℂ = 0) :
    groverDiffuser n ψ = -ψ := by
  rw [groverDiffuser_def]
  exact QuantumQuery.reflectUnitVec_orthog (uniformSuperposition n)
    (norm_uniformSuperposition n) h

/-- Fixed-point action of the canonical reflection $2|+^n\rangle\langle +^n| - I$ on
`uniformSuperposition n`. -/
theorem reflectUniform_uniformSuperposition (n : ℕ) :
    QuantumQuery.reflectUnitVec (uniformSuperposition n) (norm_uniformSuperposition n)
        (uniformSuperposition n) =
      uniformSuperposition n :=
  QuantumQuery.reflectUnitVec_self (uniformSuperposition n) (norm_uniformSuperposition n)

/-- Concrete four-qubit counterexample to the literal piecewise right-hand side of Equation (32)
(`\label{eq:24}`): `|0^4⟩ ≠ |+^4⟩`, yet $(2|+^4\rangle\langle +^4| - I)|0^4\rangle \ne
-|0^4\rangle$. -/
theorem reflectUniform_eq24_counterexample :
    ket (fun _ : Fin 4 ↦ false) ≠ uniformSuperposition 4 ∧
      QuantumQuery.reflectUnitVec (uniformSuperposition 4) (norm_uniformSuperposition 4)
        (ket (fun _ : Fin 4 ↦ false)) ≠ -ket (fun _ : Fin 4 ↦ false) := by
  have hsqrt : Real.sqrt ((2 : ℝ) ^ 4) = 4 := by
    rw [show (2 : ℝ) ^ 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hne : (fun _ : Fin 4 ↦ true) ≠ (fun _ : Fin 4 ↦ false) := fun h ↦ by
    have := congrFun h 0; simp at this
  constructor
  · intro heq
    have hval := congrArg (fun v : QubitSpace 4 ↦ v.ofLp (fun _ ↦ true)) heq
    rw [ket_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, uniformSuperposition_apply,
      hsqrt] at hval
    norm_num at hval
  · intro heq
    have hval := congrArg (fun v : QubitSpace 4 ↦ v.ofLp (fun _ ↦ true)) heq
    have hinner : ⟪uniformSuperposition 4, ket (fun _ : Fin 4 ↦ false)⟫_ℂ = (4 : ℂ)⁻¹ := by
      rw [inner_ket_right, uniformSuperposition_apply, hsqrt, ← Complex.ofReal_inv,
        Complex.conj_ofReal]
      norm_num
    rw [QuantumQuery.reflectUnitVec_apply, hinner, WithLp.ofLp_sub, WithLp.ofLp_smul,
      WithLp.ofLp_neg, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      uniformSuperposition_apply, hsqrt, ket_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hval
    norm_num at hval

/-- Global-phase `-1` invariance of Born measurement probabilities on any register space. -/
theorem bornProb_neg_state {ι : Type*} (ψ : EuclideanSpace ℂ ι) (x : ι) :
    bornProb (-ψ) x = bornProb ψ x := by
  simp [bornProb_apply]

end Papers.arxiv_2410_16231

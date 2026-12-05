module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyi Liu, Weijie Du, Lin Lin, James P.
   Vary, Chao Yang, "An Efficient Quantum Circuit for Block Encoding a Pairing Hamiltonian",
   arXiv:2402.11205 (v1), https://arxiv.org/abs/2402.11205. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.SparseBlockEncoding
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumSignalProcessing
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates

import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Shared Definitions, QSP Preliminaries, and Fermionic Pairing Algebra (`arXiv:2402.11205v1`)

This module formalizes Sections 1–3 and the fermionic/quasiparticle operator foundations of
Section 4.1.1 of D. Liu, W. Du, L. Lin, J. P. Vary, and C. Yang, *"An Efficient Quantum Circuit
for Block Encoding a Pairing Hamiltonian"* (`arXiv:2402.11205v1`):

1. **Circuit conventions, multi-qubit block encoding, and Quantum Signal Processing**
   (`intro.tex` Section 2, `blockencode.tex` Section 3):
   - Solid-circle and hollow-circle CNOT projector decompositions (Figure 2, Eqs. (4)–(5)).
   - Multi-qubit $(\alpha, m, \varepsilon)$- and $(\alpha, m)$-block-encodings (Definition 3.1)
     and ancilla post-selection norm-squared identity (`blockencode.tex:31-33`).
   - Theorem 3.1 (`\label{thm:qsp}`): full scalar Quantum Signal Processing equivalence.
2. **Fermionic Fock space, CAR operators, and paired quasiparticle operators**
   (`intro.tex` Eqs. (1)–(3), `circuit.tex` Section 4.1.1):
   - Bijection `occFinsetEquiv : (Fin N → Bool) ≃ Finset (Fin N)` bridging the `N`-qubit Fock
     register to `TauCeti`'s exterior-algebra CAR representation.
   - Fermionic creation/annihilation matrices `fermionCreate` and `fermionAnnihilate`, proving
     the canonical anticommutation relations, conjugate-transpose duality, and occupation-basis
     action with Jordan–Wigner parity sign `fermionSign`.
   - Paired nucleon creation/annihilation operators $a_p^\dagger = c_{2p}^\dagger c_{2p+1}^\dagger$
     and $a_p = c_{2p+1} c_{2p}$, proving exact fermionic sign cancellation on **all** $2n$-mode
     Fock basis states (`pairCreate_mulVec_single`, `pairAnnihilate_mulVec_single`,
     `pairCreate_mul_pairAnnihilate_mulVec_single`) and restriction to the seniority-zero
     quasiparticle hopping operators `quasiHopOp` and `quasiPairingHamiltonian`.
-/

public section

open scoped Matrix Kronecker Matrix.Norms.L2Operator
open QuantumInformation

namespace Papers.arxiv_2402_11205

/-! ### 1. Section 2–3: Controlled-NOT conventions, Definition 3.1, and Theorem 3.1 (QSP) -/

/-- Closed-control (solid-circle) two-qubit CNOT gate $E_1 \otimes X + (I - E_1) \otimes I$
from Figure 2 (`intro.tex:239-249`). -/
def cnotSolid : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  controlledNot (fun b : Bool ↦ b = true)

/-- Open-control (hollow-circle) two-qubit CNOT gate $E_0 \otimes X + (I - E_0) \otimes I$
from Figure 2 (`intro.tex:239-249`). -/
def cnotOpen : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  controlledNot (fun b : Bool ↦ b = false)

/-- Projector decomposition of the solid-circle CNOT gate (`intro.tex:240`). -/
theorem cnotSolid_eq_proj :
    cnotSolid = proj1Bool ⊗ₖ pauliXBool + (1 - proj1Bool) ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
  have h0 : (1 : Matrix Bool Bool ℂ) - proj1Bool = proj0Bool :=
    (eq_sub_iff_add_eq.mpr proj0Bool_add_proj1Bool).symm
  rw [cnotSolid, controlledNot_def, controlledGate_true_eq, h0]

/-- Projector decomposition of the hollow-circle CNOT gate (`intro.tex:242`). -/
theorem cnotOpen_eq_proj :
    cnotOpen = proj0Bool ⊗ₖ pauliXBool + (1 - proj0Bool) ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
  have h1 : (1 : Matrix Bool Bool ℂ) - proj0Bool = proj1Bool :=
    (eq_sub_iff_add_eq.mpr (add_comm proj0Bool proj1Bool ▸ proj0Bool_add_proj1Bool)).symm
  rw [cnotOpen, controlledNot_def, controlledGate_false_eq, h1]

/-- **Definition 3.1 (`blockencode.tex:37-43`)**: `U_A` is an `(α, m, ε)`-block-encoding of an
`n`-qubit matrix `A` if `0 ≤ α`, `0 ≤ ε`, `U_A` is an `(m + n)`-qubit unitary matrix, and
`‖A - α • (⟨0^m| ⊗ I_{2^n}) U_A (|0^m⟩ ⊗ I_{2^n})‖ ≤ ε` in the spectral ($\ell^2$-operator)
norm. -/
def IsQubitBlockEncoding (m n : ℕ) (α ε : ℝ)
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  IsBlockEncoding (fun _ : Fin m ↦ false) α ε U_A A

@[simp]
lemma isQubitBlockEncoding_iff (m n : ℕ) (α ε : ℝ)
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    IsQubitBlockEncoding m n α ε U_A A ↔
      0 ≤ α ∧ 0 ≤ ε ∧ U_A ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ ∧
        ‖A - (α : ℂ) • topLeftBlock (fun _ : Fin m ↦ false) U_A‖ ≤ ε :=
  isBlockEncoding_iff (fun _ : Fin m ↦ false) α ε U_A A

/-- **Definition 3.1 (`blockencode.tex:42-43`)**: Exact `(α, m)`-block-encoding (`ε = 0`). -/
def IsExactQubitBlockEncoding (m n : ℕ) (α : ℝ)
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  IsExactBlockEncoding (fun _ : Fin m ↦ false) α U_A A

@[simp]
lemma isExactQubitBlockEncoding_iff (m n : ℕ) (α : ℝ)
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    IsExactQubitBlockEncoding m n α U_A A ↔
      0 ≤ α ∧ U_A ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ ∧
        A = (α : ℂ) • topLeftBlock (fun _ : Fin m ↦ false) U_A :=
  isExactBlockEncoding_iff (fun _ : Fin m ↦ false) α U_A A

/-- Post-selection measurement probability (`blockencode.tex:31-33`): when `U_A` is a `(1, m)`
exact block-encoding of `A`, measuring the `m`-qubit ancilla register in `|0^m⟩` on input
`|0^m⟩|x⟩` succeeds with total squared amplitude `‖A x‖_2^2`. -/
theorem IsExactQubitBlockEncoding.postselect_zero_norm_sq {m n : ℕ}
    {U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h : IsExactQubitBlockEncoding m n 1 U_A A)
    (x : EuclideanSpace ℂ (Fin n → Bool)) :
    (∑ i : Fin n → Bool,
      ‖(U_A *ᵥ fun (a, j) ↦ if a = (fun _ : Fin m ↦ false) then x.ofLp j else 0)
        (fun _ : Fin m ↦ false, i)‖ ^ 2) =
      ‖Matrix.toEuclideanLin A x‖ ^ 2 :=
  IsExactBlockEncoding.ancilla_postselect_norm_sq h x

private lemma list_ofFn_prod_snoc {M : Type*} [Monoid M] :
    ∀ (d : ℕ) (g : Fin (d + 1) → M),
      (List.ofFn g).prod = (List.ofFn fun i : Fin d ↦ g i.castSucc).prod * g (Fin.last d)
  | 0, g => by simp [Fin.last]
  | d + 1, g => by
    rw [List.ofFn_succ, List.prod_cons, list_ofFn_prod_snoc d (fun i ↦ g i.succ),
      List.ofFn_succ, List.prod_cons, mul_assoc]
    rfl

/-- Explicit product-of-factors formula matching Eq. (8) (`\label{eq:Uphi}`,
`blockencode.tex:66-76`):
`qspCircuitMatrix Φ t = (-i)^d • (e^{i φ_0 Z} * ∏_{j=1}^d [U(t) e^{i φ_j Z}])`. -/
theorem qspCircuitMatrix_eq_prod_factors {d : ℕ} (Φ : Fin (d + 1) → ℝ) (t : ℝ) :
    qspCircuitMatrix Φ t =
      ((-Complex.I) ^ d) •
        (phaseZBool (Φ 0) *
          (List.ofFn fun j : Fin d ↦ qspSignalMatrix t * phaseZBool (Φ j.succ)).prod) := by
  induction d with
  | zero => simp [qspCircuitMatrix_zero]
  | succ d ih =>
    rw [qspCircuitMatrix_succ, ih (fun j : Fin (d + 1) ↦ Φ j.castSucc)]
    have hlist := list_ofFn_prod_snoc d
      (fun j : Fin (d + 1) ↦ qspSignalMatrix t * phaseZBool (Φ j.succ))
    have h0 : Fin.castSucc (0 : Fin (d + 1)) = (0 : Fin (d + 2)) := rfl
    have hsucc : (fun j : Fin d ↦ qspSignalMatrix t * phaseZBool (Φ j.succ.castSucc)) =
        (fun j : Fin d ↦ qspSignalMatrix t * phaseZBool (Φ j.castSucc.succ)) := by
      ext j a b; rw [Fin.succ_castSucc]
    have hlast : (Fin.last d).succ = Fin.last (d + 1) := Fin.succ_last d
    rw [h0, hsucc]
    rw [hlast] at hlist
    rw [hlist, pow_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc]

/-- **Theorem 3.1 (`\label{thm:qsp}`, `blockencode.tex:54-85`)**:
Quantum Signal Processing characterization of achievable polynomial target matrices
$U_{\Phi_d}(t) = (-i)^d e^{i\phi_0 Z} \prod_{j=1}^d [U(t) e^{i\phi_j Z}]$ on $t \in [-1, 1]$. -/
theorem theorem_qsp (d : ℕ) (p q : Polynomial ℂ) :
    (∃ Φ : Fin (d + 1) → ℝ, ∀ t : ℝ, |t| ≤ 1 →
      ((-Complex.I) ^ d) •
        (phaseZBool (Φ 0) *
          (List.ofFn fun j : Fin d ↦ qspSignalMatrix t * phaseZBool (Φ j.succ)).prod) =
        qspTargetMatrix p q t) ↔
      p.natDegree ≤ d ∧
      (d = 0 → q = 0) ∧
      (0 < d → q.natDegree ≤ d - 1 ∧ HasParity q (d - 1)) ∧
      HasParity p d ∧
      (∀ t : ℝ, |t| ≤ 1 →
        ‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1) := by
  simp_rw [← qspCircuitMatrix_eq_prod_factors]
  exact exists_qspCircuitMatrix_eq_iff d p q

/-! ### 2. Fermionic Fock space, CAR operators, and paired quasiparticle operators -/

/-- Occupied single-particle orbital set `{i | j i = true}` of an `N`-qubit Fock state `j`. -/
def occFinset {N : ℕ} (j : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ j i = true

/-- Occupation bitstring `i ↦ decide (i ∈ s)` of a finite set of occupied orbitals. -/
def finsetOcc {N : ℕ} (s : Finset (Fin N)) : Fin N → Bool :=
  fun i ↦ decide (i ∈ s)

@[simp]
lemma mem_occFinset {N : ℕ} (j : Fin N → Bool) (i : Fin N) :
    i ∈ occFinset j ↔ j i = true := by
  simp [occFinset]

@[simp]
lemma finsetOcc_apply {N : ℕ} (s : Finset (Fin N)) (i : Fin N) :
    finsetOcc s i = decide (i ∈ s) := by rfl

/-- Bijection between `N`-qubit occupation bitstrings `Fin N → Bool` and finite subsets
`Finset (Fin N)` indexing the exterior-algebra Fock basis. -/
def occFinsetEquiv (N : ℕ) : (Fin N → Bool) ≃ Finset (Fin N) where
  toFun := occFinset
  invFun := finsetOcc
  left_inv j := by ext i; cases h : j i <;> simp [finsetOcc, occFinset, h]
  right_inv s := by ext i; simp [finsetOcc, occFinset]

private noncomputable def endToOccMatrix (N : ℕ)
    (f : Module.End ℂ (Finset (Fin N) → ℂ)) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun i j ↦ f (Pi.single (occFinset j) 1) (occFinset i)

private lemma endToOccMatrix_zero (N : ℕ) : endToOccMatrix N 0 = 0 := by
  ext i j; simp [endToOccMatrix]

private lemma endToOccMatrix_one (N : ℕ) : endToOccMatrix N 1 = 1 := by
  ext i j
  rw [endToOccMatrix, Matrix.of_apply, Matrix.one_apply]
  change (Pi.single (M := fun _ ↦ ℂ) (occFinset j) 1) (occFinset i) = if i = j then 1 else 0
  by_cases h : i = j
  · subst h; simp
  · have hne : occFinset i ≠ occFinset j := fun heq ↦ h ((occFinsetEquiv N).injective heq)
    rw [Pi.single_eq_of_ne hne]; simp [h]

private lemma endToOccMatrix_add (N : ℕ) (f g : Module.End ℂ (Finset (Fin N) → ℂ)) :
    endToOccMatrix N (f + g) = endToOccMatrix N f + endToOccMatrix N g := by
  ext i j; simp [endToOccMatrix]

private lemma endToOccMatrix_mul (N : ℕ) (f g : Module.End ℂ (Finset (Fin N) → ℂ)) :
    endToOccMatrix N (f * g) = endToOccMatrix N f * endToOccMatrix N g := by
  ext i j
  change (f (g (Pi.single (occFinset j) 1))) (occFinset i) =
    (endToOccMatrix N f * endToOccMatrix N g) i j
  rw [Matrix.mul_apply]
  let ψ : Finset (Fin N) → ℂ := g (Pi.single (occFinset j) 1)
  have hψ : ψ = ∑ s : Finset (Fin N), ψ s • Pi.single s (1 : ℂ) := by
    ext s; simp [Finset.sum_apply, Pi.single_apply]
  have hsum : (f ψ) (occFinset i) =
      ∑ s : Finset (Fin N), f (Pi.single s 1) (occFinset i) * ψ s := by
    conv_lhs => rw [hψ]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hsum, ← Equiv.sum_comp (occFinsetEquiv N)]
  rfl

/-- Fermionic creation operator matrix $c_r^\dagger$ on the `N`-mode occupation Fock space
`Fin N → Bool`, transported from `(Pi.basisFun ℂ (Fin N)).exteriorCreation r`. -/
noncomputable def fermionCreate (N : ℕ) (r : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  endToOccMatrix N ((Pi.basisFun ℂ (Fin N)).exteriorCreation r)

/-- Fermionic annihilation operator matrix $c_r$ on the `N`-mode occupation Fock space
`Fin N → Bool`, transported from `(Pi.basisFun ℂ (Fin N)).exteriorContraction r`. -/
noncomputable def fermionAnnihilate (N : ℕ) (r : Fin N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  endToOccMatrix N ((Pi.basisFun ℂ (Fin N)).exteriorContraction r)

/-- Jordan–Wigner occupation-parity sign $(-1)^{\#\{k < r \mid j_k = 1\}}$ for mode `r` on Fock
state `j`. -/
def fermionSign {N : ℕ} (r : Fin N) (j : Fin N → Bool) : ℂ :=
  (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin N ↦ k < r ∧ j k = true).card

lemma fermionSign_mul_self {N : ℕ} (r : Fin N) (j : Fin N → Bool) :
    fermionSign r j * fermionSign r j = 1 := by
  rw [fermionSign, ← mul_pow]; norm_num

@[simp]
lemma star_fermionSign {N : ℕ} (r : Fin N) (j : Fin N → Bool) :
    star (fermionSign r j) = fermionSign r j := by
  simp [fermionSign]

/-- Canonical anticommutation relation $\{c_i^\dagger, c_k\} = \delta_{i,k} I$
(`intro.tex:70-72`). -/
theorem fermionCreate_mul_fermionAnnihilate_add_swap (N : ℕ) (i k : Fin N) :
    fermionCreate N i * fermionAnnihilate N k + fermionAnnihilate N k * fermionCreate N i =
      if i = k then 1 else 0 := by
  simp only [fermionCreate, fermionAnnihilate, ← endToOccMatrix_mul, ← endToOccMatrix_add,
    Module.Basis.exteriorCreation_mul_exteriorContraction_add_swap (Pi.basisFun ℂ (Fin N)) i k]
  split_ifs <;> simp [endToOccMatrix_one, endToOccMatrix_zero]

/-- Canonical anticommutation relation $\{c_i^\dagger, c_k^\dagger\} = 0$ (`intro.tex:70-72`). -/
theorem fermionCreate_mul_fermionCreate_add_swap (N : ℕ) (i k : Fin N) :
    fermionCreate N i * fermionCreate N k + fermionCreate N k * fermionCreate N i = 0 := by
  simp only [fermionCreate, ← endToOccMatrix_mul, ← endToOccMatrix_add,
    Module.Basis.exteriorCreation_mul_exteriorCreation_add_swap (Pi.basisFun ℂ (Fin N)) i k,
    endToOccMatrix_zero]

/-- Canonical anticommutation relation $\{c_i, c_k\} = 0$ (`intro.tex:70-72`). -/
theorem fermionAnnihilate_mul_fermionAnnihilate_add_swap (N : ℕ) (i k : Fin N) :
    fermionAnnihilate N i * fermionAnnihilate N k +
      fermionAnnihilate N k * fermionAnnihilate N i = 0 := by
  simp only [fermionAnnihilate, ← endToOccMatrix_mul, ← endToOccMatrix_add,
    Module.Basis.exteriorContraction_mul_exteriorContraction_add_swap (Pi.basisFun ℂ (Fin N)) i k,
    endToOccMatrix_zero]

private lemma neg_one_units_pow_zsmul :
    ∀ m : ℕ, ((((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) • (1 : ℂ)) = (-1 : ℂ) ^ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ', Units.val_mul, mul_zsmul, neg_one_units_pow_zsmul m]
    simp [pow_succ']

private lemma basisEraseSign_zsmul_one {N : ℕ} (r : Fin N) (s : Finset (Fin N)) :
    (TauCeti.ExteriorAlgebra.basisEraseSign r s : ℤ) • (1 : ℂ) =
      (-1 : ℂ) ^ (s.filter fun k ↦ k < r).card := by
  rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  exact neg_one_units_pow_zsmul _

/-- Action of $c_r^\dagger$ on an occupation basis state `|j⟩`. -/
theorem fermionCreate_mulVec_single (N : ℕ) (r : Fin N) (j : Fin N → Bool) :
    fermionCreate N r *ᵥ Pi.single j 1 =
      if j r = true then 0
      else fermionSign r j • Pi.single (Function.update j r true) 1 := by
  cases hjr : j r
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, fermionCreate, endToOccMatrix, Matrix.of_apply,
      Module.Basis.exteriorCreation_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi_eq : i = Function.update j r true
    · subst hi_eq
      have hmem : r ∈ occFinset (Function.update j r true) := by simp
      have herase : (occFinset (Function.update j r true)).erase r = occFinset j := by
        ext k; by_cases hk : k = r
        · subst hk; simp [hjr]
        · simp [hk]
      have hfilt : ((occFinset (Function.update j r true)).filter fun k ↦ k < r) =
          Finset.univ.filter fun k : Fin N ↦ k < r ∧ j k = true := by
        ext k; simp only [Finset.mem_filter, mem_occFinset, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by rwa [Function.update_of_ne (β := fun _ ↦ Bool) h2.ne] at h1⟩,
          fun ⟨h2, h1⟩ ↦ ⟨by rwa [Function.update_of_ne (β := fun _ ↦ Bool) h2.ne], h2⟩⟩
      simp only [hmem, ↓reduceIte, herase, Pi.single_eq_same, Units.smul_def,
        basisEraseSign_zsmul_one, hfilt, mul_one, fermionSign]
    · rw [Pi.single_eq_of_ne hi_eq, mul_zero]
      split_ifs with hir
      · have hne : (occFinset i).erase r ≠ occFinset j := by
          intro heq; apply hi_eq; ext k
          by_cases hk : k = r
          · subst hk; simpa using hir
          · have hk' : k ∈ (occFinset i).erase r ↔ k ∈ occFinset j := by rw [heq]
            simp only [Finset.mem_erase, ne_eq, hk, not_false_eq_true, true_and,
              mem_occFinset] at hk'
            rw [Function.update_of_ne (β := fun _ ↦ Bool) hk]
            cases h1 : i k <;> cases h2 : j k <;> simp_all
        rw [Pi.single_eq_of_ne hne, smul_zero]
      · rfl
  · simp only [↓reduceIte]
    ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, fermionCreate, endToOccMatrix, Matrix.of_apply,
      Module.Basis.exteriorCreation_apply, Pi.zero_apply]
    split_ifs with hir
    · have hne : (occFinset i).erase r ≠ occFinset j := fun heq ↦
        Finset.notMem_erase r (occFinset i) (heq ▸ (mem_occFinset j r).mpr hjr)
      rw [Pi.single_eq_of_ne hne, smul_zero]
    · rfl

/-- Action of $c_r$ on an occupation basis state `|j⟩`. -/
theorem fermionAnnihilate_mulVec_single (N : ℕ) (r : Fin N) (j : Fin N → Bool) :
    fermionAnnihilate N r *ᵥ Pi.single j 1 =
      if j r = true then fermionSign r j • Pi.single (Function.update j r false) 1
      else 0 := by
  cases hjr : j r
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, fermionAnnihilate, endToOccMatrix,
      Matrix.of_apply, Module.Basis.exteriorContraction_apply, Pi.zero_apply]
    split_ifs with hir
    · rfl
    · have hne : insert r (occFinset i) ≠ occFinset j := by
        intro heq
        have hmem : r ∈ occFinset j := heq ▸ Finset.mem_insert_self r (occFinset i)
        simp [hjr] at hmem
      rw [Pi.single_eq_of_ne hne, smul_zero]
  · simp only [↓reduceIte]
    ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, fermionAnnihilate, endToOccMatrix,
      Matrix.of_apply, Module.Basis.exteriorContraction_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi_eq : i = Function.update j r false
    · subst hi_eq
      have hnotmem : r ∉ occFinset (Function.update j r false) := by simp
      have hins : insert r (occFinset (Function.update j r false)) = occFinset j := by
        ext k; by_cases hk : k = r
        · subst hk; simp [hjr]
        · simp [hk]
      have hfilt : ((occFinset j).filter fun k ↦ k < r) =
          Finset.univ.filter fun k : Fin N ↦ k < r ∧ j k = true := by
        ext k; simp [and_comm]
      simp only [hnotmem, ↓reduceIte, hins, Pi.single_eq_same, Units.smul_def,
        basisEraseSign_zsmul_one, hfilt, mul_one, fermionSign]
    · rw [Pi.single_eq_of_ne hi_eq, mul_zero]
      split_ifs with hir
      · rfl
      · have hne : insert r (occFinset i) ≠ occFinset j := by
          intro heq; apply hi_eq; ext k
          by_cases hk : k = r
          · subst hk; simp only [Function.update_self, Bool.eq_false_iff]; simpa using hir
          · have hk' : k ∈ insert r (occFinset i) ↔ k ∈ occFinset j := by rw [heq]
            simp only [Finset.mem_insert, hk, false_or, mem_occFinset] at hk'
            rw [Function.update_of_ne (β := fun _ ↦ Bool) hk]
            cases h1 : i k <;> cases h2 : j k <;> simp_all
        rw [Pi.single_eq_of_ne hne, smul_zero]

/-- Conjugate-transpose duality $(c_r^\dagger)^\dagger = c_r$. -/
@[simp]
theorem fermionCreate_conjTranspose (N : ℕ) (r : Fin N) :
    (fermionCreate N r)ᴴ = fermionAnnihilate N r := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  have hsum := Module.Basis.sum_exteriorCreation_apply_mul (Pi.basisFun ℂ (Fin N)) r
    (Pi.single (occFinset i) 1) (Pi.single (occFinset j) 1)
  rw [Finset.sum_eq_single (occFinset j)
    (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs]) (by simp),
    Finset.sum_eq_single (occFinset i)
    (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs]) (by simp)] at hsum
  simp only [Pi.single_eq_same, mul_one, one_mul] at hsum
  have hreal : star ((fermionCreate N r) j i) = (fermionCreate N r) j i := by
    have hcol := congrFun (fermionCreate_mulVec_single N r i) j
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hcol
    rw [hcol]
    by_cases hir : i r = true
    · simp [hir]
    · by_cases hj : j = Function.update i r true <;> simp [hir, hj]
  rw [hreal]
  exact hsum

@[simp]
theorem fermionAnnihilate_conjTranspose (N : ℕ) (r : Fin N) :
    (fermionAnnihilate N r)ᴴ = fermionCreate N r := by
  rw [← fermionCreate_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- General second-quantized one- and two-body Hamiltonian
$\mathcal{H} = \sum_{i,j} h_{ij} c_i^\dagger c_j + \sum_{i<j, k<l} h_{ijkl} c_i^\dagger c_j^\dagger
c_l c_k$ (`Eq. (1)`, `\label{eq:h2quant}`, `intro.tex:10-13`). -/
noncomputable def secondQuantizedHamiltonian (N : ℕ)
    (h1 : Fin N → Fin N → ℂ) (h2 : Fin N → Fin N → Fin N → Fin N → ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (∑ i : Fin N, ∑ j : Fin N, h1 i j • (fermionCreate N i * fermionAnnihilate N j)) +
    ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      if i < j ∧ k < l then
        h2 i j k l •
          (fermionCreate N i * fermionCreate N j * fermionAnnihilate N l * fermionAnnihilate N k)
      else 0

/-- Even single-particle orbital index $2p$ of time-reversed pair $p$ (`intro.tex:77-80`). -/
def pairModeEven {n : ℕ} (p : Fin n) : Fin (2 * n) :=
  ⟨2 * p.1, by omega⟩

/-- Odd single-particle orbital index $2p + 1$ of time-reversed pair $p$ (`intro.tex:77-80`). -/
def pairModeOdd {n : ℕ} (p : Fin n) : Fin (2 * n) :=
  ⟨2 * p.1 + 1, by omega⟩

@[simp]
lemma pairModeEven_val {n : ℕ} (p : Fin n) : (pairModeEven p).1 = 2 * p.1 := by rfl

@[simp]
lemma pairModeOdd_val {n : ℕ} (p : Fin n) : (pairModeOdd p).1 = 2 * p.1 + 1 := by rfl

lemma pairModeEven_ne_pairModeOdd {n : ℕ} (p q : Fin n) :
    pairModeEven p ≠ pairModeOdd q := by
  intro h; have hv := congrArg Fin.val h; dsimp [pairModeEven, pairModeOdd] at hv; omega

lemma pairModeEven_injective {n : ℕ} : Function.Injective (@pairModeEven n) := by
  intro p q h; exact Fin.ext (by have hv := congrArg Fin.val h; dsimp [pairModeEven] at hv; omega)

lemma pairModeOdd_injective {n : ℕ} : Function.Injective (@pairModeOdd n) := by
  intro p q h; exact Fin.ext (by have hv := congrArg Fin.val h; dsimp [pairModeOdd] at hv; omega)

private lemma lt_pairModeOdd_iff {n : ℕ} (p : Fin n) (k : Fin (2 * n)) :
    k < pairModeOdd p ↔ k < pairModeEven p ∨ k = pairModeEven p := by
  simp only [Fin.lt_def, Fin.ext_iff, pairModeEven, pairModeOdd]
  omega

/-- Paired quasiparticle creation operator $a_p^\dagger = c_{2p}^\dagger c_{2p+1}^\dagger$ on the
$2n$-spin-orbital Fock space (`intro.tex:63, 82-88`). -/
noncomputable def pairCreate (n : ℕ) (p : Fin n) :
    Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ :=
  fermionCreate (2 * n) (pairModeEven p) * fermionCreate (2 * n) (pairModeOdd p)

/-- Paired quasiparticle annihilation operator $a_p = c_{2p+1} c_{2p}$ on the $2n$-spin-orbital
Fock space (`intro.tex:63, 82-88`). -/
noncomputable def pairAnnihilate (n : ℕ) (p : Fin n) :
    Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ :=
  fermionAnnihilate (2 * n) (pairModeOdd p) * fermionAnnihilate (2 * n) (pairModeEven p)

@[simp]
theorem pairCreate_conjTranspose (n : ℕ) (p : Fin n) :
    (pairCreate n p)ᴴ = pairAnnihilate n p := by
  rw [pairCreate, pairAnnihilate, Matrix.conjTranspose_mul, fermionCreate_conjTranspose,
    fermionCreate_conjTranspose]

@[simp]
theorem pairAnnihilate_conjTranspose (n : ℕ) (p : Fin n) :
    (pairAnnihilate n p)ᴴ = pairCreate n p := by
  rw [← pairCreate_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- Exact sign-free basis action of $a_p^\dagger = c_{2p}^\dagger c_{2p+1}^\dagger$ on **every**
$2n$-spin-orbital Fock basis ket `|J⟩`. -/
theorem pairCreate_mulVec_single (n : ℕ) (p : Fin n) (J : Fin (2 * n) → Bool) :
    pairCreate n p *ᵥ Pi.single J 1 =
      if J (pairModeEven p) = false ∧ J (pairModeOdd p) = false then
        Pi.single (Function.update (Function.update J (pairModeOdd p) true) (pairModeEven p) true) 1
      else 0 := by
  rw [pairCreate, ← Matrix.mulVec_mulVec, fermionCreate_mulVec_single]
  cases ho : J (pairModeOdd p)
  · simp only [Bool.false_eq_true, ↓reduceIte, and_true, Matrix.mulVec_smul,
      fermionCreate_mulVec_single]
    rw [Function.update_of_ne (β := fun _ ↦ Bool) (pairModeEven_ne_pairModeOdd p p)]
    cases he : J (pairModeEven p)
    · simp only [Bool.false_eq_true, ↓reduceIte, smul_smul]
      have hfilt :
          (Finset.univ.filter fun k : Fin (2 * n) ↦
            k < pairModeEven p ∧ Function.update J (pairModeOdd p) true k = true) =
          (Finset.univ.filter fun k : Fin (2 * n) ↦ k < pairModeOdd p ∧ J k = true) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_pairModeOdd_iff]
        constructor
        · rintro ⟨hlt, hk⟩
          have hne : k ≠ pairModeOdd p := fun h ↦
            lt_irrefl _ (h ▸ (lt_pairModeOdd_iff p k).mpr (Or.inl hlt))
          rw [Function.update_of_ne (β := fun _ ↦ Bool) hne] at hk
          exact ⟨Or.inl hlt, hk⟩
        · rintro ⟨hlt | rfl, hk⟩
          · have hne : k ≠ pairModeOdd p := fun h ↦
              lt_irrefl _ (h ▸ (lt_pairModeOdd_iff p k).mpr (Or.inl hlt))
            exact ⟨hlt, by rwa [Function.update_of_ne (β := fun _ ↦ Bool) hne]⟩
          · simp [he] at hk
      have hsign : fermionSign (pairModeOdd p) J *
          fermionSign (pairModeEven p) (Function.update J (pairModeOdd p) true) = 1 := by
        rw [fermionSign, fermionSign, hfilt, ← fermionSign, fermionSign_mul_self]
      rw [hsign, one_smul]
    · simp
  · simp

/-- Exact sign-free basis action of $a_q = c_{2q+1} c_{2q}$ on **every** $2n$-spin-orbital Fock
basis ket `|J⟩`. -/
theorem pairAnnihilate_mulVec_single (n : ℕ) (q : Fin n) (J : Fin (2 * n) → Bool) :
    pairAnnihilate n q *ᵥ Pi.single J 1 =
      if J (pairModeEven q) = true ∧ J (pairModeOdd q) = true then
        Pi.single
          (Function.update (Function.update J (pairModeEven q) false) (pairModeOdd q) false) 1
      else 0 := by
  rw [pairAnnihilate, ← Matrix.mulVec_mulVec, fermionAnnihilate_mulVec_single]
  cases he : J (pairModeEven q)
  · simp
  · simp only [↓reduceIte, true_and, Matrix.mulVec_smul, fermionAnnihilate_mulVec_single]
    rw [Function.update_of_ne (β := fun _ ↦ Bool) (pairModeEven_ne_pairModeOdd q q).symm]
    cases ho : J (pairModeOdd q)
    · simp
    · simp only [↓reduceIte, smul_smul]
      have hfilt :
          (Finset.univ.filter fun k : Fin (2 * n) ↦
            k < pairModeOdd q ∧ Function.update J (pairModeEven q) false k = true) =
          (Finset.univ.filter fun k : Fin (2 * n) ↦ k < pairModeEven q ∧ J k = true) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_pairModeOdd_iff]
        constructor
        · rintro ⟨hlt | rfl, hk⟩
          · exact ⟨hlt, by rwa [Function.update_of_ne (β := fun _ ↦ Bool) hlt.ne] at hk⟩
          · rw [Function.update_self] at hk; cases hk
        · rintro ⟨hlt, hk⟩
          exact ⟨Or.inl hlt, by rwa [Function.update_of_ne (β := fun _ ↦ Bool) hlt.ne]⟩
      have hsign : fermionSign (pairModeEven q) J *
          fermionSign (pairModeOdd q) (Function.update J (pairModeEven q) false) = 1 := by
        rw [fermionSign, fermionSign, hfilt, ← fermionSign, fermionSign_mul_self]
      rw [hsign, one_smul]

/-- Two-qubit fermion-pair swap gate exchanging $(2p, 2p+1) \leftrightarrow (2q, 2q+1)$ on the
$2n$-spin-orbital Fock space (`Figure 14`, `examples.tex:253-288`). -/
def twoQubitPairSwap {n : ℕ} (p q : Fin n) :
    Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ :=
  qubitSwap (pairModeEven p) (pairModeEven q) * qubitSwap (pairModeOdd p) (pairModeOdd q)

theorem twoQubitPairSwap_mem_unitaryGroup {n : ℕ} (p q : Fin n) :
    twoQubitPairSwap p q ∈ Matrix.unitaryGroup (Fin (2 * n) → Bool) ℂ :=
  mul_mem (qubitSwap_mem_unitaryGroup _ _) (qubitSwap_mem_unitaryGroup _ _)

theorem twoQubitPairSwap_mulVec_single {n : ℕ} (p q : Fin n) (J : Fin (2 * n) → Bool) :
    twoQubitPairSwap p q *ᵥ Pi.single J 1 =
      Pi.single
        (J ∘ Equiv.swap (pairModeOdd p) (pairModeOdd q) ∘
          Equiv.swap (pairModeEven p) (pairModeEven q)) 1 := by
  rw [twoQubitPairSwap, ← Matrix.mulVec_mulVec, qubitSwap_mulVec_single, qubitSwap_mulVec_single]
  rfl

/-- Exact sign-free pair-hopping theorem (`circuit.tex:153-155`, `examples.tex:251-265`):
on **every** $2n$-mode Fock basis ket `|J⟩`, $a_p^\dagger a_q |J⟩$ is nonzero if and only if
pair `q` is doubly occupied and (when `p ≠ q`) pair `p` is completely vacant, in which case
$a_p^\dagger a_q |J⟩ = +1 \cdot \mathrm{twoQubitPairSwap}(p, q) |J⟩$ with **no** negative phase. -/
theorem pairCreate_mul_pairAnnihilate_mulVec_single (n : ℕ) (p q : Fin n)
    (J : Fin (2 * n) → Bool) :
    (pairCreate n p * pairAnnihilate n q) *ᵥ Pi.single J 1 =
      if (J (pairModeEven q) = true ∧ J (pairModeOdd q) = true) ∧
          (p = q ∨ (J (pairModeEven p) = false ∧ J (pairModeOdd p) = false)) then
        twoQubitPairSwap p q *ᵥ Pi.single J 1
      else 0 := by
  rw [← Matrix.mulVec_mulVec, pairAnnihilate_mulVec_single, twoQubitPairSwap_mulVec_single]
  by_cases hq : J (pairModeEven q) = true ∧ J (pairModeOdd q) = true
  · simp only [hq, ↓reduceIte, true_and, pairCreate_mulVec_single]
    rcases hq with ⟨hqe, hqo⟩
    by_cases hpq : p = q
    · subst hpq
      have hupd1 : (Function.update (Function.update J (pairModeEven p) false)
          (pairModeOdd p) false) (pairModeEven p) = false := by
        rw [Function.update_of_ne (β := fun _ ↦ Bool) (pairModeEven_ne_pairModeOdd p p),
          Function.update_self]
      have hupd2 : (Function.update (Function.update J (pairModeEven p) false)
          (pairModeOdd p) false) (pairModeOdd p) = false := Function.update_self _ _ _
      simp only [true_or, hupd1, hupd2, and_self, ↓reduceIte]
      congr 2; ext k
      by_cases hke : k = pairModeEven p
      · subst hke; simp [hqe]
      · by_cases hko : k = pairModeOdd p
        · subst hko; simp [hke, hqo]
        · simp [hke, hko]
    · have hee : pairModeEven p ≠ pairModeEven q := pairModeEven_injective.ne hpq
      have hoo : pairModeOdd p ≠ pairModeOdd q := pairModeOdd_injective.ne hpq
      have hupd_pe : (Function.update (Function.update J (pairModeEven q) false)
          (pairModeOdd q) false) (pairModeEven p) = J (pairModeEven p) := by
        rw [Function.update_of_ne (β := fun _ ↦ Bool) (pairModeEven_ne_pairModeOdd p q),
          Function.update_of_ne (β := fun _ ↦ Bool) hee]
      have hupd_po : (Function.update (Function.update J (pairModeEven q) false)
          (pairModeOdd q) false) (pairModeOdd p) = J (pairModeOdd p) := by
        rw [Function.update_of_ne (β := fun _ ↦ Bool) hoo,
          Function.update_of_ne (β := fun _ ↦ Bool) (pairModeEven_ne_pairModeOdd q p).symm]
      rw [hupd_pe, hupd_po]
      simp only [hpq, false_or]
      by_cases hp : J (pairModeEven p) = false ∧ J (pairModeOdd p) = false
      · simp only [hp]
        rcases hp with ⟨hpe, hpo⟩
        congr 2; ext k
        by_cases h1 : k = pairModeEven p
        · subst h1
          simp [Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne (pairModeEven_ne_pairModeOdd q p)
              (pairModeEven_ne_pairModeOdd q q), hqe]
        · by_cases h2 : k = pairModeOdd p
          · subst h2
            simp [h1, Equiv.swap_apply_of_ne_of_ne (pairModeEven_ne_pairModeOdd p p).symm
              (pairModeEven_ne_pairModeOdd q p).symm, Equiv.swap_apply_left, hqo]
          · by_cases h3 : k = pairModeEven q
            · subst h3
              simp [h1, h2, pairModeEven_ne_pairModeOdd q q, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne (pairModeEven_ne_pairModeOdd p p)
                  (pairModeEven_ne_pairModeOdd p q), hpe]
            · by_cases h4 : k = pairModeOdd q
              · subst h4
                simp [h1, h2,
                  Equiv.swap_apply_of_ne_of_ne (pairModeEven_ne_pairModeOdd p q).symm
                    (pairModeEven_ne_pairModeOdd q q).symm, Equiv.swap_apply_right, hpo]
              · simp [h1, h2, h3, h4, Equiv.swap_apply_of_ne_of_ne h1 h3,
                  Equiv.swap_apply_of_ne_of_ne h2 h4]
      · simp [hp]
  · simp [hq]

/-- Occupation validity condition `Eq. (11)` (`\label{eq:pqcond}`, `circuit.tex:103-107`) for the
quasiparticle hopping operator $a_p^\dagger a_q$ on pair-occupation bitstring `j : Fin n → Bool`. -/
@[expose]
def pqCond {n : ℕ} (p q : Fin n) (j : Fin n → Bool) : Prop :=
  if p = q then j q = true else j q = true ∧ j p = false

lemma pqCond_iff {n : ℕ} (p q : Fin n) (j : Fin n → Bool) :
    pqCond p q j ↔ (if p = q then j q = true else j q = true ∧ j p = false) := by rfl

@[simp]
lemma pqCond_self {n : ℕ} (p : Fin n) (j : Fin n → Bool) :
    pqCond p p j ↔ j p = true := by
  simp [pqCond_iff]

lemma pqCond_of_ne {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (j : Fin n → Bool) :
    pqCond p q j ↔ j q = true ∧ j p = false := by
  simp [pqCond_iff, hpq]

lemma pairCreate_def (n : ℕ) (p : Fin n) :
    pairCreate n p =
      fermionCreate (2 * n) (pairModeEven p) * fermionCreate (2 * n) (pairModeOdd p) := by rfl

lemma pairAnnihilate_def (n : ℕ) (p : Fin n) :
    pairAnnihilate n p =
      fermionAnnihilate (2 * n) (pairModeOdd p) * fermionAnnihilate (2 * n) (pairModeEven p) := by
  rfl

lemma twoQubitPairSwap_def {n : ℕ} (p q : Fin n) :
    twoQubitPairSwap p q =
      qubitSwap (pairModeEven p) (pairModeEven q) *
        qubitSwap (pairModeOdd p) (pairModeOdd q) := by rfl

instance instDecidablePqCond {n : ℕ} (p q : Fin n) (j : Fin n → Bool) :
    Decidable (pqCond p q j) := by
  unfold pqCond; infer_instance

/-- Validation-qubit output bit $o(j, l) \in \{0, 1\}$ (`circuit.tex:571-576`): returns `false`
(`|0⟩`) when `pqCond p q j` holds and `true` (`|1⟩`) otherwise. -/
def validationBit {n : ℕ} (p q : Fin n) (j : Fin n → Bool) : Bool :=
  !decide (pqCond p q j)

lemma validationBit_def {n : ℕ} (p q : Fin n) (j : Fin n → Bool) :
    validationBit p q j = !decide (pqCond p q j) := by rfl

@[simp]
lemma validationBit_eq_false_iff {n : ℕ} (p q : Fin n) (j : Fin n → Bool) :
    validationBit p q j = false ↔ pqCond p q j := by
  simp [validationBit]

@[simp]
lemma validationBit_eq_true_iff {n : ℕ} (p q : Fin n) (j : Fin n → Bool) :
    validationBit p q j = true ↔ ¬pqCond p q j := by
  simp [validationBit]

/-- Quasiparticle pair-hopping matrix $\mathcal{H}_\ell = a_p^\dagger a_q$ on the `n`-pair
seniority-zero occupation space `Fin n → Bool` (`circuit.tex:97-134`). -/
def quasiHopOp (n : ℕ) (p q : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun i j ↦ if pqCond p q j ∧ i = j ∘ Equiv.swap p q then 1 else 0

@[simp]
lemma quasiHopOp_apply (n : ℕ) (p q : Fin n) (i j : Fin n → Bool) :
    quasiHopOp n p q i j = if pqCond p q j ∧ i = j ∘ Equiv.swap p q then 1 else 0 := by rfl

theorem quasiHopOp_mulVec_single (n : ℕ) (p q : Fin n) (j : Fin n → Bool) :
    quasiHopOp n p q *ᵥ Pi.single j 1 =
      if pqCond p q j then Pi.single (j ∘ Equiv.swap p q) 1 else 0 := by
  ext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, quasiHopOp_apply]
  by_cases h : pqCond p q j <;> simp [h, Pi.single_apply]

@[simp]
theorem quasiHopOp_conjTranspose (n : ℕ) (p q : Fin n) :
    (quasiHopOp n p q)ᴴ = quasiHopOp n q p := by
  ext i j
  simp only [Matrix.conjTranspose_apply, quasiHopOp_apply]
  have hequiv : (pqCond p q i ∧ j = i ∘ Equiv.swap p q) ↔
      (pqCond q p j ∧ i = j ∘ Equiv.swap q p) := by
    by_cases hpq : p = q
    · subst hpq
      simp only [pqCond_self, Equiv.swap_self]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ h1, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ h1, h2.symm⟩⟩
    · have hqp : q ≠ p := Ne.symm hpq
      simp only [pqCond_of_ne hpq, pqCond_of_ne hqp]
      constructor
      · rintro ⟨⟨hiq, hip⟩, rfl⟩
        refine ⟨⟨by simp [Equiv.swap_apply_left, hiq],
          by simp [Equiv.swap_apply_right, hip]⟩, ?_⟩
        ext k; simp [Equiv.swap_comm p q]
      · rintro ⟨⟨hjp, hjq⟩, rfl⟩
        refine ⟨⟨by simp [Equiv.swap_apply_left, hjp],
          by simp [Equiv.swap_apply_right, hjq]⟩, ?_⟩
        ext k; simp [Equiv.swap_comm q p]
  simp only [hequiv]
  split_ifs <;> simp

/-- Seniority-zero embedding `j ↦ (k ↦ j ⌊k/2⌋)` sending an `n`-pair bitstring to its doubly
occupied $2n$-spin-orbital Fock state. -/
def pairEmbed {n : ℕ} (j : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun k ↦ j ⟨k.1 / 2, by omega⟩

@[simp]
lemma pairEmbed_even {n : ℕ} (j : Fin n → Bool) (p : Fin n) :
    pairEmbed j (pairModeEven p) = j p := by
  simp [pairEmbed, pairModeEven]

@[simp]
lemma pairEmbed_odd {n : ℕ} (j : Fin n → Bool) (p : Fin n) :
    pairEmbed j (pairModeOdd p) = j p := by
  have hdiv : (2 * p.1 + 1) / 2 = p.1 := by omega
  simp [pairEmbed, pairModeOdd, hdiv]

/-- Agreement of $a_p^\dagger a_q$ on the $2n$-fermion Fock space with `quasiHopOp n p q` on the
embedded seniority-zero subspace (`intro.tex:82-88`, `circuit.tex:97-134`). -/
theorem pairCreate_mul_pairAnnihilate_pairEmbed (n : ℕ) (p q : Fin n) (j : Fin n → Bool) :
    (pairCreate n p * pairAnnihilate n q) *ᵥ Pi.single (pairEmbed j) 1 =
      if pqCond p q j then Pi.single (pairEmbed (j ∘ Equiv.swap p q)) 1 else 0 := by
  rw [pairCreate_mul_pairAnnihilate_mulVec_single, twoQubitPairSwap_mulVec_single]
  have hcond :
      ((pairEmbed j (pairModeEven q) = true ∧ pairEmbed j (pairModeOdd q) = true) ∧
        (p = q ∨ (pairEmbed j (pairModeEven p) = false ∧
          pairEmbed j (pairModeOdd p) = false))) ↔ pqCond p q j := by
    simp only [pairEmbed_even, pairEmbed_odd, and_self, pqCond_iff]
    by_cases hpq : p = q <;> simp [hpq]
  simp only [hcond]
  by_cases h : pqCond p q j
  · simp only [h, ↓reduceIte]
    apply congrArg (fun f ↦ Pi.single f (1 : ℂ))
    ext ⟨k, hk⟩
    let idx : Fin n := ⟨k / 2, by omega⟩
    have hk_split : (⟨k, hk⟩ : Fin (2 * n)) = pairModeEven idx ∨
        (⟨k, hk⟩ : Fin (2 * n)) = pairModeOdd idx := by
      rcases Nat.mod_two_eq_zero_or_one k with hm | hm
      · left; exact Fin.ext (by dsimp [pairModeEven, idx]; omega)
      · right; exact Fin.ext (by dsimp [pairModeOdd, idx]; omega)
    rcases hk_split with hke | hko
    · rw [hke, Function.comp_apply, Function.comp_apply]
      have h1 : (Equiv.swap (pairModeEven p) (pairModeEven q)) (pairModeEven idx) =
          pairModeEven (Equiv.swap p q idx) := by
        by_cases hp' : idx = p
        · subst hp'; simp
        · by_cases hq' : idx = q
          · subst hq'; simp
          · rw [Equiv.swap_apply_of_ne_of_ne (pairModeEven_injective.ne hp')
              (pairModeEven_injective.ne hq'), Equiv.swap_apply_of_ne_of_ne hp' hq']
      rw [h1, Equiv.swap_apply_of_ne_of_ne (pairModeEven_ne_pairModeOdd _ _)
        (pairModeEven_ne_pairModeOdd _ _), pairEmbed_even, pairEmbed_even, Function.comp_apply]
    · rw [hko, Function.comp_apply, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne (pairModeEven_ne_pairModeOdd _ _).symm
          (pairModeEven_ne_pairModeOdd _ _).symm]
      have h1 : (Equiv.swap (pairModeOdd p) (pairModeOdd q)) (pairModeOdd idx) =
          pairModeOdd (Equiv.swap p q idx) := by
        by_cases hp' : idx = p
        · subst hp'; simp
        · by_cases hq' : idx = q
          · subst hq'; simp
          · rw [Equiv.swap_apply_of_ne_of_ne (pairModeOdd_injective.ne hp')
              (pairModeOdd_injective.ne hq'), Equiv.swap_apply_of_ne_of_ne hp' hq']
      rw [h1, pairEmbed_odd, pairEmbed_odd, Function.comp_apply]
  · simp only [h, ↓reduceIte]

/-- Quasiparticle pairing Hamiltonian $\mathcal{H}_{\mathrm{pair}} = \sum_{\ell=0}^{L-1} v_\ell
\mathcal{H}_\ell$ on `Fin n → Bool` (`Eq. (6)`, `\label{eq:hpairnumber}`, `circuit.tex:8-10`). -/
def quasiPairingHamiltonian {n L : ℕ} (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ k : Fin L, (v k : ℂ) • quasiHopOp n (terms k).1 (terms k).2

lemma quasiPairingHamiltonian_def {n L : ℕ} (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) :
    quasiPairingHamiltonian terms v =
      ∑ k : Fin L, (v k : ℂ) • quasiHopOp n (terms k).1 (terms k).2 := by rfl

@[simp]
lemma quasiPairingHamiltonian_apply {n L : ℕ} (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ)
    (i j : Fin n → Bool) :
    quasiPairingHamiltonian terms v i j =
      ∑ k : Fin L, (v k : ℂ) * (if pqCond (terms k).1 (terms k).2 j ∧
        i = j ∘ Equiv.swap (terms k).1 (terms k).2 then 1 else 0) := by
  simp [quasiPairingHamiltonian, Matrix.sum_apply]

/-- Pair creation operators commute on the full $2n$-fermion Fock space:
$a_p^\dagger a_q^\dagger = a_q^\dagger a_p^\dagger$. -/
theorem pairCreate_mul_comm (n : ℕ) (p q : Fin n) :
    pairCreate n p * pairCreate n q = pairCreate n q * pairCreate n p := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · ext I J
    have hcol : ∀ A : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ,
        A I J = (A *ᵥ Pi.single J 1) I := fun A ↦ by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    rw [hcol (pairCreate n p * pairCreate n q), hcol (pairCreate n q * pairCreate n p),
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    apply congrFun
    rw [pairCreate_mulVec_single, pairCreate_mulVec_single]
    have hee : pairModeEven p ≠ pairModeEven q := pairModeEven_injective.ne hpq
    have hoo : pairModeOdd p ≠ pairModeOdd q := pairModeOdd_injective.ne hpq
    by_cases hq : J (pairModeEven q) = false ∧ J (pairModeOdd q) = false
    · simp only [hq, and_self, ↓reduceIte, pairCreate_mulVec_single]
      rw [Function.update_of_ne (β := fun _ ↦ Bool) hee,
        Function.update_of_ne (β := fun _ ↦ Bool) (pairModeEven_ne_pairModeOdd p q),
        Function.update_of_ne (β := fun _ ↦ Bool) (pairModeEven_ne_pairModeOdd q p).symm,
        Function.update_of_ne (β := fun _ ↦ Bool) hoo]
      by_cases hp : J (pairModeEven p) = false ∧ J (pairModeOdd p) = false
      · simp only [hp, and_self, ↓reduceIte, pairCreate_mulVec_single]
        rw [Function.update_of_ne (β := fun _ ↦ Bool) hee.symm,
          Function.update_of_ne (β := fun _ ↦ Bool) (pairModeEven_ne_pairModeOdd q p),
          Function.update_of_ne (β := fun _ ↦ Bool) (pairModeEven_ne_pairModeOdd p q).symm,
          Function.update_of_ne (β := fun _ ↦ Bool) hoo.symm]
        simp only [hq, and_self, ↓reduceIte]
        apply congrArg (fun f ↦ Pi.single f (1 : ℂ))
        ext k
        by_cases h1 : k = pairModeEven p
        · subst h1
          simp [hee, pairModeEven_ne_pairModeOdd]
        · by_cases h2 : k = pairModeOdd p
          · subst h2
            simp [h1, hoo, (pairModeEven_ne_pairModeOdd q p).symm]
          · by_cases h3 : k = pairModeEven q
            · subst h3
              simp [h1, h2]
            · by_cases h4 : k = pairModeOdd q
              · subst h4
                simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
      · simp only [hp, ↓reduceIte, Matrix.mulVec_zero]
    · simp only [hq, ↓reduceIte, Matrix.mulVec_zero]
      by_cases hp : J (pairModeEven p) = false ∧ J (pairModeOdd p) = false
      · simp only [hp, and_self, ↓reduceIte, pairCreate_mulVec_single]
        rw [Function.update_of_ne (β := fun _ ↦ Bool) hee.symm,
          Function.update_of_ne (β := fun _ ↦ Bool) (pairModeEven_ne_pairModeOdd q p),
          Function.update_of_ne (β := fun _ ↦ Bool) (pairModeEven_ne_pairModeOdd p q).symm,
          Function.update_of_ne (β := fun _ ↦ Bool) hoo.symm]
        simp [hq]
      · simp [hp]

/-- Pair annihilation operators commute on the full $2n$-fermion Fock space:
$a_p a_q = a_q a_p$. -/
theorem pairAnnihilate_mul_comm (n : ℕ) (p q : Fin n) :
    pairAnnihilate n p * pairAnnihilate n q = pairAnnihilate n q * pairAnnihilate n p := by
  rw [← Matrix.conjTranspose_inj, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    pairAnnihilate_conjTranspose, pairAnnihilate_conjTranspose, pairCreate_mul_comm]

/-- `pairEmbed` is injective on `Fin n → Bool`. -/
theorem pairEmbed_injective {n : ℕ} : Function.Injective (@pairEmbed n) := by
  intro i j h
  ext p
  have hp := congrFun h (pairModeEven p)
  simpa only [pairEmbed_even] using hp

/-- **Equation (10) (`\label{eq:binaryRepresentationOfFockState}`, `circuit.tex:91-95`)**:
Every seniority-zero $m$-pair state $|j\rangle$ (`pairEmbed j`) equals the product
$a_{f_0}^\dagger a_{f_1}^\dagger \cdots a_{f_{m-1}}^\dagger |\mathrm{vac}\rangle$ over any
duplicate-free list `fs` enumerating its occupied pair indices `{p | j p = true}`. -/
theorem pairCreate_list_prod_mulVec_vac {n : ℕ} :
    ∀ (fs : List (Fin n)) (j : Fin n → Bool),
      fs.Nodup → (∀ p : Fin n, j p = true ↔ p ∈ fs) →
      (fs.map (pairCreate n)).prod *ᵥ Pi.single (fun _ : Fin (2 * n) ↦ false) 1 =
        Pi.single (pairEmbed j) 1
  | [], j, _, hj => by
    rw [List.map_nil, List.prod_nil, Matrix.one_mulVec]
    have hj0 : pairEmbed j = fun _ : Fin (2 * n) ↦ false := by
      ext ⟨k, hk⟩
      dsimp only [pairEmbed]
      cases hval : j ⟨k / 2, by omega⟩
      · rfl
      · exact False.elim (List.not_mem_nil ((hj ⟨k / 2, by omega⟩).mp hval))
    rw [hj0]
  | p :: tl, j, hnd, hj => by
    rw [List.nodup_cons] at hnd
    let j' : Fin n → Bool := Function.update j p false
    have hj' : ∀ q : Fin n, j' q = true ↔ q ∈ tl := fun q ↦ by
      by_cases hqp : q = p
      · subst hqp
        simp [j', hnd.1]
      · simp only [j', Function.update_of_ne (β := fun _ ↦ Bool) hqp, hj q, List.mem_cons,
          hqp, false_or]
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec,
      pairCreate_list_prod_mulVec_vac tl j' hnd.2 hj', pairCreate_mulVec_single]
    have hvac_p : pairEmbed j' (pairModeEven p) = false ∧
        pairEmbed j' (pairModeOdd p) = false := by
      simp [j']
    simp only [hvac_p, and_self, ↓reduceIte]
    have hjp : j p = true := (hj p).mpr List.mem_cons_self
    apply congrArg (fun f ↦ Pi.single f (1 : ℂ))
    ext ⟨k, hk⟩
    let idx : Fin n := ⟨k / 2, by omega⟩
    have hk_split : (⟨k, hk⟩ : Fin (2 * n)) = pairModeEven idx ∨
        (⟨k, hk⟩ : Fin (2 * n)) = pairModeOdd idx := by
      rcases Nat.mod_two_eq_zero_or_one k with hm | hm
      · left; exact Fin.ext (by dsimp [pairModeEven, idx]; omega)
      · right; exact Fin.ext (by dsimp [pairModeOdd, idx]; omega)
    rcases hk_split with hke | hko
    · rw [hke, pairEmbed_even]
      by_cases hidx : idx = p
      · subst hidx; simp [hjp]
      · rw [Function.update_of_ne (β := fun _ ↦ Bool) (pairModeEven_injective.ne hidx),
          Function.update_of_ne (β := fun _ ↦ Bool) (pairModeEven_ne_pairModeOdd idx p),
          pairEmbed_even]
        simp [j', hidx]
    · rw [hko, pairEmbed_odd]
      by_cases hidx : idx = p
      · subst hidx
        rw [Function.update_of_ne (β := fun _ ↦ Bool) (pairModeEven_ne_pairModeOdd idx idx).symm,
          Function.update_self, hjp]
      · rw [Function.update_of_ne (β := fun _ ↦ Bool) (pairModeEven_ne_pairModeOdd p idx).symm,
          Function.update_of_ne (β := fun _ ↦ Bool) (pairModeOdd_injective.ne hidx),
          pairEmbed_odd]
        simp [j', hidx]

/-- Full $2n$-spin-orbital fermionic pairing Hamiltonian
$\mathcal{H}_{\mathrm{pair}}^{\mathrm{ferm}} = \sum_{k=0}^{L-1} v_k a_{p_k}^\dagger a_{q_k}
= \sum_{k=0}^{L-1} v_k c_{2p_k}^\dagger c_{2p_k+1}^\dagger c_{2q_k+1} c_{2q_k}$ on
`Fin (2 * n) → Bool` (`Eqs. (2)–(3)`, `\label{eq:pairingModel_fermions}`, `\label{eq:Ham1}`,
`intro.tex:62-88`). -/
noncomputable def fermionPairingHamiltonian {n L : ℕ}
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) :
    Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ :=
  ∑ k : Fin L, (v k : ℂ) • (pairCreate n (terms k).1 * pairAnnihilate n (terms k).2)

lemma fermionPairingHamiltonian_def {n L : ℕ}
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) :
    fermionPairingHamiltonian terms v =
      ∑ k : Fin L, (v k : ℂ) • (pairCreate n (terms k).1 * pairAnnihilate n (terms k).2) := by
  rfl

/-- Computational-basis matrix element formula for `fermionPairingHamiltonian` on all $2n$-mode
Fock basis states `I, J : Fin (2 * n) → Bool`. -/
theorem fermionPairingHamiltonian_apply {n L : ℕ}
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) (I J : Fin (2 * n) → Bool) :
    fermionPairingHamiltonian terms v I J =
      ∑ k : Fin L, (v k : ℂ) *
        if (J (pairModeEven (terms k).2) = true ∧ J (pairModeOdd (terms k).2) = true) ∧
            ((terms k).1 = (terms k).2 ∨
              (J (pairModeEven (terms k).1) = false ∧ J (pairModeOdd (terms k).1) = false)) ∧
            I = (J ∘ Equiv.swap (pairModeOdd (terms k).1) (pairModeOdd (terms k).2) ∘
              Equiv.swap (pairModeEven (terms k).1) (pairModeEven (terms k).2)) then 1 else 0 := by
  have hcol : fermionPairingHamiltonian terms v I J =
      (fermionPairingHamiltonian terms v *ᵥ Pi.single J 1) I := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hcol, fermionPairingHamiltonian_def, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, pairCreate_mul_pairAnnihilate_mulVec_single,
    twoQubitPairSwap_mulVec_single]
  by_cases hc : (J (pairModeEven (terms k).2) = true ∧ J (pairModeOdd (terms k).2) = true) ∧
      ((terms k).1 = (terms k).2 ∨
        (J (pairModeEven (terms k).1) = false ∧ J (pairModeOdd (terms k).1) = false))
  · rcases hc with ⟨hc1, hc2⟩
    simp [hc1, hc2, Pi.single_apply]
  · have hnot : ¬((J (pairModeEven (terms k).2) = true ∧ J (pairModeOdd (terms k).2) = true) ∧
        ((terms k).1 = (terms k).2 ∨
          (J (pairModeEven (terms k).1) = false ∧ J (pairModeOdd (terms k).1) = false)) ∧
        I = (J ∘ Equiv.swap (pairModeOdd (terms k).1) (pairModeOdd (terms k).2) ∘
          Equiv.swap (pairModeEven (terms k).1) (pairModeEven (terms k).2))) :=
      fun ⟨h1, h2, _⟩ ↦ hc ⟨h1, h2⟩
    simp [hc, hnot]

/-- Exact restriction of `fermionPairingHamiltonian` on seniority-zero basis kets `pairEmbed i,
pairEmbed j` to `quasiPairingHamiltonian` (`intro.tex:82-88`, `circuit.tex:97-135`). -/
theorem fermionPairingHamiltonian_pairEmbed_entry {n L : ℕ}
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) (i j : Fin n → Bool) :
    fermionPairingHamiltonian terms v (pairEmbed i) (pairEmbed j) =
      quasiPairingHamiltonian terms v i j := by
  have hcol : fermionPairingHamiltonian terms v (pairEmbed i) (pairEmbed j) =
      (fermionPairingHamiltonian terms v *ᵥ Pi.single (pairEmbed j) 1) (pairEmbed i) := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hcol, fermionPairingHamiltonian_def, Matrix.sum_mulVec, Finset.sum_apply,
    quasiPairingHamiltonian_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, pairCreate_mul_pairAnnihilate_pairEmbed]
  by_cases hpq : pqCond (terms k).1 (terms k).2 j
  · simp [hpq, Pi.single_apply, pairEmbed_injective.eq_iff]
  · simp [hpq]

end Papers.arxiv_2402_11205

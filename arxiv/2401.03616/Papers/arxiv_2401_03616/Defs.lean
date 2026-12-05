module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunou Lee, Ojas Parekh, "An improved
   Quantum Max Cut approximation via matching", arXiv:2401.03616,
   https://arxiv.org/abs/2401.03616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Sym2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Quantum Max Cut Hamiltonian and Level-`k` Quantum Lasserre SDP

Core definitions for the formalization of Lee and Parekh,
*An improved Quantum Max Cut approximation via Maximum Matching* (`arXiv:2401.03616`).

## Main definitions

* `Papers.arxiv_2401_03616.SinglePauli`, `Papers.arxiv_2401_03616.PauliString`,
  `Papers.arxiv_2401_03616.PauliLe`: single-qubit and weight-bounded `n`-qubit Pauli operators.
* `Papers.arxiv_2401_03616.tensorMat`, `Papers.arxiv_2401_03616.pauliMat`: tensor-product
  `2^|V| × 2^|V|` complex matrices on `V → Bool`.
* `Papers.arxiv_2401_03616.qmcEdgeH`, `Papers.arxiv_2401_03616.qmcHamiltonian`,
  `Papers.arxiv_2401_03616.qmcEnergy`, `Papers.arxiv_2401_03616.qmcMaxEnergy`:
  the Quantum Max Cut antiferromagnetic Heisenberg Hamiltonian and its energy.
* `Papers.arxiv_2401_03616.IsLiteralLasserreFeasible` and
  `Papers.arxiv_2401_03616.IsLasserreFeasible`: the level-`k` Quantum Lasserre SDP
  (`main.tex:90-101`), including the sign-consistency relation for
  `P₁ Q₁ = -P₂ Q₂`.
* `Papers.arxiv_2401_03616.sdpG`, `Papers.arxiv_2401_03616.sdpH`,
  `Papers.arxiv_2401_03616.sdpHPos`, `Papers.arxiv_2401_03616.sdpObj`,
  `Papers.arxiv_2401_03616.gpVec`: SDP solution values (`main.tex:148-159`) and
  Gharibian-Parekh stacked vectors (`main.tex:207`).

## Main results

* `Papers.arxiv_2401_03616.exists_lasserre_of_densityMatrix`: every `n`-qubit density matrix
  induces a feasible level-`k` Lasserre SDP solution matching its QMC energy.
* `Papers.arxiv_2401_03616.exists_optimal_lasserre`: the level-`k` Lasserre SDP attains its
  maximum objective value on every finite weighted graph.
* `Papers.arxiv_2401_03616.qmcMaxEnergy_le_optimal_sdpObj`: the level-2 Lasserre SDP is a
  sound upper bound on `qmcMaxEnergy`.
-/

public section

namespace Papers.arxiv_2401_03616

open scoped BigOperators RealInnerProductSpace MatrixOrder ComplexOrder
open Matrix Finset

/-! ### Single-qubit and `n`-qubit Pauli matrices -/

/-- The four single-qubit Pauli labels `I, X, Y, Z`. -/
inductive SinglePauli : Type
  | I | X | Y | Z
  deriving DecidableEq, Repr

/-- Equivalence between `SinglePauli` and `Fin 4`. -/
def singlePauliEquivFin4 : SinglePauli ≃ Fin 4 where
  toFun
    | .I => 0
    | .X => 1
    | .Y => 2
    | .Z => 3
  invFun
    | ⟨0, _⟩ => .I
    | ⟨1, _⟩ => .X
    | ⟨2, _⟩ => .Y
    | ⟨3, _⟩ => .Z
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeSinglePauli : Fintype SinglePauli :=
  Fintype.ofEquiv (Fin 4) singlePauliEquivFin4.symm

/-- The single-qubit Pauli matrix `Y = [[0, -i], [i, 0]] = i X Z`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  Complex.I • (Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ)

theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = !c then (if b then Complex.I else -Complex.I) else 0 := by
  cases b <;> cases c <;>
    simp [pauliY, Matrix.mul_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.conjTranspose_apply, pauliY_apply]

theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY_apply]

/-- The `2 × 2` complex matrix corresponding to a single-qubit Pauli label. -/
noncomputable def singlePauliMat : SinglePauli → Matrix Bool Bool ℂ
  | .I => 1
  | .X => Cslib.Quantum.pauliX
  | .Y => pauliY
  | .Z => Cslib.Quantum.pauliZ

@[simp] theorem singlePauliMat_I : singlePauliMat .I = 1 := by rfl
@[simp] theorem singlePauliMat_X : singlePauliMat .X = Cslib.Quantum.pauliX := by rfl
@[simp] theorem singlePauliMat_Y : singlePauliMat .Y = pauliY := by rfl
@[simp] theorem singlePauliMat_Z : singlePauliMat .Z = Cslib.Quantum.pauliZ := by rfl

theorem singlePauliMat_isHermitian (a : SinglePauli) : (singlePauliMat a).IsHermitian := by
  cases a
  · exact Matrix.isHermitian_one
  · exact Cslib.Quantum.pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact Cslib.Quantum.pauliZ_isHermitian

theorem singlePauliMat_mul_self (a : SinglePauli) :
    singlePauliMat a * singlePauliMat a = 1 := by
  cases a
  · simp
  · exact Cslib.Quantum.pauliX_mul_self
  · exact pauliY_mul_self
  · exact Cslib.Quantum.pauliZ_mul_self

theorem trace_singlePauliMat (a : SinglePauli) :
    (singlePauliMat a).trace = if a = .I then 2 else 0 := by
  cases a <;>
    simp [Matrix.trace, Matrix.diag_apply, singlePauliMat, pauliY_apply,
      Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

theorem pauliX_mul_pauliY :
    Cslib.Quantum.pauliX * pauliY = Complex.I • Cslib.Quantum.pauliZ := by
  ext b c; cases b <;> cases c <;>
    simp [Matrix.mul_apply, pauliY_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

theorem pauliY_mul_pauliX :
    pauliY * Cslib.Quantum.pauliX = (-Complex.I) • Cslib.Quantum.pauliZ := by
  ext b c; cases b <;> cases c <;>
    simp [Matrix.mul_apply, pauliY_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

theorem pauliY_mul_pauliZ :
    pauliY * Cslib.Quantum.pauliZ = Complex.I • Cslib.Quantum.pauliX := by
  ext b c; cases b <;> cases c <;>
    simp [Matrix.mul_apply, pauliY_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

theorem pauliZ_mul_pauliY :
    Cslib.Quantum.pauliZ * pauliY = (-Complex.I) • Cslib.Quantum.pauliX := by
  ext b c; cases b <;> cases c <;>
    simp [Matrix.mul_apply, pauliY_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

theorem pauliZ_mul_pauliX_eq :
    Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX = Complex.I • pauliY := by
  ext b c; cases b <;> cases c <;>
    simp [Matrix.mul_apply, pauliY_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

theorem pauliX_mul_pauliZ_eq :
    Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ = (-Complex.I) • pauliY := by
  ext b c; cases b <;> cases c <;>
    simp [Matrix.mul_apply, pauliY_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

/-! ### Tensor-product matrices on `V → Bool` -/

section TensorMat

variable {V : Type*} [Fintype V]

/-- Tensor product of single-qubit matrices indexed by `V` acting on `V → Bool`. -/
def tensorMat (A : V → Matrix Bool Bool ℂ) : Matrix (V → Bool) (V → Bool) ℂ :=
  fun a b ↦ ∏ v : V, A v (a v) (b v)

theorem tensorMat_apply (A : V → Matrix Bool Bool ℂ) (a b : V → Bool) :
    tensorMat A a b = ∏ v : V, A v (a v) (b v) := by
  rfl

theorem tensorMat_one :
    tensorMat (fun _ : V ↦ (1 : Matrix Bool Bool ℂ)) = 1 := by
  classical
  ext a b
  by_cases h : a = b
  · subst h
    simp [tensorMat]
  · rw [Matrix.one_apply_ne h, tensorMat]
    have hex : ∃ v : V, a v ≠ b v := Function.ne_iff.mp h
    obtain ⟨v, hv⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ v) (Matrix.one_apply_ne hv)

theorem tensorMat_mul [DecidableEq V] (A B : V → Matrix Bool Bool ℂ) :
    tensorMat A * tensorMat B = tensorMat (fun v ↦ A v * B v) := by
  ext a c
  simp only [Matrix.mul_apply, tensorMat]
  calc
    ∑ b : V → Bool, (∏ v : V, A v (a v) (b v)) * ∏ v : V, B v (b v) (c v)
      = ∑ b : V → Bool, ∏ v : V, (A v (a v) (b v) * B v (b v) (c v)) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.prod_mul_distrib]
    _ = ∏ v : V, ∑ x : Bool, A v (a v) x * B v x (c v) := by
        symm
        exact Fintype.prod_sum (fun v x ↦ A v (a v) x * B v x (c v))

theorem tensorMat_conjTranspose (A : V → Matrix Bool Bool ℂ) :
    (tensorMat A)ᴴ = tensorMat (fun v ↦ (A v)ᴴ) := by
  ext a b
  simp [tensorMat, Matrix.conjTranspose_apply]

theorem tensorMat_isHermitian {A : V → Matrix Bool Bool ℂ}
    (hA : ∀ v, (A v).IsHermitian) : (tensorMat A).IsHermitian := by
  rw [Matrix.IsHermitian, tensorMat_conjTranspose]
  congr 1
  ext v i j
  exact congrFun (congrFun (hA v).eq i) j

theorem trace_tensorMat [DecidableEq V] (A : V → Matrix Bool Bool ℂ) :
    (tensorMat A).trace = ∏ v : V, (A v).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  symm
  exact Fintype.prod_sum (fun v x ↦ A v x x)

theorem posSemidef_tensorMat {A : V → Matrix Bool Bool ℂ}
    (hA : ∀ v, (A v).PosSemidef) : (tensorMat A).PosSemidef := by
  classical
  let B : V → Matrix Bool Bool ℂ := fun v ↦ CFC.sqrt (A v)
  have hB : ∀ v, (B v)ᴴ * B v = A v := fun v ↦ by
    have hHerm : (B v).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A v))).isHermitian
    rw [hHerm.eq]
    exact CFC.sqrt_mul_sqrt_self (A v) (Matrix.nonneg_iff_posSemidef.mpr (hA v))
  have hEq : tensorMat A = (tensorMat B)ᴴ * tensorMat B := by
    rw [tensorMat_conjTranspose, tensorMat_mul]
    congr 1
    funext v
    exact (hB v).symm
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self (tensorMat B)

theorem isDensityMatrix_tensorMat [DecidableEq V] {A : V → Matrix Bool Bool ℂ}
    (hA : ∀ v, Cslib.Quantum.IsDensityMatrix (A v)) :
    Cslib.Quantum.IsDensityMatrix (tensorMat A) :=
  ⟨posSemidef_tensorMat (fun v ↦ (hA v).posSemidef),
   by rw [trace_tensorMat]; exact Finset.prod_eq_one fun v _ ↦ (hA v).trace_eq_one⟩

end TensorMat

/-- The maximally mixed `n`-qubit state `(1 / 2^|V|) I`, a canonical density matrix. -/
noncomputable def maxMixedState (V : Type*) [Fintype V] : Matrix (V → Bool) (V → Bool) ℂ :=
  tensorMat (fun _ : V ↦ ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)))

theorem isDensityMatrix_maxMixedState (V : Type*) [Fintype V] [DecidableEq V] :
    Cslib.Quantum.IsDensityMatrix (maxMixedState V) := by
  refine isDensityMatrix_tensorMat fun _ ↦ ?_
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h1 : (1 : Matrix Bool Bool ℂ).PosSemidef := Matrix.PosSemidef.one
    have heq : ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) =
        (1 / 2 : ℝ) • (1 : Matrix Bool Bool ℂ) := by
      ext a b
      simp [Complex.real_smul]
    rw [heq]
    exact h1.smul hpos
  · simp [Matrix.trace, Matrix.diag_apply]

/-! ### `n`-qubit Pauli strings and weight-bounded sets `𝒫_k(V)` -/

/-- An `n`-qubit unsigned Pauli string assigning a single-qubit Pauli to each vertex. -/
abbrev PauliString (V : Type*) := V → SinglePauli

/-- The weight (number of non-identity tensor factors) of a Pauli string. -/
def pauliWeight {V : Type*} [Fintype V] (P : PauliString V) : ℕ :=
  (Finset.univ.filter fun v ↦ P v ≠ .I).card

theorem pauliWeight_eq {V : Type*} [Fintype V] (P : PauliString V) :
    pauliWeight P = (Finset.univ.filter fun v ↦ P v ≠ .I).card := by rfl

/-- The finite type `𝒫_k(V)` of Pauli strings with weight at most `k`. -/
abbrev PauliLe (V : Type*) [Fintype V] (k : ℕ) :=
  { P : PauliString V // pauliWeight P ≤ k }

/-- The all-identity Pauli string in `𝒫_k(V)`. -/
def pauliId (V : Type*) [Fintype V] (k : ℕ) : PauliLe V k :=
  ⟨fun _ ↦ .I, by simp [pauliWeight]⟩

@[simp] theorem pauliId_apply (V : Type*) [Fintype V] (k : ℕ) (v : V) :
    (pauliId V k).1 v = .I := by rfl

section PauliAlgebra

variable {V : Type*} [Fintype V]

/-- The `2^|V| × 2^|V|` complex matrix of a Pauli string `P`. -/
noncomputable def pauliMat (P : PauliString V) : Matrix (V → Bool) (V → Bool) ℂ :=
  tensorMat (fun v ↦ singlePauliMat (P v))

theorem pauliMat_eq_tensorMat (P : PauliString V) :
    pauliMat P = tensorMat (fun v ↦ singlePauliMat (P v)) := by rfl

theorem pauliMat_isHermitian (P : PauliString V) : (pauliMat P).IsHermitian :=
  tensorMat_isHermitian (fun v ↦ singlePauliMat_isHermitian (P v))

theorem pauliMat_mul_self [DecidableEq V] (P : PauliString V) :
    pauliMat P * pauliMat P = 1 := by
  rw [pauliMat, tensorMat_mul]
  have h : (fun v ↦ singlePauliMat (P v) * singlePauliMat (P v)) = fun _ ↦ 1 := by
    funext v; exact singlePauliMat_mul_self (P v)
  rw [h, tensorMat_one]

theorem pauliMat_id (k : ℕ) : pauliMat (pauliId V k).1 = 1 :=
  tensorMat_one

/-- Single-qubit Pauli `a` acting on qubit `i` (identity elsewhere), in `𝒫_k(V)` for `1 ≤ k`. -/
def pauliSingle [DecidableEq V] (a : SinglePauli) (i : V) {k : ℕ} (hk : 1 ≤ k) :
    PauliLe V k :=
  ⟨fun v ↦ if v = i then a else .I, by
    refine le_trans ?_ hk
    have hsub : (Finset.univ.filter fun v : V ↦ (if v = i then a else .I) ≠ .I) ⊆ {i} := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hv
      simp only [Finset.mem_singleton]
      by_contra hne
      simp [hne] at hv
    exact le_trans (Finset.card_le_card hsub) (by simp)⟩

theorem pauliSingle_apply [DecidableEq V] (a : SinglePauli) (i : V) {k : ℕ} (hk : 1 ≤ k) (v : V) :
    (pauliSingle a i hk).1 v = if v = i then a else .I := by rfl

/-- Two-qubit Pauli `a_i a_j` (equals `I` when `i = j`), in `𝒫_k(V)` for `2 ≤ k`. -/
def pauliPair [DecidableEq V] (a : SinglePauli) (i j : V) {k : ℕ} (hk : 2 ≤ k) :
    PauliLe V k :=
  ⟨fun v ↦ if i = j then .I else if v = i ∨ v = j then a else .I, by
    by_cases hij : i = j
    · simp [pauliWeight, hij]
    · refine le_trans ?_ hk
      have hsub :
          (Finset.univ.filter fun v : V ↦
            (if i = j then .I else if v = i ∨ v = j then a else .I) ≠ .I) ⊆ {i, j} := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hij, ↓reduceIte, ne_eq] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hne
        simp [hne] at hv
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)⟩

theorem pauliPair_apply [DecidableEq V] (a : SinglePauli) (i j : V) {k : ℕ} (hk : 2 ≤ k) (v : V) :
    (pauliPair a i j hk).1 v = if i = j then .I else if v = i ∨ v = j then a else .I := by rfl

theorem pauliPair_comm [DecidableEq V] (a : SinglePauli) (i j : V) {k : ℕ} (hk : 2 ≤ k) :
    pauliPair a i j hk = pauliPair a j i hk := by
  ext v
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [pauliPair, hij, hji, ↓reduceIte, or_comm]

theorem pauliPair_self [DecidableEq V] (a : SinglePauli) (i : V) {k : ℕ} (hk : 2 ≤ k) :
    pauliPair a i i hk = pauliId V k := by
  ext v
  simp [pauliPair, pauliId]

theorem pauliMat_single_mul_single [DecidableEq V] (a : SinglePauli) (i j : V)
    {k : ℕ} (hk : 2 ≤ k) :
    pauliMat (pauliSingle a i (le_trans (by decide) hk)).1 *
      pauliMat (pauliSingle a j (le_trans (by decide) hk)).1 =
      pauliMat (pauliPair a i j hk).1 := by
  rw [pauliMat, pauliMat, pauliMat, tensorMat_mul]
  congr 1
  ext v
  by_cases hij : i = j
  · subst hij
    by_cases hv : v = i
    · simp [pauliSingle, pauliPair, hv, singlePauliMat_mul_self]
    · simp [pauliSingle, pauliPair, hv]
  · by_cases hvi : v = i
    · subst hvi
      simp [pauliSingle, pauliPair, hij]
    · by_cases hvj : v = j
      · subst hvj
        simp [pauliSingle, pauliPair, hij, Ne.symm hij]
      · simp [pauliSingle, pauliPair, hij, hvi, hvj]

theorem pauliMat_pair_mul_pair_same [DecidableEq V] (a : SinglePauli) (i j l : V)
    {k : ℕ} (hk : 2 ≤ k) :
    pauliMat (pauliPair a i j hk).1 * pauliMat (pauliPair a j l hk).1 =
      pauliMat (pauliPair a i l hk).1 := by
  rw [← pauliMat_single_mul_single a i j hk, ← pauliMat_single_mul_single a j l hk,
    ← pauliMat_single_mul_single a i l hk, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (pauliMat (pauliSingle a j _).1), pauliMat_mul_self, Matrix.one_mul]

private theorem pauliMat_pair_mul_pair_of_I [DecidableEq V] {a b c : SinglePauli}
    (hmul : singlePauliMat a * singlePauliMat b = Complex.I • singlePauliMat c)
    {i j : V} (hij : i ≠ j) {k : ℕ} (hk : 2 ≤ k) :
    pauliMat (pauliPair a i j hk).1 * pauliMat (pauliPair b i j hk).1 =
      -pauliMat (pauliPair c i j hk).1 := by
  rw [pauliMat, pauliMat, pauliMat, tensorMat_mul]
  ext x y
  simp only [Matrix.neg_apply, tensorMat_apply]
  have hsplit : ∀ f : V → ℂ,
      ∏ v : V, f v = f i * f j * ∏ v ∈ (Finset.univ.erase i).erase j, f v := fun f ↦ by
    have hi : i ∈ Finset.univ := Finset.mem_univ i
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hj, mul_assoc]
  rw [hsplit, hsplit]
  have hrest :
      ∏ v ∈ (Finset.univ.erase i).erase j,
        (singlePauliMat ((pauliPair a i j hk).1 v) *
          singlePauliMat ((pauliPair b i j hk).1 v)) (x v) (y v) =
      ∏ v ∈ (Finset.univ.erase i).erase j,
        singlePauliMat ((pauliPair c i j hk).1 v) (x v) (y v) := by
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hvj : v ≠ j := (Finset.mem_erase.mp hv).1
    have hvi : v ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    simp [pauliPair, hij, hvi, hvj]
  rw [hrest]
  have hi_eq :
      (singlePauliMat ((pauliPair a i j hk).1 i) *
        singlePauliMat ((pauliPair b i j hk).1 i)) (x i) (y i) =
      Complex.I * singlePauliMat ((pauliPair c i j hk).1 i) (x i) (y i) := by
    simp [pauliPair, hij, hmul]
  have hj_eq :
      (singlePauliMat ((pauliPair a i j hk).1 j) *
        singlePauliMat ((pauliPair b i j hk).1 j)) (x j) (y j) =
      Complex.I * singlePauliMat ((pauliPair c i j hk).1 j) (x j) (y j) := by
    simp [pauliPair, hij, hmul]
  rw [hi_eq, hj_eq]
  ring_nf
  simp

/-- `(X_i X_j)(Y_i Y_j) = - Z_i Z_j` for distinct vertices `i ≠ j`. -/
theorem pauliMat_pair_X_mul_Y [DecidableEq V] {i j : V} (hij : i ≠ j) {k : ℕ} (hk : 2 ≤ k) :
    pauliMat (pauliPair .X i j hk).1 * pauliMat (pauliPair .Y i j hk).1 =
      -pauliMat (pauliPair .Z i j hk).1 :=
  pauliMat_pair_mul_pair_of_I (by simp [pauliX_mul_pauliY]) hij hk

/-- `(Y_i Y_j)(Z_i Z_j) = - X_i X_j` for distinct vertices `i ≠ j`. -/
theorem pauliMat_pair_Y_mul_Z [DecidableEq V] {i j : V} (hij : i ≠ j) {k : ℕ} (hk : 2 ≤ k) :
    pauliMat (pauliPair .Y i j hk).1 * pauliMat (pauliPair .Z i j hk).1 =
      -pauliMat (pauliPair .X i j hk).1 :=
  pauliMat_pair_mul_pair_of_I (by simp [pauliY_mul_pauliZ]) hij hk

/-- `(Z_i Z_j)(X_i X_j) = - Y_i Y_j` for distinct vertices `i ≠ j`. -/
theorem pauliMat_pair_Z_mul_X [DecidableEq V] {i j : V} (hij : i ≠ j) {k : ℕ} (hk : 2 ≤ k) :
    pauliMat (pauliPair .Z i j hk).1 * pauliMat (pauliPair .X i j hk).1 =
      -pauliMat (pauliPair .Y i j hk).1 :=
  pauliMat_pair_mul_pair_of_I (by simp [pauliZ_mul_pauliX_eq]) hij hk

theorem pauliMat_pair_anticomm_distinct [DecidableEq V] {a b : SinglePauli}
    (ha : a ≠ .I) (hb : b ≠ .I) (hab : a ≠ b)
    {i j l : V} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) {k : ℕ} (hk : 2 ≤ k) :
    pauliMat (pauliPair a i j hk).1 * pauliMat (pauliPair b i l hk).1 +
      pauliMat (pauliPair b i l hk).1 * pauliMat (pauliPair a i j hk).1 = 0 := by
  have hsingle_anticomm : singlePauliMat a * singlePauliMat b =
      -(singlePauliMat b * singlePauliMat a) := by
    cases a <;> cases b <;> try contradiction
    · rw [singlePauliMat_X, singlePauliMat_Y, pauliX_mul_pauliY, pauliY_mul_pauliX]; simp
    · rw [singlePauliMat_X, singlePauliMat_Z, Cslib.Quantum.pauliZ_mul_pauliX]; simp
    · rw [singlePauliMat_Y, singlePauliMat_X, pauliX_mul_pauliY, pauliY_mul_pauliX]; simp
    · rw [singlePauliMat_Y, singlePauliMat_Z, pauliY_mul_pauliZ, pauliZ_mul_pauliY]; simp
    · rw [singlePauliMat_Z, singlePauliMat_X, Cslib.Quantum.pauliZ_mul_pauliX]
    · rw [singlePauliMat_Z, singlePauliMat_Y, pauliY_mul_pauliZ, pauliZ_mul_pauliY]; simp
  rw [pauliMat, pauliMat, tensorMat_mul, tensorMat_mul]
  ext x y
  simp only [Matrix.add_apply, Matrix.zero_apply, tensorMat_apply]
  have hi : i ∈ (Finset.univ : Finset V) := Finset.mem_univ i
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
  have hrest :
      ∏ v ∈ Finset.univ.erase i,
        (singlePauliMat ((pauliPair a i j hk).1 v) *
          singlePauliMat ((pauliPair b i l hk).1 v)) (x v) (y v) =
      ∏ v ∈ Finset.univ.erase i,
        (singlePauliMat ((pauliPair b i l hk).1 v) *
          singlePauliMat ((pauliPair a i j hk).1 v)) (x v) (y v) := by
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hvi : v ≠ i := (Finset.mem_erase.mp hv).1
    by_cases hvj : v = j
    · subst hvj
      simp [pauliPair, hij, hil, hvi, hjl]
    · by_cases hvl : v = l
      · subst hvl
        simp [pauliPair, hij, hil, hvi, Ne.symm hjl]
      · simp [pauliPair, hij, hil, hvi, hvj, hvl]
  rw [hrest]
  have hfirst :
      (singlePauliMat ((pauliPair a i j hk).1 i) *
        singlePauliMat ((pauliPair b i l hk).1 i)) (x i) (y i) =
      -((singlePauliMat ((pauliPair b i l hk).1 i) *
        singlePauliMat ((pauliPair a i j hk).1 i)) (x i) (y i)) := by
    simp [pauliPair, hij, hil, hsingle_anticomm]
  rw [hfirst]
  ring

end PauliAlgebra

/-! ### Quantum Max Cut Hamiltonian -/

section QMC

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The local Quantum Max Cut Hamiltonian `H_{ij} = (I - X_i X_j - Y_i Y_j - Z_i Z_j) / 4`. -/
noncomputable def qmcEdgeH (i j : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  (1 / 4 : ℂ) • (1 - pauliMat (pauliPair .X i j (k := 2) (by decide)).1 -
    pauliMat (pauliPair .Y i j (k := 2) (by decide)).1 -
    pauliMat (pauliPair .Z i j (k := 2) (by decide)).1)

theorem qmcEdgeH_eq (i j : V) :
    qmcEdgeH i j =
      (1 / 4 : ℂ) • (1 - pauliMat (pauliPair .X i j (k := 2) (by decide)).1 -
        pauliMat (pauliPair .Y i j (k := 2) (by decide)).1 -
        pauliMat (pauliPair .Z i j (k := 2) (by decide)).1) := by rfl

theorem qmcEdgeH_symm (i j : V) : qmcEdgeH i j = qmcEdgeH j i := by
  simp only [qmcEdgeH, pauliPair_comm]

/-- The local Quantum Max Cut Hamiltonian indexed by an unordered pair `e : Sym2 V`. -/
noncomputable def qmcSym2H : Sym2 V → Matrix (V → Bool) (V → Bool) ℂ :=
  Sym2.lift ⟨qmcEdgeH, qmcEdgeH_symm⟩

@[simp] theorem qmcSym2H_mk (i j : V) : qmcSym2H s(i, j) = qmcEdgeH i j := by
  simp [qmcSym2H]

theorem qmcEdgeH_isHermitian (i j : V) : (qmcEdgeH i j).IsHermitian := by
  unfold qmcEdgeH
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def]
  simp only [map_div₀, map_one, map_ofNat]
  congr 1
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    (pauliMat_isHermitian _).eq]

theorem qmcSym2H_isHermitian (e : Sym2 V) : (qmcSym2H e).IsHermitian := by
  induction e using Sym2.ind with
  | _ i j => exact qmcEdgeH_isHermitian i j

/-- The total Quantum Max Cut Hamiltonian `H = ∑_{e ∈ E} w_e H_e`. -/
noncomputable def qmcHamiltonian (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : Matrix (V → Bool) (V → Bool) ℂ :=
  ∑ e ∈ G.edgeFinset, (w e : ℂ) • qmcSym2H e

theorem qmcHamiltonian_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : (qmcHamiltonian G w).IsHermitian := by
  unfold qmcHamiltonian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (qmcSym2H_isHermitian e).eq]

/-- The expected QMC energy `Re Tr(ρ H)` of a density matrix `ρ`. -/
noncomputable def qmcEnergy (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (ρ : Matrix (V → Bool) (V → Bool) ℂ) : ℝ :=
  (ρ * qmcHamiltonian G w).trace.re

theorem qmcEnergy_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    qmcEnergy G w ρ = ∑ e ∈ G.edgeFinset, w e * (ρ * qmcSym2H e).trace.re := by
  simp only [qmcEnergy, qmcHamiltonian, Matrix.mul_sum, Matrix.trace_sum,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The maximum Quantum Max Cut energy `λ_max(H) = sup_{ρ density matrix} Tr(ρ H)`. -/
noncomputable def qmcMaxEnergy (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ ρ, Cslib.Quantum.IsDensityMatrix ρ ∧ qmcEnergy G w ρ = r }

theorem qmcMaxEnergy_eq (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    qmcMaxEnergy G w =
      sSup { r : ℝ | ∃ ρ, Cslib.Quantum.IsDensityMatrix ρ ∧ qmcEnergy G w ρ = r } := by rfl

/-- Every Pauli expectation on a density matrix satisfies `|Re Tr(ρ P)| ≤ 1`. -/
theorem abs_re_trace_mul_pauliMat_le_one {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (P : PauliString V) :
    |(ρ * pauliMat P).trace.re| ≤ 1 := by
  have hPSD_plus : (1 + pauliMat P).PosSemidef := by
    have h2 : 1 + pauliMat P =
        (1 / 2 : ℝ) • ((1 + pauliMat P)ᴴ * (1 + pauliMat P)) := by
      have hH : (pauliMat P).IsHermitian := pauliMat_isHermitian P
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hH.eq,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, pauliMat_mul_self]
      ext a b
      simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul]
      push_cast
      ring
    rw [h2]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hPSD_minus : (1 - pauliMat P).PosSemidef := by
    have h2 : 1 - pauliMat P =
        (1 / 2 : ℝ) • ((1 - pauliMat P)ᴴ * (1 - pauliMat P)) := by
      have hH : (pauliMat P).IsHermitian := pauliMat_isHermitian P
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, pauliMat_mul_self]
      ext a b
      simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul]
      push_cast
      ring
    rw [h2]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have htrace_nonneg : ∀ A : Matrix (V → Bool) (V → Bool) ℂ, A.PosSemidef →
      0 ≤ (ρ * A).trace.re := fun A hA ↦ by
    have hsq := Matrix.PosSemidef.trace_sqrt_mul_mul_sqrt hρ.posSemidef A
    have hS : (CFC.sqrt ρ * A * CFC.sqrt ρ).PosSemidef := by
      have hHerm : (CFC.sqrt ρ).IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
      simpa [hHerm.eq] using hA.mul_mul_conjTranspose_same (CFC.sqrt ρ)
    have htr : 0 ≤ (CFC.sqrt ρ * A * CFC.sqrt ρ).trace.re := by
      rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_nonneg fun x _ ↦ by simpa using hS.diag_nonneg.1
    rw [hsq, Matrix.trace_mul_comm] at htr
    exact htr
  have h1 := htrace_nonneg (1 + pauliMat P) hPSD_plus
  have h2 := htrace_nonneg (1 - pauliMat P) hPSD_minus
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, hρ.trace_eq_one,
    Complex.add_re, Complex.one_re] at h1
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hρ.trace_eq_one,
    Complex.sub_re, Complex.one_re] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem bddAbove_qmcEnergy_set (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) :
    BddAbove { r : ℝ | ∃ ρ, Cslib.Quantum.IsDensityMatrix ρ ∧ qmcEnergy G w ρ = r } := by
  refine ⟨∑ e ∈ G.edgeFinset, |w e|, ?_⟩
  rintro r ⟨ρ, hρ, rfl⟩
  rw [qmcEnergy_eq_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hedge : |(ρ * qmcSym2H e).trace.re| ≤ 1 := by
    induction e using Sym2.ind with
    | _ i j =>
      simp only [qmcSym2H_mk, qmcEdgeH, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hρ.trace_eq_one]
      have hX := abs_re_trace_mul_pauliMat_le_one hρ (pauliPair .X i j (k := 2) (by decide)).1
      have hY := abs_re_trace_mul_pauliMat_le_one hρ (pauliPair .Y i j (k := 2) (by decide)).1
      have hZ := abs_re_trace_mul_pauliMat_le_one hρ (pauliPair .Z i j (k := 2) (by decide)).1
      have hre :
          ((1 / 4 : ℂ) * (1 -
            (ρ * pauliMat (pauliPair .X i j (k := 2) (by decide)).1).trace -
            (ρ * pauliMat (pauliPair .Y i j (k := 2) (by decide)).1).trace -
            (ρ * pauliMat (pauliPair .Z i j (k := 2) (by decide)).1).trace)).re =
          (1 - (ρ * pauliMat (pauliPair .X i j (k := 2) (by decide)).1).trace.re -
            (ρ * pauliMat (pauliPair .Y i j (k := 2) (by decide)).1).trace.re -
            (ρ * pauliMat (pauliPair .Z i j (k := 2) (by decide)).1).trace.re) / 4 := by
        simp [Complex.mul_re]; ring
      rw [hre]
      rw [abs_le] at hX hY hZ ⊢
      constructor <;> linarith
  calc
    w e * (ρ * qmcSym2H e).trace.re ≤ |w e * (ρ * qmcSym2H e).trace.re| := le_abs_self _
    _ = |w e| * |(ρ * qmcSym2H e).trace.re| := abs_mul _ _
    _ ≤ |w e| * 1 := mul_le_mul_of_nonneg_left hedge (abs_nonneg _)
    _ = |w e| := mul_one _

theorem qmcEnergy_le_qmcMaxEnergy (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    qmcEnergy G w ρ ≤ qmcMaxEnergy G w :=
  le_csSup (bddAbove_qmcEnergy_set G w) ⟨ρ, hρ, rfl⟩

end QMC

/-! ### Level-`k` Quantum Lasserre SDP (`main.tex:90-101`) -/

/-- Vector assignment `v : 𝒫_k(V) → ℝ^{|𝒫_k(V)|}` for the level-`k` Quantum Lasserre SDP. -/
abbrev LasserreVec (V : Type*) [Fintype V] (k : ℕ) :=
  PauliLe V k → EuclideanSpace ℝ (PauliLe V k)

section LasserreSDP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The literal four constraints written in Definition (Level-`k` Quantum Lasserre SDP),
`main.tex:96-99`. Without the negative-product sign-consistency constraint
`P₁ Q₁ = -P₂ Q₂ → v(P₁) · v(Q₁) = -v(P₂) · v(Q₂)`, this relaxation does not enforce
triangle monogamy (see `literalLasserre_triangle_monogamy_counterexample`). -/
structure IsLiteralLasserreFeasible (k : ℕ) (v : LasserreVec V k) : Prop where
  /-- Every vector has unit Euclidean norm (`v(P) · v(P) = 1`). -/
  norm_sq_eq_one : ∀ P : PauliLe V k, ⟪v P, v P⟫ = 1
  /-- Equal Pauli products yield equal inner products. -/
  mul_eq : ∀ P₁ P₂ Q₁ Q₂ : PauliLe V k,
    pauliMat P₁.1 * pauliMat Q₁.1 = pauliMat P₂.1 * pauliMat Q₂.1 →
      ⟪v P₁, v Q₁⟫ = ⟪v P₂, v Q₂⟫
  /-- Anticommuting Pauli operators yield orthogonal vectors. -/
  anticomm : ∀ P Q : PauliLe V k,
    pauliMat P.1 * pauliMat Q.1 + pauliMat Q.1 * pauliMat P.1 = 0 →
      ⟪v P, v Q⟫ = 0

/-- Feasible solution to the level-`k` Quantum Lasserre SDP (`main.tex:90-101`),
including the standard Quantum Lasserre sign-consistency constraint for negated products
`P₁ Q₁ = -P₂ Q₂` (e.g. `(X_i X_j)(Y_i Y_j) = -I (Z_i Z_j)`). -/
structure IsLasserreFeasible (k : ℕ) (v : LasserreVec V k) : Prop
    extends IsLiteralLasserreFeasible k v where
  /-- Negated Pauli products yield negated inner products. -/
  mul_neg_eq : ∀ P₁ P₂ Q₁ Q₂ : PauliLe V k,
    pauliMat P₁.1 * pauliMat Q₁.1 = -(pauliMat P₂.1 * pauliMat Q₂.1) →
      ⟪v P₁, v Q₁⟫ = -⟪v P₂, v Q₂⟫

/-! #### SDP solution values (`main.tex:148-159`) -/

/-- Edge value `g_{ij} = (1/4) v(I) · (v(I) - v(X_i X_j) - v(Y_i Y_j) - v(Z_i Z_j))`. -/
noncomputable def sdpG (v : LasserreVec V 2) (i j : V) : ℝ :=
  (1 / 4 : ℝ) * (⟪v (pauliId V 2), v (pauliId V 2)⟫ -
    ⟪v (pauliId V 2), v (pauliPair .X i j (k := 2) (by decide))⟫ -
    ⟪v (pauliId V 2), v (pauliPair .Y i j (k := 2) (by decide))⟫ -
    ⟪v (pauliId V 2), v (pauliPair .Z i j (k := 2) (by decide))⟫)

theorem sdpG_eq (v : LasserreVec V 2) (i j : V) :
    sdpG v i j = (1 / 4 : ℝ) * (⟪v (pauliId V 2), v (pauliId V 2)⟫ -
      ⟪v (pauliId V 2), v (pauliPair .X i j (k := 2) (by decide))⟫ -
      ⟪v (pauliId V 2), v (pauliPair .Y i j (k := 2) (by decide))⟫ -
      ⟪v (pauliId V 2), v (pauliPair .Z i j (k := 2) (by decide))⟫) := by rfl

/-- Shifted edge value `h_{ij} = g_{ij} - 1/2`. -/
noncomputable def sdpH (v : LasserreVec V 2) (i j : V) : ℝ :=
  sdpG v i j - 1 / 2

theorem sdpH_eq (v : LasserreVec V 2) (i j : V) :
    sdpH v i j = sdpG v i j - 1 / 2 := by rfl

/-- Positive part `h⁺_{ij} = max(h_{ij}, 0)`. -/
noncomputable def sdpHPos (v : LasserreVec V 2) (i j : V) : ℝ :=
  max (sdpH v i j) 0

theorem sdpHPos_eq (v : LasserreVec V 2) (i j : V) :
    sdpHPos v i j = max (sdpH v i j) 0 := by rfl

theorem sdpHPos_nonneg (v : LasserreVec V 2) (i j : V) : 0 ≤ sdpHPos v i j :=
  le_max_right _ _

theorem sdpHPos_eq_self_of_nonneg {v : LasserreVec V 2} {i j : V} (h : 0 ≤ sdpH v i j) :
    sdpHPos v i j = sdpH v i j :=
  max_eq_left h

theorem sdpHPos_eq_zero_of_nonpos {v : LasserreVec V 2} {i j : V} (h : sdpH v i j ≤ 0) :
    sdpHPos v i j = 0 :=
  max_eq_right h

theorem sdpG_symm (v : LasserreVec V 2) (i j : V) :
    sdpG v i j = sdpG v j i := by
  simp only [sdpG, pauliPair_comm]

theorem sdpH_symm (v : LasserreVec V 2) (i j : V) :
    sdpH v i j = sdpH v j i := by
  simp only [sdpH, sdpG_symm]

theorem sdpHPos_symm (v : LasserreVec V 2) (i j : V) :
    sdpHPos v i j = sdpHPos v j i := by
  simp only [sdpHPos, sdpH_symm]

/-- Edge value `g_e` on an unordered pair `e : Sym2 V`. -/
noncomputable def sdpGEdge (v : LasserreVec V 2) : Sym2 V → ℝ :=
  Sym2.lift ⟨sdpG v, sdpG_symm v⟩

/-- Shifted edge value `h_e` on an unordered pair `e : Sym2 V`. -/
noncomputable def sdpHEdge (v : LasserreVec V 2) : Sym2 V → ℝ :=
  Sym2.lift ⟨sdpH v, sdpH_symm v⟩

/-- Positive part `h⁺_e` on an unordered pair `e : Sym2 V`. -/
noncomputable def sdpHPosEdge (v : LasserreVec V 2) : Sym2 V → ℝ :=
  Sym2.lift ⟨sdpHPos v, sdpHPos_symm v⟩

@[simp] theorem sdpGEdge_mk (v : LasserreVec V 2) (i j : V) :
    sdpGEdge v s(i, j) = sdpG v i j := by
  simp [sdpGEdge]

@[simp] theorem sdpHEdge_mk (v : LasserreVec V 2) (i j : V) :
    sdpHEdge v s(i, j) = sdpH v i j := by
  simp [sdpHEdge]

@[simp] theorem sdpHPosEdge_mk (v : LasserreVec V 2) (i j : V) :
    sdpHPosEdge v s(i, j) = sdpHPos v i j := by
  simp [sdpHPosEdge]

/-- The level-2 Lasserre SDP objective value `ν = ∑_{e ∈ E} w_e g_e` (`main.tex:158`). -/
noncomputable def sdpObj (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (v : LasserreVec V 2) : ℝ :=
  ∑ e ∈ G.edgeFinset, w e * sdpGEdge v e

theorem sdpObj_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (v : LasserreVec V 2) :
    sdpObj G w v = ∑ e ∈ G.edgeFinset, w e * sdpGEdge v e := by rfl

/-- The Gharibian-Parekh stacked vector `v_i = (v(X_i) ‖ v(Y_i) ‖ v(Z_i)) / √3`
in `ℝ^{3 |𝒫_2(V)|}` (`main.tex:207`). -/
noncomputable def gpVec (v : LasserreVec V 2) (i : V) :
    EuclideanSpace ℝ (Fin 3 × PauliLe V 2) :=
  WithLp.toLp 2 fun p : Fin 3 × PauliLe V 2 ↦
    match p.1 with
    | ⟨0, _⟩ => (v (pauliSingle .X i (k := 2) (by decide))).ofLp p.2 / Real.sqrt 3
    | ⟨1, _⟩ => (v (pauliSingle .Y i (k := 2) (by decide))).ofLp p.2 / Real.sqrt 3
    | ⟨2, _⟩ => (v (pauliSingle .Z i (k := 2) (by decide))).ofLp p.2 / Real.sqrt 3

theorem inner_gpVec (v : LasserreVec V 2) (i j : V) :
    ⟪gpVec v i, gpVec v j⟫ =
      (⟪v (pauliSingle .X i (k := 2) (by decide)), v (pauliSingle .X j (k := 2) (by decide))⟫ +
       ⟪v (pauliSingle .Y i (k := 2) (by decide)), v (pauliSingle .Y j (k := 2) (by decide))⟫ +
       ⟪v (pauliSingle .Z i (k := 2) (by decide)), v (pauliSingle .Z j (k := 2) (by decide))⟫) /
        3 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, gpVec,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hterm : ∀ (a b : PauliLe V 2 → ℝ),
      ∑ x : PauliLe V 2, b x / Real.sqrt 3 * (a x / Real.sqrt 3) =
        (∑ x : PauliLe V 2, b x * a x) / 3 := fun a b ↦ by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [div_mul_div_comm, hsq]
  rw [hterm, hterm, hterm]
  ring

theorem norm_gpVec_eq_one {v : LasserreVec V 2}
    (hv : IsLiteralLasserreFeasible 2 v) (i : V) : ‖gpVec v i‖ = 1 := by
  have hsq : ‖gpVec v i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_gpVec,
      hv.norm_sq_eq_one, hv.norm_sq_eq_one, hv.norm_sq_eq_one]
    norm_num
  nlinarith [norm_nonneg (gpVec v i)]

/-! #### Soundness of the Level-`k` Quantum Lasserre Relaxation -/

/-- Every `n`-qubit density matrix `ρ` induces a feasible level-`k` Quantum Lasserre SDP
solution whose Gram matrix is `M_{P, Q} = Re Tr(ρ P Q)`. -/
theorem exists_lasserre_of_densityMatrix (k : ℕ)
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ∃ v : LasserreVec V k, IsLasserreFeasible k v ∧
      ∀ P Q : PauliLe V k, ⟪v P, v Q⟫ = (ρ * (pauliMat P.1 * pauliMat Q.1)).trace.re := by
  let M : Matrix (PauliLe V k) (PauliLe V k) ℝ :=
    fun P Q ↦ (ρ * (pauliMat P.1 * pauliMat Q.1)).trace.re
  have hM_symm : M.IsHermitian := by
    ext P Q
    change M Q P = M P Q
    have hconj : star (ρ * (pauliMat P.1 * pauliMat Q.1)).trace =
        (ρ * (pauliMat Q.1 * pauliMat P.1)).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        (pauliMat_isHermitian P.1).eq, (pauliMat_isHermitian Q.1).eq,
        hρ.posSemidef.isHermitian.eq, Matrix.trace_mul_comm]
    have hre := congrArg Complex.re hconj
    simpa [M, Complex.star_def] using hre.symm
  have hM_psd : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM_symm, fun c ↦ ?_⟩
    let A : Matrix (V → Bool) (V → Bool) ℂ := ∑ P : PauliLe V k, (c P : ℂ) • pauliMat P.1
    have hA_herm : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (pauliMat_isHermitian P.1).eq]
    have hquad : star c ⬝ᵥ (M *ᵥ c) = (ρ * (A * A)).trace.re := by
      have hAA_expand : ρ * (A * A) =
          ∑ P : PauliLe V k, ∑ Q : PauliLe V k,
            ((c P * c Q : ℝ) : ℂ) • (ρ * (pauliMat P.1 * pauliMat Q.1)) := by
        simp only [A, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
          Finset.smul_sum, smul_smul, Complex.ofReal_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
        rw [mul_comm (c Q : ℂ) (c P : ℂ)]
      rw [hAA_expand, Matrix.trace_sum, Complex.re_sum]
      simp only [star_trivial, dotProduct, mulVec, M, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      simp only [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [hquad]
    have hAA : (A * A).PosSemidef := by
      simpa [hA_herm.eq] using Matrix.posSemidef_conjTranspose_mul_self A
    have hsq := Matrix.PosSemidef.trace_sqrt_mul_mul_sqrt hρ.posSemidef (A * A)
    have hS : (CFC.sqrt ρ * (A * A) * CFC.sqrt ρ).PosSemidef := by
      have hHerm : (CFC.sqrt ρ).IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
      simpa [hHerm.eq] using hAA.mul_mul_conjTranspose_same (CFC.sqrt ρ)
    have htr : 0 ≤ (CFC.sqrt ρ * (A * A) * CFC.sqrt ρ).trace.re := by
      rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_nonneg fun x _ ↦ by simpa using hS.diag_nonneg.1
    rw [hsq, Matrix.trace_mul_comm] at htr
    exact htr
  let S : Matrix (PauliLe V k) (PauliLe V k) ℝ := CFC.sqrt M
  have hSS : S * Sᵀ = M := Matrix.PosSemidef.sqrt_mul_transpose_sqrt hM_psd
  let v : LasserreVec V k := fun P ↦ WithLp.toLp 2 (fun R ↦ S P R)
  have hv_inner : ∀ P Q : PauliLe V k,
      ⟪v P, v Q⟫ = (ρ * (pauliMat P.1 * pauliMat Q.1)).trace.re := fun P Q ↦ by
    have h1 : ⟪v P, v Q⟫ = (S * Sᵀ) P Q := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, v,
        Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun R _ ↦ mul_comm _ _
    rw [h1, hSS]
  refine ⟨v, ⟨⟨?_, ?_, ?_⟩, ?_⟩, hv_inner⟩
  · intro P
    rw [hv_inner, pauliMat_mul_self, Matrix.mul_one, hρ.trace_eq_one, Complex.one_re]
  · intro P₁ P₂ Q₁ Q₂ hEq
    rw [hv_inner, hv_inner, hEq]
  · intro P Q hAnti
    rw [hv_inner]
    have hneg : pauliMat Q.1 * pauliMat P.1 = -(pauliMat P.1 * pauliMat Q.1) := by
      exact eq_neg_of_add_eq_zero_right hAnti
    have hconj : star (ρ * (pauliMat P.1 * pauliMat Q.1)).trace =
        -(ρ * (pauliMat P.1 * pauliMat Q.1)).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        (pauliMat_isHermitian P.1).eq, (pauliMat_isHermitian Q.1).eq,
        hρ.posSemidef.isHermitian.eq, hneg, Matrix.neg_mul,
        Matrix.trace_neg, Matrix.trace_mul_comm]
    have hre := congrArg Complex.re hconj
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
    linarith
  · intro P₁ P₂ Q₁ Q₂ hNeg
    rw [hv_inner, hv_inner, hNeg, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]

/-- Every `n`-qubit density matrix induces a feasible level-2 Lasserre SDP solution with the
same QMC objective value. -/
theorem exists_lasserre2_of_densityMatrix
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ∃ v : LasserreVec V 2, IsLasserreFeasible 2 v ∧ sdpObj G w v = qmcEnergy G w ρ := by
  obtain ⟨v, hv, hinner⟩ := exists_lasserre_of_densityMatrix (V := V) 2 hρ
  refine ⟨v, hv, ?_⟩
  rw [sdpObj, qmcEnergy_eq_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  congr 1
  induction e using Sym2.ind with
  | _ i j =>
    simp only [sdpGEdge_mk, sdpG, qmcSym2H_mk, qmcEdgeH]
    rw [hinner, hinner, hinner, hinner, pauliMat_id, Matrix.one_mul, Matrix.one_mul,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hρ.trace_eq_one]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.trace_sub, hρ.trace_eq_one, Complex.mul_re, Complex.one_re,
      Complex.sub_re]
    norm_num

/-- The set of feasible level-`k` Quantum Lasserre SDP solutions is nonempty. -/
theorem isLasserreFeasible_nonempty (k : ℕ) :
    ∃ v : LasserreVec V k, IsLasserreFeasible k v := by
  obtain ⟨v, hv, _⟩ := exists_lasserre_of_densityMatrix (V := V) k (isDensityMatrix_maxMixedState V)
  exact ⟨v, hv⟩

/-- The set of feasible level-`k` Quantum Lasserre SDP solutions is compact. -/
theorem isCompact_isLasserreFeasible (k : ℕ) :
    IsCompact { v : LasserreVec V k | IsLasserreFeasible k v } := by
  have hball : IsCompact (Set.pi Set.univ fun _ : PauliLe V k ↦
      Metric.closedBall (0 : EuclideanSpace ℝ (PauliLe V k)) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  have hsub : { v : LasserreVec V k | IsLasserreFeasible k v } ⊆
      Set.pi Set.univ fun _ : PauliLe V k ↦
        Metric.closedBall (0 : EuclideanSpace ℝ (PauliLe V k)) 1 := by
    intro v hv P _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖v P‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hv.norm_sq_eq_one]
    nlinarith [norm_nonneg (v P)]
  have hclosed : IsClosed { v : LasserreVec V k | IsLasserreFeasible k v } := by
    have hEq : { v : LasserreVec V k | IsLasserreFeasible k v } =
        (⋂ P : PauliLe V k, { v | ⟪v P, v P⟫ = 1 }) ∩
        (⋂ P₁ : PauliLe V k, ⋂ P₂ : PauliLe V k, ⋂ Q₁ : PauliLe V k, ⋂ Q₂ : PauliLe V k,
          { v | pauliMat P₁.1 * pauliMat Q₁.1 = pauliMat P₂.1 * pauliMat Q₂.1 →
            ⟪v P₁, v Q₁⟫ = ⟪v P₂, v Q₂⟫ }) ∩
        (⋂ P : PauliLe V k, ⋂ Q : PauliLe V k,
          { v | pauliMat P.1 * pauliMat Q.1 + pauliMat Q.1 * pauliMat P.1 = 0 →
            ⟪v P, v Q⟫ = 0 }) ∩
        (⋂ P₁ : PauliLe V k, ⋂ P₂ : PauliLe V k, ⋂ Q₁ : PauliLe V k, ⋂ Q₂ : PauliLe V k,
          { v | pauliMat P₁.1 * pauliMat Q₁.1 = -(pauliMat P₂.1 * pauliMat Q₂.1) →
            ⟪v P₁, v Q₁⟫ = -⟪v P₂, v Q₂⟫ }) := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun hv ↦ ⟨⟨⟨hv.norm_sq_eq_one, hv.mul_eq⟩, hv.anticomm⟩, hv.mul_neg_eq⟩,
        fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩⟩
    rw [hEq]
    refine (((isClosed_iInter fun P ↦ isClosed_eq
      ((continuous_apply P).inner (continuous_apply P)) continuous_const).inter
      (isClosed_iInter fun P₁ ↦ isClosed_iInter fun P₂ ↦ isClosed_iInter fun Q₁ ↦
        isClosed_iInter fun Q₂ ↦ ?_)).inter
      (isClosed_iInter fun P ↦ isClosed_iInter fun Q ↦ ?_)).inter
      (isClosed_iInter fun P₁ ↦ isClosed_iInter fun P₂ ↦ isClosed_iInter fun Q₁ ↦
        isClosed_iInter fun Q₂ ↦ ?_)
    · by_cases h : pauliMat P₁.1 * pauliMat Q₁.1 = pauliMat P₂.1 * pauliMat Q₂.1
      · simpa [h] using isClosed_eq ((continuous_apply P₁).inner (continuous_apply Q₁))
          ((continuous_apply P₂).inner (continuous_apply Q₂))
      · simp [h]
    · by_cases h : pauliMat P.1 * pauliMat Q.1 + pauliMat Q.1 * pauliMat P.1 = 0
      · simpa [h] using isClosed_eq ((continuous_apply P).inner (continuous_apply Q))
          continuous_const
      · simp [h]
    · by_cases h : pauliMat P₁.1 * pauliMat Q₁.1 = -(pauliMat P₂.1 * pauliMat Q₂.1)
      · simpa [h] using isClosed_eq ((continuous_apply P₁).inner (continuous_apply Q₁))
          (((continuous_apply P₂).inner (continuous_apply Q₂)).neg)
      · simp [h]
  exact hball.of_isClosed_subset hclosed hsub

theorem continuous_sdpObj (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : Continuous (sdpObj G w) := by
  have hterm : ∀ e : Sym2 V, Continuous fun v : LasserreVec V 2 ↦ w e * sdpGEdge v e := fun e ↦ by
    refine continuous_const.mul ?_
    induction e using Sym2.ind with
    | _ i j =>
      simp only [sdpGEdge_mk, sdpG]
      refine continuous_const.mul ((((continuous_apply _).inner (continuous_apply _)).sub
        ((continuous_apply _).inner (continuous_apply _))).sub
        ((continuous_apply _).inner (continuous_apply _)) |>.sub
        ((continuous_apply _).inner (continuous_apply _)))
  have hsum : ∀ s : Finset (Sym2 V),
      Continuous fun v : LasserreVec V 2 ↦ ∑ e ∈ s, w e * sdpGEdge v e := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      have hEq : (fun v ↦ ∑ e ∈ Finset.cons a s ha, w e * sdpGEdge v e) =
          (fun v ↦ w a * sdpGEdge v a) + (fun v ↦ ∑ e ∈ s, w e * sdpGEdge v e) := by
        funext v
        exact Finset.sum_cons ha
      rw [hEq]
      exact (hterm a).add ih
  exact hsum G.edgeFinset

/-- An optimal level-2 Quantum Lasserre SDP solution exists on every finite weighted graph. -/
theorem exists_optimal_lasserre (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) :
    ∃ v : LasserreVec V 2, IsLasserreFeasible 2 v ∧
      ∀ v' : LasserreVec V 2, IsLasserreFeasible 2 v' → sdpObj G w v' ≤ sdpObj G w v := by
  obtain ⟨v₀, hv₀⟩ := isLasserreFeasible_nonempty (V := V) 2
  obtain ⟨v, hv, hmax⟩ := (isCompact_isLasserreFeasible (V := V) 2).exists_isMaxOn
    ⟨v₀, hv₀⟩ (continuous_sdpObj G w).continuousOn
  exact ⟨v, hv, fun v' hv' ↦ hmax hv'⟩

/-- Any optimal level-2 Quantum Lasserre SDP solution upper bounds the maximum QMC energy
`λ_max(H)`. -/
theorem qmcMaxEnergy_le_optimal_sdpObj (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {v : LasserreVec V 2}
    (hopt : ∀ v' : LasserreVec V 2, IsLasserreFeasible 2 v' → sdpObj G w v' ≤ sdpObj G w v) :
    qmcMaxEnergy G w ≤ sdpObj G w v := by
  refine csSup_le ⟨qmcEnergy G w (maxMixedState V), maxMixedState V,
    isDensityMatrix_maxMixedState V, rfl⟩ ?_
  rintro r ⟨ρ, hρ, rfl⟩
  obtain ⟨v', hv', hEq⟩ := exists_lasserre2_of_densityMatrix G w hρ
  rw [← hEq]
  exact hopt v' hv'

end LasserreSDP

end Papers.arxiv_2401_03616

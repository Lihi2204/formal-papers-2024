module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Alternative Method for
   Estimating Betti Numbers", arXiv:2403.04686, https://arxiv.org/abs/2403.04686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitary Block Encodings: Density Matrix and Tensor Product Constructions

This module formalizes exact unitary block encodings and proves Lemma 1 and Lemma 3 of
`arXiv:2403.04686` (§2.2) unconditionally under standard Lean axioms:

* `IsBlockEncoding`: exact unitary block encoding `U` on `α × σ` of an operator `A : Matrix σ σ ℂ`
  in the `(a₀, a₀)` ancilla block, together with `IsBlockEncoding.opNorm_le_one` (`‖A‖ ≤ 1`).
* Explicit unitary block encodings for the zero-projector `|p₀⟩⟨p₀|` (`projectorBlockEncoding`),
  the identity operator (`identityBlockEncoding`), and `2 × 2` real diagonal contractions
  (`diagTwoBlockEncoding`, covering `|1⟩⟨1|`, `|0⟩⟨0|`, and arbitrary real diagonal `M` with
  `‖M‖ ≤ 1`).
* **Lemma 1** (`lemma_improveddme` and qubit-circuit realization `lemma_improveddme_circuit`,
  formalizing `\label{lemma: improveddme}` at `main.tex:125–128`, citing Gilyén–Su–Low–Wiebe 2019
  Lemma 45): given a unitary `U` preparing `|Φ⟩ = U |a₀, b₀⟩` with `ρ = Tr_A |Φ⟩⟨Φ|`, the unitary
  `G = (Uᴴ ⊗ I) (I ⊗ SWAP) (U ⊗ I)` is an exact unitary block encoding of `ρ`, realized on
  `qA + qB + qB` qubits by a `Cslib.Quantum.Circuit` of exact size `2 * C.length + qB`
  (`O(T_U + log n)` for `n = 2 ^ qB`).
* **Lemma 3** (`lemma_camps_tensor_blockEncoding` for arbitrary `m` operators, binary
  `isBlockEncoding_tensor₂`, and qubit-circuit realization `lemma_camps_tensor_circuit`,
  formalizing `main.tex:139–141`, citing Camps–Van Beeumen 2020): exact unitary block encoding of
  `⨂_{i=1}^m M_i` using a single copy of each block encoding `U_i`.
-/

public section

namespace Papers.arxiv_2403_04686

open Matrix Finset
open scoped Kronecker

/-! ### Exact Unitary Block Encodings -/

/-- `U` is an exact unitary block encoding of `A : Matrix σ σ ℂ` with ancilla index type `α` and
designated ancilla basis state `a₀ : α` if `U` is unitary on `α × σ` and its `(a₀, a₀)` block
equals `A`. -/
structure IsBlockEncoding {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ]
    (U : Matrix (α × σ) (α × σ) ℂ) (a₀ : α) (A : Matrix σ σ ℂ) : Prop where
  /-- The dilation matrix `U` is unitary. -/
  unitary : U ∈ Matrix.unitaryGroup (α × σ) ℂ
  /-- The `(a₀, a₀)` block of `U` equals `A`. -/
  block_eq : ∀ i j : σ, U (a₀, i) (a₀, j) = A i j

/-- Any operator admitting an exact unitary block encoding has `ℓ_2` operator norm at most `1`. -/
theorem IsBlockEncoding.opNorm_le_one {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ]
    {U : Matrix (α × σ) (α × σ) ℂ} {a₀ : α} {A : Matrix σ σ ℂ}
    (h : IsBlockEncoding U a₀ A) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  let w : EuclideanSpace ℂ (α × σ) := Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) v
  have hw_norm : ‖w‖ = ‖v‖ := by
    rw [Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, one_mul]
  let Uu : Matrix.unitaryGroup (α × σ) ℂ := ⟨U, h.unitary⟩
  have hUw_norm : ‖Cslib.Quantum.unitaryEquiv Uu w‖ = ‖w‖ :=
    (Cslib.Quantum.unitaryEquiv Uu).norm_map w
  have hcomp : ∀ i : σ,
      (Cslib.Quantum.unitaryEquiv Uu w).ofLp (a₀, i) =
        (Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp i := by
    intro i
    rw [Cslib.Quantum.unitaryEquiv_apply]
    change (U *ᵥ w.ofLp) (a₀, i) = (A *ᵥ v.ofLp) i
    simp only [Matrix.mulVec, dotProduct, w, Cslib.Quantum.prodState_apply,
      Cslib.Quantum.ket_apply]
    rw [Fintype.sum_prod_type]
    have hsum : ∀ a : α, (∑ j : σ, U (a₀, i) (a, j) * ((if a =
      a₀ then (1 : ℂ) else 0) * v.ofLp j)) =
        if a = a₀ then ∑ j : σ, U (a₀, i) (a₀, j) * v.ofLp j else 0 := by
      intro a
      split_ifs with ha
      · subst ha; simp only [one_mul]
      · simp only [zero_mul, mul_zero, Finset.sum_const_zero]
    simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h.block_eq]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ^ 2 ≤ ‖Cslib.Quantum.unitaryEquiv Uu w‖ ^ 2 := by
    let f : α × σ → ℝ := fun p ↦ ‖(Cslib.Quantum.unitaryEquiv Uu w).ofLp p‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : σ, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp i‖ ^ 2
        = ∑ i : σ, f (a₀, i) := by
            refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [f]; rw [hcomp i]
      _ ≤ ∑ a : α, ∑ i : σ, f (a, i) :=
            Finset.single_le_sum (f := fun a : α ↦ ∑ i : σ, f (a, i))
              (fun a _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Finset.mem_univ a₀)
      _ = ∑ p : α × σ, f p := (Fintype.sum_prod_type f).symm
  rw [hUw_norm, hw_norm] at hsq
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A v), norm_nonneg v]

private theorem reindex_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A B : Matrix ι ι ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm

/-- Reindexing a unitary matrix by an equivalence yields a unitary matrix. -/
theorem reindex_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Matrix.reindex e e U ∈ Matrix.unitaryGroup κ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex]
  rw [← reindex_mul, ← Matrix.star_eq_conjTranspose, hU]
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

/-- The Kronecker product of two unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup κ ℂ) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU hV ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    hU, hV, Matrix.one_kronecker_one]

/-! ### Explicit Block Encodings of Projectors, Identity, and `2 × 2` Diagonal Contractions -/

/-- Exact 1-ancilla unitary block encoding of the rank-1 projector `|p₀⟩⟨p₀|` on `P`: leaves the
ancilla qubit unchanged on `|p₀⟩` and applies Pauli-X to the ancilla on all `p ≠ p₀`. -/
def projectorBlockEncoding (P : Type*) [DecidableEq P] (p₀ : P) :
    Matrix (Bool × P) (Bool × P) ℂ :=
  Matrix.of fun (b', p') (b, p) ↦
    if p' = p ∧ b' = (if p = p₀ then b else !b) then 1 else 0

/-- `projectorBlockEncoding P p₀` is an exact unitary block encoding of `|p₀⟩⟨p₀|`. -/
theorem isBlockEncoding_projector (P : Type*) [Fintype P] [DecidableEq P] (p₀ : P) :
    IsBlockEncoding (projectorBlockEncoding P p₀) false
      (Cslib.Quantum.pureState (Cslib.Quantum.ket p₀)) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨b₁, p₁⟩ ⟨b₂, p₂⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      projectorBlockEncoding, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ b : Bool, ∀ p : P,
        (if p₁ = p ∧ b₁ = (if p = p₀ then b else !b) then (1 : ℂ) else 0) *
          star (if p₂ = p ∧ b₂ = (if p = p₀ then b else !b) then (1 : ℂ) else 0) =
        if p = p₁ ∧ p₂ = p₁ ∧ b = (if p₁ = p₀ then b₁ else !b₁) ∧ b₁ = b₂ then 1 else 0 := by
      intro b p
      by_cases hp1 : p = p₁
      · subst hp1
        by_cases hp2 : p₂ = p
        · subst hp2
          by_cases h0 : p₂ = p₀ <;> cases b <;> cases b₁ <;> cases b₂ <;> simp [h0]
        · simp [hp2]
      · have hp1' : p₁ ≠ p := Ne.symm hp1
        simp [hp1, hp1']
    simp_rw [hterm]
    by_cases h12 : p₁ = p₂
    · subst h12
      by_cases hb : b₁ = b₂
      · subst hb
        simp only [and_true, true_and, ↓reduceIte]
        have hinner : ∀ b : Bool,
            (∑ p : P, if p = p₁ ∧ b = (if p₁ = p₀ then b₁ else !b₁) then (1 : ℂ) else 0) =
              if b = (if p₁ = p₀ then b₁ else !b₁) then 1 else 0 := by
          intro b
          by_cases hbe : b = (if p₁ = p₀ then b₁ else !b₁)
          · simp [hbe]
          · simp [hbe]
        simp_rw [hinner]
        simp
      · simp [hb]
    · have hne : p₂ ≠ p₁ := Ne.symm h12
      simp [hne, h12]
  · intro i j
    simp only [projectorBlockEncoding, Matrix.of_apply, Cslib.Quantum.pureState_apply,
      Cslib.Quantum.ket_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = p₀ <;> simp [hi]
    · by_cases hi : i = p₀ <;> by_cases hj : j = p₀ <;> simp [hij, hi, hj]

/-- Exact 0-ancilla (`Unit`) unitary block encoding of the identity matrix on `σ`. -/
def identityBlockEncoding (σ : Type*) [DecidableEq σ] : Matrix (Unit × σ) (Unit × σ) ℂ :=
  1

/-- `identityBlockEncoding σ` is an exact unitary block encoding of `1 : Matrix σ σ ℂ`. -/
theorem isBlockEncoding_identity (σ : Type*) [Fintype σ] [DecidableEq σ] :
    IsBlockEncoding (identityBlockEncoding σ) () (1 : Matrix σ σ ℂ) := by
  refine ⟨Submonoid.one_mem _, ?_⟩
  intro i j
  simp [identityBlockEncoding, Matrix.one_apply]

/-- A real diagonal `2 × 2` matrix indexed by `Bool`, with `(false, false)` entry `c₀` and
`(true, true)` entry `c₁`. -/
def diagTwoMatrix (c₀ c₁ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ ((if b then c₁ else c₀ : ℝ) : ℂ)

/-- `diagTwoMatrix c₀ c₁` is Hermitian. -/
theorem diagTwoMatrix_isHermitian (c₀ c₁ : ℝ) : (diagTwoMatrix c₀ c₁).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, diagTwoMatrix, Matrix.diagonal]
  by_cases h : i = j
  · subst h; cases i <;> simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

/-- Exact 1-ancilla unitary block encoding of `diagTwoMatrix c₀ c₁` whenever `|c₀| ≤ 1` and
`|c₁| ≤ 1`, implemented via a `2 × 2` orthogonal rotation on each `Bool` sector. -/
noncomputable def diagTwoBlockEncoding (c₀ c₁ : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun (b', s') (b, s) ↦
    if s' = s then
      let c : ℝ := if s then c₁ else c₀
      let r : ℝ := Real.sqrt (1 - c ^ 2)
      match b', b with
      | false, false => (c : ℂ)
      | false, true => (-r : ℂ)
      | true, false => (r : ℂ)
      | true, true => (c : ℂ)
    else 0

/-- `diagTwoBlockEncoding c₀ c₁` is an exact unitary block encoding of `diagTwoMatrix c₀ c₁`
whenever `|c₀| ≤ 1` and `|c₁| ≤ 1`. -/
theorem isBlockEncoding_diagTwo {c₀ c₁ : ℝ} (h₀ : |c₀| ≤ 1) (h₁ : |c₁| ≤ 1) :
    IsBlockEncoding (diagTwoBlockEncoding c₀ c₁) false (diagTwoMatrix c₀ c₁) := by
  have hsq₀ : c₀ ^ 2 ≤ 1 := by
    have := sq_abs c₀
    nlinarith [abs_nonneg c₀]
  have hsq₁ : c₁ ^ 2 ≤ 1 := by
    have := sq_abs c₁
    nlinarith [abs_nonneg c₁]
  have hsr : ∀ c : ℝ, c ^ 2 ≤ 1 →
      (c : ℂ) ^ 2 + (Real.sqrt (1 - c ^ 2) : ℂ) ^ 2 = 1 := by
    intro c hc
    norm_cast
    rw [Real.sq_sqrt (by linarith)]
    ring
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨b₁, s₁⟩ ⟨b₂, s₂⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      diagTwoBlockEncoding, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    cases s₁ <;> cases s₂ <;> cases b₁ <;> cases b₂ <;>
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Prod.mk.injEq, and_true, and_false, mul_zero, zero_mul, add_zero, zero_add,
        Complex.star_def, map_zero, map_neg, Complex.conj_ofReal, neg_mul, mul_neg, neg_neg]
    all_goals
      first
      | ring1
      | (ring_nf; exact hsr c₀ hsq₀)
      | (ring_nf; exact hsr c₁ hsq₁)
      | (ring_nf; rw [add_comm]; exact hsr c₀ hsq₀)
      | (ring_nf; rw [add_comm]; exact hsr c₁ hsq₁)
  · intro i j
    cases i <;> cases j <;> simp [diagTwoBlockEncoding, diagTwoMatrix]

/-- Entry evaluation of `diagTwoMatrix c₀ c₁` on `Bool`. -/
@[simp]
theorem diagTwoMatrix_apply (c₀ c₁ : ℝ) (i j : Bool) :
    diagTwoMatrix c₀ c₁ i j = if i = j then ((if i then c₁ else c₀ : ℝ) : ℂ) else 0 := by
  cases i <;> cases j <;> simp [diagTwoMatrix]

/-! ### Lemma 1 (`lemma: improveddme`, GSLW 2019 Lemma 45): Density Matrix Block Encoding -/

/-- The SWAP permutation matrix `I_α ⊗ SWAP_{β, β}` acting on `(α × β) × β`. -/
def gslwSwap (α β : Type*) [DecidableEq α] [DecidableEq β] :
    Matrix ((α × β) × β) ((α × β) × β) ℂ :=
  Matrix.of fun p q ↦
    if p.1.1 = q.1.1 ∧ p.1.2 = q.2 ∧ p.2 = q.1.2 then 1 else 0

/-- `gslwSwap α β` is unitary (in fact, a Hermitian involution). -/
theorem gslwSwap_mem_unitaryGroup (α β : Type*) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] :
    gslwSwap α β ∈ Matrix.unitaryGroup ((α × β) × β) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    gslwSwap, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hclean : ∀ (a : α) (b c : β),
      (if a₁ = a ∧ b₁ = c ∧ c₁ = b then (1 : ℂ) else 0) *
        star (if a₂ = a ∧ b₂ = c ∧ c₂ = b then (1 : ℂ) else 0) =
      if a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ then
        if a = a₁ then if b = c₁ then if c = b₁ then 1 else 0 else 0 else 0
      else 0 := by
    intro a b c
    by_cases h1 : a = a₁ ∧ b = c₁ ∧ c = b₁
    · rcases h1 with ⟨rfl, rfl, rfl⟩
      by_cases h2 : a₂ = a ∧ b₂ = c ∧ c₂ = b
      · rcases h2 with ⟨rfl, rfl, rfl⟩; simp
      · have h2' : ¬(a = a₂ ∧ c = b₂ ∧ b = c₂) :=
          fun ⟨ha, hb, hc⟩ ↦ h2 ⟨ha.symm, hb.symm, hc.symm⟩
        simp [h2, h2']
    · have h1' : ¬(a₁ = a ∧ b₁ = c ∧ c₁ = b) :=
        fun ⟨ha, hb, hc⟩ ↦ h1 ⟨ha.symm, hc.symm, hb.symm⟩
      simp only [h1', ↓reduceIte, zero_mul]
      split_ifs with heq ha hb hc
      · exact absurd ⟨ha, hb, hc⟩ h1
      all_goals rfl
  simp_rw [hclean]
  by_cases heq : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂
  · rcases heq with ⟨rfl, rfl, rfl⟩
    simp
  · have hne : ((a₁, b₁), c₁) ≠ ((a₂, b₂), c₂) := by
      intro h
      simp only [Prod.mk.injEq] at h
      exact heq ⟨h.1.1, h.1.2, h.2⟩
    simp [heq, hne]

/-- The GSLW density-matrix block-encoding unitary `G = (Uᴴ ⊗ I) (I ⊗ SWAP) (U ⊗ I)` on
`(α × β) × β`. -/
def gslwBlockEncoding {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (U : Matrix (α × β) (α × β) ℂ) :
    Matrix ((α × β) × β) ((α × β) × β) ℂ :=
  (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * gslwSwap α β * (U ⊗ₖ (1 : Matrix β β ℂ))

/-- **Lemma 1** (`\label{lemma: improveddme}`, `main.tex:125–128`, Gilyén–Su–Low–Wiebe 2019
Lemma 45): if `U` is a unitary preparing `|Φ⟩ = U (|a₀⟩ ⊗ |b₀⟩)` on `α × β` and
`ρ = Tr_A |Φ⟩⟨Φ|` is the reduced density matrix on `β`, then
`gslwBlockEncoding U = (Uᴴ ⊗ I) (I ⊗ SWAP) (U ⊗ I)` is an exact unitary block encoding of `ρ`. -/
theorem lemma_improveddme {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) (hU : U ∈ Matrix.unitaryGroup (α × β) ℂ)
    (a₀ : α) (b₀ : β) :
    IsBlockEncoding (gslwBlockEncoding U) (a₀, b₀)
      (Cslib.Quantum.partialTraceLeft
        (Cslib.Quantum.pureState (U.toEuclideanLin (Cslib.Quantum.ket (a₀, b₀))))) := by
  have hUdag : Uᴴ ∈ Matrix.unitaryGroup (α × β) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hU
  refine ⟨?_, ?_⟩
  · unfold gslwBlockEncoding
    refine Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ (gslwSwap_mem_unitaryGroup α β)) ?_
    · exact kronecker_mem_unitaryGroup hUdag (Submonoid.one_mem _)
    · exact kronecker_mem_unitaryGroup hU (Submonoid.one_mem _)
  · intro i j
    unfold gslwBlockEncoding
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, gslwSwap, Matrix.of_apply]
    -- First evaluate the inner product `gslwSwap * (U ⊗ I)` at `((a, b), b')`, `((a₀, b₀), j)`
    have hinner : ∀ (a : α) (b b' : β),
        (∑ q : (α × β) × β,
          (if a = q.1.1 ∧ b = q.2 ∧ b' = q.1.2 then (1 : ℂ) else 0) *
            (U q.1 (a₀, b₀) * (if q.2 = j then 1 else 0))) =
          if b = j then U (a, b') (a₀, b₀) else 0 := by
      intro a b b'
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hterm : ∀ (a₁ : α) (b₁ c₁ : β),
          (if a = a₁ ∧ b = c₁ ∧ b' = b₁ then (1 : ℂ) else 0) *
            (U (a₁, b₁) (a₀, b₀) * (if c₁ = j then 1 else 0)) =
          if b = j then
            if a₁ = a then if b₁ = b' then if c₁ = b then U (a, b') (a₀, b₀) else 0 else 0 else 0
          else 0 := by
        intro a₁ b₁ c₁
        by_cases h : a₁ = a ∧ b₁ = b' ∧ c₁ = b
        · rcases h with ⟨rfl, rfl, rfl⟩
          by_cases hbj : c₁ = j <;> simp [hbj]
        · have h' : ¬(a = a₁ ∧ b = c₁ ∧ b' = b₁) :=
            fun ⟨ha, hc, hb⟩ ↦ h ⟨ha.symm, hb.symm, hc.symm⟩
          simp only [h', ↓reduceIte, zero_mul]
          split_ifs with hbj ha hb hc
          · exact absurd ⟨ha, hb, hc⟩ h
          all_goals rfl
      simp_rw [hterm]
      by_cases hbj : b = j
      · simp [hbj]
      · simp [hbj]
    -- Now evaluate the outer product `(Uᴴ ⊗ I) * (gslwSwap * (U ⊗ I))`
    have houter : (∑ r : (α × β) × β,
        (star (U r.1 (a₀, b₀)) * (if i = r.2 then (1 : ℂ) else 0)) *
          (∑ q : (α × β) × β,
            (if r.1.1 = q.1.1 ∧ r.1.2 = q.2 ∧ r.2 = q.1.2 then (1 : ℂ) else 0) *
              (U q.1 (a₀, b₀) * (if q.2 = j then 1 else 0)))) =
        ∑ a : α, U (a, i) (a₀, b₀) * star (U (a, j) (a₀, b₀)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hinner]
      have hsimp : ∀ (a : α) (b b' : β),
          (star (U (a, b) (a₀, b₀)) * (if i = b' then (1 : ℂ) else 0)) *
            (if b = j then U (a, b') (a₀, b₀) else 0) =
          if b = j then if b' = i then U (a, i) (a₀, b₀) * star (U (a, j) (a₀, b₀)) else 0
          else 0 := by
        intro a b b'
        by_cases hbj : b = j
        · subst hbj
          by_cases hbi : b' = i
          · subst hbi; simp [mul_comm]
          · have hbi' : i ≠ b' := Ne.symm hbi
            simp [hbi, hbi']
        · simp [hbj]
      simp_rw [hsimp]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp
    -- Match the matrix multiplication association `(A * B) * C` with `A * (B * C)`
    have hassoc :
        (∑ r : (α × β) × β,
          (∑ q : (α × β) × β,
            star (U q.1 (a₀, b₀)) * (if i = q.2 then (1 : ℂ) else 0) *
              (if q.1.1 = r.1.1 ∧ q.1.2 = r.2 ∧ q.2 = r.1.2 then 1 else 0)) *
            (U r.1 (a₀, b₀) * (if r.2 = j then 1 else 0))) =
        (∑ q : (α × β) × β,
          (star (U q.1 (a₀, b₀)) * (if i = q.2 then (1 : ℂ) else 0)) *
            (∑ r : (α × β) × β,
              (if q.1.1 = r.1.1 ∧ q.1.2 = r.2 ∧ q.2 = r.1.2 then (1 : ℂ) else 0) *
                (U r.1 (a₀, b₀) * (if r.2 = j then 1 else 0)))) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [hassoc, houter, Cslib.Quantum.partialTraceLeft_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Cslib.Quantum.pureState_apply]
    have hval : ∀ p : α × β,
        (U.toEuclideanLin (Cslib.Quantum.ket (a₀, b₀))).ofLp p = U p (a₀, b₀) := by
      intro p
      change (U *ᵥ (Cslib.Quantum.ket (a₀, b₀)).ofLp) p = U p (a₀, b₀)
      simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hval (a, i), hval (a, j)]

/-! ### Qubit-Circuit Realization of Lemma 1 (`Cslib.Quantum.Circuit`, size `2 T_U + log₂ n`) -/

/-- The adjoint of a placed gate, obtained by taking the unitary inverse (`star`) of its gate
matrix on the same wires. -/
def placedGateAdjoint {m : ℕ} (g : Cslib.Quantum.PlacedGate m) : Cslib.Quantum.PlacedGate m :=
  ⟨g.arity, star g.gate, g.wires⟩

/-- The adjoint of a quantum circuit `C`, reversing gate order and conjugating each gate. -/
def circuitAdjoint {m : ℕ} (C : Cslib.Quantum.Circuit m) : Cslib.Quantum.Circuit m :=
  C.reverse.map placedGateAdjoint

/-- `circuitAdjoint C` has the same gate count as `C`. -/
@[simp]
theorem circuitAdjoint_length {m : ℕ} (C : Cslib.Quantum.Circuit m) :
    (circuitAdjoint C).length = C.length := by
  simp [circuitAdjoint]

/-- The matrix of `placedGateAdjoint g` is the conjugate transpose of `g.matrix`. -/
theorem placedGateAdjoint_matrix {m : ℕ} (g : Cslib.Quantum.PlacedGate m) :
    ((placedGateAdjoint g).matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) =
      (g.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ := by
  ext y x
  rw [Cslib.Quantum.PlacedGate.matrix_apply, Matrix.conjTranspose_apply,
    Cslib.Quantum.PlacedGate.matrix_apply]
  have hiff : (∀ j, (¬∃ i, g.wires i = j) → y j = x j) ↔
      (∀ j, (¬∃ i, g.wires i = j) → x j = y j) :=
    ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩
  simp only [placedGateAdjoint]
  rw [apply_ite star]
  exact if_congr hiff rfl (by simp)

/-- The matrix of `circuitAdjoint C` is the conjugate transpose of `C.matrix`. -/
theorem circuitAdjoint_matrix {m : ℕ} (C : Cslib.Quantum.Circuit m) :
    ((circuitAdjoint C).matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) =
      (C.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ := by
  induction C with
  | nil =>
    simp [circuitAdjoint]
  | cons g C ih =>
    simp only [circuitAdjoint, List.reverse_cons, List.map_append, List.map_singleton,
      Cslib.Quantum.Circuit.matrix_append, Cslib.Quantum.Circuit.matrix_cons,
      Cslib.Quantum.Circuit.matrix_nil, Submonoid.coe_mul, one_mul,
      Matrix.conjTranspose_mul]
    rw [placedGateAdjoint_matrix]
    change (g.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ *
      ((circuitAdjoint C).matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) = _
    rw [ih]

/-- The 2-qubit SWAP gate as a `Cslib.Quantum.Gate 2`. -/
noncomputable def swapGate : Cslib.Quantum.Gate 2 :=
  Cslib.Quantum.Gate.ofInvolutive (fun b i ↦ b ⟨1 - i.val, by omega⟩) (by
    intro b
    funext i
    fin_cases i <;> rfl)

/-- The wire embedding of a `(qA + qB)`-qubit register into the first `qA + qB` qubits of a
`(qA + qB + qB)`-qubit register. -/
def leftRegisterEmb (qA qB : ℕ) : Fin (qA + qB) ↪ Fin (qA + qB + qB) :=
  ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

private theorem leftRegisterEmb_val (qA qB : ℕ) (i : Fin (qA + qB)) :
    (leftRegisterEmb qA qB i).val = i.val := rfl

/-- A single 2-qubit SWAP gate placed on wires `qA + r` and `qA + qB + r`. -/
noncomputable def placedSwapBit (qA qB : ℕ) (r : Fin qB) :
    Cslib.Quantum.PlacedGate (qA + qB + qB) :=
  ⟨2, swapGate,
    ⟨fun i ↦ if i.val = 0 then ⟨qA + r.val, by omega⟩ else ⟨qA + qB + r.val, by omega⟩, by
      intro i j h
      have hr := r.isLt
      fin_cases i <;> fin_cases j
      · rfl
      · simp only [↓reduceIte, one_ne_zero, Fin.mk.injEq] at h; omega
      · simp only [↓reduceIte, one_ne_zero, Fin.mk.injEq] at h; omega
      · rfl⟩⟩

/-- Register-SWAP circuit swapping the `qB`-qubit `B` register with the `qB`-qubit `B'` register
using exactly `qB` two-qubit SWAP gates. -/
noncomputable def swapRegisterCircuit (qA qB : ℕ) : Cslib.Quantum.Circuit (qA + qB + qB) :=
  List.ofFn (placedSwapBit qA qB)

/-- `swapRegisterCircuit qA qB` has gate count exactly `qB` (`= log₂ (dim ℍ_B)`). -/
@[simp]
theorem swapRegisterCircuit_length (qA qB : ℕ) :
    (swapRegisterCircuit qA qB).length = qB := by
  simp [swapRegisterCircuit]

/-- The GSLW circuit `(U† ⊗ I) (I ⊗ SWAP) (U ⊗ I)` on `qA + qB + qB` qubits, constructed from a
state-preparation circuit `C` on `qA + qB` qubits. -/
noncomputable def gslwCircuit (qA qB : ℕ) (C : Cslib.Quantum.Circuit (qA + qB)) :
    Cslib.Quantum.Circuit (qA + qB + qB) :=
  C.mapWires (leftRegisterEmb qA qB) ++ swapRegisterCircuit qA qB ++
    (circuitAdjoint C).mapWires (leftRegisterEmb qA qB)

/-- Canonical equivalence splitting a `(qA + qB)`-qubit basis string into `(A, B)`. -/
def splitAB (qA qB : ℕ) : (Fin (qA + qB) → Bool) ≃ (Fin qA → Bool) × (Fin qB → Bool) where
  toFun x := (fun i ↦ x ⟨i.val, by omega⟩, fun j ↦ x ⟨qA + j.val, by omega⟩)
  invFun p k := if h : k.val < qA then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - qA, by omega⟩
  left_inv x := by
    funext k
    by_cases h : k.val < qA
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext i
    · simp [i.isLt]
    · have h : ¬(qA + i.val < qA) := by omega
      simp only [h, ↓reduceDIte]
      congr 1
      ext; dsimp; omega

/-- Canonical equivalence splitting a `(qA + qB + qB)`-qubit basis string into `((A, B), B')`. -/
def splitABB (qA qB : ℕ) :
    (Fin (qA + qB + qB) → Bool) ≃ ((Fin qA → Bool) × (Fin qB → Bool)) × (Fin qB → Bool) where
  toFun x := (splitAB qA qB (x ∘ leftRegisterEmb qA qB),
    fun j ↦ x ⟨qA + qB + j.val, by omega⟩)
  invFun p k :=
    if h : k.val < qA + qB then
      (splitAB qA qB).symm p.1 ⟨k.val, h⟩
    else
      p.2 ⟨k.val - (qA + qB), by omega⟩
  left_inv x := by
    funext k
    by_cases h : k.val < qA + qB
    · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
      rfl
    · simp only [h, ↓reduceDIte]
      congr 1
      ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨ab, b'⟩
    refine Prod.ext ?_ ?_
    · have hcomp : ((fun k ↦
          if h : k.val < qA + qB then
            (splitAB qA qB).symm ab ⟨k.val, h⟩
          else b' ⟨k.val - (qA + qB), by omega⟩) ∘ leftRegisterEmb qA qB) =
          (splitAB qA qB).symm ab := by
        funext i
        simp only [Function.comp_apply, leftRegisterEmb_val, i.isLt, ↓reduceDIte, Fin.eta]
      change splitAB qA qB _ = ab
      rw [hcomp, Equiv.apply_symm_apply]
    · funext j
      have hj : ¬(qA + qB + j.val < qA + qB) := by omega
      simp only [hj, ↓reduceDIte]
      congr 1
      ext; dsimp; omega

/-- Action of a single placed SWAP bit on `ket x`: swaps bits `qA + r` and `qA + qB + r`. -/
private def swapBitFun (qA qB : ℕ) (r : Fin qB) (x : Fin (qA + qB + qB) → Bool) :
    Fin (qA + qB + qB) → Bool :=
  fun k ↦
    if k.val = qA + r.val then x ⟨qA + qB + r.val, by omega⟩
    else if k.val = qA + qB + r.val then x ⟨qA + r.val, by omega⟩
    else x k

private theorem swapBitFun_involutive (qA qB : ℕ) (r : Fin qB) (x : Fin (qA + qB + qB) → Bool) :
    swapBitFun qA qB r (swapBitFun qA qB r x) = x := by
  funext k
  have hr := r.isLt
  unfold swapBitFun
  by_cases h1 : k.val = qA + r.val
  · have hne : qA + qB + r.val ≠ qA + r.val := by omega
    simp only [h1, hne, ↓reduceIte]
    exact congrArg x (Fin.ext (by dsimp; omega))
  · by_cases h2 : k.val = qA + qB + r.val
    · have hne : qA + qB + r.val ≠ qA + r.val := by omega
      simp only [h2, hne, ↓reduceIte]
      exact congrArg x (Fin.ext (by dsimp; omega))
    · simp only [h1, h2, ↓reduceIte]

private theorem placedSwapBit_matrix_apply (qA qB : ℕ) (r : Fin qB)
    (y x : Fin (qA + qB + qB) → Bool) :
    ((placedSwapBit qA qB r).matrix : Matrix _ _ ℂ) y x =
      if y = swapBitFun qA qB r x then 1 else 0 := by
  rw [Cslib.Quantum.PlacedGate.matrix_apply]
  let w : Fin 2 ↪ Fin (qA + qB + qB) := (placedSwapBit qA qB r).wires
  have hw0 : w 0 = ⟨qA + r.val, by omega⟩ := rfl
  have hw1 : w 1 = ⟨qA + qB + r.val, by omega⟩ := rfl
  have hswap : ∀ b₁ b₂ : Fin 2 → Bool,
      (swapGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) b₁ b₂ =
        if b₁ 0 = b₂ 1 ∧ b₁ 1 = b₂ 0 then 1 else 0 := by
    intro b₁ b₂
    simp only [swapGate, Cslib.Quantum.Gate.ofInvolutive, Cslib.Quantum.Gate.ofPerm_apply]
    change (if b₁ = (fun i : Fin 2 ↦ b₂ ⟨1 - i.val, by omega⟩) then (1 : ℂ) else 0) = _
    have hiff : b₁ = (fun i : Fin 2 ↦ b₂ ⟨1 - i.val, by omega⟩) ↔ b₁ 0 = b₂ 1 ∧ b₁ 1 = b₂ 0 := by
      constructor
      · intro h; rw [h]; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
    rw [if_congr hiff rfl rfl]
  change (if ∀ j, (¬∃ i : Fin 2, w i = j) → y j = x j then
      (swapGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (y ∘ w) (x ∘ w)
    else 0) = _
  rw [hswap]
  have hiff : ((∀ j, (¬∃ i : Fin 2, w i = j) → y j = x j) ∧
      ((y ∘ w) 0 = (x ∘ w) 1 ∧ (y ∘ w) 1 = (x ∘ w) 0)) ↔
      y = swapBitFun qA qB r x := by
    constructor
    · rintro ⟨hoff, h0, h1⟩
      funext k
      unfold swapBitFun
      by_cases hk0 : k.val = qA + r.val
      · simp only [hk0, ↓reduceIte]
        have hk : k = w 0 := Fin.ext hk0
        rw [hk]; exact h0
      · simp only [hk0, ↓reduceIte]
        by_cases hk1 : k.val = qA + qB + r.val
        · simp only [hk1, ↓reduceIte]
          have hk : k = w 1 := Fin.ext hk1
          rw [hk]; exact h1
        · simp only [hk1, ↓reduceIte]
          refine hoff k fun ⟨i, hi⟩ ↦ ?_
          fin_cases i
          · exact hk0 (congrArg Fin.val hi).symm
          · exact hk1 (congrArg Fin.val hi).symm
    · intro hy
      subst hy
      refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
      · unfold swapBitFun
        have h0 : j.val ≠ qA + r.val := fun h ↦ hj ⟨0, Fin.ext h.symm⟩
        have h1 : j.val ≠ qA + qB + r.val := fun h ↦ hj ⟨1, Fin.ext h.symm⟩
        simp [h0, h1]
      · simp only [Function.comp_apply, hw0, hw1, swapBitFun, ↓reduceIte]
      · have hne : qA + qB + r.val ≠ qA + r.val := by omega
        simp only [Function.comp_apply, hw0, hw1, swapBitFun, hne, ↓reduceIte]
  split_ifs with h1 h2 h3 h4 h5
  · rfl
  · exact absurd (hiff.mp ⟨h1, h2⟩) h3
  · exact absurd (hiff.mpr h4).2 h2
  · rfl
  · exact absurd (hiff.mpr h5).1 h1
  · rfl

/-- `swapRegisterCircuit qA qB` swaps the `B` and `B'` registers bit-by-bit. -/
private theorem swapRegisterCircuit_matrix_apply (qA qB : ℕ)
    (y x : Fin (qA + qB + qB) → Bool) :
    ((swapRegisterCircuit qA qB).matrix : Matrix _ _ ℂ) y x =
      gslwSwap (Fin qA → Bool) (Fin qB → Bool) (splitABB qA qB y) (splitABB qA qB x) := by
  -- Prove by induction on `k ≤ qB` for the prefix of the first `k` SWAP gates
  have hprefix : ∀ (k : ℕ) (hk : k ≤ qB) (y x : Fin (qA + qB + qB) → Bool),
      ((Cslib.Quantum.Circuit.matrix
        ((List.finRange k).map fun r ↦ placedSwapBit qA qB ⟨r.val, by omega⟩) : Matrix _ _ ℂ) y x) =
        if (∀ i : Fin qA, y ⟨i.val, by omega⟩ = x ⟨i.val, by omega⟩) ∧
           (∀ r : Fin qB, r.val < k →
             y ⟨qA + r.val, by omega⟩ = x ⟨qA + qB + r.val, by omega⟩ ∧
             y ⟨qA + qB + r.val, by omega⟩ = x ⟨qA + r.val, by omega⟩) ∧
           (∀ r : Fin qB, k ≤ r.val →
             y ⟨qA + r.val, by omega⟩ = x ⟨qA + r.val, by omega⟩ ∧
             y ⟨qA + qB + r.val, by omega⟩ = x ⟨qA + qB + r.val, by omega⟩)
        then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro _ y x
      simp only [List.finRange_zero, List.map_nil, Cslib.Quantum.Circuit.matrix_nil,
        OneMemClass.coe_one, Matrix.one_apply, Nat.not_lt_zero, false_implies, implies_true,
        Nat.zero_le, true_implies, true_and]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro rfl; exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩⟩
      · rintro ⟨ha, hb⟩
        funext j
        by_cases hj1 : j.val < qA
        · exact ha ⟨j.val, hj1⟩
        · by_cases hj2 : j.val < qA + qB
          · have h := (hb ⟨j.val - qA, by omega⟩).1
            convert h using 2 <;> ext <;> dsimp <;> omega
          · have h := (hb ⟨j.val - (qA + qB), by omega⟩).2
            convert h using 2 <;> ext <;> dsimp <;> omega
    | succ k ih =>
      intro hk y x
      rw [List.finRange_succ_last, List.map_append, List.map_singleton,
        Cslib.Quantum.Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
      have hlast : ∀ z : Fin (qA + qB + qB) → Bool,
          ((Cslib.Quantum.Circuit.matrix
            [placedSwapBit qA qB ⟨(Fin.last k).val, by omega⟩] : Matrix _ _ ℂ) y z) =
            if z = swapBitFun qA qB ⟨k, by omega⟩ y then 1 else 0 := by
        intro z
        have hfin : (⟨(Fin.last k).val, by omega⟩ : Fin qB) = ⟨k, by omega⟩ :=
          Fin.ext (Fin.val_last k)
        rw [hfin]
        simp only [Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul,
          placedSwapBit_matrix_apply]
        refine if_congr ?_ rfl rfl
        constructor
        · intro hy; subst hy; exact (swapBitFun_involutive qA qB ⟨k, by omega⟩ z).symm
        · intro hz; subst hz; exact (swapBitFun_involutive qA qB ⟨k, by omega⟩ y).symm
      simp only [hlast, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        List.map_map]
      have hcast : ((fun r : Fin (k + 1) ↦ placedSwapBit qA qB ⟨r.val, by omega⟩) ∘ Fin.castSucc) =
          (fun r : Fin k ↦ placedSwapBit qA qB ⟨r.val, by omega⟩) := by
        funext r; rfl
      rw [hcast, ih (by omega)]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨ha, hlt, hge⟩
        refine ⟨fun i ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · have hi := ha i
          have h1 : i.val ≠ qA + k := by omega
          have h2 : i.val ≠ qA + qB + k := by omega
          simpa [swapBitFun, h1, h2] using hi
        · by_cases hrk : r.val < k
          · have hr' := hlt r hrk
            have hr_ne : r.val ≠ k := by omega
            have h2 : qA + r.val ≠ qA + qB + k := by omega
            have h3 : qA + qB + r.val ≠ qA + k := by omega
            simpa [swapBitFun, hr_ne, h2, h3] using hr'
          · have hr_eq : r.val = k := by omega
            have hr' := hge r (by omega)
            have h1 : qA + r.val = qA + k := by omega
            have h2 : qA + qB + k ≠ qA + k := by omega
            have h3 : qA + qB + r.val = qA + qB + k := by omega
            simp only [swapBitFun, h1, h3, h2, ↓reduceIte] at hr'
            refine ⟨?_, ?_⟩
            · exact (congrArg y (Fin.ext (by dsimp; omega))).trans
                (hr'.2.trans (congrArg x (Fin.ext (by dsimp; omega))))
            · exact (congrArg y (Fin.ext (by dsimp; omega))).trans
                (hr'.1.trans (congrArg x (Fin.ext (by dsimp; omega))))
        · have hr' := hge r (by omega)
          have hr_ne : r.val ≠ k := by omega
          have h2 : qA + r.val ≠ qA + qB + k := by omega
          have h3 : qA + qB + r.val ≠ qA + k := by omega
          simpa [swapBitFun, hr_ne, h2, h3] using hr'
      · rintro ⟨ha, hlt, hge⟩
        refine ⟨fun i ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · have h1 : i.val ≠ qA + k := by omega
          have h2 : i.val ≠ qA + qB + k := by omega
          simpa [swapBitFun, h1, h2] using ha i
        · have hr_ne : r.val ≠ k := by omega
          have h2 : qA + r.val ≠ qA + qB + k := by omega
          have h3 : qA + qB + r.val ≠ qA + k := by omega
          simpa [swapBitFun, hr_ne, h2, h3] using hlt r (by omega)
        · by_cases hr_eq : r.val = k
          · have hr' := hlt r (by omega)
            have h1 : qA + r.val = qA + k := by omega
            have h2 : qA + qB + k ≠ qA + k := by omega
            have h3 : qA + qB + r.val = qA + qB + k := by omega
            simp only [swapBitFun, h1, h3, h2, ↓reduceIte]
            refine ⟨?_, ?_⟩
            · exact (congrArg y (Fin.ext (by dsimp; omega))).trans
                (hr'.2.trans (congrArg x (Fin.ext (by dsimp; omega))))
            · exact (congrArg y (Fin.ext (by dsimp; omega))).trans
                (hr'.1.trans (congrArg x (Fin.ext (by dsimp; omega))))
          · have hr_ne : r.val ≠ k := hr_eq
            have h2 : qA + r.val ≠ qA + qB + k := by omega
            have h3 : qA + qB + r.val ≠ qA + k := by omega
            simpa [swapBitFun, hr_ne, h2, h3] using hge r (by omega)
  have hlist : swapRegisterCircuit qA qB =
      (List.finRange qB).map fun r ↦ placedSwapBit qA qB ⟨r.val, r.isLt⟩ := by
    simp [swapRegisterCircuit, List.ofFn_eq_map]
  rw [hlist, hprefix qB le_rfl]
  simp only [gslwSwap, Matrix.of_apply, splitABB, splitAB, leftRegisterEmb, Equiv.coe_fn_mk,
    Function.comp_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨ha, hlt, _⟩
    refine ⟨funext ha, funext fun r ↦ (hlt r r.isLt).1, funext fun r ↦ (hlt r r.isLt).2⟩
  · rintro ⟨ha, hb1, hb2⟩
    refine ⟨fun i ↦ congrFun ha i, fun r _ ↦ ⟨congrFun hb1 r, congrFun hb2 r⟩,
      fun r hr ↦ absurd r.isLt (not_lt.mpr hr)⟩

/-- **Qubit-Circuit Realization of Lemma 1** (`\label{lemma: improveddme}`, `main.tex:125–128`):
Given any quantum circuit `C` on `qA + qB` qubits preparing `|Φ⟩ = C.run 0` with reduced density
matrix `ρ = Tr_A |Φ⟩⟨Φ|` on `qB` qubits (dimension `n = 2 ^ qB`), the explicit circuit
`gslwCircuit qA qB C` on `qA + qB + qB` qubits has exact gate count `2 * C.length + qB`
(`O(T_U + log n)`) and its unitary matrix (under `splitABB`) is an exact unitary block encoding
of `ρ`. -/
theorem lemma_improveddme_circuit (qA qB : ℕ) (C : Cslib.Quantum.Circuit (qA + qB)) :
    (gslwCircuit qA qB C).length = 2 * C.length + qB ∧
      IsBlockEncoding
        (Matrix.reindex (splitABB qA qB) (splitABB qA qB)
          ((gslwCircuit qA qB C).matrix : Matrix _ _ ℂ))
        (fun _ ↦ false, fun _ ↦ false)
        (Cslib.Quantum.partialTraceLeft
          (Cslib.Quantum.pureState
            ((Matrix.reindex (splitAB qA qB) (splitAB qA qB)
              (C.matrix : Matrix _ _ ℂ)).toEuclideanLin
              (Cslib.Quantum.ket (fun _ ↦ false, fun _ ↦ false))))) := by
  refine ⟨?_, ?_⟩
  · simp [gslwCircuit, Cslib.Quantum.Circuit.mapWires]; omega
  · set U : Matrix ((Fin qA → Bool) × (Fin qB → Bool)) ((Fin qA → Bool) × (Fin qB → Bool)) ℂ :=
      Matrix.reindex (splitAB qA qB) (splitAB qA qB) (C.matrix : Matrix _ _ ℂ)
    have hU : U ∈ Matrix.unitaryGroup _ ℂ :=
      reindex_mem_unitaryGroup (splitAB qA qB) C.matrix.2
    have hmat_eq : Matrix.reindex (splitABB qA qB) (splitABB qA qB)
        ((gslwCircuit qA qB C).matrix : Matrix _ _ ℂ) = gslwBlockEncoding U := by
      -- Express each of the three factors after reindexing via `splitABB`
      have hmap : ∀ (D : Cslib.Quantum.Circuit (qA + qB)),
          Matrix.reindex (splitABB qA qB) (splitABB qA qB)
            ((D.mapWires (leftRegisterEmb qA qB)).matrix : Matrix _ _ ℂ) =
          (Matrix.reindex (splitAB qA qB) (splitAB qA qB) (D.matrix : Matrix _ _ ℂ)) ⊗ₖ
            (1 : Matrix (Fin qB → Bool) (Fin qB → Bool) ℂ) := by
        intro D
        ext ⟨ab₁, b₁⟩ ⟨ab₂, b₂⟩
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
          Cslib.Quantum.Circuit.matrix_mapWires, Matrix.kroneckerMap_apply, Matrix.one_apply]
        have hcomp_emb : ∀ (p : ((Fin qA → Bool) × (Fin qB → Bool)) × (Fin qB → Bool)),
            ((splitABB qA qB).symm p) ∘ leftRegisterEmb qA qB = (splitAB qA qB).symm p.1 := by
          intro p
          funext i
          simp only [Function.comp_apply, splitABB, Equiv.coe_fn_symm_mk, leftRegisterEmb_val,
            i.isLt, ↓reduceDIte, Fin.eta]
        have hagree : Cslib.Quantum.AgreeOff (leftRegisterEmb qA qB)
            ((splitABB qA qB).symm (ab₁, b₁)) ((splitABB qA qB).symm (ab₂, b₂)) ↔ b₁ = b₂ := by
          constructor
          · intro h
            funext j
            have hj : ∀ i : Fin (qA + qB), leftRegisterEmb qA qB i ≠
              ⟨qA + qB + j.val, by omega⟩ := by
              intro i hi
              have hi_lt := i.isLt
              have hval : i.val = qA + qB + j.val := by
                simpa only [leftRegisterEmb_val] using congrArg Fin.val hi
              omega
            have hval := h ⟨qA + qB + j.val, by omega⟩ hj
            have hnot : ¬(qA + qB + j.val < qA + qB) := by omega
            simpa [splitABB, hnot] using hval
          · intro hb j hj
            subst hb
            have hnot : ¬(j.val < qA + qB) := by
              intro hlt
              exact hj ⟨j.val, hlt⟩ (Fin.ext rfl)
            simp [splitABB, hnot]
        rw [hcomp_emb, hcomp_emb]
        by_cases hb : b₁ = b₂
        · subst hb
          simp only [hagree.mpr rfl, ↓reduceIte, mul_one]
        · have hnot : ¬Cslib.Quantum.AgreeOff (leftRegisterEmb qA qB)
              ((splitABB qA qB).symm (ab₁, b₁)) ((splitABB qA qB).symm (ab₂, b₂)) :=
            fun h ↦ hb (hagree.mp h)
          simp only [hnot, hb, ↓reduceIte, mul_zero]
      have hswap : Matrix.reindex (splitABB qA qB) (splitABB qA qB)
          ((swapRegisterCircuit qA qB).matrix : Matrix _ _ ℂ) =
          gslwSwap (Fin qA → Bool) (Fin qB → Bool) := by
        ext p q
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, swapRegisterCircuit_matrix_apply,
          Equiv.apply_symm_apply]
      unfold gslwCircuit gslwBlockEncoding
      simp only [Cslib.Quantum.Circuit.matrix_append, Submonoid.coe_mul, reindex_mul]
      rw [hmap (circuitAdjoint C), hswap, hmap C, circuitAdjoint_matrix,
        Matrix.conjTranspose_reindex, mul_assoc]
    rw [hmat_eq]
    exact lemma_improveddme U hU (fun _ ↦ false) (fun _ ↦ false)

/-! ### Lemma 3 (Camps–Van Beeumen 2020): Tensor Product of Block Encodings -/

/-- Regrouping equivalence `((α₁ × α₂) × (σ₁ × σ₂)) ≃ (α₁ × σ₁) × (α₂ × σ₂)` for binary tensor
product block encodings. -/
def regroupTwo (α₁ α₂ σ₁ σ₂ : Type*) :
    ((α₁ × α₂) × (σ₁ × σ₂)) ≃ (α₁ × σ₁) × (α₂ × σ₂) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact unitary block encoding of `M₁ ⊗ₖ M₂` obtained by regrouping `U₁ ⊗ₖ U₂`. -/
def tensorBlockEncoding₂ {α₁ α₂ σ₁ σ₂ : Type*}
    (U₁ : Matrix (α₁ × σ₁) (α₁ × σ₁) ℂ) (U₂ : Matrix (α₂ × σ₂) (α₂ × σ₂) ℂ) :
    Matrix ((α₁ × α₂) × (σ₁ × σ₂)) ((α₁ × α₂) × (σ₁ × σ₂)) ℂ :=
  Matrix.reindex (regroupTwo α₁ α₂ σ₁ σ₂).symm (regroupTwo α₁ α₂ σ₁ σ₂).symm (U₁ ⊗ₖ U₂)

/-- Binary case of **Lemma 3** (`main.tex:139–141`, Camps–Van Beeumen 2020): given exact unitary
block encodings `U₁` of `M₁` and `U₂` of `M₂`, `tensorBlockEncoding₂ U₁ U₂` is an exact unitary
block encoding of `M₁ ⊗ₖ M₂`. -/
theorem isBlockEncoding_tensor₂ {α₁ α₂ σ₁ σ₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype σ₁] [Fintype σ₂]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq σ₁] [DecidableEq σ₂]
    {U₁ : Matrix (α₁ × σ₁) (α₁ × σ₁) ℂ} {a₁ : α₁} {M₁ : Matrix σ₁ σ₁ ℂ}
    {U₂ : Matrix (α₂ × σ₂) (α₂ × σ₂) ℂ} {a₂ : α₂} {M₂ : Matrix σ₂ σ₂ ℂ}
    (h₁ : IsBlockEncoding U₁ a₁ M₁) (h₂ : IsBlockEncoding U₂ a₂ M₂) :
    IsBlockEncoding (tensorBlockEncoding₂ U₁ U₂) (a₁, a₂) (M₁ ⊗ₖ M₂) := by
  refine ⟨?_, ?_⟩
  · exact reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup h₁.unitary h₂.unitary)
  · rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [tensorBlockEncoding₂, Matrix.reindex_apply, Matrix.submatrix_apply,
      regroupTwo, Equiv.symm_symm, Equiv.coe_fn_mk,
      Matrix.kroneckerMap_apply, h₁.block_eq, h₂.block_eq]

/-- General `m`-fold tensor (Kronecker) product of square matrices `{M_i}_{i : Fin m}`. -/
def piTensorMatrix {m : ℕ} {ι : Fin m → Type*}
    (M : ∀ i : Fin m, Matrix (ι i) (ι i) ℂ) :
    Matrix (∀ i : Fin m, ι i) (∀ i : Fin m, ι i) ℂ :=
  Matrix.of fun x y ↦ ∏ i : Fin m, M i (x i) (y i)

/-- The `m`-fold tensor product of unitary matrices is unitary. -/
theorem piTensorMatrix_mem_unitaryGroup {m : ℕ} {ι : Fin m → Type*}
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (U : ∀ i : Fin m, Matrix (ι i) (ι i) ℂ)
    (hU : ∀ i : Fin m, U i ∈ Matrix.unitaryGroup (ι i) ℂ) :
    piTensorMatrix U ∈ Matrix.unitaryGroup (∀ i : Fin m, ι i) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    piTensorMatrix, Matrix.of_apply, Matrix.one_apply]
  have hprod : ∀ z : ∀ i : Fin m, ι i,
      (∏ i : Fin m, U i (x i) (z i)) * star (∏ i : Fin m, U i (y i) (z i)) =
        ∏ i : Fin m, (U i (x i) (z i) * star (U i (y i) (z i))) := by
    intro z
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i z ↦ U i (x i) z * star (U i (y i) z))]
  have hfactor : ∀ i : Fin m,
      (∑ z : ι i, U i (x i) z * star (U i (y i) z)) = if x i = y i then 1 else 0 := by
    intro i
    have hi := Matrix.mem_unitaryGroup_iff.mp (hU i)
    have hentry := congrFun (congrFun hi (x i)) (y i)
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] using hentry
  simp_rw [hfactor]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin m, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])

/-- Regrouping equivalence `((∀ i, α i) × (∀ i, σ i)) ≃ (∀ i, α i × σ i)` for `m`-fold tensor
product block encodings. -/
def regroupPi {m : ℕ} (α σ : Fin m → Type*) :
    ((∀ i : Fin m, α i) × (∀ i : Fin m, σ i)) ≃ (∀ i : Fin m, α i × σ i) where
  toFun p i := (p.1 i, p.2 i)
  invFun q := (fun i ↦ (q i).1, fun i ↦ (q i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact unitary block encoding of `⨂_{i=1}^m M_i` constructed from exact unitary block encodings
`{U_i}_{i=1}^m`. -/
def tensorBlockEncodingPi {m : ℕ} {α σ : Fin m → Type*}
    (U : ∀ i : Fin m, Matrix (α i × σ i) (α i × σ i) ℂ) :
    Matrix ((∀ i : Fin m, α i) × (∀ i : Fin m, σ i))
      ((∀ i : Fin m, α i) × (∀ i : Fin m, σ i)) ℂ :=
  Matrix.reindex (regroupPi α σ).symm (regroupPi α σ).symm (piTensorMatrix U)

/-- **Lemma 3** (`main.tex:139–141`, Camps–Van Beeumen 2020): given exact unitary block encodings
`{U_i}_{i : Fin m}` of operators `{M_i}_{i : Fin m}`, `tensorBlockEncodingPi U` is an exact unitary
block encoding of the `m`-fold tensor product `piTensorMatrix M`, using each `U_i` exactly once. -/
theorem lemma_camps_tensor_blockEncoding {m : ℕ} {α σ : Fin m → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (σ i)]
    [∀ i, DecidableEq (α i)] [∀ i, DecidableEq (σ i)]
    (U : ∀ i : Fin m, Matrix (α i × σ i) (α i × σ i) ℂ)
    (a : ∀ i : Fin m, α i)
    (M : ∀ i : Fin m, Matrix (σ i) (σ i) ℂ)
    (hU : ∀ i : Fin m, IsBlockEncoding (U i) (a i) (M i)) :
    IsBlockEncoding (tensorBlockEncodingPi U) a (piTensorMatrix M) := by
  refine ⟨?_, ?_⟩
  · exact reindex_mem_unitaryGroup _
      (piTensorMatrix_mem_unitaryGroup U fun i ↦ (hU i).unitary)
  · intro x y
    simp only [tensorBlockEncodingPi, Matrix.reindex_apply, Matrix.submatrix_apply,
      regroupPi, Equiv.symm_symm, Equiv.coe_fn_mk,
      piTensorMatrix, Matrix.of_apply]
    refine Finset.prod_congr rfl fun i _ ↦ (hU i).block_eq (x i) (y i)

/-- Disjoint wire embedding placing circuit 1 (`a₁ + s₁` qubits) onto ancillas `0 .. a₁ - 1` and
system wires `(a₁ + a₂) .. (a₁ + a₂ + s₁ - 1)`. -/
def tensorEmbLeft (a₁ a₂ s₁ s₂ : ℕ) : Fin (a₁ + s₁) ↪ Fin ((a₁ + a₂) + (s₁ + s₂)) :=
  ⟨fun i ↦ if h : i.val < a₁ then ⟨i.val, by omega⟩ else ⟨a₂ + i.val, by omega⟩, by
    intro i j h
    ext
    by_cases hi : i.val < a₁ <;> by_cases hj : j.val < a₁ <;>
      simp only [hi, hj, ↓reduceDIte, Fin.mk.injEq] at h <;> omega⟩

/-- Disjoint wire embedding placing circuit 2 (`a₂ + s₂` qubits) onto ancillas `a₁ .. a₁ + a₂ - 1`
and system wires `(a₁ + a₂ + s₁) .. (a₁ + a₂ + s₁ + s₂ - 1)`. -/
def tensorEmbRight (a₁ a₂ s₁ s₂ : ℕ) : Fin (a₂ + s₂) ↪ Fin ((a₁ + a₂) + (s₁ + s₂)) :=
  ⟨fun i ↦ if h : i.val < a₂ then ⟨a₁ + i.val, by omega⟩ else ⟨a₁ + s₁ + i.val, by omega⟩, by
    intro i j h
    ext
    by_cases hi : i.val < a₂ <;> by_cases hj : j.val < a₂ <;>
      simp only [hi, hj, ↓reduceDIte, Fin.mk.injEq] at h <;> omega⟩

private theorem tensorEmbLeft_val (a₁ a₂ s₁ s₂ : ℕ) (i : Fin (a₁ + s₁)) :
    (tensorEmbLeft a₁ a₂ s₁ s₂ i).val = if i.val < a₁ then i.val else a₂ + i.val := by
  by_cases h : i.val < a₁ <;> simp [tensorEmbLeft, h]

private theorem tensorEmbRight_val (a₁ a₂ s₁ s₂ : ℕ) (i : Fin (a₂ + s₂)) :
    (tensorEmbRight a₁ a₂ s₁ s₂ i).val = if i.val < a₂ then a₁ + i.val else a₁ + s₁ + i.val := by
  by_cases h : i.val < a₂ <;> simp [tensorEmbRight, h]

/-- Qubit-circuit realization of the binary tensor product block encoding (`Cslib.Quantum.Circuit`):
places `C₁` and `C₂` on disjoint ancilla/system wire blocks using a single copy of each circuit. -/
def tensorBlockEncodingCircuit {a₁ a₂ s₁ s₂ : ℕ}
    (C₁ : Cslib.Quantum.Circuit (a₁ + s₁)) (C₂ : Cslib.Quantum.Circuit (a₂ + s₂)) :
    Cslib.Quantum.Circuit ((a₁ + a₂) + (s₁ + s₂)) :=
  C₁.mapWires (tensorEmbLeft a₁ a₂ s₁ s₂) ++ C₂.mapWires (tensorEmbRight a₁ a₂ s₁ s₂)

/-- `tensorBlockEncodingCircuit C₁ C₂` uses each circuit once, with total gate count
`C₁.length + C₂.length`. -/
@[simp]
theorem tensorBlockEncodingCircuit_length {a₁ a₂ s₁ s₂ : ℕ}
    (C₁ : Cslib.Quantum.Circuit (a₁ + s₁)) (C₂ : Cslib.Quantum.Circuit (a₂ + s₂)) :
    (tensorBlockEncodingCircuit C₁ C₂).length = C₁.length + C₂.length := by
  simp [tensorBlockEncodingCircuit, Cslib.Quantum.Circuit.mapWires]

/-- Canonical register splitting `Fin ((a₁ + a₂) + (s₁ + s₂)) → Bool` into
`((Fin a₁ → Bool) × (Fin a₂ → Bool)) × ((Fin s₁ → Bool) × (Fin s₂ → Bool))`. -/
def splitTensorRegs (a₁ a₂ s₁ s₂ : ℕ) :
    (Fin ((a₁ + a₂) + (s₁ + s₂)) → Bool) ≃
      ((Fin a₁ → Bool) × (Fin a₂ → Bool)) × ((Fin s₁ → Bool) × (Fin s₂ → Bool)) where
  toFun x :=
    ((fun i ↦ x ⟨i.val, by omega⟩, fun i ↦ x ⟨a₁ + i.val, by omega⟩),
     (fun i ↦ x ⟨a₁ + a₂ + i.val, by omega⟩, fun i ↦ x ⟨a₁ + a₂ + s₁ + i.val, by omega⟩))
  invFun p k :=
    if h1 : k.val < a₁ then p.1.1 ⟨k.val, h1⟩
    else if h2 : k.val < a₁ + a₂ then p.1.2 ⟨k.val - a₁, by omega⟩
    else if h3 : k.val < a₁ + a₂ + s₁ then p.2.1 ⟨k.val - (a₁ + a₂), by omega⟩
    else p.2.2 ⟨k.val - (a₁ + a₂ + s₁), by omega⟩
  left_inv x := by
    funext k
    by_cases h1 : k.val < a₁
    · simp [h1]
    · by_cases h2 : k.val < a₁ + a₂
      · simp only [h1, h2, ↓reduceDIte]; congr 1; ext; dsimp; omega
      · by_cases h3 : k.val < a₁ + a₂ + s₁
        · simp only [h1, h2, h3, ↓reduceDIte]; congr 1; ext; dsimp; omega
        · simp only [h1, h2, h3, ↓reduceDIte]; congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · funext i; simp [i.isLt]
    · funext i
      have h1 : ¬(a₁ + i.val < a₁) := by omega
      have h2 : a₁ + i.val < a₁ + a₂ := by omega
      simp only [h1, h2, ↓reduceDIte]; congr 1; ext; dsimp; omega
    · funext i
      have h1 : ¬(a₁ + a₂ + i.val < a₁) := by omega
      have h2 : ¬(a₁ + a₂ + i.val < a₁ + a₂) := by omega
      have h3 : a₁ + a₂ + i.val < a₁ + a₂ + s₁ := by omega
      simp only [h1, h2, h3, ↓reduceDIte]; congr 1; ext; dsimp; omega
    · funext i
      have h1 : ¬(a₁ + a₂ + s₁ + i.val < a₁) := by omega
      have h2 : ¬(a₁ + a₂ + s₁ + i.val < a₁ + a₂) := by omega
      have h3 : ¬(a₁ + a₂ + s₁ + i.val < a₁ + a₂ + s₁) := by omega
      simp only [h1, h2, h3, ↓reduceDIte]; congr 1; ext; dsimp; omega

/-- **Qubit-Circuit Realization of Lemma 3** (`main.tex:139–141`, Camps–Van Beeumen 2020):
If `C₁` and `C₂` are circuits whose matrices (under `splitAB`) block-encode `M₁` and `M₂`, then
`tensorBlockEncodingCircuit C₁ C₂` has gate count `C₁.length + C₂.length` and its unitary matrix
(under `splitTensorRegs`) is an exact unitary block encoding of `M₁ ⊗ₖ M₂`. -/
theorem lemma_camps_tensor_circuit {a₁ a₂ s₁ s₂ : ℕ}
    (C₁ : Cslib.Quantum.Circuit (a₁ + s₁)) (C₂ : Cslib.Quantum.Circuit (a₂ + s₂))
    {M₁ : Matrix (Fin s₁ → Bool) (Fin s₁ → Bool) ℂ}
    {M₂ : Matrix (Fin s₂ → Bool) (Fin s₂ → Bool) ℂ}
    (h₁ : IsBlockEncoding
      (Matrix.reindex (splitAB a₁ s₁) (splitAB a₁ s₁) (C₁.matrix : Matrix _ _ ℂ))
      (fun _ ↦ false) M₁)
    (h₂ : IsBlockEncoding
      (Matrix.reindex (splitAB a₂ s₂) (splitAB a₂ s₂) (C₂.matrix : Matrix _ _ ℂ))
      (fun _ ↦ false) M₂) :
    (tensorBlockEncodingCircuit C₁ C₂).length = C₁.length + C₂.length ∧
      IsBlockEncoding
        (Matrix.reindex (splitTensorRegs a₁ a₂ s₁ s₂) (splitTensorRegs a₁ a₂ s₁ s₂)
          ((tensorBlockEncodingCircuit C₁ C₂).matrix : Matrix _ _ ℂ))
        (fun _ ↦ false, fun _ ↦ false) (M₁ ⊗ₖ M₂) := by
  refine ⟨tensorBlockEncodingCircuit_length C₁ C₂, ?_⟩
  have hmat : Matrix.reindex (splitTensorRegs a₁ a₂ s₁ s₂) (splitTensorRegs a₁ a₂ s₁ s₂)
      ((tensorBlockEncodingCircuit C₁ C₂).matrix : Matrix _ _ ℂ) =
      tensorBlockEncoding₂
        (Matrix.reindex (splitAB a₁ s₁) (splitAB a₁ s₁) (C₁.matrix : Matrix _ _ ℂ))
        (Matrix.reindex (splitAB a₂ s₂) (splitAB a₂ s₂) (C₂.matrix : Matrix _ _ ℂ)) := by
    ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩
    simp only [tensorBlockEncodingCircuit, Cslib.Quantum.Circuit.matrix_append, Submonoid.coe_mul,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Cslib.Quantum.Circuit.matrix_mapWires, tensorBlockEncoding₂, regroupTwo,
      Equiv.symm_symm, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply]
    -- The unique intermediate bitstring `z` agreeing with left off `embR` and right off `embL`
    let z₀ := (splitTensorRegs a₁ a₂ s₁ s₂).symm ((x₁, u₂), (y₁, v₂))
    have hcompL : ∀ (p : ((Fin a₁ → Bool) × (Fin a₂ → Bool)) × ((Fin s₁ → Bool) × (Fin s₂ → Bool))),
        ((splitTensorRegs a₁ a₂ s₁ s₂).symm p) ∘ tensorEmbLeft a₁ a₂ s₁ s₂ =
          (splitAB a₁ s₁).symm (p.1.1, p.2.1) := by
      intro p
      funext i
      by_cases hi : i.val < a₁
      · simp only [Function.comp_apply, splitTensorRegs, splitAB, Equiv.coe_fn_symm_mk,
          tensorEmbLeft_val, hi, ↓reduceIte, ↓reduceDIte]
      · have h1 : ¬(a₂ + i.val < a₁) := by omega
        have h2 : ¬(a₂ + i.val < a₁ + a₂) := by omega
        have h3 : a₂ + i.val < a₁ + a₂ + s₁ := by omega
        simp only [Function.comp_apply, splitTensorRegs, splitAB, Equiv.coe_fn_symm_mk,
          tensorEmbLeft_val, hi, ↓reduceIte, h1, h2, h3, ↓reduceDIte]
        exact congrArg p.2.1 (Fin.ext (by dsimp; omega))
    have hcompR : ∀ (p : ((Fin a₁ → Bool) × (Fin a₂ → Bool)) × ((Fin s₁ → Bool) × (Fin s₂ → Bool))),
        ((splitTensorRegs a₁ a₂ s₁ s₂).symm p) ∘ tensorEmbRight a₁ a₂ s₁ s₂ =
          (splitAB a₂ s₂).symm (p.1.2, p.2.2) := by
      intro p
      funext i
      by_cases hi : i.val < a₂
      · have h1 : ¬(a₁ + i.val < a₁) := by omega
        have h2 : a₁ + i.val < a₁ + a₂ := by omega
        simp only [Function.comp_apply, splitTensorRegs, splitAB, Equiv.coe_fn_symm_mk,
          tensorEmbRight_val, hi, ↓reduceIte, h1, h2, ↓reduceDIte]
        exact congrArg p.1.2 (Fin.ext (by dsimp; omega))
      · have h1 : ¬(a₁ + s₁ + i.val < a₁) := by omega
        have h2 : ¬(a₁ + s₁ + i.val < a₁ + a₂) := by omega
        have h3 : ¬(a₁ + s₁ + i.val < a₁ + a₂ + s₁) := by omega
        simp only [Function.comp_apply, splitTensorRegs, splitAB, Equiv.coe_fn_symm_mk,
          tensorEmbRight_val, hi, ↓reduceIte, h1, h2, h3, ↓reduceDIte]
        exact congrArg p.2.2 (Fin.ext (by dsimp; omega))
    have huniq : ∀ z : Fin ((a₁ + a₂) + (s₁ + s₂)) → Bool,
        (Cslib.Quantum.AgreeOff (tensorEmbRight a₁ a₂ s₁ s₂)
            ((splitTensorRegs a₁ a₂ s₁ s₂).symm ((x₁, x₂), (y₁, y₂))) z ∧
         Cslib.Quantum.AgreeOff (tensorEmbLeft a₁ a₂ s₁ s₂) z
            ((splitTensorRegs a₁ a₂ s₁ s₂).symm ((u₁, u₂), (v₁, v₂)))) ↔ z = z₀ := by
      intro z
      constructor
      · rintro ⟨hR, hL⟩
        funext k
        by_cases h1 : k.val < a₁
        · have hnotR : ∀ i, tensorEmbRight a₁ a₂ s₁ s₂ i ≠ k := by
            intro i hi; have := congrArg Fin.val hi
            by_cases hi2 : i.val < a₂ <;> simp [tensorEmbRight, hi2] at this <;> omega
          simpa only [z₀, splitTensorRegs, Equiv.coe_fn_symm_mk, h1, ↓reduceDIte] using
            (hR k hnotR).symm
        · by_cases h2 : k.val < a₁ + a₂
          · have hnotL : ∀ i, tensorEmbLeft a₁ a₂ s₁ s₂ i ≠ k := by
              intro i hi; have := congrArg Fin.val hi
              by_cases hi1 : i.val < a₁ <;> simp [tensorEmbLeft, hi1] at this <;> omega
            simpa only [z₀, splitTensorRegs, Equiv.coe_fn_symm_mk, h1, h2, ↓reduceDIte] using
              hL k hnotL
          · by_cases h3 : k.val < a₁ + a₂ + s₁
            · have hnotR : ∀ i, tensorEmbRight a₁ a₂ s₁ s₂ i ≠ k := by
                intro i hi; have := congrArg Fin.val hi
                by_cases hi2 : i.val < a₂ <;> simp [tensorEmbRight, hi2] at this <;> omega
              simpa only [z₀, splitTensorRegs, Equiv.coe_fn_symm_mk, h1, h2, h3, ↓reduceDIte] using
                (hR k hnotR).symm
            · have hnotL : ∀ i, tensorEmbLeft a₁ a₂ s₁ s₂ i ≠ k := by
                intro i hi; have := congrArg Fin.val hi
                by_cases hi1 : i.val < a₁ <;> simp [tensorEmbLeft, hi1] at this <;> omega
              simpa only [z₀, splitTensorRegs, Equiv.coe_fn_symm_mk, h1, h2, h3, ↓reduceDIte] using
                hL k hnotL
      · intro hz
        subst hz
        refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · by_cases h1 : k.val < a₁
          · simp [z₀, splitTensorRegs, h1]
          · by_cases h2 : k.val < a₁ + a₂
            · exfalso; exact hk ⟨k.val - a₁, by omega⟩ (by
                ext; simp [tensorEmbRight, show k.val - a₁ < a₂ by omega]; omega)
            · by_cases h3 : k.val < a₁ + a₂ + s₁
              · simp [z₀, splitTensorRegs, h1, h2, h3]
              · exfalso; exact hk ⟨k.val - (a₁ + s₁), by omega⟩ (by
                  ext; simp [tensorEmbRight, show ¬(k.val - (a₁ + s₁) < a₂) by omega]; omega)
        · by_cases h1 : k.val < a₁
          · exfalso; exact hk ⟨k.val, by omega⟩ (by
              ext; simp [tensorEmbLeft, h1])
          · by_cases h2 : k.val < a₁ + a₂
            · simp [z₀, splitTensorRegs, h1, h2]
            · by_cases h3 : k.val < a₁ + a₂ + s₁
              · exfalso; exact hk ⟨k.val - a₂, by omega⟩ (by
                  ext; simp [tensorEmbLeft, show ¬(k.val - a₂ < a₁) by omega]; omega)
              · simp [z₀, splitTensorRegs, h1, h2, h3]
    have hterm : ∀ z : Fin ((a₁ + a₂) + (s₁ + s₂)) → Bool,
        (if Cslib.Quantum.AgreeOff (tensorEmbRight a₁ a₂ s₁ s₂)
            ((splitTensorRegs a₁ a₂ s₁ s₂).symm ((x₁, x₂), (y₁, y₂))) z then
          (C₂.matrix : Matrix _ _ ℂ)
            (((splitTensorRegs a₁ a₂ s₁ s₂).symm ((x₁, x₂), (y₁, y₂))) ∘
              tensorEmbRight a₁ a₂ s₁ s₂)
            (z ∘ tensorEmbRight a₁ a₂ s₁ s₂)
        else 0) *
        (if Cslib.Quantum.AgreeOff (tensorEmbLeft a₁ a₂ s₁ s₂) z
            ((splitTensorRegs a₁ a₂ s₁ s₂).symm ((u₁, u₂), (v₁, v₂))) then
          (C₁.matrix : Matrix _ _ ℂ)
            (z ∘ tensorEmbLeft a₁ a₂ s₁ s₂)
            (((splitTensorRegs a₁ a₂ s₁ s₂).symm ((u₁, u₂), (v₁, v₂))) ∘
              tensorEmbLeft a₁ a₂ s₁ s₂)
        else 0) =
        if z = z₀ then
          (C₂.matrix : Matrix _ _ ℂ) ((splitAB a₂ s₂).symm (x₂, y₂)) ((splitAB a₂ s₂).symm (u₂,
            v₂)) *
          (C₁.matrix : Matrix _ _ ℂ) ((splitAB a₁ s₁).symm (x₁, y₁)) ((splitAB a₁ s₁).symm (u₁, v₁))
        else 0 := by
      intro z
      by_cases hz : z = z₀
      · subst hz
        have ⟨hR, hL⟩ := (huniq z₀).mpr rfl
        simp only [hR, hL, ↓reduceIte, z₀, hcompR, hcompL]
      · have hnot : ¬(Cslib.Quantum.AgreeOff (tensorEmbRight a₁ a₂ s₁ s₂)
              ((splitTensorRegs a₁ a₂ s₁ s₂).symm ((x₁, x₂), (y₁, y₂))) z ∧
            Cslib.Quantum.AgreeOff (tensorEmbLeft a₁ a₂ s₁ s₂) z
              ((splitTensorRegs a₁ a₂ s₁ s₂).symm ((u₁, u₂), (v₁, v₂)))) :=
          fun h ↦ hz ((huniq z).mp h)
        simp only [hz, ↓reduceIte]
        by_cases hR : Cslib.Quantum.AgreeOff (tensorEmbRight a₁ a₂ s₁ s₂)
            ((splitTensorRegs a₁ a₂ s₁ s₂).symm ((x₁, x₂), (y₁, y₂))) z
        · have hL : ¬Cslib.Quantum.AgreeOff (tensorEmbLeft a₁ a₂ s₁ s₂) z
              ((splitTensorRegs a₁ a₂ s₁ s₂).symm ((u₁, u₂), (v₁, v₂))) :=
            fun h ↦ hnot ⟨hR, h⟩
          simp only [hL, ↓reduceIte, mul_zero]
        · simp only [hR, ↓reduceIte, zero_mul]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [mul_comm]
  rw [hmat]
  exact isBlockEncoding_tensor₂ h₁ h₂

end Papers.arxiv_2403_04686

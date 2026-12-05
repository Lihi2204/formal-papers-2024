module

/- Source paper attribution (adapted work):
   Adapted from: Emanuele Borgonovo, Marco Artusa, Elmar Plischke, Francesco Viganò,
   "X-matrices", arXiv:2403.17962, https://arxiv.org/abs/2403.17962.
   Copyright (c) 2024 Emanuele Borgonovo, Marco Artusa, Elmar Plischke, Francesco Viganò,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2403_17962.Antitranspose

/-!
# X-Matrices: Definition, Subring Structure, and Matrix Power Series

This module defines X-matrices (`Matrix.IsXMatrix`) and establishes their double-diagonal
representation, closure under transposition, anti-transposition, ring and algebra operations,
non-commutativity in dimension `n ≥ 2`, and closure under convergent matrix power series and the
matrix exponential.

## Main declarations

- `Matrix.IsXMatrix`: predicate asserting that all entries off both the main diagonal (`i = j`) and
  the anti-diagonal (`j = i.rev`) vanish.
- `Matrix.isXMatrix_diagonal_add_mul_antiIdentity`,
  `Matrix.IsXMatrix.eq_diagonal_add_mul_antiIdentity`,
  `Matrix.isXMatrix_iff_exists_diagonal_add_mul_antiIdentity`,
  `Matrix.diagonal_add_mul_antiIdentity_inj_of_even`,
  `Matrix.exists_diagonal_add_mul_antiIdentity_ne_of_odd`: double-diagonal representation
  `D * I + E * J`, uniqueness for even `n`, and non-uniqueness witness for odd `n`.
- `Matrix.IsXMatrix.transpose`, `Matrix.IsXMatrix.antitranspose`, `Matrix.IsXMatrix.add`,
  `Matrix.IsXMatrix.neg`, `Matrix.IsXMatrix.mul`, `Matrix.IsXMatrix.pow`: invariance of X-matrices
  under transpose, anti-transpose, ring operations, and natural-number powers.
- `Matrix.xMatrixSubring`, `Matrix.xMatrixSubalgebra`,
  `Matrix.exists_mul_ne_of_two_le_xMatrixSubring`: bundled subring and subalgebra of X-matrices
  and non-commutativity when `2 ≤ n` over a nontrivial ring.
- `Matrix.isClosed_isXMatrix`, `Matrix.IsXMatrix.of_tendsto`,
  `Matrix.IsXMatrix.of_hasSum_smul_pow`, `Matrix.IsXMatrix.tsum_smul_pow`, `Matrix.IsXMatrix.exp`:
  topological closedness and invariance under convergent power series and `NormedSpace.exp`.
- `Matrix.isXMatrix_example_four_by_four`, `Matrix.isXMatrix_example_five_by_five`,
  `Matrix.not_isXMatrix_single`: concrete `4 × 4`, `5 × 5`, and non-X-matrix witnesses.

## Source correspondence

- `XMatrices240219.tex`, Section 3 (`X-matrices`,
  `arXiv:2403.17962`):
  - Definition: `Matrix.IsXMatrix`.
  - Example (`4 × 4` and `5 × 5` X-matrices): `Matrix.isXMatrix_example_four_by_four`,
    `Matrix.isXMatrix_example_five_by_five`.
  - Remark: `Matrix.isXMatrix_iff_exists_diagonal_add_mul_antiIdentity`,
    `Matrix.diagonal_add_mul_antiIdentity_inj_of_even`,
    `Matrix.exists_diagonal_add_mul_antiIdentity_ne_of_odd`.
  - Lemma (`A^T, A^{\AT} ∈ X`): `Matrix.IsXMatrix.transpose`, `Matrix.IsXMatrix.antitranspose`.
  - Lemma: `Matrix.IsXMatrix.add`, `Matrix.IsXMatrix.neg`,
    `Matrix.IsXMatrix.mul`, `Matrix.diagonal_add_mul_antiIdentity_mul`.
  - Proposition (`X` is a subring closed under transpose and anti-transpose):
    `Matrix.xMatrixSubring`, `Matrix.xMatrixSubalgebra`, `Matrix.transpose_mem_xMatrixSubring`,
    `Matrix.antitranspose_mem_xMatrixSubring`, `Matrix.exists_mul_ne_of_two_le_xMatrixSubring`.
  - Corollary (`A^m ∈ X`): `Matrix.IsXMatrix.pow`.
  - Proposition (`∑ a_i A^i ∈ X`): `Matrix.isClosed_isXMatrix`, `Matrix.IsXMatrix.of_tendsto`,
    `Matrix.IsXMatrix.of_hasSum_smul_pow`, `Matrix.IsXMatrix.tsum_smul_pow`,
    `Matrix.IsXMatrix.exp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Matrix

section Basic

variable {n : ℕ} {α : Type*}

/-- A square `n × n` matrix `A` is an **X-matrix** if every entry off both the main diagonal
(`i = j`) and the anti-diagonal (`j = i.rev`) is zero. -/
def IsXMatrix [Zero α] (A : Matrix (Fin n) (Fin n) α) : Prop :=
  ∀ i j : Fin n, i ≠ j → j ≠ i.rev → A i j = 0

/-- Definitional unfolding of `Matrix.IsXMatrix`. -/
theorem isXMatrix_def [Zero α] :
    IsXMatrix (n := n) (α := α) =
      fun A ↦ ∀ i j : Fin n, i ≠ j → j ≠ i.rev → A i j = 0 :=
  rfl

/-- Characterization of `Matrix.IsXMatrix`. -/
@[grind =]
theorem isXMatrix_iff [Zero α] (A : Matrix (Fin n) (Fin n) α) :
    A.IsXMatrix ↔ ∀ i j : Fin n, i ≠ j → j ≠ i.rev → A i j = 0 :=
  Iff.rfl

/-- Entrywise vanishing off the diagonal and anti-diagonal of an X-matrix. -/
theorem IsXMatrix.apply_eq_zero [Zero α] {A : Matrix (Fin n) (Fin n) α}
    (hA : A.IsXMatrix) {i j : Fin n} (hij : i ≠ j) (hrev : j ≠ i.rev) :
    A i j = 0 :=
  hA i j hij hrev

/-- Every square matrix of order `n ≤ 2` is automatically an X-matrix. -/
theorem isXMatrix_of_le_two [Zero α] (hn : n ≤ 2) (A : Matrix (Fin n) (Fin n) α) :
    A.IsXMatrix := by
  intro i j hij hrev
  exfalso
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  have h1 : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  have h2 : j.val ≠ n - (i.val + 1) := fun h ↦
    hrev (Fin.ext (by simpa only [Fin.val_rev] using h))
  omega

/-- The zero matrix is an X-matrix. -/
@[simp]
theorem isXMatrix_zero [Zero α] : (0 : Matrix (Fin n) (Fin n) α).IsXMatrix :=
  fun _ _ _ _ ↦ rfl

/-- The identity matrix is an X-matrix. -/
@[simp]
theorem isXMatrix_one [Zero α] [One α] : (1 : Matrix (Fin n) (Fin n) α).IsXMatrix :=
  fun _ _ hij _ ↦ one_apply_ne hij

/-- The anti-identity matrix `J` is an X-matrix. -/
@[simp]
theorem isXMatrix_antiIdentity [Zero α] [One α] :
    (antiIdentity n α).IsXMatrix := by
  intro i j _ hrev
  simp [antiIdentity_apply, hrev]

/-- Every diagonal matrix is an X-matrix. -/
@[simp]
theorem isXMatrix_diagonal [Zero α] (d : Fin n → α) : (diagonal d).IsXMatrix :=
  fun _ _ hij _ ↦ diagonal_apply_ne d hij

/-- Every scalar matrix is an X-matrix. -/
theorem isXMatrix_scalar [Semiring α] (c : α) : (scalar (Fin n) c).IsXMatrix :=
  isXMatrix_diagonal _

/-- An X-matrix remains an X-matrix under entrywise mapping fixing zero. -/
theorem IsXMatrix.map {β : Type*} [Zero α] [Zero β] {A : Matrix (Fin n) (Fin n) α}
    (hA : A.IsXMatrix) {f : α → β} (hf : f 0 = 0) : (A.map f).IsXMatrix :=
  fun i j hij hrev ↦ by simp [hA.apply_eq_zero hij hrev, hf]

/-- Transposition preserves the X-matrix property. -/
theorem IsXMatrix.transpose [Zero α] {A : Matrix (Fin n) (Fin n) α} (hA : A.IsXMatrix) :
    Aᵀ.IsXMatrix := by
  intro i j hij hrev
  have hrev' : i ≠ j.rev := fun h ↦ hrev (by rw [h, Fin.rev_rev])
  exact hA.apply_eq_zero hij.symm hrev'

@[simp]
theorem isXMatrix_transpose_iff [Zero α] (A : Matrix (Fin n) (Fin n) α) :
    Aᵀ.IsXMatrix ↔ A.IsXMatrix :=
  ⟨fun h ↦ A.transpose_transpose ▸ h.transpose, IsXMatrix.transpose⟩

/-- Anti-transposition preserves the X-matrix property. -/
theorem IsXMatrix.antitranspose [Zero α] {A : Matrix (Fin n) (Fin n) α} (hA : A.IsXMatrix) :
    A.antitranspose.IsXMatrix := by
  intro i j hij hrev
  have h1 : j.rev ≠ i.rev := fun h ↦ hij (Fin.rev_injective h).symm
  have h2 : i.rev ≠ j.rev.rev := by
    rw [Fin.rev_rev]
    intro h
    exact hrev h.symm
  rw [antitranspose_apply]
  exact hA.apply_eq_zero h1 h2

@[simp]
theorem isXMatrix_antitranspose_iff [Zero α] (A : Matrix (Fin n) (Fin n) α) :
    A.antitranspose.IsXMatrix ↔ A.IsXMatrix :=
  ⟨fun h ↦ A.antitranspose_antitranspose ▸ h.antitranspose, IsXMatrix.antitranspose⟩

/-- Sum of two X-matrices is an X-matrix. -/
theorem IsXMatrix.add [AddZeroClass α] {A B : Matrix (Fin n) (Fin n) α}
    (hA : A.IsXMatrix) (hB : B.IsXMatrix) : (A + B).IsXMatrix :=
  fun i j hij hrev ↦ by simp [hA.apply_eq_zero hij hrev, hB.apply_eq_zero hij hrev]

/-- Negation of an X-matrix is an X-matrix. -/
theorem IsXMatrix.neg [AddGroup α] {A : Matrix (Fin n) (Fin n) α}
    (hA : A.IsXMatrix) : (-A).IsXMatrix :=
  fun i j hij hrev ↦ by simp [hA.apply_eq_zero hij hrev]

/-- Difference of two X-matrices is an X-matrix. -/
theorem IsXMatrix.sub [AddGroup α] {A B : Matrix (Fin n) (Fin n) α}
    (hA : A.IsXMatrix) (hB : B.IsXMatrix) : (A - B).IsXMatrix :=
  fun i j hij hrev ↦ by simp [hA.apply_eq_zero hij hrev, hB.apply_eq_zero hij hrev]

/-- Scalar multiple of an X-matrix is an X-matrix. -/
theorem IsXMatrix.smul {R : Type*} [Zero α] [SMulZeroClass R α] (c : R)
    {A : Matrix (Fin n) (Fin n) α} (hA : A.IsXMatrix) : (c • A).IsXMatrix :=
  fun i j hij hrev ↦ by simp [hA.apply_eq_zero hij hrev]

/-- Product of two X-matrices is an X-matrix. -/
theorem IsXMatrix.mul [NonUnitalNonAssocSemiring α] {A B : Matrix (Fin n) (Fin n) α}
    (hA : A.IsXMatrix) (hB : B.IsXMatrix) : (A * B).IsXMatrix := by
  intro i j hij hrev
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki
    rw [hB.apply_eq_zero hij hrev, mul_zero]
  · by_cases hkrev : k = i.rev
    · subst hkrev
      have hk_ne_j : i.rev ≠ j := hrev.symm
      have hj_ne_rev : j ≠ i.rev.rev := by rwa [Fin.rev_rev, ne_comm]
      rw [hB.apply_eq_zero hk_ne_j hj_ne_rev, mul_zero]
    · rw [hA.apply_eq_zero (Ne.symm hki) hkrev, zero_mul]

/-- Natural-number power of an X-matrix is an X-matrix. -/
theorem IsXMatrix.pow [Semiring α] {A : Matrix (Fin n) (Fin n) α}
    (hA : A.IsXMatrix) (m : ℕ) : (A ^ m).IsXMatrix := by
  induction m with
  | zero => rw [pow_zero]; exact isXMatrix_one
  | succ m ih => rw [pow_succ]; exact ih.mul hA

end Basic

section DoubleDiagonal

variable {n : ℕ} {R : Type*}

/-- Any matrix of the form `D * I + E * J` with `D = diagonal d`, `E = diagonal e` is an
X-matrix. -/
theorem isXMatrix_diagonal_add_mul_antiIdentity [NonAssocSemiring R] (d e : Fin n → R) :
    (diagonal d + diagonal e * antiIdentity n R).IsXMatrix := by
  intro i j hij hrev
  have hne : i ≠ j.rev := fun h ↦ hrev (by rw [h, Fin.rev_rev])
  rw [Matrix.add_apply, diagonal_apply_ne d hij, zero_add, mul_antiIdentity_apply,
    diagonal_apply_ne e hne]

/-- Canonical double-diagonal decomposition of an X-matrix `A` with zero anti-diagonal center
entry (`e c = 0` when `n` is odd). -/
theorem IsXMatrix.eq_diagonal_add_mul_antiIdentity [NonAssocSemiring R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsXMatrix) :
    A = diagonal (fun i ↦ A i i) +
      diagonal (fun i ↦ if i = i.rev then 0 else A i i.rev) * antiIdentity n R := by
  ext i j
  rw [Matrix.add_apply, mul_antiIdentity_apply]
  by_cases hij : i = j
  · subst hij
    rw [diagonal_apply_eq]
    by_cases hrev : i = i.rev
    · rw [← hrev, diagonal_apply_eq]; split_ifs; simp
    · rw [diagonal_apply_ne _ hrev, add_zero]
  · rw [diagonal_apply_ne _ hij, zero_add]
    by_cases hrev : j = i.rev
    · subst hrev
      rw [Fin.rev_rev, diagonal_apply_eq]; simp [hij]
    · have hne : i ≠ j.rev := fun h ↦ hrev (by rw [h, Fin.rev_rev])
      rw [diagonal_apply_ne _ hne, hA.apply_eq_zero hij hrev]

/-- An `n × n` matrix over a semiring is an X-matrix if and only if it can be written as
`diagonal d + diagonal e * antiIdentity n R`. -/
theorem isXMatrix_iff_exists_diagonal_add_mul_antiIdentity [NonAssocSemiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    A.IsXMatrix ↔ ∃ d e : Fin n → R, A = diagonal d + diagonal e * antiIdentity n R :=
  ⟨fun hA ↦ ⟨_, _, hA.eq_diagonal_add_mul_antiIdentity⟩,
    fun ⟨_, _, h⟩ ↦ h ▸ isXMatrix_diagonal_add_mul_antiIdentity _ _⟩

/-- For even `n`, the double-diagonal decomposition `diagonal d + diagonal e * J` is uniquely
determined. -/
theorem diagonal_add_mul_antiIdentity_inj_of_even [NonAssocSemiring R] (hn : Even n)
    {d₁ e₁ d₂ e₂ : Fin n → R}
    (h : diagonal d₁ + diagonal e₁ * antiIdentity n R =
      diagonal d₂ + diagonal e₂ * antiIdentity n R) :
    d₁ = d₂ ∧ e₁ = e₂ := by
  have hrev_ne : ∀ i : Fin n, i ≠ i.rev := by
    intro i hi
    have hval := congrArg Fin.val hi
    simp only [Fin.val_rev] at hval
    obtain ⟨k, hk⟩ := hn
    omega
  constructor
  · ext i
    have hii := congrFun₂ h i i
    simpa only [Matrix.add_apply, mul_antiIdentity_apply, diagonal_apply_eq,
      diagonal_apply_ne _ (hrev_ne i), add_zero] using hii
  · ext i
    have hirev := congrFun₂ h i i.rev
    simpa only [Matrix.add_apply, mul_antiIdentity_apply, diagonal_apply_ne _ (hrev_ne i),
      Fin.rev_rev, diagonal_apply_eq, zero_add] using hirev

/-- For odd `n` over any nontrivial semiring, the double-diagonal decomposition is not unique. -/
theorem exists_diagonal_add_mul_antiIdentity_ne_of_odd [NonAssocSemiring R] [Nontrivial R]
    (hn : Odd n) :
    ∃ d₁ e₁ d₂ e₂ : Fin n → R, (d₁ ≠ d₂ ∨ e₁ ≠ e₂) ∧
      diagonal d₁ + diagonal e₁ * antiIdentity n R =
        diagonal d₂ + diagonal e₂ * antiIdentity n R := by
  classical
  have hn_pos : 0 < n := hn.pos
  let c : Fin n := ⟨n / 2, Nat.div_lt_self hn_pos (by decide : 1 < 2)⟩
  have hc : c.rev = c := by
    ext
    simp only [Fin.val_rev, c]
    obtain ⟨k, hk⟩ := hn
    omega
  refine ⟨Pi.single c (1 : R), 0, 0, Pi.single c (1 : R), .inl ?_, ?_⟩
  · intro h
    exact (one_ne_zero (α := R)) (by simpa using congrFun h c)
  · ext i j
    rw [Matrix.add_apply, Matrix.add_apply, mul_antiIdentity_apply, mul_antiIdentity_apply]
    simp only [diagonal_apply, Pi.zero_apply, ite_self, add_zero, zero_add]
    by_cases hic : i = c
    · subst hic
      have hiff : c = j ↔ c = j.rev := by
        constructor <;> intro h
        · rw [← h, hc]
        · rw [← hc] at h
          exact (Fin.rev_injective h.symm).symm
      simp only [Pi.single_eq_same, hiff]
    · simp only [Pi.single_eq_of_ne hic, ite_self]

/-- Explicit double-diagonal multiplication formula from the proof of Lemma `\ref{Le:Prod}`:
`(D₁ + E₁ J)(D₂ + E₂ J) = (D₁ D₂ + E₁ E₂^{\AT}) + (E₁ D₂^{\AT} + D₁ E₂) J`. -/
theorem diagonal_add_mul_antiIdentity_mul [Semiring R] (d₁ e₁ d₂ e₂ : Fin n → R) :
    (diagonal d₁ + diagonal e₁ * antiIdentity n R) *
      (diagonal d₂ + diagonal e₂ * antiIdentity n R) =
      (diagonal d₁ * diagonal d₂ + diagonal e₁ * (diagonal e₂).antitranspose) +
        (diagonal e₁ * (diagonal d₂).antitranspose + diagonal d₁ * diagonal e₂) *
          antiIdentity n R := by
  have h1 : antiIdentity n R * diagonal d₂ = (diagonal d₂).antitranspose * antiIdentity n R :=
    antiIdentity_mul_diagonal d₂
  have h2 : antiIdentity n R * diagonal e₂ = (diagonal e₂).antitranspose * antiIdentity n R :=
    antiIdentity_mul_diagonal e₂
  have h3 : diagonal e₁ * antiIdentity n R * (diagonal e₂ * antiIdentity n R) =
      diagonal e₁ * (diagonal e₂).antitranspose := by
    calc
      diagonal e₁ * antiIdentity n R * (diagonal e₂ * antiIdentity n R)
        = diagonal e₁ * (antiIdentity n R * diagonal e₂) * antiIdentity n R := by
          simp only [Matrix.mul_assoc]
      _ = diagonal e₁ * ((diagonal e₂).antitranspose * antiIdentity n R) * antiIdentity n R := by
          rw [h2]
      _ = diagonal e₁ * (diagonal e₂).antitranspose * (antiIdentity n R * antiIdentity n R) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal e₁ * (diagonal e₂).antitranspose := by
          rw [antiIdentity_mul_antiIdentity, Matrix.mul_one]
  calc
    (diagonal d₁ + diagonal e₁ * antiIdentity n R) *
        (diagonal d₂ + diagonal e₂ * antiIdentity n R)
      = (diagonal d₁ * diagonal d₂ + diagonal d₁ * (diagonal e₂ * antiIdentity n R)) +
          (diagonal e₁ * antiIdentity n R * diagonal d₂ +
            diagonal e₁ * antiIdentity n R * (diagonal e₂ * antiIdentity n R)) := by
        rw [add_mul, mul_add, mul_add]
    _ = (diagonal d₁ * diagonal d₂ + diagonal d₁ * diagonal e₂ * antiIdentity n R) +
          (diagonal e₁ * (diagonal d₂).antitranspose * antiIdentity n R +
            diagonal e₁ * (diagonal e₂).antitranspose) := by
        rw [h3, ← Matrix.mul_assoc (diagonal d₁), Matrix.mul_assoc (diagonal e₁), h1,
          ← Matrix.mul_assoc (diagonal e₁)]
    _ = (diagonal d₁ * diagonal d₂ + diagonal e₁ * (diagonal e₂).antitranspose) +
          (diagonal e₁ * (diagonal d₂).antitranspose + diagonal d₁ * diagonal e₂) *
            antiIdentity n R := by
        rw [add_mul]
        abel

end DoubleDiagonal

section SubringAndSubalgebra

variable {n : ℕ}

/-- The subring of `n × n` X-matrices over any ring `R`. -/
def xMatrixSubring (R : Type*) [Ring R] (n : ℕ) : Subring (Matrix (Fin n) (Fin n) R) where
  carrier := {A | A.IsXMatrix}
  zero_mem' := isXMatrix_zero
  one_mem' := isXMatrix_one
  add_mem' := IsXMatrix.add
  neg_mem' := IsXMatrix.neg
  mul_mem' := IsXMatrix.mul

@[simp]
theorem mem_xMatrixSubring {R : Type*} [Ring R] {A : Matrix (Fin n) (Fin n) R} :
    A ∈ xMatrixSubring R n ↔ A.IsXMatrix :=
  Iff.rfl

/-- `xMatrixSubring R n` is closed under transposition. -/
theorem transpose_mem_xMatrixSubring {R : Type*} [Ring R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A ∈ xMatrixSubring R n) : Aᵀ ∈ xMatrixSubring R n :=
  hA.transpose

/-- `xMatrixSubring R n` is closed under anti-transposition. -/
theorem antitranspose_mem_xMatrixSubring {R : Type*} [Ring R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A ∈ xMatrixSubring R n) : A.antitranspose ∈ xMatrixSubring R n :=
  hA.antitranspose

/-- The `R`-subalgebra of `n × n` X-matrices over a commutative semiring `R` in any `R`-algebra
`A`. -/
def xMatrixSubalgebra (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] (n : ℕ) :
    Subalgebra R (Matrix (Fin n) (Fin n) A) where
  carrier := {M | M.IsXMatrix}
  zero_mem' := isXMatrix_zero
  one_mem' := isXMatrix_one
  add_mem' := IsXMatrix.add
  mul_mem' := IsXMatrix.mul
  algebraMap_mem' r := by
    change (algebraMap R (Matrix (Fin n) (Fin n) A) r).IsXMatrix
    rw [Algebra.algebraMap_eq_smul_one]
    exact isXMatrix_one.smul r

@[simp]
theorem mem_xMatrixSubalgebra {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {M : Matrix (Fin n) (Fin n) A} :
    M ∈ xMatrixSubalgebra R A n ↔ M.IsXMatrix :=
  Iff.rfl

/-- For `n ≥ 2` over any nontrivial ring `R`, `xMatrixSubring R n` is not commutative. -/
theorem exists_mul_ne_of_two_le_xMatrixSubring {R : Type*} [Ring R] [Nontrivial R] (hn : 2 ≤ n) :
    ∃ A B : xMatrixSubring R n, A * B ≠ B * A := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let D : Matrix (Fin n) (Fin n) R := diagonal (Pi.single i₀ 1)
  let J : Matrix (Fin n) (Fin n) R := antiIdentity n R
  refine ⟨⟨D, isXMatrix_diagonal _⟩, ⟨J, isXMatrix_antiIdentity⟩, ?_⟩
  intro heq
  have hentry := congrFun₂ (congrArg Subtype.val heq) i₀ i₀.rev
  have hrev_ne : i₀ ≠ i₀.rev := by
    intro h
    have hval := congrArg Fin.val h
    simp only [i₀, Fin.val_rev] at hval
    omega
  simp only [Subring.coe_mul, D, J, mul_antiIdentity_apply, antiIdentity_mul_apply,
    Fin.rev_rev, diagonal_apply_eq, Pi.single_eq_same, Pi.single_eq_of_ne hrev_ne.symm] at hentry
  exact one_ne_zero hentry

end SubringAndSubalgebra

section PowerSeries

variable {n : ℕ} {R : Type*}

/-- The set of `n × n` X-matrices over any T1 topological space is closed in the entrywise
topology. -/
theorem isClosed_isXMatrix [Zero R] [TopologicalSpace R] [T1Space R] :
    IsClosed {A : Matrix (Fin n) (Fin n) R | A.IsXMatrix} := by
  have heq : {A : Matrix (Fin n) (Fin n) R | A.IsXMatrix} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j) (_ : j ≠ i.rev),
        {A : Matrix (Fin n) (Fin n) R | A i j = 0} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, isXMatrix_iff]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_singleton.preimage (continuous_apply_apply i j)

/-- Any limit of X-matrices is an X-matrix. -/
theorem IsXMatrix.of_tendsto [Zero R] [TopologicalSpace R] [T1Space R] {α : Type*} {l : Filter α}
    [l.NeBot] {f : α → Matrix (Fin n) (Fin n) R} {S : Matrix (Fin n) (Fin n) R}
    (hf : ∀ x, (f x).IsXMatrix) (ht : Filter.Tendsto f l (nhds S)) : S.IsXMatrix :=
  isClosed_isXMatrix.mem_of_tendsto ht (Filter.Eventually.of_forall hf)

/-- Any convergent matrix power series `∑' i, a i • A ^ i` of an X-matrix `A` (in the `HasSum`
sense) is an X-matrix. -/
theorem IsXMatrix.of_hasSum_smul_pow [Ring R] [TopologicalSpace R] [T1Space R]
    {A S : Matrix (Fin n) (Fin n) R} (hA : A.IsXMatrix) (a : ℕ → R)
    (hs : HasSum (fun i : ℕ ↦ a i • A ^ i) S) : S.IsXMatrix :=
  IsXMatrix.of_tendsto (fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      exact ((hA.pow k).smul (a k)).add ih) hs

/-- Any infinite power series `∑' i, a i • A ^ i` of an X-matrix `A` is an X-matrix. -/
theorem IsXMatrix.tsum_smul_pow [Ring R] [TopologicalSpace R] [T2Space R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsXMatrix) (a : ℕ → R) :
    (∑' i : ℕ, a i • A ^ i).IsXMatrix := by
  by_cases hs : Summable (fun i : ℕ ↦ a i • A ^ i)
  · exact hA.of_hasSum_smul_pow a hs.hasSum
  · rw [tsum_eq_zero_of_not_summable hs]
    exact isXMatrix_zero

/-- The matrix exponential `NormedSpace.exp A` of an X-matrix `A` is an X-matrix. -/
theorem IsXMatrix.exp [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    [Algebra ℚ R] {A : Matrix (Fin n) (Fin n) R} (hA : A.IsXMatrix) :
    (NormedSpace.exp A).IsXMatrix :=
  NormedSpace.exp_mem (s := xMatrixSubalgebra ℚ R n) isClosed_isXMatrix hA

end PowerSeries

section Examples

/-- Concrete `4 × 4` X-matrix example from Section 3 of `XMatrices240219.tex`. -/
theorem isXMatrix_example_four_by_four :
    (Matrix.of (n := Fin 4) (m := Fin 4) (α := ℤ) fun i j ↦
      match i.val, j.val with
      | 0, 0 => 1 | 0, 3 => 2
      | 1, 2 => 1
      | 2, 1 => 4 | 2, 2 => 9
      | 3, 0 => 3
      | _, _ => 0).IsXMatrix := by
  intro i j hij hrev
  fin_cases i <;> fin_cases j <;> simp_all

/-- Concrete `5 × 5` X-matrix example from Section 3 of `XMatrices240219.tex`. -/
theorem isXMatrix_example_five_by_five :
    (Matrix.of (n := Fin 5) (m := Fin 5) (α := ℤ) fun i j ↦
      match i.val, j.val with
      | 0, 0 => 1 | 0, 4 => 5
      | 1, 1 => 4 | 1, 3 => 3
      | 2, 2 => 6
      | 3, 1 => 9 | 3, 3 => 1
      | 4, 0 => 7 | 4, 4 => 8
      | _, _ => 0).IsXMatrix := by
  intro i j hij hrev
  fin_cases i <;> fin_cases j <;> simp_all

/-- For `n ≥ 3` over any nontrivial ring, not every matrix is an X-matrix (witnessed by
`Matrix.single 0 1 1`). -/
theorem not_isXMatrix_single {R : Type*} [Zero R] [One R] [NeZero (1 : R)] {n : ℕ}
    (hn : 3 ≤ n) :
    ¬ (Matrix.single (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (1 : R)).IsXMatrix := by
  classical
  intro h
  have h12 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h'
    have := congrArg Fin.val h'
    dsimp at this
    omega
  have hrev : (⟨1, by omega⟩ : Fin n) ≠ (⟨0, by omega⟩ : Fin n).rev := by
    intro h'
    have := congrArg Fin.val h'
    rw [Fin.val_rev] at this
    dsimp at this
    omega
  have hzero := h.apply_eq_zero h12 hrev
  simp at hzero

end Examples

end Matrix

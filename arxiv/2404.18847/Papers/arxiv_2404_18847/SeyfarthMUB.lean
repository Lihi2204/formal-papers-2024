module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gonzalez Avella, Jakub Czartowski,
   Dardo Goyeneche, Karol Życzkowski, "Cyclic measurements and simplified quantum state
   tomography", arXiv:2404.18847 (v4), https://arxiv.org/abs/2404.18847, DOI:
   https://doi.org/10.22331/q-2025-06-04-1763. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.IteratedQuadratic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2404_18847.Defs
public import Papers.arxiv_2404_18847.MUBAndUncertainty
public import Papers.arxiv_2404_18847.WelchBound

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Seyfarth Recursive Cyclic MUB Construction, Clifford Equivalence, and Counterexamples

Formalization of Construction 1, Eq. (1), and the recursive cyclic MUB
theory from Gonzalez Avella, Czartowski, Goyeneche, and Życzkowski (*"Cyclic measurements and
simplified quantum state tomography"*, `arXiv:2404.18847v4`), together with the repaired
right-product construction from Seyfarth's thesis (`arXiv:1907.02726`), under standard Lean axioms:

1. **Printed Construction 1 (`seyfarthUnitary`) and scaling counterexample**: `seyfarthIndexEquiv`,
   `seyfarthStep`, `seyfarthUnitary`, `seyfarthUnitary_mem_unitaryGroup`, and the $n = 1$ ($d = 4$)
   counterexample `seyfarthUnitaryUnscaledOne_not_mem_unitaryGroup` showing that the printed
   $2^{(n-1)/2}$ prefactor fails unitarity.
2. **Corrected right-product construction (`seyfarthRightUnitary`)**: `seyfarthRightStep` reverses
   the order to $(M \otimes M)\,\mathrm{diag}[M]$ (`arXiv:1907.02726`), preserving unitarity.
3. **Clifford equivalence to Wiedemann's conjecture**: Using `seyfarthBitEquiv` and Weyl
   operators `pauliX`, `pauliZ`, `pauliXZ`, we prove `isCyclicMUB_seyfarthRightUnitary_iff`
   (equivalence with `Polynomial.WiedemannConjectureAt n`) and unconditional cyclic MUB /
   cyclic $2$-design corollaries for $n \le 4$ ($d \in \{2, 4, 16, 256, 65536\}$).
4. **Refutation of printed left-product Construction 1 at $n = 2$ ($d = 16$)**:
   `not_isCyclicMUB_seyfarthUnitary_two` shows `leftSymplecticMat 2 ^ 15 = 1`, forcing entries
   of `(seyfarthUnitary 2) ^ 15` to vanish.

## Source correspondence & errata

- `Paper.tex` (`arXiv:2404.18847v4`), Section 2 (`sec:setting`),
  Eq. (1) and Construction 1; Seyfarth's thesis
  (`arXiv:1907.02726`).
- **Errata on Construction 1 (`Paper.tex:355-359`)**: (1) the printed prefactor $2^{(n-1)/2}$
  must be $\sqrt{2^{2^{n-1}}}$ (`seyfarthUnitaryUnscaledOne_not_mem_unitaryGroup`); (2) even with
  $\sqrt{2^{2^{n-1}}}$, left-multiplication $\mathrm{diag}[U](U \otimes U)$ fails `IsCyclicMUB`
  already at $n = 2$ (`not_isCyclicMUB_seyfarthUnitary_two`), whereas right-multiplication
  $(U \otimes U)\,\mathrm{diag}[U]$ (`seyfarthRightUnitary`) succeeds iff
  `Polynomial.WiedemannConjectureAt n` holds.
-/

public section

open scoped InnerProductSpace Matrix ComplexConjugate Kronecker

namespace Papers.arxiv_2404_18847

private lemma mul_star_self_s (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mul_self_s (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_self_s]

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 :=
  (by decide : ∀ x : ZMod 2, x + x = 0) a

private lemma zmod2_vec_add_self {m : ℕ} (v : Fin m → ZMod 2) : v + v = 0 := by
  ext i; exact zmod2_add_self (v i)

private lemma zmod2_mat_add_self {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    M + M = 0 := by
  ext i j; exact zmod2_add_self (M i j)

private lemma zmod2_vec_add_eq_iff {m : ℕ} (u x v : Fin m → ZMod 2) :
    u + x = v ↔ u = v + x := by
  constructor <;> rintro rfl <;> simp [add_assoc, zmod2_vec_add_self]

private lemma reindex_mul {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  classical
  exact (Matrix.reindexRingEquiv ℂ e).map_mul A B

private lemma reindex_inj {α β : Type*} (e : α ≃ β) {A B : Matrix α α ℂ}
    (h : Matrix.reindex e e A = Matrix.reindex e e B) : A = B := by
  ext i j
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] using
    congrArg (fun M ↦ M (e i) (e j)) h

/-! ### 1. Construction 1 as Printed, Unitarity, and Unscaled Prefactor Counterexample -/

section PrintedConstruction

/-- Row-major index equivalence
`Fin (2 ^ (2 ^ n)) × Fin (2 ^ (2 ^ n)) ≃ Fin (2 ^ (2 ^ (n + 1)))`. -/
def seyfarthIndexEquiv (n : ℕ) :
    Fin (2 ^ (2 ^ n)) × Fin (2 ^ (2 ^ n)) ≃ Fin (2 ^ (2 ^ (n + 1))) :=
  finProdFinEquiv.trans (finCongr (by rw [← pow_add, ← two_mul, ← pow_succ']))

/-- Definitional unfolding of `seyfarthIndexEquiv`. -/
lemma seyfarthIndexEquiv_def (n : ℕ) :
    seyfarthIndexEquiv n =
      finProdFinEquiv.trans (finCongr (by rw [← pow_add, ← two_mul, ← pow_succ'])) := by rfl

private noncomputable def seyfarthDiagBlock (n : ℕ)
    (M : Matrix (Fin (2 ^ (2 ^ n))) (Fin (2 ^ (2 ^ n))) ℂ) :
    Matrix (Fin (2 ^ (2 ^ n)) × Fin (2 ^ (2 ^ n)))
      (Fin (2 ^ (2 ^ n)) × Fin (2 ^ (2 ^ n))) ℂ :=
  Matrix.diagonal fun p ↦ (Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) * M p.1 p.2

/-- One recursive step of Construction 1 with corrected scaling prefactor
$\sqrt{2^{2^n}}$ and printed left-product ordering $D (M \otimes M)$. -/
noncomputable def seyfarthStep (n : ℕ)
    (M : Matrix (Fin (2 ^ (2 ^ n))) (Fin (2 ^ (2 ^ n))) ℂ) :
    Matrix (Fin (2 ^ (2 ^ (n + 1)))) (Fin (2 ^ (2 ^ (n + 1)))) ℂ :=
  Matrix.diagonal (fun q ↦
    (Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) *
      M ((seyfarthIndexEquiv n).symm q).1 ((seyfarthIndexEquiv n).symm q).2) *
    Matrix.reindex (seyfarthIndexEquiv n) (seyfarthIndexEquiv n) (M ⊗ₖ M)

/-- Definitional unfolding of `seyfarthStep`. -/
lemma seyfarthStep_def (n : ℕ) (M : Matrix (Fin (2 ^ (2 ^ n))) (Fin (2 ^ (2 ^ n))) ℂ) :
    seyfarthStep n M =
      Matrix.diagonal (fun q ↦
        (Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) *
          M ((seyfarthIndexEquiv n).symm q).1 ((seyfarthIndexEquiv n).symm q).2) *
        Matrix.reindex (seyfarthIndexEquiv n) (seyfarthIndexEquiv n) (M ⊗ₖ M) := by rfl

private lemma seyfarthStep_eq_reindex (n : ℕ)
    (M : Matrix (Fin (2 ^ (2 ^ n))) (Fin (2 ^ (2 ^ n))) ℂ) :
    seyfarthStep n M =
      Matrix.reindex (seyfarthIndexEquiv n) (seyfarthIndexEquiv n)
        (seyfarthDiagBlock n M * (M ⊗ₖ M)) := by
  ext i j
  simp only [seyfarthStep_def, seyfarthDiagBlock, Matrix.diagonal_mul, Matrix.reindex_apply,
    Matrix.submatrix_apply]

/-- Recursive sequence of $2^{2^n} \times 2^{2^n}$ unitaries from Construction 1 (left-product
ordering with corrected prefactor), starting from `qubitCyclicMUBMat` at $n = 0$. -/
noncomputable def seyfarthUnitary : (n : ℕ) → Matrix (Fin (2 ^ (2 ^ n))) (Fin (2 ^ (2 ^ n))) ℂ
  | 0 => qubitCyclicMUBMat
  | n + 1 => seyfarthStep n (seyfarthUnitary n)

/-- Base case $n = 0$ of `seyfarthUnitary`. -/
@[simp, grind =]
lemma seyfarthUnitary_zero : seyfarthUnitary 0 = qubitCyclicMUBMat := by rfl

/-- Step recurrence for `seyfarthUnitary`. -/
lemma seyfarthUnitary_succ (n : ℕ) :
    seyfarthUnitary (n + 1) = seyfarthStep n (seyfarthUnitary n) := by rfl

private lemma sqrt_two_pow_norm_sq (n : ℕ) :
    ‖(Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ)‖ ^ 2 = (2 : ℝ) ^ (2 ^ n) := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (pow_nonneg (by norm_num) _)]

private lemma diag_entry_mul_star_self {n : ℕ} {α : Type*} {U : Matrix α α ℂ} {p q : α}
    (hflat : ‖U p q‖ ^ 2 = 1 / (2 : ℝ) ^ (2 ^ n)) :
    ((Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) * U p q) *
      star ((Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) * U p q) = 1 := by
  rw [mul_star_self_s, norm_mul, mul_pow, sqrt_two_pow_norm_sq, hflat,
    mul_one_div_cancel (pow_ne_zero _ (by norm_num)), Complex.ofReal_one]

private lemma seyfarthDiagBlock_mem_unitaryGroup {n : ℕ}
    {M : Matrix (Fin (2 ^ (2 ^ n))) (Fin (2 ^ (2 ^ n))) ℂ}
    (hflat : ∀ i j, ‖M i j‖ ^ 2 = 1 / (2 : ℝ) ^ (2 ^ n)) :
    seyfarthDiagBlock n M ∈
      Matrix.unitaryGroup (Fin (2 ^ (2 ^ n)) × Fin (2 ^ (2 ^ n))) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, seyfarthDiagBlock,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext p q
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  split_ifs with hpq
  · exact diag_entry_mul_star_self (hflat p.1 p.2)
  · rfl

private lemma kronecker_self_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M ∈ Matrix.unitaryGroup α ℂ) :
    M ⊗ₖ M ∈ Matrix.unitaryGroup (α × α) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp hM, Matrix.one_kronecker_one]

private lemma reindex_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {M : Matrix α α ℂ}
    (hM : M ∈ Matrix.unitaryGroup α ℂ) : Matrix.reindex e e M ∈ Matrix.unitaryGroup β ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
    ← reindex_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hM]
  exact map_one (Matrix.reindexRingEquiv ℂ e)

private lemma qubitCyclicMUBMat_flat (i j : Fin (2 ^ (2 ^ 0))) :
    ‖qubitCyclicMUBMat i j‖ ^ 2 = 1 / (2 : ℝ) ^ (2 ^ 0) := by
  rw [qubitCyclicMUBMat_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), one_div_pow, Real.sq_sqrt (by norm_num)]
  have h1 : ‖if i = 0 then (if j = 0 then (1 : ℂ) else -Complex.I)
      else (if j = 0 then 1 else Complex.I)‖ ^ 2 = 1 := by
    fin_cases i <;> fin_cases j <;> simp
  rw [h1, mul_one]; norm_num

private lemma seyfarthUnitary_unitary_and_flat (n : ℕ) :
    seyfarthUnitary n ∈ Matrix.unitaryGroup (Fin (2 ^ (2 ^ n))) ℂ ∧
      ∀ i j, ‖seyfarthUnitary n i j‖ ^ 2 = 1 / (2 : ℝ) ^ (2 ^ n) := by
  induction n with
  | zero => exact ⟨qubitCyclicMUBMat_mem_unitaryGroup, qubitCyclicMUBMat_flat⟩
  | succ n ih =>
    rcases ih with ⟨hU, hflat⟩
    refine ⟨?_, fun i j ↦ ?_⟩
    · rw [seyfarthUnitary_succ, seyfarthStep_eq_reindex]
      exact reindex_mem_unitaryGroup (seyfarthIndexEquiv n)
        (Submonoid.mul_mem _ (seyfarthDiagBlock_mem_unitaryGroup hflat)
          (kronecker_self_mem_unitaryGroup hU))
    · rw [seyfarthUnitary_succ, seyfarthStep_eq_reindex, Matrix.reindex_apply,
        Matrix.submatrix_apply, seyfarthDiagBlock, Matrix.diagonal_mul, Matrix.kroneckerMap_apply]
      simp_rw [norm_mul, mul_pow, sqrt_two_pow_norm_sq, hflat]
      have hne : (2 : ℝ) ^ (2 ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [pow_succ, pow_mul]; field_simp

/-- Every matrix `seyfarthUnitary n` belongs to $\mathcal{U}(2^{2^n})$. -/
theorem seyfarthUnitary_mem_unitaryGroup (n : ℕ) :
    seyfarthUnitary n ∈ Matrix.unitaryGroup (Fin (2 ^ (2 ^ n))) ℂ :=
  (seyfarthUnitary_unitary_and_flat n).1

/-- Entrywise squared modulus of `seyfarthUnitary n`. -/
theorem seyfarthUnitary_entry_norm_sq (n : ℕ) (i j : Fin (2 ^ (2 ^ n))) :
    ‖seyfarthUnitary n i j‖ ^ 2 = 1 / (2 : ℝ) ^ (2 ^ n) :=
  (seyfarthUnitary_unitary_and_flat n).2 i j

/-- Construction 1 as literally printed at $n = 1$ ($2$ qubits, $d = 4$),
where the printed prefactor $2^{(1-1)/2} = 1$ omits the factor $\sqrt{2}$. -/
noncomputable def seyfarthUnitaryUnscaledOne :
    Matrix (Fin (2 ^ (2 ^ 1))) (Fin (2 ^ (2 ^ 1))) ℂ :=
  Matrix.diagonal (fun q ↦
    qubitCyclicMUBMat ((seyfarthIndexEquiv 0).symm q).1
      ((seyfarthIndexEquiv 0).symm q).2) *
    Matrix.reindex (seyfarthIndexEquiv 0) (seyfarthIndexEquiv 0)
      (qubitCyclicMUBMat ⊗ₖ qubitCyclicMUBMat)

/-- Definitional unfolding of `seyfarthUnitaryUnscaledOne`. -/
lemma seyfarthUnitaryUnscaledOne_def :
    seyfarthUnitaryUnscaledOne =
      Matrix.diagonal (fun q ↦
        qubitCyclicMUBMat ((seyfarthIndexEquiv 0).symm q).1
          ((seyfarthIndexEquiv 0).symm q).2) *
        Matrix.reindex (seyfarthIndexEquiv 0) (seyfarthIndexEquiv 0)
          (qubitCyclicMUBMat ⊗ₖ qubitCyclicMUBMat) := by rfl

/-- Counterexample to the printed $2^{(n-1)/2}$ prefactor in Construction 1 at $n = 1$ ($d = 4$):
`seyfarthUnitaryUnscaledOne` is not unitary. -/
theorem seyfarthUnitaryUnscaledOne_not_mem_unitaryGroup :
    seyfarthUnitaryUnscaledOne ∉ Matrix.unitaryGroup (Fin (2 ^ (2 ^ 1))) ℂ := by
  intro hmem
  have hunit := congrArg (fun M : Matrix (Fin (2 ^ (2 ^ 1))) (Fin (2 ^ (2 ^ 1))) ℂ ↦ M 0 0)
    (Matrix.mem_unitaryGroup_iff.mp hmem)
  rw [Matrix.star_eq_conjTranspose, Matrix.one_apply_eq, seyfarthUnitaryUnscaledOne_def] at hunit
  set D := Matrix.diagonal (fun q : Fin (2 ^ (2 ^ 1)) ↦
    qubitCyclicMUBMat ((seyfarthIndexEquiv 0).symm q).1 ((seyfarthIndexEquiv 0).symm q).2)
  set K := Matrix.reindex (seyfarthIndexEquiv 0) (seyfarthIndexEquiv 0)
    (qubitCyclicMUBMat ⊗ₖ qubitCyclicMUBMat)
  have hKK : K * Kᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (reindex_mem_unitaryGroup (seyfarthIndexEquiv 0)
      (kronecker_self_mem_unitaryGroup qubitCyclicMUBMat_mem_unitaryGroup))
  have hprod : (D * K) * (D * K)ᴴ = D * Dᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc K Kᴴ Dᴴ, hKK, Matrix.one_mul]
  have h0 : (seyfarthIndexEquiv 0).symm (0 : Fin (2 ^ (2 ^ 1))) = (0, 0) := by
    apply (seyfarthIndexEquiv 0).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; rfl
  rw [hprod] at hunit
  simp only [D, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_apply,
    ↓reduceIte, Pi.star_apply, h0, qubitCyclicMUBMat_apply] at hunit
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [mul_star_self_s, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      one_div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [mul_one, hsq] at hunit; norm_num at hunit

end PrintedConstruction

/-! ### 2. Corrected Right-Product Construction (`seyfarthRightUnitary`) -/

section CorrectedRightConstruction

/-- One recursive step of the corrected Seyfarth construction (Seyfarth's thesis,
`arXiv:1907.02726`), using the right-product ordering $(M \otimes M)\,\mathrm{diag}[M]$. -/
noncomputable def seyfarthRightStep (n : ℕ)
    (M : Matrix (Fin (2 ^ (2 ^ n))) (Fin (2 ^ (2 ^ n))) ℂ) :
    Matrix (Fin (2 ^ (2 ^ (n + 1)))) (Fin (2 ^ (2 ^ (n + 1)))) ℂ :=
  Matrix.reindex (seyfarthIndexEquiv n) (seyfarthIndexEquiv n) (M ⊗ₖ M) *
    Matrix.diagonal (fun q ↦
      (Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) *
        M ((seyfarthIndexEquiv n).symm q).1 ((seyfarthIndexEquiv n).symm q).2)

/-- Definitional unfolding of `seyfarthRightStep`. -/
lemma seyfarthRightStep_def (n : ℕ) (M : Matrix (Fin (2 ^ (2 ^ n))) (Fin (2 ^ (2 ^ n))) ℂ) :
    seyfarthRightStep n M =
      Matrix.reindex (seyfarthIndexEquiv n) (seyfarthIndexEquiv n) (M ⊗ₖ M) *
        Matrix.diagonal (fun q ↦
          (Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) *
            M ((seyfarthIndexEquiv n).symm q).1 ((seyfarthIndexEquiv n).symm q).2) := by rfl

private lemma seyfarthRightStep_eq_reindex (n : ℕ)
    (M : Matrix (Fin (2 ^ (2 ^ n))) (Fin (2 ^ (2 ^ n))) ℂ) :
    seyfarthRightStep n M =
      Matrix.reindex (seyfarthIndexEquiv n) (seyfarthIndexEquiv n)
        ((M ⊗ₖ M) * seyfarthDiagBlock n M) := by
  ext i j
  simp only [seyfarthRightStep_def, seyfarthDiagBlock, Matrix.mul_diagonal, Matrix.reindex_apply,
    Matrix.submatrix_apply]

/-- Corrected Seyfarth recursive unitary sequence (`seyfarthRightUnitary n`), matching Seyfarth's
thesis (`arXiv:1907.02726`) with right-product ordering $(M \otimes M)\,\mathrm{diag}[M]$. -/
noncomputable def seyfarthRightUnitary :
    (n : ℕ) → Matrix (Fin (2 ^ (2 ^ n))) (Fin (2 ^ (2 ^ n))) ℂ
  | 0 => qubitCyclicMUBMat
  | n + 1 => seyfarthRightStep n (seyfarthRightUnitary n)

/-- Base case $n = 0$ of `seyfarthRightUnitary`. -/
@[simp, grind =]
lemma seyfarthRightUnitary_zero : seyfarthRightUnitary 0 = qubitCyclicMUBMat := by rfl

/-- Step recurrence for `seyfarthRightUnitary`. -/
lemma seyfarthRightUnitary_succ (n : ℕ) :
    seyfarthRightUnitary (n + 1) = seyfarthRightStep n (seyfarthRightUnitary n) := by rfl

private lemma seyfarthRightUnitary_unitary_and_flat (n : ℕ) :
    seyfarthRightUnitary n ∈ Matrix.unitaryGroup (Fin (2 ^ (2 ^ n))) ℂ ∧
      ∀ i j, ‖seyfarthRightUnitary n i j‖ ^ 2 = 1 / (2 : ℝ) ^ (2 ^ n) := by
  induction n with
  | zero => exact ⟨qubitCyclicMUBMat_mem_unitaryGroup, qubitCyclicMUBMat_flat⟩
  | succ n ih =>
    rcases ih with ⟨hU, hflat⟩
    refine ⟨?_, fun i j ↦ ?_⟩
    · rw [seyfarthRightUnitary_succ, seyfarthRightStep_eq_reindex]
      exact reindex_mem_unitaryGroup (seyfarthIndexEquiv n)
        (Submonoid.mul_mem _ (kronecker_self_mem_unitaryGroup hU)
          (seyfarthDiagBlock_mem_unitaryGroup hflat))
    · rw [seyfarthRightUnitary_succ, seyfarthRightStep_eq_reindex, Matrix.reindex_apply,
        Matrix.submatrix_apply, seyfarthDiagBlock, Matrix.mul_diagonal, Matrix.kroneckerMap_apply]
      simp_rw [norm_mul, mul_pow, sqrt_two_pow_norm_sq, hflat]
      have hne : (2 : ℝ) ^ (2 ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [pow_succ, pow_mul]; field_simp

/-- Every corrected matrix `seyfarthRightUnitary n` belongs to $\mathcal{U}(2^{2^n})$. -/
theorem seyfarthRightUnitary_mem_unitaryGroup (n : ℕ) :
    seyfarthRightUnitary n ∈ Matrix.unitaryGroup (Fin (2 ^ (2 ^ n))) ℂ :=
  (seyfarthRightUnitary_unitary_and_flat n).1

/-- Entrywise squared modulus of `seyfarthRightUnitary n`. -/
theorem seyfarthRightUnitary_entry_norm_sq (n : ℕ) (i j : Fin (2 ^ (2 ^ n))) :
    ‖seyfarthRightUnitary n i j‖ ^ 2 = 1 / (2 : ℝ) ^ (2 ^ n) :=
  (seyfarthRightUnitary_unitary_and_flat n).2 i j

end CorrectedRightConstruction

/-! ### 3. Bit-Vector Indexing, Pauli Weyl Operators, and Wiedemann Equivalence -/

section PauliAndClifford

private def vecSplitEquiv (n : ℕ) :
    (Fin (2 ^ (n + 1)) → ZMod 2) ≃ (Fin (2 ^ n) → ZMod 2) × (Fin (2 ^ n) → ZMod 2) :=
  (Equiv.piCongrLeft' (fun _ ↦ ZMod 2) (Matrix.wiedemannSplitEquiv n)).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2))

private lemma vecSplitEquiv_apply_fst (n : ℕ) (v : Fin (2 ^ (n + 1)) → ZMod 2)
    (i : Fin (2 ^ n)) :
    (vecSplitEquiv n v).1 i = v (Matrix.wiedemannSplitEquiv n (Sum.inl i)) := by
  simp [vecSplitEquiv]

private lemma vecSplitEquiv_apply_snd (n : ℕ) (v : Fin (2 ^ (n + 1)) → ZMod 2)
    (i : Fin (2 ^ n)) :
    (vecSplitEquiv n v).2 i = v (Matrix.wiedemannSplitEquiv n (Sum.inr i)) := by
  simp [vecSplitEquiv]

private lemma vecSplitEquiv_add (n : ℕ) (u v : Fin (2 ^ (n + 1)) → ZMod 2) :
    vecSplitEquiv n (u + v) =
      ((vecSplitEquiv n u).1 + (vecSplitEquiv n v).1,
        (vecSplitEquiv n u).2 + (vecSplitEquiv n v).2) := by
  ext i <;> simp [vecSplitEquiv_apply_fst, vecSplitEquiv_apply_snd]

private lemma dotProduct_vecSplitEquiv (n : ℕ) (z u : Fin (2 ^ (n + 1)) → ZMod 2) :
    dotProduct z u =
      dotProduct (vecSplitEquiv n z).1 (vecSplitEquiv n u).1 +
        dotProduct (vecSplitEquiv n z).2 (vecSplitEquiv n u).2 := by
  simp only [dotProduct]
  rw [← (Matrix.wiedemannSplitEquiv n).sum_comp (fun j ↦ z j * u j), Fintype.sum_sum_type]
  simp only [vecSplitEquiv_apply_fst, vecSplitEquiv_apply_snd]

private lemma vecSplitEquiv_mulVec {n : ℕ}
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) (ZMod 2))
    (x : Fin (2 ^ (n + 1)) → ZMod 2) :
    vecSplitEquiv n (M *ᵥ x) =
      (M.submatrix (Matrix.wiedemannSplitEquiv n ∘ Sum.inl)
          (Matrix.wiedemannSplitEquiv n ∘ Sum.inl) *ᵥ (vecSplitEquiv n x).1 +
        M.submatrix (Matrix.wiedemannSplitEquiv n ∘ Sum.inl)
          (Matrix.wiedemannSplitEquiv n ∘ Sum.inr) *ᵥ (vecSplitEquiv n x).2,
       M.submatrix (Matrix.wiedemannSplitEquiv n ∘ Sum.inr)
          (Matrix.wiedemannSplitEquiv n ∘ Sum.inl) *ᵥ (vecSplitEquiv n x).1 +
        M.submatrix (Matrix.wiedemannSplitEquiv n ∘ Sum.inr)
          (Matrix.wiedemannSplitEquiv n ∘ Sum.inr) *ᵥ (vecSplitEquiv n x).2) := by
  ext i <;>
  · first | rw [vecSplitEquiv_apply_fst] | rw [vecSplitEquiv_apply_snd]
    simp only [Matrix.mulVec, dotProduct]
    rw [← (Matrix.wiedemannSplitEquiv n).sum_comp, Fintype.sum_sum_type]
    simp [Matrix.mulVec, dotProduct, vecSplitEquiv_apply_fst, vecSplitEquiv_apply_snd]

private lemma vecSplitEquiv_fromBlocks_mulVec (n : ℕ)
    (A B C D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2))
    (x : Fin (2 ^ (n + 1)) → ZMod 2) :
    vecSplitEquiv n (Matrix.reindex (Matrix.wiedemannSplitEquiv n)
        (Matrix.wiedemannSplitEquiv n) (Matrix.fromBlocks A B C D) *ᵥ x) =
      (A *ᵥ (vecSplitEquiv n x).1 + B *ᵥ (vecSplitEquiv n x).2,
        C *ᵥ (vecSplitEquiv n x).1 + D *ᵥ (vecSplitEquiv n x).2) := by
  rw [vecSplitEquiv_mulVec]
  ext i <;> simp [Matrix.mulVec, dotProduct, Matrix.reindex_apply]

/-- Recursive bijection `(Fin (2 ^ n) → ZMod 2) ≃ Fin (2 ^ (2 ^ n))` aligned with
`Matrix.wiedemannSplitEquiv` and `seyfarthIndexEquiv`. -/
def seyfarthBitEquiv : (n : ℕ) → (Fin (2 ^ n) → ZMod 2) ≃ Fin (2 ^ (2 ^ n))
  | 0 =>
    { toFun := fun v ↦ ⟨(v 0).val, ZMod.val_lt _⟩
      invFun := fun i _ ↦ (i : ZMod 2)
      left_inv := fun v ↦ funext fun j ↦ by
        have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
        rw [hj]; rcases zmod2_cases (v 0) with h | h
        · simp [h]
        · simp only [h]; apply Fin.ext; simp [ZMod.val_one]; rfl
      right_inv := fun i ↦ by
        have hi : (i : ℕ) < 2 := by simpa using i.isLt
        rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1) with h | h
        · have : i = 0 := Fin.ext h; subst this; exact Fin.ext (by simp; rfl)
        · have : i = 1 := Fin.ext h; subst this; exact Fin.ext (by simp; rfl) }
  | n + 1 =>
    (vecSplitEquiv n).trans
      ((Equiv.prodCongr (seyfarthBitEquiv n) (seyfarthBitEquiv n)).trans (seyfarthIndexEquiv n))

/-- Base case $n = 0$ of `seyfarthBitEquiv`. -/
lemma seyfarthBitEquiv_zero_apply (v : Fin (2 ^ 0) → ZMod 2) :
    seyfarthBitEquiv 0 v = ⟨(v 0).val, ZMod.val_lt _⟩ := by rfl

/-- Recursive step of `seyfarthBitEquiv`. -/
lemma seyfarthBitEquiv_succ_apply (n : ℕ) (v : Fin (2 ^ (n + 1)) → ZMod 2) :
    seyfarthBitEquiv (n + 1) v =
      seyfarthIndexEquiv n
        (seyfarthBitEquiv n (v ∘ Matrix.wiedemannSplitEquiv n ∘ Sum.inl),
          seyfarthBitEquiv n (v ∘ Matrix.wiedemannSplitEquiv n ∘ Sum.inr)) := by
  change seyfarthIndexEquiv n
    (seyfarthBitEquiv n (vecSplitEquiv n v).1, seyfarthBitEquiv n (vecSplitEquiv n v).2) = _
  rw [show (vecSplitEquiv n v).1 = v ∘ Matrix.wiedemannSplitEquiv n ∘ Sum.inl from
      funext (vecSplitEquiv_apply_fst n v),
    show (vecSplitEquiv n v).2 = v ∘ Matrix.wiedemannSplitEquiv n ∘ Sum.inr from
      funext (vecSplitEquiv_apply_snd n v)]

/-- Sign character $(-1)^b \in \{\pm 1\} \subset \mathbb{C}$ for $b \in \mathbb{F}_2$. -/
def pauliSign (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

/-- Definitional unfolding of `pauliSign`. -/
lemma pauliSign_def (b : ZMod 2) : pauliSign b = if b = 0 then 1 else -1 := by rfl

/-- Value of `pauliSign` at `0`. -/
@[simp, grind =] lemma pauliSign_zero : pauliSign 0 = 1 := by simp [pauliSign_def]

/-- Value of `pauliSign` at `1`. -/
@[simp, grind =] lemma pauliSign_one : pauliSign 1 = -1 := by simp [pauliSign_def]

/-- Additivity of `pauliSign` on `ZMod 2`. -/
lemma pauliSign_add (a b : ZMod 2) : pauliSign (a + b) = pauliSign a * pauliSign b := by
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp [h2]

/-- `pauliSign b` is self-conjugate. -/
@[simp] lemma star_pauliSign (b : ZMod 2) : star (pauliSign b) = pauliSign b := by
  rcases zmod2_cases b with rfl | rfl <;> simp

/-- `pauliSign b` has unit modulus. -/
@[simp] lemma norm_pauliSign (b : ZMod 2) : ‖pauliSign b‖ = 1 := by
  rcases zmod2_cases b with rfl | rfl <;> simp

/-- Squaring `pauliSign b` gives `1`. -/
lemma pauliSign_mul_self (b : ZMod 2) : pauliSign b * pauliSign b = 1 := by
  rcases zmod2_cases b with rfl | rfl <;> simp

/-- Multi-qubit Pauli-$X$ shift matrix $X^x$ indexed by `Fin m → ZMod 2`. -/
def pauliX {m : ℕ} (x : Fin m → ZMod 2) : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ :=
  Matrix.of fun u v ↦ if u + x = v then 1 else 0

/-- Definitional unfolding of `pauliX`. -/
lemma pauliX_def {m : ℕ} (x : Fin m → ZMod 2) :
    pauliX x = Matrix.of fun u v ↦ if u + x = v then 1 else 0 := by rfl

/-- Entry formula for `pauliX`. -/
@[simp, grind =] lemma pauliX_apply {m : ℕ} (x u v : Fin m → ZMod 2) :
    pauliX x u v = if u + x = v then 1 else 0 := by rfl

/-- `pauliX 0` is the identity matrix. -/
@[simp] lemma pauliX_zero (m : ℕ) : pauliX (0 : Fin m → ZMod 2) = 1 := by
  ext u v; simp [Matrix.one_apply]

/-- Multiplication law for `pauliX`. -/
lemma pauliX_mul_pauliX {m : ℕ} (x y : Fin m → ZMod 2) : pauliX x * pauliX y = pauliX (x + y) := by
  ext u w; simp only [Matrix.mul_apply, pauliX_apply]
  rw [Finset.sum_eq_single (u + x) (fun v _ hv ↦ by simp [Ne.symm hv])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp [add_assoc]

/-- `pauliX x` is Hermitian. -/
@[simp] lemma pauliX_conjTranspose {m : ℕ} (x : Fin m → ZMod 2) : (pauliX x)ᴴ = pauliX x := by
  ext u v; simp only [Matrix.conjTranspose_apply, pauliX_apply]
  by_cases h : v + x = u
  · have h' := (zmod2_vec_add_eq_iff v x u).mp h; subst h'; simp [add_assoc, zmod2_vec_add_self]
  · have h' : ¬ u + x = v := fun h'' ↦ h ((zmod2_vec_add_eq_iff v x u).mpr h''.symm)
    simp [h, h']

/-- Multi-qubit Pauli-$Z$ phase matrix $Z^z$ indexed by `Fin m → ZMod 2`. -/
def pauliZ {m : ℕ} (z : Fin m → ZMod 2) : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ :=
  Matrix.of fun u v ↦ if u = v then pauliSign (dotProduct z u) else 0

/-- Definitional unfolding of `pauliZ`. -/
lemma pauliZ_def {m : ℕ} (z : Fin m → ZMod 2) :
    pauliZ z = Matrix.of fun u v ↦ if u = v then pauliSign (dotProduct z u) else 0 := by rfl

/-- Entry formula for `pauliZ`. -/
@[simp, grind =] lemma pauliZ_apply {m : ℕ} (z u v : Fin m → ZMod 2) :
    pauliZ z u v = if u = v then pauliSign (dotProduct z u) else 0 := by rfl

/-- `pauliZ 0` is the identity matrix. -/
@[simp] lemma pauliZ_zero (m : ℕ) : pauliZ (0 : Fin m → ZMod 2) = 1 := by
  ext u v; simp [Matrix.one_apply]

/-- Multiplication law for `pauliZ`. -/
lemma pauliZ_mul_pauliZ {m : ℕ} (z₁ z₂ : Fin m → ZMod 2) :
    pauliZ z₁ * pauliZ z₂ = pauliZ (z₁ + z₂) := by
  ext u w; simp only [Matrix.mul_apply, pauliZ_apply]
  rw [Finset.sum_eq_single u (fun v _ hv ↦ by simp [Ne.symm hv])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp only [↓reduceIte]
  by_cases h : u = w
  · subst h; simp [add_dotProduct, pauliSign_add]
  · simp [h]

/-- `pauliZ z` is Hermitian. -/
@[simp] lemma pauliZ_conjTranspose {m : ℕ} (z : Fin m → ZMod 2) : (pauliZ z)ᴴ = pauliZ z := by
  ext u v; simp only [Matrix.conjTranspose_apply, pauliZ_apply]
  by_cases h : v = u
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Pauli Weyl commutation relation $Z^z X^x = (-1)^{z \cdot x} X^x Z^z$. -/
lemma pauliZ_mul_pauliX {m : ℕ} (z x : Fin m → ZMod 2) :
    pauliZ z * pauliX x = pauliSign (dotProduct z x) • (pauliX x * pauliZ z) := by
  ext u v
  simp only [Matrix.mul_apply, pauliZ_apply, pauliX_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single u (fun w _ hw ↦ by simp [Ne.symm hw])
      (fun hm ↦ absurd (Finset.mem_univ _) hm),
    Finset.sum_eq_single v (fun w _ hw ↦ by simp [hw]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp only [↓reduceIte]
  by_cases h : u + x = v
  · subst h; simp only [↓reduceIte, mul_one, one_mul, dotProduct_add, pauliSign_add]
    rw [mul_left_comm, pauliSign_mul_self, mul_one]
  · simp [h]

/-- Multi-qubit Weyl operator $X^x Z^z$ indexed by `Fin m → ZMod 2`. -/
def pauliXZ {m : ℕ} (x z : Fin m → ZMod 2) : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ :=
  pauliX x * pauliZ z

/-- Definitional unfolding of `pauliXZ`. -/
lemma pauliXZ_def {m : ℕ} (x z : Fin m → ZMod 2) : pauliXZ x z = pauliX x * pauliZ z := by rfl

/-- Entry formula for `pauliXZ`. -/
@[simp, grind =] lemma pauliXZ_apply {m : ℕ} (x z u v : Fin m → ZMod 2) :
    pauliXZ x z u v = if u + x = v then pauliSign (dotProduct z v) else 0 := by
  simp only [pauliXZ_def, Matrix.mul_apply, pauliX_apply, pauliZ_apply]
  rw [Finset.sum_eq_single v (fun w _ hw ↦ by simp [hw]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp

/-- `pauliXZ 0 0` is the identity matrix. -/
lemma pauliXZ_zero_zero (m : ℕ) : pauliXZ (0 : Fin m → ZMod 2) 0 = 1 := by
  rw [pauliXZ_def, pauliX_zero, pauliZ_zero, Matrix.one_mul]

/-- `pauliXZ 0 z` reduces to `pauliZ z`. -/
@[simp] lemma pauliXZ_zero_left {m : ℕ} (z : Fin m → ZMod 2) : pauliXZ 0 z = pauliZ z := by
  rw [pauliXZ_def, pauliX_zero, Matrix.one_mul]

/-- `pauliXZ x 0` reduces to `pauliX x`. -/
@[simp] lemma pauliXZ_zero_right {m : ℕ} (x : Fin m → ZMod 2) : pauliXZ x 0 = pauliX x := by
  rw [pauliXZ_def, pauliZ_zero, Matrix.mul_one]

/-- Multiplication law for Weyl operators `pauliXZ`. -/
lemma pauliXZ_mul_pauliXZ {m : ℕ} (x₁ z₁ x₂ z₂ : Fin m → ZMod 2) :
    pauliXZ x₁ z₁ * pauliXZ x₂ z₂ =
      pauliSign (dotProduct z₁ x₂) • pauliXZ (x₁ + x₂) (z₁ + z₂) := by
  rw [pauliXZ_def, pauliXZ_def, pauliXZ_def, Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZ z₁),
    pauliZ_mul_pauliX, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc (pauliX x₂),
    pauliZ_mul_pauliZ, ← Matrix.mul_assoc (pauliX x₁), pauliX_mul_pauliX]

private lemma reindex_vecSplit_pauliX (n : ℕ) (x : Fin (2 ^ (n + 1)) → ZMod 2) :
    Matrix.reindex (vecSplitEquiv n) (vecSplitEquiv n) (pauliX x) =
      pauliX (vecSplitEquiv n x).1 ⊗ₖ pauliX (vecSplitEquiv n x).2 := by
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker_apply, pauliX_apply]
  have hiff : (vecSplitEquiv n).symm (u₁, u₂) + x = (vecSplitEquiv n).symm (v₁, v₂) ↔
      u₁ + (vecSplitEquiv n x).1 = v₁ ∧ u₂ + (vecSplitEquiv n x).2 = v₂ := by
    rw [← (vecSplitEquiv n).apply_eq_iff_eq, vecSplitEquiv_add, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Prod.ext_iff]
  by_cases h1 : u₁ + (vecSplitEquiv n x).1 = v₁ <;>
    by_cases h2 : u₂ + (vecSplitEquiv n x).2 = v₂ <;> simp [hiff, h1, h2]

private lemma reindex_vecSplit_pauliZ (n : ℕ) (z : Fin (2 ^ (n + 1)) → ZMod 2) :
    Matrix.reindex (vecSplitEquiv n) (vecSplitEquiv n) (pauliZ z) =
      pauliZ (vecSplitEquiv n z).1 ⊗ₖ pauliZ (vecSplitEquiv n z).2 := by
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker_apply, pauliZ_apply,
    Equiv.apply_eq_iff_eq, Prod.ext_iff]
  by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂ <;>
    simp [h1, h2, dotProduct_vecSplitEquiv, Equiv.apply_symm_apply, pauliSign_add]

private lemma reindex_vecSplit_pauliXZ (n : ℕ) (x z : Fin (2 ^ (n + 1)) → ZMod 2) :
    Matrix.reindex (vecSplitEquiv n) (vecSplitEquiv n) (pauliXZ x z) =
      pauliXZ (vecSplitEquiv n x).1 (vecSplitEquiv n z).1 ⊗ₖ
        pauliXZ (vecSplitEquiv n x).2 (vecSplitEquiv n z).2 := by
  rw [pauliXZ_def, reindex_mul, reindex_vecSplit_pauliX, reindex_vecSplit_pauliZ,
    ← Matrix.mul_kronecker_mul, ← pauliXZ_def, ← pauliXZ_def]

private lemma reindex_seyfarthBitEquiv_step (n : ℕ)
    (M : Matrix (Fin (2 ^ (2 ^ n)) × Fin (2 ^ (2 ^ n)))
      (Fin (2 ^ (2 ^ n)) × Fin (2 ^ (2 ^ n))) ℂ) :
    Matrix.reindex (vecSplitEquiv n) (vecSplitEquiv n)
      (Matrix.reindex (seyfarthBitEquiv (n + 1)).symm (seyfarthBitEquiv (n + 1)).symm
        (Matrix.reindex (seyfarthIndexEquiv n) (seyfarthIndexEquiv n) M)) =
      Matrix.reindex (Equiv.prodCongr (seyfarthBitEquiv n).symm (seyfarthBitEquiv n).symm)
        (Equiv.prodCongr (seyfarthBitEquiv n).symm (seyfarthBitEquiv n).symm) M := by
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.symm_symm,
    Equiv.prodCongr_apply, Prod.map_apply]
  have h : ∀ p₁ p₂ : Fin (2 ^ n) → ZMod 2,
      (seyfarthIndexEquiv n).symm
        (seyfarthBitEquiv (n + 1) ((vecSplitEquiv n).symm (p₁, p₂))) =
        (seyfarthBitEquiv n p₁, seyfarthBitEquiv n p₂) := fun p₁ p₂ ↦ by
    change (seyfarthIndexEquiv n).symm (seyfarthIndexEquiv n
      (seyfarthBitEquiv n (vecSplitEquiv n ((vecSplitEquiv n).symm (p₁, p₂))).1,
       seyfarthBitEquiv n (vecSplitEquiv n ((vecSplitEquiv n).symm (p₁, p₂))).2)) = _
    simp
  rw [h, h]

private lemma pauliX_mul_left_apply {m : ℕ} (a : Fin m → ZMod 2)
    (M : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ) (u v : Fin m → ZMod 2) :
    (pauliX a * M) u v = M (u + a) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (u + a) (fun w _ hw ↦ by simp [Ne.symm hw])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp

private lemma mul_pauliX_right_apply {m : ℕ} (b : Fin m → ZMod 2)
    (M : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ) (u v : Fin m → ZMod 2) :
    (M * pauliX b) u v = M u (v + b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (v + b)
    (fun w _ hw ↦ by simp [zmod2_vec_add_eq_iff w b v, hw])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp [add_assoc, zmod2_vec_add_self]

private lemma pauliZ_mul_left_apply {m : ℕ} (a : Fin m → ZMod 2)
    (M : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ) (u v : Fin m → ZMod 2) :
    (pauliZ a * M) u v = pauliSign (dotProduct a u) * M u v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single u (fun w _ hw ↦ by simp [Ne.symm hw])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp

private lemma mul_pauliZ_right_apply {m : ℕ} (b : Fin m → ZMod 2)
    (M : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ) (u v : Fin m → ZMod 2) :
    (M * pauliZ b) u v = M u v * pauliSign (dotProduct b v) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single v (fun w _ hw ↦ by simp [hw])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp

private lemma reindex_diag_prodCongr {n : ℕ}
    (U_orig : Matrix (Fin (2 ^ (2 ^ n))) (Fin (2 ^ (2 ^ n))) ℂ) :
    let e := Equiv.prodCongr (seyfarthBitEquiv n).symm (seyfarthBitEquiv n).symm
    let U := Matrix.reindex (seyfarthBitEquiv n).symm (seyfarthBitEquiv n).symm U_orig
    Matrix.reindex e e (seyfarthDiagBlock n U_orig) =
      Matrix.diagonal fun p ↦ (Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) * U p.1 p.2 := by
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, seyfarthDiagBlock, Matrix.diagonal_apply]
  by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂ <;> simp [h1, h2]

private lemma diag_conj_pauliXZ_kronecker {n : ℕ}
    {U : Matrix (Fin (2 ^ n) → ZMod 2) (Fin (2 ^ n) → ZMod 2) ℂ}
    (hflat : ∀ u v, ‖U u v‖ ^ 2 = 1 / (2 : ℝ) ^ (2 ^ n))
    {a₁ b₁ a₂ b₂ p q : Fin (2 ^ n) → ZMod 2} {c : ℂ} (hc : ‖c‖ = 1)
    (hXUX : pauliX a₁ * U * pauliX a₂ = c • (pauliZ p * U * pauliZ q)) :
    let D := Matrix.diagonal fun r : (Fin (2 ^ n) → ZMod 2) × (Fin (2 ^ n) → ZMod 2) ↦
      (Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) * U r.1 r.2
    ∃ c' : ℂ, ‖c'‖ = 1 ∧
      D * (pauliXZ a₁ b₁ ⊗ₖ pauliXZ a₂ b₂) * Dᴴ =
        c' • (pauliXZ a₁ (b₁ + p) ⊗ₖ pauliXZ a₂ (b₂ + q)) := by
  intro D
  let c' : ℂ := star c * pauliSign (dotProduct p a₁) * pauliSign (dotProduct q a₂)
  refine ⟨c', by simp [c', hc], ?_⟩
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose,
    Pi.star_apply, Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul, pauliXZ_apply]
  by_cases h1 : u₁ + a₁ = v₁ <;> by_cases h2 : u₂ + a₂ = v₂
  · subst h1 h2
    have hshift : U (u₁ + a₁) (u₂ + a₂) =
        c * pauliSign (dotProduct p u₁) * U u₁ u₂ * pauliSign (dotProduct q u₂) := by
      have hL : (pauliX a₁ * U * pauliX a₂) u₁ u₂ = U (u₁ + a₁) (u₂ + a₂) := by
        rw [Matrix.mul_assoc, pauliX_mul_left_apply, mul_pauliX_right_apply]
      have hR : (c • (pauliZ p * U * pauliZ q)) u₁ u₂ =
          c * pauliSign (dotProduct p u₁) * U u₁ u₂ * pauliSign (dotProduct q u₂) := by
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, pauliZ_mul_left_apply,
          mul_pauliZ_right_apply]; ring
      rw [← hL, hXUX, hR]
    have hnormU := diag_entry_mul_star_self (hflat u₁ u₂)
    have hsr : star (Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) =
        (Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) := Complex.conj_ofReal _
    simp only [↓reduceIte, hshift, star_mul', star_pauliSign, add_dotProduct, dotProduct_add,
      pauliSign_add]
    calc _ = ((Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) * U u₁ u₂ *
            star ((Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) * U u₁ u₂)) *
            (star c * (pauliSign (dotProduct p a₁) * pauliSign (dotProduct p a₁)) *
              (pauliSign (dotProduct q a₂) * pauliSign (dotProduct q a₂)) *
              pauliSign (dotProduct b₁ u₁) * pauliSign (dotProduct b₁ a₁) *
              pauliSign (dotProduct b₂ u₂) * pauliSign (dotProduct b₂ a₂) *
              pauliSign (dotProduct p u₁) * pauliSign (dotProduct q u₂)) := by
          rw [pauliSign_mul_self, pauliSign_mul_self, star_mul', hsr]; ring
      _ = c' * _ := by rw [hnormU, one_mul]; dsimp [c']; ring
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma diag_conj_pauliZ_kronecker {n : ℕ}
    {U : Matrix (Fin (2 ^ n) → ZMod 2) (Fin (2 ^ n) → ZMod 2) ℂ}
    (hflat : ∀ u v, ‖U u v‖ ^ 2 = 1 / (2 : ℝ) ^ (2 ^ n)) (z₁ z₂ : Fin (2 ^ n) → ZMod 2) :
    let D := Matrix.diagonal fun p : (Fin (2 ^ n) → ZMod 2) × (Fin (2 ^ n) → ZMod 2) ↦
      (Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) * U p.1 p.2
    D * (pauliZ z₁ ⊗ₖ pauliZ z₂) * Dᴴ = pauliZ z₁ ⊗ₖ pauliZ z₂ := by
  intro D; ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose,
    Pi.star_apply, Matrix.kronecker_apply, pauliZ_apply]
  by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂
  · subst h1 h2; simp only [↓reduceIte]
    have hmul := diag_entry_mul_star_self (hflat u₁ u₂)
    calc _ = ((Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) * U u₁ u₂ *
            star ((Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) * U u₁ u₂)) *
            (pauliSign (dotProduct z₁ u₁) * pauliSign (dotProduct z₂ u₂)) := by ring
      _ = _ := by rw [hmul, one_mul]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private noncomputable def seyfarthRightBit (n : ℕ) :
    Matrix (Fin (2 ^ n) → ZMod 2) (Fin (2 ^ n) → ZMod 2) ℂ :=
  Matrix.reindex (seyfarthBitEquiv n).symm (seyfarthBitEquiv n).symm (seyfarthRightUnitary n)

private lemma seyfarthRightBit_mem_unitaryGroup (n : ℕ) :
    seyfarthRightBit n ∈ Matrix.unitaryGroup (Fin (2 ^ n) → ZMod 2) ℂ :=
  reindex_mem_unitaryGroup (seyfarthBitEquiv n).symm (seyfarthRightUnitary_mem_unitaryGroup n)

private lemma seyfarthRightBit_unitary_eq (n : ℕ) :
    (seyfarthRightBit n)ᴴ * seyfarthRightBit n = 1 ∧
      seyfarthRightBit n * (seyfarthRightBit n)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact ⟨Matrix.mem_unitaryGroup_iff'.mp (seyfarthRightBit_mem_unitaryGroup n),
    Matrix.mem_unitaryGroup_iff.mp (seyfarthRightBit_mem_unitaryGroup n)⟩

private lemma bitZero_eq_zero_or_one (v : Fin (2 ^ 0) → ZMod 2) :
    v = 0 ∨ v = (fun _ ↦ 1) := by
  rcases zmod2_cases (v 0) with h | h
  · left; ext i; have hi : i = 0 := Fin.ext (by have := i.isLt; omega); rw [hi, h]; rfl
  · right; ext i; have hi : i = 0 := Fin.ext (by have := i.isLt; omega); rw [hi, h]

private lemma seyfarthRightBit_zero_X_and_Z :
    (seyfarthRightBit 0 * pauliX (fun _ ↦ (1 : ZMod 2)) * (seyfarthRightBit 0)ᴴ =
      Complex.I • pauliXZ (fun _ ↦ 1) (fun _ ↦ 1)) ∧
    (seyfarthRightBit 0 * pauliZ (fun _ ↦ (1 : ZMod 2)) * (seyfarthRightBit 0)ᴴ =
      pauliX (fun _ ↦ 1)) := by
  have hbit0 : (seyfarthBitEquiv 0).symm 0 = (0 : Fin (2 ^ 0) → ZMod 2) := by ext i; rfl
  have hbit1 : (seyfarthBitEquiv 0).symm 1 = (fun _ ↦ 1) := by ext i; rfl
  have hU0 : Matrix.reindex (seyfarthBitEquiv 0) (seyfarthBitEquiv 0) (seyfarthRightBit 0) =
      qubitCyclicMUBMat := by ext i j; simp [seyfarthRightBit, Matrix.reindex_apply]
  have hX0 : Matrix.reindex (seyfarthBitEquiv 0) (seyfarthBitEquiv 0)
      (pauliX (fun _ ↦ (1 : ZMod 2))) = Matrix.of ![![(0 : ℂ), 1], ![1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, hbit0, hbit1, funext_iff, zmod2_add_self]
  have hZ0 : Matrix.reindex (seyfarthBitEquiv 0) (seyfarthBitEquiv 0)
      (pauliZ (fun _ ↦ (1 : ZMod 2))) = Matrix.of ![![(1 : ℂ), 0], ![0, -1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, hbit0, hbit1, funext_iff, dotProduct]
  have hXZ0 : Matrix.reindex (seyfarthBitEquiv 0) (seyfarthBitEquiv 0)
      (pauliXZ (fun _ ↦ (1 : ZMod 2)) (fun _ ↦ (1 : ZMod 2))) =
      Matrix.of ![![(0 : ℂ), -1], ![1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, hbit0, hbit1, funext_iff, zmod2_add_self, dotProduct]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hQ : qubitCyclicMUBMat =
      ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of ![![(1 : ℂ), -Complex.I], ![1, Complex.I]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [qubitCyclicMUBMat_apply, one_div]
  have hQH : qubitCyclicMUBMatᴴ =
      ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of ![![(1 : ℂ), 1], ![Complex.I, -Complex.I]] := by
    rw [hQ, Matrix.conjTranspose_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.conj_I]
  constructor
  · apply reindex_inj (seyfarthBitEquiv 0)
    rw [reindex_mul, reindex_mul, ← Matrix.conjTranspose_reindex, hU0, hX0]
    rw [show Matrix.reindex (seyfarthBitEquiv 0) (seyfarthBitEquiv 0)
        (Complex.I • pauliXZ (fun _ ↦ (1 : ZMod 2)) (fun _ ↦ (1 : ZMod 2))) =
        Complex.I • Matrix.of ![![(0 : ℂ), -1], ![1, 0]] by rw [← hXZ0]; rfl, hQH, hQ]
    ext i j
    simp only [Nat.pow_zero, Nat.reducePow, Matrix.smul_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> dsimp
    · field_simp [hne]; ring
    · field_simp [hne]; ring_nf; rw [hsq]
    · field_simp [hne]; ring_nf; rw [hsq]
    · field_simp [hne]; ring
  · apply reindex_inj (seyfarthBitEquiv 0)
    rw [reindex_mul, reindex_mul, ← Matrix.conjTranspose_reindex, hU0, hZ0, hX0, hQH, hQ]
    ext i j
    simp only [Nat.pow_zero, Nat.reducePow, Matrix.smul_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> dsimp <;>
      (field_simp [hne]; ring_nf; rw [Complex.I_sq]; (try rw [hsq]); ring)

private lemma pauliXZ_zero_conj (x z : Fin (2 ^ 0) → ZMod 2) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      seyfarthRightBit 0 * pauliXZ x z * (seyfarthRightBit 0)ᴴ =
        ω • pauliXZ (Matrix.wiedemannMat 0 *ᵥ x + z) x := by
  set e : Fin (2 ^ 0) → ZMod 2 := fun _ ↦ 1
  rw [Matrix.wiedemannMat_zero, Matrix.one_mulVec]
  rcases bitZero_eq_zero_or_one x with rfl | rfl <;>
    rcases bitZero_eq_zero_or_one z with rfl | rfl
  · exact ⟨1, by simp, by simp [(seyfarthRightBit_unitary_eq 0).2]⟩
  · exact ⟨1, by simp, by simpa [one_smul] using seyfarthRightBit_zero_X_and_Z.2⟩
  · exact ⟨Complex.I, by simp, by simpa [pauliXZ_zero_right] using seyfarthRightBit_zero_X_and_Z.1⟩
  · refine ⟨-Complex.I, by simp, ?_⟩
    rw [zmod2_vec_add_self, pauliXZ_zero_left]
    have hsplit : seyfarthRightBit 0 * pauliXZ e e * (seyfarthRightBit 0)ᴴ =
        (seyfarthRightBit 0 * pauliX e * (seyfarthRightBit 0)ᴴ) *
          (seyfarthRightBit 0 * pauliZ e * (seyfarthRightBit 0)ᴴ) := by
      simp only [pauliXZ_def, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (seyfarthRightBit 0)ᴴ, (seyfarthRightBit_unitary_eq 0).1,
        Matrix.one_mul]
    rw [hsplit, seyfarthRightBit_zero_X_and_Z.1, seyfarthRightBit_zero_X_and_Z.2, Matrix.smul_mul,
      pauliXZ_def, Matrix.mul_assoc, pauliZ_mul_pauliX, Matrix.mul_smul, ← Matrix.mul_assoc,
      pauliX_mul_pauliX, zmod2_vec_add_self, pauliX_zero, Matrix.one_mul, smul_smul,
      show dotProduct e e = 1 by simp [dotProduct, e], pauliSign_one]
    ring_nf

private lemma pauliXZ_conj_from_step {m : ℕ} {U : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ}
    {A : Matrix (Fin m) (Fin m) (ZMod 2)} (hUU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (hconj : ∀ x z, ∃ ω : ℂ, ‖ω‖ = 1 ∧ U * pauliXZ x z * Uᴴ = ω • pauliXZ (A *ᵥ x + z) x)
    (x₁ x₂ : Fin m → ZMod 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      pauliX x₁ * U * pauliX x₂ = c • (pauliZ x₂ * U * pauliZ (A *ᵥ x₂ + x₁)) := by
  rcases hconj 0 x₁ with ⟨ω₁, hω₁, hU₁⟩
  rw [pauliXZ_zero_left, Matrix.mulVec_zero, zero_add, pauliXZ_zero_right] at hU₁
  have hX₁ : pauliX x₁ * U = star ω₁ • (U * pauliZ x₁) := by
    have hm := congrArg (· * U) hU₁
    rw [Matrix.mul_assoc, hUU.1, Matrix.mul_one, Matrix.smul_mul] at hm
    have hm2 := congrArg (star ω₁ • ·) hm
    rw [smul_smul, star_mul_self_s, hω₁, one_pow, Complex.ofReal_one, one_smul] at hm2
    exact hm2.symm
  rcases hconj x₂ (A *ᵥ x₂) with ⟨ω₂, hω₂, hU₂⟩
  rw [zmod2_vec_add_self, pauliXZ_zero_left, pauliXZ_def] at hU₂
  have hX₂ : U * pauliX x₂ = ω₂ • (pauliZ x₂ * U * pauliZ (A *ᵥ x₂)) := by
    have hm' : U * pauliX x₂ * pauliZ (A *ᵥ x₂) = ω₂ • (pauliZ x₂ * U) := by
      have h := congrArg (· * U) hU₂
      rw [Matrix.mul_assoc, hUU.1, Matrix.mul_one, Matrix.smul_mul, ← Matrix.mul_assoc U] at h
      exact h
    have hm2 := congrArg (· * pauliZ (A *ᵥ x₂)) hm'
    rwa [Matrix.mul_assoc, pauliZ_mul_pauliZ, zmod2_vec_add_self, pauliZ_zero, Matrix.mul_one,
      Matrix.smul_mul] at hm2
  refine ⟨star ω₁ * pauliSign (dotProduct x₁ x₂) * ω₂, by simp [hω₁, hω₂], ?_⟩
  calc pauliX x₁ * U * pauliX x₂
      = (star ω₁ • (U * pauliZ x₁)) * pauliX x₂ := by rw [hX₁]
    _ = star ω₁ • (U * (pauliZ x₁ * pauliX x₂)) := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = (star ω₁ * pauliSign (dotProduct x₁ x₂)) • ((U * pauliX x₂) * pauliZ x₁) := by
        rw [pauliZ_mul_pauliX, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    _ = _ := by
        rw [hX₂, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, Matrix.mul_assoc,
          pauliZ_mul_pauliZ, ← Matrix.mul_assoc (pauliZ x₂)]

private lemma seyfarthRightBit_conj_pauliXZ (n : ℕ) :
    ∀ x z : Fin (2 ^ n) → ZMod 2, ∃ ω : ℂ, ‖ω‖ = 1 ∧
      seyfarthRightBit n * pauliXZ x z * (seyfarthRightBit n)ᴴ =
        ω • pauliXZ (Matrix.wiedemannMat n *ᵥ x + z) x := by
  induction n with
  | zero => exact pauliXZ_zero_conj
  | succ n ih =>
    intro x z
    let e := vecSplitEquiv n; let U := seyfarthRightBit n; let A := Matrix.wiedemannMat n
    let D : Matrix ((Fin (2 ^ n) → ZMod 2) × (Fin (2 ^ n) → ZMod 2))
        ((Fin (2 ^ n) → ZMod 2) × (Fin (2 ^ n) → ZMod 2)) ℂ :=
      Matrix.diagonal fun p ↦ (Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) * U p.1 p.2
    have hUsplit : Matrix.reindex e e (seyfarthRightBit (n + 1)) = (U ⊗ₖ U) * D := by
      rw [seyfarthRightBit, seyfarthRightUnitary_succ, seyfarthRightStep_eq_reindex,
        reindex_seyfarthBitEquiv_step, reindex_mul, reindex_diag_prodCongr]; rfl
    let U_split := (U ⊗ₖ U) * D
    have hU_unit : U_splitᴴ * U_split = 1 := by
      have h1 := reindex_mem_unitaryGroup e (seyfarthRightBit_mem_unitaryGroup (n + 1))
      rw [hUsplit] at h1; rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp h1
    let x₁ := (e x).1; let x₂ := (e x).2; let z₁ := (e z).1; let z₂ := (e z).2
    rcases ih 0 z₁ with ⟨ωz₁, hωz₁, hUz₁⟩
    rw [pauliXZ_zero_left, Matrix.mulVec_zero, zero_add, pauliXZ_zero_right] at hUz₁
    rcases ih 0 z₂ with ⟨ωz₂, hωz₂, hUz₂⟩
    rw [pauliXZ_zero_left, Matrix.mulVec_zero, zero_add, pauliXZ_zero_right] at hUz₂
    have hflat : ∀ u v, ‖U u v‖ ^ 2 = 1 / (2 : ℝ) ^ (2 ^ n) := fun _ _ ↦
      seyfarthRightUnitary_entry_norm_sq n _ _
    have hZ_conj : U_split * (pauliZ z₁ ⊗ₖ pauliZ z₂) * U_splitᴴ =
        (ωz₁ * ωz₂) • (pauliX z₁ ⊗ₖ pauliX z₂) := by
      calc U_split * (pauliZ z₁ ⊗ₖ pauliZ z₂) * U_splitᴴ
          = (U ⊗ₖ U) * (D * (pauliZ z₁ ⊗ₖ pauliZ z₂) * Dᴴ) * (U ⊗ₖ U)ᴴ := by
            simp only [U_split, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (U * pauliZ z₁ * Uᴴ) ⊗ₖ (U * pauliZ z₂ * Uᴴ) := by
            rw [diag_conj_pauliZ_kronecker hflat, Matrix.conjTranspose_kronecker,
              ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        _ = (ωz₁ * ωz₂) • (pauliX z₁ ⊗ₖ pauliX z₂) := by
            rw [hUz₁, hUz₂, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    rcases pauliXZ_conj_from_step (seyfarthRightBit_unitary_eq n) ih x₁ x₂ with ⟨c, hc, hXUX⟩
    rcases diag_conj_pauliXZ_kronecker hflat (b₁ := 0) (b₂ := 0) hc hXUX with ⟨c', hc', hDX⟩
    simp only [pauliXZ_zero_right, zero_add] at hDX
    rcases ih x₁ x₂ with ⟨α₁, hα₁, hU₁⟩
    rcases ih x₂ (A *ᵥ x₂ + x₁) with ⟨α₂, hα₂, hU₂⟩
    rw [show A *ᵥ x₂ + (A *ᵥ x₂ + x₁) = x₁ by rw [← add_assoc, zmod2_vec_add_self, zero_add]]
      at hU₂
    have hX_conj : U_split * (pauliX x₁ ⊗ₖ pauliX x₂) * U_splitᴴ =
        (c' * α₁ * α₂) • (pauliXZ (A *ᵥ x₁ + x₂) x₁ ⊗ₖ pauliXZ x₁ x₂) := by
      calc U_split * (pauliX x₁ ⊗ₖ pauliX x₂) * U_splitᴴ
          = (U ⊗ₖ U) * (D * (pauliX x₁ ⊗ₖ pauliX x₂) * Dᴴ) * (U ⊗ₖ U)ᴴ := by
            simp only [U_split, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = c' • ((U * pauliXZ x₁ x₂ * Uᴴ) ⊗ₖ (U * pauliXZ x₂ (A *ᵥ x₂ + x₁) * Uᴴ)) := by
            rw [hDX, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_kronecker,
              ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        _ = (c' * α₁ * α₂) • (pauliXZ (A *ᵥ x₁ + x₂) x₁ ⊗ₖ pauliXZ x₁ x₂) := by
            rw [hU₁, hU₂, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, smul_smul,
              mul_assoc]
    let ω := (c' * α₁ * α₂) * (ωz₁ * ωz₂) *
      pauliSign (dotProduct x₁ z₁) * pauliSign (dotProduct x₂ z₂)
    refine ⟨ω, by simp [ω, hc', hα₁, hα₂, hωz₁, hωz₂], reindex_inj e ?_⟩
    have hLHS_reind :
        Matrix.reindex e e (seyfarthRightBit (n + 1) * pauliXZ x z * (seyfarthRightBit (n + 1))ᴴ) =
          U_split * (pauliXZ x₁ z₁ ⊗ₖ pauliXZ x₂ z₂) * U_splitᴴ := by
      rw [reindex_mul, reindex_mul, ← Matrix.conjTranspose_reindex, hUsplit,
        reindex_vecSplit_pauliXZ]
    have hRHS_reind :
        Matrix.reindex e e (ω • pauliXZ (Matrix.wiedemannMat (n + 1) *ᵥ x + z) x) =
          ω • (pauliXZ (A *ᵥ x₁ + x₂ + z₁) x₁ ⊗ₖ pauliXZ (x₁ + z₂) x₂) := by
      rw [show Matrix.reindex e e (ω • pauliXZ (Matrix.wiedemannMat (n + 1) *ᵥ x + z) x) =
          ω • Matrix.reindex e e (pauliXZ (Matrix.wiedemannMat (n + 1) *ᵥ x + z) x) from rfl,
        reindex_vecSplit_pauliXZ, vecSplitEquiv_add, Matrix.wiedemannMat_succ,
        vecSplitEquiv_fromBlocks_mulVec]
      simp only [Matrix.one_mulVec, Matrix.zero_mulVec]
      change ω • (pauliXZ (A *ᵥ x₁ + x₂ + z₁) x₁ ⊗ₖ pauliXZ (x₁ + 0 + z₂) x₂) = _
      rw [add_zero]
    rw [hLHS_reind, hRHS_reind]
    have hfact : pauliXZ x₁ z₁ ⊗ₖ pauliXZ x₂ z₂ =
        (pauliX x₁ ⊗ₖ pauliX x₂) * (pauliZ z₁ ⊗ₖ pauliZ z₂) := by
      rw [pauliXZ_def, pauliXZ_def, ← Matrix.mul_kronecker_mul]
    calc U_split * (pauliXZ x₁ z₁ ⊗ₖ pauliXZ x₂ z₂) * U_splitᴴ
        = (U_split * (pauliX x₁ ⊗ₖ pauliX x₂) * U_splitᴴ) *
            (U_split * (pauliZ z₁ ⊗ₖ pauliZ z₂) * U_splitᴴ) := by
          rw [hfact]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U_splitᴴ, hU_unit, Matrix.one_mul]
      _ = ((c' * α₁ * α₂) • (pauliXZ (A *ᵥ x₁ + x₂) x₁ ⊗ₖ pauliXZ x₁ x₂)) *
            ((ωz₁ * ωz₂) • (pauliX z₁ ⊗ₖ pauliX z₂)) := by rw [hX_conj, hZ_conj]
      _ = ((c' * α₁ * α₂) * (ωz₁ * ωz₂)) •
            ((pauliXZ (A *ᵥ x₁ + x₂) x₁ * pauliXZ z₁ 0) ⊗ₖ (pauliXZ x₁ x₂ * pauliXZ z₂ 0)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul,
            pauliXZ_zero_right, pauliXZ_zero_right]
      _ = _ := by
          rw [pauliXZ_mul_pauliXZ, pauliXZ_mul_pauliXZ, add_zero, add_zero,
            Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, smul_smul]

private lemma bit_pow_conj_pauliXZ {n : ℕ}
    (U : Matrix (Fin (2 ^ n) → ZMod 2) (Fin (2 ^ n) → ZMod 2) ℂ)
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) (ZMod 2))
    (hstep : ∀ x z, ∃ ω : ℂ, ‖ω‖ = 1 ∧
      U * pauliXZ x z * Uᴴ =
        ω • pauliXZ (vecSplitEquiv n (M *ᵥ (vecSplitEquiv n).symm (x, z))).1
          (vecSplitEquiv n (M *ᵥ (vecSplitEquiv n).symm (x, z))).2)
    (k : ℕ) (x z : Fin (2 ^ n) → ZMod 2) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      (U ^ k) * pauliXZ x z * (U ^ k)ᴴ =
        ω • pauliXZ (vecSplitEquiv n ((M ^ k) *ᵥ (vecSplitEquiv n).symm (x, z))).1
          (vecSplitEquiv n ((M ^ k) *ᵥ (vecSplitEquiv n).symm (x, z))).2 := by
  induction k with
  | zero => exact ⟨1, by simp, by simp [Equiv.apply_symm_apply]⟩
  | succ k ih =>
    rcases ih with ⟨ωk, hωk, hpow⟩
    set w := (vecSplitEquiv n).symm (x, z)
    set xk := (vecSplitEquiv n ((M ^ k) *ᵥ w)).1
    set zk := (vecSplitEquiv n ((M ^ k) *ᵥ w)).2
    rcases hstep xk zk with ⟨ω', hω', hs⟩
    refine ⟨ωk * ω', by simp [hωk, hω'], ?_⟩
    rw [show (M ^ (k + 1)) *ᵥ w = M *ᵥ ((M ^ k) *ᵥ w) by simp [pow_succ', Matrix.mulVec_mulVec],
      ← (vecSplitEquiv n).symm_apply_apply ((M ^ k) *ᵥ w)]
    calc (U ^ (k + 1)) * pauliXZ x z * (U ^ (k + 1))ᴴ
        = U * ((U ^ k) * pauliXZ x z * (U ^ k)ᴴ) * Uᴴ := by
          rw [pow_succ', Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = ωk • (U * pauliXZ xk zk * Uᴴ) := by rw [hpow, Matrix.mul_smul, Matrix.smul_mul]
      _ = (ωk * ω') • _ := by rw [hs, smul_smul]

private lemma seyfarthRightBit_pow_conj_pauliZ (n k : ℕ) (z : Fin (2 ^ n) → ZMod 2) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      (seyfarthRightBit n ^ k) * pauliZ z * (seyfarthRightBit n ^ k)ᴴ =
        ω • pauliXZ
          (((Matrix.wiedemannMat (n + 1) ^ k).submatrix
            (Matrix.wiedemannSplitEquiv n ∘ Sum.inl)
            (Matrix.wiedemannSplitEquiv n ∘ Sum.inr)) *ᵥ z)
          (((Matrix.wiedemannMat (n + 1) ^ k).submatrix
            (Matrix.wiedemannSplitEquiv n ∘ Sum.inr)
            (Matrix.wiedemannSplitEquiv n ∘ Sum.inr)) *ᵥ z) := by
  have hstep : ∀ x' z', ∃ ω : ℂ, ‖ω‖ = 1 ∧
      seyfarthRightBit n * pauliXZ x' z' * (seyfarthRightBit n)ᴴ =
        ω • pauliXZ
          (vecSplitEquiv n (Matrix.wiedemannMat (n + 1) *ᵥ (vecSplitEquiv n).symm (x', z'))).1
          (vecSplitEquiv n (Matrix.wiedemannMat (n + 1) *ᵥ (vecSplitEquiv n).symm (x', z'))).2 :=
    fun x' z' ↦ by
      rw [Matrix.wiedemannMat_succ, vecSplitEquiv_fromBlocks_mulVec, Equiv.apply_symm_apply]
      simpa [Matrix.one_mulVec, Matrix.zero_mulVec] using seyfarthRightBit_conj_pauliXZ n x' z'
  rcases bit_pow_conj_pauliXZ (seyfarthRightBit n) (Matrix.wiedemannMat (n + 1)) hstep k 0 z with
    ⟨ω, hω, h⟩
  rw [pauliXZ_zero_left, vecSplitEquiv_mulVec, Equiv.apply_symm_apply] at h
  simp only [Matrix.mulVec_zero, zero_add] at h; exact ⟨ω, hω, h⟩

private lemma entry_eq_of_conj_pauliZ {m : ℕ}
    {P : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ} (hPP : Pᴴ * P = 1 ∧ P * Pᴴ = 1)
    {z b c : Fin m → ZMod 2} {ω : ℂ} (hconj : P * pauliZ z * Pᴴ = ω • pauliXZ b c)
    (u v : Fin m → ZMod 2) :
    P u v * pauliSign (dotProduct z v) = ω * pauliSign (dotProduct c (u + b)) * P (u + b) v := by
  have hmul : P * pauliZ z = ω • (pauliXZ b c * P) := by
    have h := congrArg (· * P) hconj
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, hPP.1, Matrix.mul_one, Matrix.smul_mul] at h
  have hent := congrArg (fun M : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ ↦ M u v) hmul
  rw [mul_pauliZ_right_apply] at hent
  simpa [Matrix.smul_apply, smul_eq_mul, pauliXZ_def, Matrix.mul_assoc, pauliX_mul_left_apply,
    pauliZ_mul_left_apply, mul_assoc] using hent

private lemma flat_of_unitary_pauliZ_unit {m : ℕ}
    {P : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ} (hPP : Pᴴ * P = 1 ∧ P * Pᴴ = 1)
    {B : Matrix (Fin m) (Fin m) (ZMod 2)} (hB : IsUnit B)
    (hconj : ∀ z, ∃ ω : ℂ, ∃ c, ‖ω‖ = 1 ∧ P * pauliZ z * Pᴴ = ω • pauliXZ (B *ᵥ z) c)
    (u v : Fin m → ZMod 2) : ‖P u v‖ ^ 2 = 1 / (2 : ℝ) ^ m := by
  rcases hB.exists_right_inv with ⟨Binv, hBinv⟩
  have hconst : ∀ u' : Fin m → ZMod 2, ‖P u' v‖ = ‖P 0 v‖ := fun u' ↦ by
    rcases hconj (Binv *ᵥ u') with ⟨ω, c, hω, hc⟩
    have hent := entry_eq_of_conj_pauliZ hPP hc u' v
    rw [Matrix.mulVec_mulVec, hBinv, Matrix.one_mulVec, zmod2_vec_add_self] at hent
    simpa [norm_mul, norm_pauliSign, hω] using congrArg norm hent
  have hsum : (∑ u' : Fin m → ZMod 2, ‖P u' v‖ ^ 2) = 1 := by
    have hv := congrArg (fun M : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ ↦ M v v) hPP.1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hv
    have hC : (∑ u' : Fin m → ZMod 2, ((‖P u' v‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      rw [← hv]; exact Finset.sum_congr rfl fun u' _ ↦ (star_mul_self_s (P u' v)).symm
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using hC)
  have hsum_const : (∑ u' : Fin m → ZMod 2, ‖P u' v‖ ^ 2) = (2 : ℝ) ^ m * ‖P 0 v‖ ^ 2 := by
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card]; simp
  rw [hsum_const] at hsum; rw [hconst u]
  have hpos : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num); field_simp; linarith

private lemma not_all_nonzero_of_pauliZ_comm {m : ℕ}
    {P : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ} (hPP : Pᴴ * P = 1 ∧ P * Pᴴ = 1)
    {z c : Fin m → ZMod 2} (hz : z ≠ 0) {ω : ℂ} (hconj : P * pauliZ z * Pᴴ = ω • pauliXZ 0 c) :
    ∃ v : Fin m → ZMod 2, P 0 v = 0 := by
  have hi : ∃ i₀ : Fin m, z i₀ = 1 := by
    by_contra hnone; apply hz; ext i
    exact (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) (z i) (not_exists.mp hnone i)
  rcases hi with ⟨i₀, hi₀⟩
  by_contra hnz; push Not at hnz
  have h00 := entry_eq_of_conj_pauliZ hPP hconj 0 0
  simp only [dotProduct_zero, pauliSign_zero, mul_one, zero_add] at h00
  have hω1 : ω = 1 := (mul_left_cancel₀ (hnz 0) (by simpa [mul_comm] using h00)).symm
  let v₀ : Fin m → ZMod 2 := Pi.single i₀ 1
  have hv₀ := entry_eq_of_conj_pauliZ hPP hconj 0 v₀
  have hdot : dotProduct z v₀ = 1 := by
    rw [dotProduct, Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [v₀, hj])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [v₀, hi₀]
  simp only [hdot, pauliSign_one, dotProduct_zero, pauliSign_zero, zero_add, hω1, one_mul] at hv₀
  have hneg : (-1 : ℂ) = 1 := mul_left_cancel₀ (hnz v₀) (by simpa [mul_comm] using hv₀)
  norm_num at hneg

private lemma isCyclicMUB_two_pow_iff_entry_norm_sq (n : ℕ)
    {W : Matrix (Fin (2 ^ (2 ^ n))) (Fin (2 ^ (2 ^ n))) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin (2 ^ (2 ^ n))) ℂ) :
    IsCyclicMUB (2 ^ (2 ^ n)) W ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (2 ^ n) →
        ∀ α β : Fin (2 ^ (2 ^ n)), ‖(W ^ k) α β‖ ^ 2 = 1 / ((2 ^ (2 ^ n) : ℕ) : ℝ) := by
  rw [isCyclicMUB_iff]
  refine ⟨fun ⟨_, hMUB⟩ k hk1 hk2 α β ↦ ?_, fun hpow ↦ ⟨hW, (isMUB_iff).mpr ?_⟩⟩
  · have hpair := (isUnbiasedBasisPair_iff.mp (((isMUB_iff).mp hMUB).2
      (by simp [Fin.ext_iff]; omega : (⟨0, Nat.succ_pos _⟩ : Fin (2 ^ (2 ^ n) + 1)) ≠
        ⟨k, Nat.lt_succ_of_le hk2⟩))).2.2 α β
    rw [← cyclicMeasurementVectors_apply (2 ^ (2 ^ n)) (2 ^ (2 ^ n)) W ⟨0, Nat.succ_pos _⟩ α,
      ← cyclicMeasurementVectors_apply (2 ^ (2 ^ n)) (2 ^ (2 ^ n)) W
        ⟨k, Nat.lt_succ_of_le hk2⟩ β,
      inner_cyclicMeasurementVectors_of_le (k := 2 ^ (2 ^ n)) hW (by simp)] at hpair
    simpa using hpair
  · refine ⟨fun j ↦ unitary_pow_col_orthonormal hW (j : ℕ), fun j₁ j₂ hij ↦ ?_⟩
    rw [isUnbiasedBasisPair_iff]
    refine ⟨unitary_pow_col_orthonormal hW (j₁ : ℕ),
      unitary_pow_col_orthonormal hW (j₂ : ℕ), fun α β ↦ ?_⟩
    rcases lt_trichotomy (j₁ : ℕ) (j₂ : ℕ) with hlt | heq | hgt
    · have hin := inner_cyclicMeasurementVectors_of_le (k := 2 ^ (2 ^ n)) hW hlt.le α β
      simp only [cyclicMeasurementVectors_apply] at hin
      rw [hin]; exact hpow ((j₂ : ℕ) - (j₁ : ℕ)) (by omega) (by omega) α β
    · exact absurd (Fin.ext heq) hij
    · rw [norm_inner_symm]
      have hin := inner_cyclicMeasurementVectors_of_le (k := 2 ^ (2 ^ n)) hW hgt.le β α
      simp only [cyclicMeasurementVectors_apply] at hin
      rw [hin]; exact hpow ((j₁ : ℕ) - (j₂ : ℕ)) (by omega) (by omega) β α

private lemma reindex_bit_pow_entry_norm_sq_iff {n k : ℕ}
    (W : Matrix (Fin (2 ^ (2 ^ n))) (Fin (2 ^ (2 ^ n))) ℂ) :
    (∀ α β : Fin (2 ^ (2 ^ n)), ‖(W ^ k) α β‖ ^ 2 = 1 / ((2 ^ (2 ^ n) : ℕ) : ℝ)) ↔
      (∀ u v : Fin (2 ^ n) → ZMod 2,
        ‖((Matrix.reindex (seyfarthBitEquiv n).symm (seyfarthBitEquiv n).symm W) ^ k) u v‖ ^ 2 =
          1 / (2 : ℝ) ^ (2 ^ n)) := by
  have hpow : (Matrix.reindex (seyfarthBitEquiv n).symm (seyfarthBitEquiv n).symm W) ^ k =
      Matrix.reindex (seyfarthBitEquiv n).symm (seyfarthBitEquiv n).symm (W ^ k) :=
    (map_pow (Matrix.reindexRingEquiv ℂ (seyfarthBitEquiv n).symm) W k).symm
  rw [hpow]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Nat.cast_pow,
    Nat.cast_ofNat]
  exact ⟨fun h u v ↦ h _ _, fun h α β ↦ by
    simpa using h ((seyfarthBitEquiv n).symm α) ((seyfarthBitEquiv n).symm β)⟩

/-- **Clifford–Wiedemann equivalence**: `seyfarthRightUnitary n` generates a maximal set of
cyclic MUB in dimension $2^{2^n}$ if and only if `Polynomial.WiedemannConjectureAt n` holds. -/
theorem isCyclicMUB_seyfarthRightUnitary_iff (n : ℕ) :
    IsCyclicMUB (2 ^ (2 ^ n)) (seyfarthRightUnitary n) ↔ Polynomial.WiedemannConjectureAt n := by
  rw [isCyclicMUB_two_pow_iff_entry_norm_sq n (seyfarthRightUnitary_mem_unitaryGroup n)]
  simp_rw [reindex_bit_pow_entry_norm_sq_iff]
  change (∀ k, 1 ≤ k → k ≤ 2 ^ (2 ^ n) → ∀ u v,
      ‖(seyfarthRightBit n ^ k) u v‖ ^ 2 = 1 / (2 : ℝ) ^ (2 ^ n)) ↔
    Polynomial.WiedemannConjectureAt n
  have hflat_iff_unit : ∀ k : ℕ,
      (∀ u v, ‖(seyfarthRightBit n ^ k) u v‖ ^ 2 = 1 / (2 : ℝ) ^ (2 ^ n)) ↔
        IsUnit ((Matrix.wiedemannMat (n + 1) ^ k).submatrix
          (Matrix.wiedemannSplitEquiv n ∘ Sum.inl) (Matrix.wiedemannSplitEquiv n ∘ Sum.inr)) := by
    intro k
    set B := (Matrix.wiedemannMat (n + 1) ^ k).submatrix
      (Matrix.wiedemannSplitEquiv n ∘ Sum.inl) (Matrix.wiedemannSplitEquiv n ∘ Sum.inr)
    have hP := Submonoid.pow_mem (Matrix.unitaryGroup (Fin (2 ^ n) → ZMod 2) ℂ)
      (seyfarthRightBit_mem_unitaryGroup n) k
    have hPP : (seyfarthRightBit n ^ k)ᴴ * (seyfarthRightBit n ^ k) = 1 ∧
        (seyfarthRightBit n ^ k) * (seyfarthRightBit n ^ k)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact ⟨Matrix.mem_unitaryGroup_iff'.mp hP, Matrix.mem_unitaryGroup_iff.mp hP⟩
    constructor
    · intro hflat; by_contra hnot; rw [Matrix.isUnit_iff_isUnit_det] at hnot
      have hdet0 : B.det = 0 := by by_contra hd0; exact hnot (IsUnit.mk0 B.det hd0)
      obtain ⟨z, hz0, hBz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      rcases seyfarthRightBit_pow_conj_pauliZ n k z with ⟨ω, _, hconj⟩
      rw [hBz] at hconj
      obtain ⟨v, hv0⟩ := not_all_nonzero_of_pauliZ_comm hPP hz0 hconj
      have hpos := hflat 0 v; rw [hv0, norm_zero, zero_pow two_ne_zero] at hpos
      linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (2 ^ n) by positivity]
    · intro hB u v
      exact flat_of_unitary_pauliZ_unit hPP hB
        (fun z ↦ by rcases seyfarthRightBit_pow_conj_pauliZ n k z with ⟨ω, hω, hconj⟩
                    exact ⟨ω, _, hω, hconj⟩) u v
  simp_rw [hflat_iff_unit, Matrix.isUnit_upperRightBlock_wiedemannMat_pow_iff]
  rw [Polynomial.wiedemannConjectureAt_iff]
  constructor
  · intro hne
    have hdvd := Polynomial.orderOf_root_wiedemannPoly_dvd_fermat n
    have hgt1 := Polynomial.one_lt_orderOf_root_wiedemannPoly n
    have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd
    by_contra hlt; exact hne _ (by omega) (by omega) (pow_orderOf_eq_one _)
  · intro hord k hk1 hk2 hpow1
    have hdvd := orderOf_dvd_of_pow_eq_one hpow1; rw [hord] at hdvd
    exact absurd (Nat.le_of_dvd hk1 hdvd) (by omega)

/-- Unconditional cyclic MUB theorem for `seyfarthRightUnitary n` at Fermat-prime levels
$n \le 4$ ($d \in \{2, 4, 16, 256, 65536\}$). -/
theorem seyfarthRightUnitary_isCyclicMUB_of_le_four {n : ℕ} (hn : n ≤ 4) :
    IsCyclicMUB (2 ^ (2 ^ n)) (seyfarthRightUnitary n) := by
  rw [isCyclicMUB_seyfarthRightUnitary_iff]
  interval_cases n
  · exact Polynomial.wiedemannConjectureAt_zero
  · exact Polynomial.wiedemannConjectureAt_one
  · exact Polynomial.wiedemannConjectureAt_two
  · exact Polynomial.wiedemannConjectureAt_three
  · exact Polynomial.wiedemannConjectureAt_four

/-- Unconditional cyclic $2$-design corollary for `seyfarthRightUnitary n` at Fermat-prime levels
$n \le 4$ ($d \in \{2, 4, 16, 256, 65536\}$). -/
theorem seyfarthRightUnitary_isCyclicDesign_two_of_le_four {n : ℕ} (hn : n ≤ 4) :
    IsCyclicDesign (2 ^ (2 ^ n)) (2 ^ (2 ^ n)) 2 (seyfarthRightUnitary n) :=
  (isCyclicDesign_two_eq_dim_iff_isCyclicMUB Nat.one_le_two_pow _).mpr
    (seyfarthRightUnitary_isCyclicMUB_of_le_four hn)

end PauliAndClifford

/-! ### 4. Refutation of Printed Left-Product Construction 1 at $n = 2$ ($d = 16$) -/

section LeftProductRefutation

/-- Auxiliary $2^n \times 2^n$ lower-block matrices $(C_n, D_n)$ over $\mathbb{F}_2$ describing
the $Z$-phase output of conjugating multi-qubit Pauli operators by `seyfarthUnitary n`. -/
def leftCD : (n : ℕ) →
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2) × Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)
  | 0 => (1, 0)
  | n + 1 =>
    let cd := leftCD n; let e := Matrix.wiedemannSplitEquiv n
    (Matrix.reindex e e (Matrix.fromBlocks 1 1 1 cd.2),
      Matrix.reindex e e (Matrix.fromBlocks 0 1 1 cd.1))

/-- Base case $n = 0$ of `leftCD`. -/
lemma leftCD_zero : leftCD 0 = (1, 0) := by rfl

/-- Recursive step of `leftCD`. -/
lemma leftCD_succ (n : ℕ) :
    leftCD (n + 1) =
      (Matrix.reindex (Matrix.wiedemannSplitEquiv n) (Matrix.wiedemannSplitEquiv n)
          (Matrix.fromBlocks 1 1 1 (leftCD n).2),
        Matrix.reindex (Matrix.wiedemannSplitEquiv n) (Matrix.wiedemannSplitEquiv n)
          (Matrix.fromBlocks 0 1 1 (leftCD n).1)) := by rfl

private lemma leftCD_sum_eq_one (n : ℕ) : (leftCD n).1 + (leftCD n).2 = 1 := by
  induction n with
  | zero => simp [leftCD_zero]
  | succ n ih =>
    rw [leftCD_succ]
    have h2 : (1 + 1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) = 0 := zmod2_mat_add_self 1
    have hcd : (leftCD n).2 + (leftCD n).1 = 1 := by rw [add_comm, ih]
    change Matrix.reindex (Matrix.wiedemannSplitEquiv n) (Matrix.wiedemannSplitEquiv n)
        (Matrix.fromBlocks 1 1 1 (leftCD n).2 + Matrix.fromBlocks 0 1 1 (leftCD n).1) = 1
    rw [Matrix.fromBlocks_add, add_zero, h2, hcd, Matrix.fromBlocks_one]
    exact map_one (Matrix.reindexRingEquiv (ZMod 2) (Matrix.wiedemannSplitEquiv n))

/-- The $2^{n+1} \times 2^{n+1}$ symplectic matrix over $\mathbb{F}_2$ governing Pauli
conjugation by the printed left-product unitary `seyfarthUnitary n`. -/
def leftSymplecticMat (n : ℕ) : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) (ZMod 2) :=
  Matrix.reindex (Matrix.wiedemannSplitEquiv n) (Matrix.wiedemannSplitEquiv n)
    (Matrix.fromBlocks 1 1 (leftCD n).1 (leftCD n).2)

/-- Definitional unfolding of `leftSymplecticMat`. -/
lemma leftSymplecticMat_def (n : ℕ) :
    leftSymplecticMat n =
      Matrix.reindex (Matrix.wiedemannSplitEquiv n) (Matrix.wiedemannSplitEquiv n)
        (Matrix.fromBlocks 1 1 (leftCD n).1 (leftCD n).2) := by rfl

private lemma fin_sub_pow_lt {n : ℕ} (i : Fin (2 ^ (n + 1))) (hi : ¬ (i : ℕ) < 2 ^ n) :
    (i : ℕ) - 2 ^ n < 2 ^ n := by
  have : (i : ℕ) < 2 ^ n + 2 ^ n := by rw [← two_mul, ← pow_succ']; exact i.isLt
  omega

private lemma wiedemannSplitEquiv_symm_eq (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    (Matrix.wiedemannSplitEquiv n).symm i =
      if h : (i : ℕ) < 2 ^ n then Sum.inl ⟨i, h⟩
      else Sum.inr ⟨(i : ℕ) - 2 ^ n, fin_sub_pow_lt i h⟩ := by
  apply (Matrix.wiedemannSplitEquiv n).injective
  rw [Equiv.apply_symm_apply, Matrix.wiedemannSplitEquiv_def]
  split_ifs with h
  · apply Fin.ext; rfl
  · apply Fin.ext; change (i : ℕ) = 2 ^ n + ((i : ℕ) - 2 ^ n); omega

private lemma reindex_wiedemann_fromBlocks_apply {n : ℕ}
    (A B C D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) (i j : Fin (2 ^ (n + 1))) :
    Matrix.reindex (Matrix.wiedemannSplitEquiv n) (Matrix.wiedemannSplitEquiv n)
        (Matrix.fromBlocks A B C D) i j =
      if hi : (i : ℕ) < 2 ^ n then
        if hj : (j : ℕ) < 2 ^ n then A ⟨i, hi⟩ ⟨j, hj⟩
        else B ⟨i, hi⟩ ⟨(j : ℕ) - 2 ^ n, fin_sub_pow_lt j hj⟩
      else
        if hj : (j : ℕ) < 2 ^ n then C ⟨(i : ℕ) - 2 ^ n, fin_sub_pow_lt i hi⟩ ⟨j, hj⟩
        else D ⟨(i : ℕ) - 2 ^ n, fin_sub_pow_lt i hi⟩
          ⟨(j : ℕ) - 2 ^ n, fin_sub_pow_lt j hj⟩ := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, wiedemannSplitEquiv_symm_eq]
  split_ifs <;> rfl

private def leftSymp2Lit : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  Matrix.of ![
    ![1, 0, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 1, 0, 0],
    ![0, 0, 1, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 1],
    ![1, 0, 1, 0, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0, 0, 1],
    ![1, 0, 0, 1, 1, 0, 1, 1], ![0, 1, 1, 1, 0, 1, 1, 0]]

private lemma leftSymplecticMat_two_pow_fifteen : (leftSymplecticMat 2) ^ 15 = 1 := by
  have hlit : leftSymplecticMat 2 = leftSymp2Lit := by
    ext i j
    rw [leftSymplecticMat_def, leftCD_succ 1, leftCD_succ 0, leftCD_zero]
    simp only [reindex_wiedemann_fromBlocks_apply, Matrix.one_apply, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> decide
  have hsq : ∀ A : Matrix (Fin 8) (Fin 8) (ZMod 2),
      A ^ 15 = A * (A ^ 2 * ((A ^ 2) ^ 2 * ((A ^ 2) ^ 2) ^ 2)) := fun A ↦ by
    calc A ^ 15 = A ^ (1 + (2 + (4 + 8))) := by rfl
      _ = A * (A ^ 2 * (A ^ 4 * A ^ 8)) := by simp only [pow_add, pow_one]
      _ = A * (A ^ 2 * ((A ^ 2) ^ 2 * ((A ^ 2) ^ 2) ^ 2)) := by simp only [← pow_mul]
  rw [hlit, hsq]; decide

private noncomputable def seyfarthLeftBit (n : ℕ) :
    Matrix (Fin (2 ^ n) → ZMod 2) (Fin (2 ^ n) → ZMod 2) ℂ :=
  Matrix.reindex (seyfarthBitEquiv n).symm (seyfarthBitEquiv n).symm (seyfarthUnitary n)

private lemma seyfarthLeftBit_mem_unitaryGroup (n : ℕ) :
    seyfarthLeftBit n ∈ Matrix.unitaryGroup (Fin (2 ^ n) → ZMod 2) ℂ :=
  reindex_mem_unitaryGroup (seyfarthBitEquiv n).symm (seyfarthUnitary_mem_unitaryGroup n)

private lemma seyfarthLeftBit_unitary_eq (n : ℕ) :
    (seyfarthLeftBit n)ᴴ * seyfarthLeftBit n = 1 ∧
      seyfarthLeftBit n * (seyfarthLeftBit n)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact ⟨Matrix.mem_unitaryGroup_iff'.mp (seyfarthLeftBit_mem_unitaryGroup n),
    Matrix.mem_unitaryGroup_iff.mp (seyfarthLeftBit_mem_unitaryGroup n)⟩

private lemma seyfarthLeftBit_conj_pauliXZ (n : ℕ) :
    ∀ x z : Fin (2 ^ n) → ZMod 2, ∃ ω : ℂ, ‖ω‖ = 1 ∧
      seyfarthLeftBit n * pauliXZ x z * (seyfarthLeftBit n)ᴴ =
        ω • pauliXZ (x + z) ((leftCD n).1 *ᵥ x + (leftCD n).2 *ᵥ z) := by
  induction n with
  | zero =>
    intro x z
    have h0 : seyfarthLeftBit 0 = seyfarthRightBit 0 := rfl
    rw [h0, leftCD_zero, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
    simpa [Matrix.wiedemannMat_zero, Matrix.one_mulVec] using pauliXZ_zero_conj x z
  | succ n ih =>
    intro x z
    let e := vecSplitEquiv n; let U := seyfarthLeftBit n
    let C := (leftCD n).1; let Dmat := (leftCD n).2
    let D : Matrix ((Fin (2 ^ n) → ZMod 2) × (Fin (2 ^ n) → ZMod 2))
        ((Fin (2 ^ n) → ZMod 2) × (Fin (2 ^ n) → ZMod 2)) ℂ :=
      Matrix.diagonal fun p ↦ (Real.sqrt ((2 : ℝ) ^ (2 ^ n)) : ℂ) * U p.1 p.2
    have hUsplit : Matrix.reindex e e (seyfarthLeftBit (n + 1)) = D * (U ⊗ₖ U) := by
      rw [seyfarthLeftBit, seyfarthUnitary_succ, seyfarthStep_eq_reindex,
        reindex_seyfarthBitEquiv_step, reindex_mul, reindex_diag_prodCongr]; rfl
    let x₁ := (e x).1; let x₂ := (e x).2; let z₁ := (e z).1; let z₂ := (e z).2
    let a₁ := x₁ + z₁; let b₁ := C *ᵥ x₁ + Dmat *ᵥ z₁
    let a₂ := x₂ + z₂; let b₂ := C *ᵥ x₂ + Dmat *ᵥ z₂
    rcases ih x₁ z₁ with ⟨ω₁, hω₁, hU₁⟩; rcases ih x₂ z₂ with ⟨ω₂, hω₂, hU₂⟩
    let q := a₁ + a₂; let p := C *ᵥ a₂ + Dmat *ᵥ q
    rcases ih a₂ q with ⟨ωq, hωq, hUq⟩
    rw [show a₂ + q = a₁ by dsimp [q]; rw [add_comm a₁ a₂, ← add_assoc, zmod2_vec_add_self,
      zero_add]] at hUq
    have hXUX : pauliX a₁ * U * pauliX a₂ = ωq • (pauliZ p * U * pauliZ q) := by
      have h1 := congrArg (· * U) hUq
      rw [Matrix.mul_assoc, (seyfarthLeftBit_unitary_eq n).1, Matrix.mul_one, Matrix.smul_mul] at h1
      have h2 := congrArg (fun M ↦ pauliX a₁ * M * pauliZ q) h1
      rw [Matrix.mul_smul, Matrix.smul_mul, pauliXZ_def, pauliXZ_def] at h2
      simp only [Matrix.mul_assoc] at h2
      rw [pauliZ_mul_pauliZ, zmod2_vec_add_self, pauliZ_zero, Matrix.mul_one,
        ← Matrix.mul_assoc (pauliX a₁) (pauliX a₁), pauliX_mul_pauliX, zmod2_vec_add_self,
        pauliX_zero, Matrix.one_mul] at h2
      simpa only [Matrix.mul_assoc] using h2
    have hflat : ∀ u v, ‖U u v‖ ^ 2 = 1 / (2 : ℝ) ^ (2 ^ n) := fun _ _ ↦
      seyfarthUnitary_entry_norm_sq n _ _
    rcases diag_conj_pauliXZ_kronecker hflat (b₁ := b₁) (b₂ := b₂) hωq hXUX with ⟨c', hc', hDX⟩
    have hCD : C + Dmat = 1 := leftCD_sum_eq_one n
    have hC1 : C + 1 = Dmat := by
      calc C + 1 = C + (C + Dmat) := by rw [hCD]
        _ = Dmat := by rw [← add_assoc, zmod2_mat_add_self, zero_add]
    have hD1 : Dmat + 1 = C := by
      calc Dmat + 1 = Dmat + (C + Dmat) := by rw [hCD]
        _ = C := by rw [add_comm C Dmat, ← add_assoc, zmod2_mat_add_self, zero_add]
    have hb₁p : b₁ + p = x₁ + x₂ + z₂ := by
      dsimp [b₁, p, q, a₁, a₂]; simp only [Matrix.mulVec_add]
      calc C *ᵥ x₁ + Dmat *ᵥ z₁ + (C *ᵥ x₂ + C *ᵥ z₂ + (Dmat *ᵥ x₁ + Dmat *ᵥ z₁ +
            (Dmat *ᵥ x₂ + Dmat *ᵥ z₂)))
          = (C + Dmat) *ᵥ x₁ + (C + Dmat) *ᵥ x₂ + (Dmat *ᵥ z₁ + Dmat *ᵥ z₁) +
              (C + Dmat) *ᵥ z₂ := by simp only [Matrix.add_mulVec]; abel
        _ = x₁ + x₂ + z₂ := by simp [hCD, zmod2_vec_add_self]
    have hb₂q : b₂ + q = x₁ + Dmat *ᵥ x₂ + z₁ + C *ᵥ z₂ := by
      dsimp [b₂, q, a₁, a₂]
      calc C *ᵥ x₂ + Dmat *ᵥ z₂ + (x₁ + z₁ + (x₂ + z₂))
          = x₁ + (C + 1) *ᵥ x₂ + z₁ + (Dmat + 1) *ᵥ z₂ := by
            simp only [Matrix.add_mulVec, Matrix.one_mulVec]; abel
        _ = x₁ + Dmat *ᵥ x₂ + z₁ + C *ᵥ z₂ := by rw [hC1, hD1]
    refine ⟨ω₁ * ω₂ * c', by simp [hω₁, hω₂, hc'], reindex_inj e ?_⟩
    have hLHS_reind :
        Matrix.reindex e e (seyfarthLeftBit (n + 1) * pauliXZ x z * (seyfarthLeftBit (n + 1))ᴴ) =
          D * ((U * pauliXZ x₁ z₁ * Uᴴ) ⊗ₖ (U * pauliXZ x₂ z₂ * Uᴴ)) * Dᴴ := by
      calc Matrix.reindex e e (seyfarthLeftBit (n + 1) * pauliXZ x z * (seyfarthLeftBit (n + 1))ᴴ)
          = (D * (U ⊗ₖ U)) * (pauliXZ x₁ z₁ ⊗ₖ pauliXZ x₂ z₂) * ((Uᴴ ⊗ₖ Uᴴ) * Dᴴ) := by
            rw [reindex_mul, reindex_mul, ← Matrix.conjTranspose_reindex, hUsplit,
              reindex_vecSplit_pauliXZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker]
        _ = D * ((U * pauliXZ x₁ z₁ * Uᴴ) ⊗ₖ (U * pauliXZ x₂ z₂ * Uᴴ)) * Dᴴ := by
            rw [Matrix.mul_assoc D (U ⊗ₖ U), ← Matrix.mul_kronecker_mul,
              Matrix.mul_assoc D _ ((Uᴴ ⊗ₖ Uᴴ) * Dᴴ),
              ← Matrix.mul_assoc ((U * pauliXZ x₁ z₁) ⊗ₖ (U * pauliXZ x₂ z₂)) (Uᴴ ⊗ₖ Uᴴ) Dᴴ,
              ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc D]
    have hRHS_reind :
        Matrix.reindex e e ((ω₁ * ω₂ * c') •
            pauliXZ (x + z) ((leftCD (n + 1)).1 *ᵥ x + (leftCD (n + 1)).2 *ᵥ z)) =
          (ω₁ * ω₂ * c') • (pauliXZ (x₁ + z₁) (x₁ + x₂ + z₂) ⊗ₖ
            pauliXZ (x₂ + z₂) (x₁ + Dmat *ᵥ x₂ + z₁ + C *ᵥ z₂)) := by
      rw [show Matrix.reindex e e ((ω₁ * ω₂ * c') •
            pauliXZ (x + z) ((leftCD (n + 1)).1 *ᵥ x + (leftCD (n + 1)).2 *ᵥ z)) =
          (ω₁ * ω₂ * c') • Matrix.reindex e e
            (pauliXZ (x + z) ((leftCD (n + 1)).1 *ᵥ x + (leftCD (n + 1)).2 *ᵥ z)) from rfl,
        reindex_vecSplit_pauliXZ, vecSplitEquiv_add, vecSplitEquiv_add, leftCD_succ,
        vecSplitEquiv_fromBlocks_mulVec, vecSplitEquiv_fromBlocks_mulVec]
      simp only [Matrix.one_mulVec, Matrix.zero_mulVec, zero_add]
      change (ω₁ * ω₂ * c') • (pauliXZ (x₁ + z₁) (x₁ + x₂ + z₂) ⊗ₖ
          pauliXZ (x₂ + z₂) (x₁ + Dmat *ᵥ x₂ + (z₁ + C *ᵥ z₂))) = _
      rw [show x₁ + Dmat *ᵥ x₂ + (z₁ + C *ᵥ z₂) = x₁ + Dmat *ᵥ x₂ + z₁ + C *ᵥ z₂ by abel]
    rw [hLHS_reind, hRHS_reind, hU₁, hU₂, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, Matrix.mul_smul, Matrix.smul_mul, hDX, smul_smul, hb₁p, hb₂q]

/-- **Refutation of Construction 1 as printed at $n = 2$ ($4$ qubits,
$d = 16$)**: even with the corrected scaling prefactor, `seyfarthUnitary 2` fails `IsCyclicMUB`
because its $8 \times 8$ symplectic matrix satisfies `(leftSymplecticMat 2) ^ 15 = 1`, forcing
entries of `(seyfarthUnitary 2) ^ 15` to vanish. -/
theorem not_isCyclicMUB_seyfarthUnitary_two : ¬ IsCyclicMUB (2 ^ (2 ^ 2)) (seyfarthUnitary 2) := by
  intro hMUB
  rw [isCyclicMUB_two_pow_iff_entry_norm_sq 2 (seyfarthUnitary_mem_unitaryGroup 2)] at hMUB
  have h15 := (reindex_bit_pow_entry_norm_sq_iff (seyfarthUnitary 2) (k := 15)).mp
    (hMUB 15 (by norm_num) (by norm_num))
  let z₀ : Fin (2 ^ 2) → ZMod 2 := Pi.single 0 1
  have hz₀ : z₀ ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; simp [z₀] at h0
  have hstep : ∀ x z, ∃ ω : ℂ, ‖ω‖ = 1 ∧
      seyfarthLeftBit 2 * pauliXZ x z * (seyfarthLeftBit 2)ᴴ =
        ω • pauliXZ (vecSplitEquiv 2 (leftSymplecticMat 2 *ᵥ (vecSplitEquiv 2).symm (x, z))).1
          (vecSplitEquiv 2 (leftSymplecticMat 2 *ᵥ (vecSplitEquiv 2).symm (x, z))).2 :=
    fun x z ↦ by
      rw [leftSymplecticMat_def, vecSplitEquiv_fromBlocks_mulVec, Equiv.apply_symm_apply]
      simpa [Matrix.one_mulVec] using seyfarthLeftBit_conj_pauliXZ 2 x z
  rcases bit_pow_conj_pauliXZ (seyfarthLeftBit 2) (leftSymplecticMat 2) hstep 15 0 z₀ with
    ⟨ω, _, hconj⟩
  rw [leftSymplecticMat_two_pow_fifteen, Matrix.one_mulVec, Equiv.apply_symm_apply] at hconj
  conv_lhs at hconj => rw [pauliXZ_zero_left]
  have hP := Submonoid.pow_mem (Matrix.unitaryGroup (Fin (2 ^ 2) → ZMod 2) ℂ)
    (seyfarthLeftBit_mem_unitaryGroup 2) 15
  have hPP : (seyfarthLeftBit 2 ^ 15)ᴴ * (seyfarthLeftBit 2 ^ 15) = 1 ∧
      (seyfarthLeftBit 2 ^ 15) * (seyfarthLeftBit 2 ^ 15)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact ⟨Matrix.mem_unitaryGroup_iff'.mp hP, Matrix.mem_unitaryGroup_iff.mp hP⟩
  obtain ⟨v, hv0⟩ := not_all_nonzero_of_pauliZ_comm hPP hz₀ hconj
  have hpos := h15 0 v
  change ‖(seyfarthLeftBit 2 ^ 15) 0 v‖ ^ 2 = 1 / (2 : ℝ) ^ (2 ^ 2) at hpos
  rw [hv0, norm_zero, zero_pow two_ne_zero] at hpos; norm_num at hpos

end LeftProductRefutation

end Papers.arxiv_2404_18847

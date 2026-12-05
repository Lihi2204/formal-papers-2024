module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "Schmidt Decomposition of
   Multipartite States", arXiv:2411.02473 (v5), https://arxiv.org/abs/2411.02473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02473.MatrixBackground

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tripartite/Quadripartite Index Adapters and Unitary Bi-Diagonalization Contractions

Provides the tripartite and quadripartite index/slice adapters (`tripartiteIndex`,
`quadripartiteIndex`, `tripartiteFinFun`, `quadripartiteFinFun`, `tripartiteDiagSquareMatrix`),
`Fin` unitary contraction helpers (`unitary_mul_conj_fin`, `conj_mul_unitary_fin`,
`norm_sq_complex_eq_star_mul`), Frobenius norm preservation helpers, and the proof that
simultaneous bi-diagonalization implies positive commutation
(`positivelyCommutes_of_isBidiagonalizingPair`).

## Source correspondence

- `main.tex` (`arXiv:2411.02473v5`): Sections 2–3 (lines 191–308).
-/

public section

namespace Papers.arxiv_2411_02473

open scoped BigOperators ComplexOrder Matrix

/-! ### 1. State adapters and square scaled-unitary equivalence -/

/-- Dependent 3-tuple constructor for `∀ m : Fin 3, Fin (d m)`. -/
def tripartiteIndex {d : Fin 3 → ℕ}
    (i : Fin (d 0)) (j : Fin (d 1)) (k : Fin (d 2)) : ∀ m : Fin 3, Fin (d m)
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j
  | ⟨2, _⟩ => k

/-- Evaluation of `tripartiteIndex` at coordinate `0`. -/
@[simp]
theorem tripartiteIndex_zero {d : Fin 3 → ℕ} (i : Fin (d 0)) (j : Fin (d 1)) (k : Fin (d 2)) :
    tripartiteIndex i j k 0 = i := by rfl

/-- Evaluation of `tripartiteIndex` at coordinate `1`. -/
@[simp]
theorem tripartiteIndex_one {d : Fin 3 → ℕ} (i : Fin (d 0)) (j : Fin (d 1)) (k : Fin (d 2)) :
    tripartiteIndex i j k 1 = j := by rfl

/-- Evaluation of `tripartiteIndex` at coordinate `2`. -/
@[simp]
theorem tripartiteIndex_two {d : Fin 3 → ℕ} (i : Fin (d 0)) (j : Fin (d 1)) (k : Fin (d 2)) :
    tripartiteIndex i j k 2 = k := by rfl

/-- Dependent 4-tuple constructor for `∀ idx : Fin 4, Fin (d idx)`. -/
def quadripartiteIndex {d : Fin 4 → ℕ}
    (l : Fin (d 0)) (m : Fin (d 1)) (n : Fin (d 2)) (o : Fin (d 3)) :
    ∀ idx : Fin 4, Fin (d idx)
  | ⟨0, _⟩ => l
  | ⟨1, _⟩ => m
  | ⟨2, _⟩ => n
  | ⟨3, _⟩ => o

/-- Evaluation of `quadripartiteIndex` at coordinate `0`. -/
@[simp]
theorem quadripartiteIndex_zero {d : Fin 4 → ℕ}
    (l : Fin (d 0)) (m : Fin (d 1)) (n : Fin (d 2)) (o : Fin (d 3)) :
    quadripartiteIndex l m n o 0 = l := by rfl

/-- Evaluation of `quadripartiteIndex` at coordinate `1`. -/
@[simp]
theorem quadripartiteIndex_one {d : Fin 4 → ℕ}
    (l : Fin (d 0)) (m : Fin (d 1)) (n : Fin (d 2)) (o : Fin (d 3)) :
    quadripartiteIndex l m n o 1 = m := by rfl

/-- Evaluation of `quadripartiteIndex` at coordinate `2`. -/
@[simp]
theorem quadripartiteIndex_two {d : Fin 4 → ℕ}
    (l : Fin (d 0)) (m : Fin (d 1)) (n : Fin (d 2)) (o : Fin (d 3)) :
    quadripartiteIndex l m n o 2 = n := by rfl

/-- Evaluation of `quadripartiteIndex` at coordinate `3`. -/
@[simp]
theorem quadripartiteIndex_three {d : Fin 4 → ℕ}
    (l : Fin (d 0)) (m : Fin (d 1)) (n : Fin (d 2)) (o : Fin (d 3)) :
    quadripartiteIndex l m n o 3 = o := by rfl

/-- View a dependent tripartite state `ψ : (∀ k : Fin 3, Fin (d k)) → ℂ` as a curried
3-index function `Fin (d 0) → Fin (d 1) → Fin (d 2) → ℂ`. -/
def tripartiteFinFun {d : Fin 3 → ℕ} (ψ : (∀ k : Fin 3, Fin (d k)) → ℂ) :
    Fin (d 0) → Fin (d 1) → Fin (d 2) → ℂ :=
  fun i j k ↦ ψ (tripartiteIndex i j k)

/-- Definitional expansion of `tripartiteFinFun`. -/
theorem tripartiteFinFun_def {d : Fin 3 → ℕ} (ψ : (∀ k : Fin 3, Fin (d k)) → ℂ) :
    tripartiteFinFun ψ = fun i j k ↦ ψ (tripartiteIndex i j k) := by rfl

/-- Entrywise evaluation of `tripartiteFinFun`. -/
@[simp, grind =]
theorem tripartiteFinFun_apply {d : Fin 3 → ℕ} (ψ : (∀ k : Fin 3, Fin (d k)) → ℂ)
    (i : Fin (d 0)) (j : Fin (d 1)) (k : Fin (d 2)) :
    tripartiteFinFun ψ i j k = ψ (tripartiteIndex i j k) := by rfl

/-- On equal-dimension tripartite states, `tripartiteFinFun ψ i j k = ψ ![i, j, k]`. -/
theorem tripartiteFinFun_vecCons {d₀ : ℕ} (ψ : (∀ _ : Fin 3, Fin d₀) → ℂ)
    (i j k : Fin d₀) : tripartiteFinFun ψ i j k = ψ ![i, j, k] := by
  rw [tripartiteFinFun_apply]; congr 1; funext m; fin_cases m <;> simp

/-- View a dependent quadripartite state `ψ : (∀ k : Fin 4, Fin (d k)) → ℂ` as a curried
4-index function `Fin (d 0) → Fin (d 1) → Fin (d 2) → Fin (d 3) → ℂ`. -/
def quadripartiteFinFun {d : Fin 4 → ℕ} (ψ : (∀ k : Fin 4, Fin (d k)) → ℂ) :
    Fin (d 0) → Fin (d 1) → Fin (d 2) → Fin (d 3) → ℂ :=
  fun l m n o ↦ ψ (quadripartiteIndex l m n o)

/-- Definitional expansion of `quadripartiteFinFun`. -/
theorem quadripartiteFinFun_def {d : Fin 4 → ℕ} (ψ : (∀ k : Fin 4, Fin (d k)) → ℂ) :
    quadripartiteFinFun ψ = fun l m n o ↦ ψ (quadripartiteIndex l m n o) := by rfl

/-- Entrywise evaluation of `quadripartiteFinFun`. -/
@[simp, grind =]
theorem quadripartiteFinFun_apply {d : Fin 4 → ℕ} (ψ : (∀ k : Fin 4, Fin (d k)) → ℂ)
    (l : Fin (d 0)) (m : Fin (d 1)) (n : Fin (d 2)) (o : Fin (d 3)) :
    quadripartiteFinFun ψ l m n o = ψ (quadripartiteIndex l m n o) := by rfl

/-- On equal-dimension quadripartite states, `quadripartiteFinFun ψ l m n o = ψ ![l, m, n, o]`. -/
theorem quadripartiteFinFun_vecCons {d₀ : ℕ} (ψ : (∀ _ : Fin 4, Fin d₀) → ℂ)
    (l m n o : Fin d₀) : quadripartiteFinFun ψ l m n o = ψ ![l, m, n, o] := by
  rw [quadripartiteFinFun_apply]; congr 1; funext idx; fin_cases idx <;> simp

/-- Square `d₀ × d₀` view of `tripartiteDiagMatrix` when `dB = dC = dA = d₀`. -/
def tripartiteDiagSquareMatrix {d₀ : ℕ} (ψ : Fin d₀ → Fin d₀ → Fin d₀ → ℂ)
    (P Q : Matrix.unitaryGroup (Fin d₀) ℂ) : Matrix (Fin d₀) (Fin d₀) ℂ :=
  (tripartiteDiagMatrix ψ P Q).submatrix (Fin.cast (min_self d₀).symm) id

/-- Definitional expansion of `tripartiteDiagSquareMatrix`. -/
theorem tripartiteDiagSquareMatrix_def {d₀ : ℕ} (ψ : Fin d₀ → Fin d₀ → Fin d₀ → ℂ)
    (P Q : Matrix.unitaryGroup (Fin d₀) ℂ) :
    tripartiteDiagSquareMatrix ψ P Q =
      (tripartiteDiagMatrix ψ P Q).submatrix (Fin.cast (min_self d₀).symm) id := by rfl

/-- Entrywise evaluation of `tripartiteDiagSquareMatrix`. -/
@[simp, grind =]
theorem tripartiteDiagSquareMatrix_apply {d₀ : ℕ} (ψ : Fin d₀ → Fin d₀ → Fin d₀ → ℂ)
    (P Q : Matrix.unitaryGroup (Fin d₀) ℂ) (l i : Fin d₀) :
    tripartiteDiagSquareMatrix ψ P Q l i =
      tripartiteDiagMatrix ψ P Q (Fin.cast (min_self d₀).symm l) i := by rfl

private theorem isRectScaledUnitary_submatrix_iff {m d₀ : ℕ} (hm : m = d₀)
    (S : Matrix (Fin m) (Fin d₀) ℂ) :
    IsRectScaledUnitary S ↔ IsScaledUnitary (S.submatrix (Fin.cast hm.symm) id) := by
  subst hm
  have hsub : S.submatrix (Fin.cast rfl) id = S := by ext i j; rfl
  rw [hsub]
  exact isRectScaledUnitary_iff_isScaledUnitary S

/-- `IsRectScaledUnitary (tripartiteDiagMatrix ψ P Q)` is equivalent to
`IsScaledUnitary (tripartiteDiagSquareMatrix ψ P Q)` on square `d₀ × d₀ × d₀` tensors. -/
theorem isRectScaledUnitary_tripartiteDiagMatrix_iff_isScaledUnitary {d₀ : ℕ}
    (ψ : Fin d₀ → Fin d₀ → Fin d₀ → ℂ) (P Q : Matrix.unitaryGroup (Fin d₀) ℂ) :
    IsRectScaledUnitary (tripartiteDiagMatrix ψ P Q) ↔
      IsScaledUnitary (tripartiteDiagSquareMatrix ψ P Q) :=
  isRectScaledUnitary_submatrix_iff (min_self d₀) (tripartiteDiagMatrix ψ P Q)

/-! ### 2. Unitary contraction, Frobenius norm, and bi-diagonalization helpers -/

/-- Right unitary identity `U * Uᴴ = 1` on `Fin n`. -/
theorem unitary_mul_conj_fin {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.prop

/-- Left unitary identity `Uᴴ * U = 1` on `Fin n`. -/
theorem conj_mul_unitary_fin {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.prop

/-- Row-orthonormality entry identity for a unitary matrix on `Fin n`. -/
theorem unitary_mul_conjTranspose_entry_fin {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (a b : Fin n) :
    ∑ k : Fin n, (U : Matrix (Fin n) (Fin n) ℂ) a k *
      star ((U : Matrix (Fin n) (Fin n) ℂ) b k) = if a = b then 1 else 0 := by
  have h := congr_fun₂ (Matrix.mem_unitaryGroup_iff.mp U.prop) a b
  simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply] using h

/-- Column-orthonormality entry identity for a unitary matrix on `Fin n`. -/
theorem conjTranspose_mul_unitary_entry_fin {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (a b : Fin n) :
    ∑ k : Fin n, star ((U : Matrix (Fin n) (Fin n) ℂ) k a) *
      (U : Matrix (Fin n) (Fin n) ℂ) k b = if a = b then 1 else 0 := by
  have h := congr_fun₂ (Matrix.mem_unitaryGroup_iff'.mp U.prop) a b
  simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply] using h

/-- Conjugation flip `dotProduct (star x) y = star (dotProduct x (star y))`. -/
theorem dotProduct_star_left_eq_star_right {α : Type*} [Fintype α] (x y : α → ℂ) :
    dotProduct (star x) y = star (dotProduct x (star y)) := by
  simp only [dotProduct, star_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- Injective selection of rows from a unitary matrix forms an orthonormal family. -/
theorem unitary_row_orthonormal {n r : ℕ} (Q : Matrix.unitaryGroup (Fin n) ℂ)
    (f : Fin r → Fin n) (hf : Function.Injective f) :
    IsOrthonormalVecFamily (fun a k ↦ (Q : Matrix (Fin n) (Fin n) ℂ) (f a) k) := by
  rw [isOrthonormalVecFamily_iff]; intro a b; rw [dotProduct_star_left_eq_star_right]
  have hrow : dotProduct (fun k ↦ (Q : Matrix (Fin n) (Fin n) ℂ) (f a) k)
      (star fun k ↦ (Q : Matrix (Fin n) (Fin n) ℂ) (f b) k) =
      if f a = f b then 1 else 0 := unitary_mul_conjTranspose_entry_fin Q (f a) (f b)
  by_cases hab : a = b
  · subst hab; simp [hrow]
  · simp [hrow, hab, hf.eq_iff]

/-- Injective selection of columns from a unitary matrix forms an orthonormal family. -/
theorem unitary_col_orthonormal {n r : ℕ} (P : Matrix.unitaryGroup (Fin n) ℂ)
    (f : Fin r → Fin n) (hf : Function.Injective f) :
    IsOrthonormalVecFamily (fun a j ↦ (P : Matrix (Fin n) (Fin n) ℂ) j (f a)) := by
  rw [isOrthonormalVecFamily_iff]; intro a b
  have hcol : dotProduct (star fun j ↦ (P : Matrix (Fin n) (Fin n) ℂ) j (f a))
      (fun j ↦ (P : Matrix (Fin n) (Fin n) ℂ) j (f b)) =
      if f a = f b then 1 else 0 := conjTranspose_mul_unitary_entry_fin P (f a) (f b)
  by_cases hab : a = b
  · subst hab; simp [hcol]
  · simp [hcol, hab, hf.eq_iff]

/-- Complex squared norm as `(star z * z)`. -/
theorem norm_sq_complex_eq_star_mul (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Trace of `Rᴴ * R` equals the sum of squared entry norms. -/
theorem trace_conjTranspose_mul_self_eq_sum_norm_sq {m n : ℕ}
    (R : Matrix (Fin m) (Fin n) ℂ) :
    ((Rᴴ * R).trace : ℂ) = ∑ a : Fin m, ∑ b : Fin n, ((‖R a b‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    (norm_sq_complex_eq_star_mul _).symm

/-- Trace of `R * Rᴴ` equals the sum of squared entry norms. -/
theorem trace_self_mul_conjTranspose_eq_sum_norm_sq {m n : ℕ}
    (R : Matrix (Fin m) (Fin n) ℂ) :
    ((R * Rᴴ).trace : ℂ) = ∑ a : Fin m, ∑ b : Fin n, ((‖R a b‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    rw [norm_sq_complex_eq_star_mul, mul_comm]

private theorem sum_norm_sq_unitary_conj {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (P : Matrix.unitaryGroup (Fin m) ℂ) (Q : Matrix.unitaryGroup (Fin n) ℂ) :
    ∑ a : Fin m, ∑ b : Fin n,
        ‖((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * M * (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) a b‖ ^ 2 =
      ∑ j : Fin m, ∑ k : Fin n, ‖M j k‖ ^ 2 := by
  apply Complex.ofReal_injective; simp only [Complex.ofReal_sum]
  rw [← trace_conjTranspose_mul_self_eq_sum_norm_sq, ← trace_conjTranspose_mul_self_eq_sum_norm_sq]
  let Pm : Matrix (Fin m) (Fin m) ℂ := P; let Qm : Matrix (Fin n) (Fin n) ℂ := Q
  have hconj : (Pmᴴ * M * Qmᴴ)ᴴ * (Pmᴴ * M * Qmᴴ) = Qm * (Mᴴ * M) * Qmᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pm, unitary_mul_conj_fin P, Matrix.one_mul]
  rw [hconj, Matrix.trace_mul_cycle, conj_mul_unitary_fin Q, Matrix.one_mul]

private theorem sum_rectDiagVec_norm_sq_add_offDiag {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℂ) :
    (∑ l : Fin (min m n), ‖rectDiagVec R l‖ ^ 2) +
        (∑ a : Fin m, ∑ b : Fin n, if (a : ℕ) = (b : ℕ) then (0 : ℝ) else ‖R a b‖ ^ 2) =
      ∑ a : Fin m, ∑ b : Fin n, ‖R a b‖ ^ 2 := by
  have hsplit : (∑ a : Fin m, ∑ b : Fin n, ‖R a b‖ ^ 2) =
      (∑ a : Fin m, ∑ b : Fin n, if (a : ℕ) = (b : ℕ) then ‖R a b‖ ^ 2 else 0) +
        (∑ a : Fin m, ∑ b : Fin n, if (a : ℕ) = (b : ℕ) then 0 else ‖R a b‖ ^ 2) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  rw [hsplit]; congr 1
  let s : Finset (Fin m × Fin n) := Finset.univ.filter (fun p ↦ (p.1 : ℕ) = (p.2 : ℕ))
  have hs : ∑ a : Fin m, ∑ b : Fin n, (if (a : ℕ) = (b : ℕ) then ‖R a b‖ ^ 2 else 0) =
      ∑ p ∈ s, ‖R p.1 p.2‖ ^ 2 := by
    simp only [s, Finset.sum_filter]
    exact (Fintype.sum_prod_type (fun p : Fin m × Fin n ↦
      if (p.1 : ℕ) = (p.2 : ℕ) then ‖R p.1 p.2‖ ^ 2 else 0)).symm
  rw [hs, ← Finset.sum_coe_sort s]
  let e : Fin (min m n) ≃ ↥s :=
    { toFun := fun l ↦ ⟨(⟨l.1, lt_of_lt_of_le l.2 (min_le_left m n)⟩,
          ⟨l.1, lt_of_lt_of_le l.2 (min_le_right m n)⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      invFun := fun p ↦ ⟨p.1.1.1, lt_min p.1.1.2
        (by rw [(Finset.mem_filter.mp p.2).2]; exact p.1.2.2)⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun p ↦ Subtype.ext <| Prod.ext (Fin.ext rfl)
        (Fin.ext (Finset.mem_filter.mp p.2).2) }
  exact Fintype.sum_equiv e (fun l ↦ ‖rectDiagVec R l‖ ^ 2)
    (fun p ↦ ‖R p.1.1 p.1.2‖ ^ 2) fun l ↦ by rw [rectDiagVec_apply]; rfl

/-- If the squared diagonal Frobenius weight of `Pᴴ A_i Qᴴ` matches the total Frobenius weight
of `A`, then `(P, Q)` is a bi-diagonalizing pair for `A`. -/
theorem isBidiagonalizingPair_of_diag_norm_sq_eq {ι : Type*} [Fintype ι] {m n : ℕ}
    (A : ι → Matrix (Fin m) (Fin n) ℂ)
    (P : Matrix.unitaryGroup (Fin m) ℂ) (Q : Matrix.unitaryGroup (Fin n) ℂ)
    (heq : ∑ i : ι, ∑ l : Fin (min m n),
        ‖rectDiagVec ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * A i *
          (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) l‖ ^ 2 =
      ∑ i : ι, ∑ j : Fin m, ∑ k : Fin n, ‖A i j k‖ ^ 2) :
    IsBidiagonalizingPair A P Q := by
  let R (i : ι) : Matrix (Fin m) (Fin n) ℂ :=
    (P : Matrix (Fin m) (Fin m) ℂ)ᴴ * A i * (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ
  have hsum : (∑ i : ι, ∑ l : Fin (min m n), ‖rectDiagVec (R i) l‖ ^ 2) +
      (∑ i : ι, ∑ a : Fin m, ∑ b : Fin n,
        if (a : ℕ) = (b : ℕ) then (0 : ℝ) else ‖R i a b‖ ^ 2) =
      ∑ i : ι, ∑ l : Fin (min m n), ‖rectDiagVec (R i) l‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i : ι, ((∑ l : Fin (min m n), ‖rectDiagVec (R i) l‖ ^ 2) +
            ∑ a : Fin m, ∑ b : Fin n, if (a : ℕ) = (b : ℕ) then (0 : ℝ) else ‖R i a b‖ ^ 2)
        = ∑ i : ι, ∑ a : Fin m, ∑ b : Fin n, ‖R i a b‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ sum_rectDiagVec_norm_sq_add_offDiag (R i)
      _ = ∑ i : ι, ∑ j : Fin m, ∑ k : Fin n, ‖A i j k‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ sum_norm_sq_unitary_conj (A i) P Q
      _ = ∑ i : ι, ∑ l : Fin (min m n), ‖rectDiagVec (R i) l‖ ^ 2 := heq.symm
  have hoff : ∑ i : ι, ∑ a : Fin m, ∑ b : Fin n,
      (if (a : ℕ) = (b : ℕ) then (0 : ℝ) else ‖R i a b‖ ^ 2) = 0 :=
    add_left_cancel (by simpa only [add_zero] using hsum)
  rw [isBidiagonalizingPair_iff]; intro i; rw [isRectDiagonal_iff]; intro a b hab
  have hnonneg : ∀ (i' : ι) (a' : Fin m) (b' : Fin n),
      0 ≤ if (a' : ℕ) = (b' : ℕ) then (0 : ℝ) else ‖R i' a' b'‖ ^ 2 :=
    fun _ _ _ ↦ by split_ifs <;> positivity
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    Finset.sum_nonneg fun z _ ↦ hnonneg x y z).mp hoff i (Finset.mem_univ i)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
    Finset.sum_nonneg fun z _ ↦ hnonneg i y z).mp hi a (Finset.mem_univ a)
  have hb := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hnonneg i a z).mp ha b (Finset.mem_univ b)
  split_ifs at hb with h
  · exact absurd h hab
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb)

/-- Parseval identity for a Schmidt expansion: `stateNormSq ψ = ∑ l, lam l ^ 2`. -/
theorem stateNormSq_eq_sum_sq_of_schmidt {n r : ℕ} (hn : 0 < n) {d : Fin n → ℕ}
    {ψ : (∀ k : Fin n, Fin (d k)) → ℂ} {lam : Fin r → ℝ}
    {u : ∀ k : Fin n, Fin r → (Fin (d k) → ℂ)}
    (hu : ∀ k, IsOrthonormalVecFamily (u k))
    (hψ : ∀ x, ψ x = ∑ l : Fin r, (lam l : ℂ) * ∏ k : Fin n, u k l (x k)) :
    stateNormSq ψ = ∑ l : Fin r, lam l ^ 2 := by
  apply Complex.ofReal_injective
  rw [stateNormSq_apply, Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [norm_sq_complex_eq_star_mul, hψ, Complex.star_def, map_sum, map_mul,
    Complex.conj_ofReal, map_prod]
  have h1 (x : ∀ k : Fin n, Fin (d k)) :
      (∑ l₁ : Fin r, (lam l₁ : ℂ) * ∏ k : Fin n, (starRingEnd ℂ) (u k l₁ (x k))) *
        (∑ l₂ : Fin r, (lam l₂ : ℂ) * ∏ k : Fin n, u k l₂ (x k)) =
      ∑ l₁ : Fin r, ∑ l₂ : Fin r, (lam l₁ : ℂ) * (lam l₂ : ℂ) *
        ∏ k : Fin n, ((starRingEnd ℂ) (u k l₁ (x k)) * u k l₂ (x k)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  simp_rw [h1]; rw [Finset.sum_comm]
  have h2 : ∑ l₁ : Fin r, ∑ x : (∀ k : Fin n, Fin (d k)), ∑ l₂ : Fin r,
      (lam l₁ : ℂ) * (lam l₂ : ℂ) *
        ∏ k : Fin n, ((starRingEnd ℂ) (u k l₁ (x k)) * u k l₂ (x k)) =
      ∑ l₁ : Fin r, ∑ l₂ : Fin r, (lam l₁ : ℂ) * (lam l₂ : ℂ) *
        ∑ x : (∀ k : Fin n, Fin (d k)),
          ∏ k : Fin n, ((starRingEnd ℂ) (u k l₁ (x k)) * u k l₂ (x k)) := by
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l₂ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h2]
  have hprod : ∀ l₁ l₂ : Fin r,
      (∑ x : (∀ k : Fin n, Fin (d k)),
        ∏ k : Fin n, ((starRingEnd ℂ) (u k l₁ (x k)) * u k l₂ (x k))) =
        if l₁ = l₂ then 1 else 0 := by
    intro l₁ l₂
    rw [← Fintype.prod_sum
      (fun (k : Fin n) (y : Fin (d k)) ↦ (starRingEnd ℂ) (u k l₁ y) * u k l₂ y)]
    have hfac : ∀ k : Fin n,
        (∑ y : Fin (d k), (starRingEnd ℂ) (u k l₁ y) * u k l₂ y) =
          if l₁ = l₂ then (1 : ℂ) else 0 := fun k ↦ by
      simp_rw [← Complex.star_def]
      simpa [dotProduct] using (isOrthonormalVecFamily_iff _).mp (hu k) l₁ l₂
    simp_rw [hfac]
    by_cases hl : l₁ = l₂
    · simp [hl]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hl h).elim)]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) rfl
  simp_rw [hprod, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun l _ ↦ by norm_cast; ring

/-- Zero-padding `lam : Fin r → ℝ` up to `m ≥ r` preserves the sum of squares. -/
theorem sum_sq_prefix_eq {r m : ℕ} (hrm : r ≤ m) (lam : Fin r → ℝ) :
    ∑ l : Fin m, (if hl : l.1 < r then lam ⟨l.1, hl⟩ else 0) ^ 2 = ∑ l : Fin r, lam l ^ 2 := by
  let s : Finset (Fin m) := Finset.univ.filter (fun l ↦ l.1 < r)
  have hsub : ∑ l : Fin m, (if hl : l.1 < r then lam ⟨l.1, hl⟩ else 0) ^ 2 =
      ∑ l ∈ s, (if hl : l.1 < r then lam ⟨l.1, hl⟩ else 0) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun l _ hls ↦ ?_).symm
    simp [show ¬ l.1 < r by simpa [s] using hls]
  rw [hsub, ← Finset.sum_coe_sort s]
  let e : Fin r ≃ ↥s :=
    { toFun := fun l ↦
        ⟨⟨l.1, lt_of_lt_of_le l.2 hrm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩⟩
      invFun := fun l ↦ ⟨l.1.1, (Finset.mem_filter.mp l.2).2⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun l _ ↦ ?_; simp [e]

/-- Expand a sum over `∀ k : Fin 3, Fin (d k)` into nested sums over `i, j, k`. -/
theorem tripartiteIdxSum {d : Fin 3 → ℕ} (f : (∀ k : Fin 3, Fin (d k)) → ℝ) :
    (∑ x : (∀ k : Fin 3, Fin (d k)), f x) =
      ∑ i : Fin (d 0), ∑ j : Fin (d 1), ∑ k : Fin (d 2), f (tripartiteIndex i j k) := by
  let e : Fin (d 0) × Fin (d 1) × Fin (d 2) ≃ (∀ k : Fin 3, Fin (d k)) :=
    { toFun := fun p ↦ tripartiteIndex p.1 p.2.1 p.2.2
      invFun := fun x ↦ (x 0, x 1, x 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun x ↦ by funext m; fin_cases m <;> simp }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

/-- Expand a sum over `∀ k : Fin 4, Fin (d k)` into nested sums over `l, m, n, o`. -/
theorem quadripartiteIdxSum {d : Fin 4 → ℕ} (f : (∀ k : Fin 4, Fin (d k)) → ℝ) :
    (∑ x : (∀ k : Fin 4, Fin (d k)), f x) =
      ∑ l : Fin (d 0), ∑ m : Fin (d 1), ∑ n : Fin (d 2), ∑ o : Fin (d 3),
        f (quadripartiteIndex l m n o) := by
  let e : Fin (d 0) × Fin (d 1) × Fin (d 2) × Fin (d 3) ≃ (∀ k : Fin 4, Fin (d k)) :=
    { toFun := fun p ↦ quadripartiteIndex p.1 p.2.1 p.2.2.1 p.2.2.2
      invFun := fun x ↦ (x 0, x 1, x 2, x 3)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun x ↦ by funext idx; fin_cases idx <;> simp }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

/-- Conjugating a rank-`r` sum `∑ l, c l * uL l j * uR l k` by orthonormal-extension unitaries
`Pᴴ * M * Qᴴ` yields a rectangular-diagonal matrix with prefix entries `c a`. -/
theorem bidiagonalize_rank_sum {r m n : ℕ} (hm : r ≤ m) (hn : r ≤ n)
    (c : Fin r → ℂ) {uL : Fin r → Fin m → ℂ} {uR : Fin r → Fin n → ℂ}
    {P : Matrix.unitaryGroup (Fin m) ℂ} {Q : Matrix.unitaryGroup (Fin n) ℂ}
    (hP : ∀ (l : Fin r) (hl : l.1 < m) (j : Fin m),
      (P : Matrix (Fin m) (Fin m) ℂ) j ⟨l.1, hl⟩ = uL l j)
    (hQ : ∀ (l : Fin r) (hl : l.1 < n) (k : Fin n),
      (Q : Matrix (Fin n) (Fin n) ℂ) ⟨l.1, hl⟩ k = uR l k)
    (M : Matrix (Fin m) (Fin n) ℂ) (hM : ∀ j k, M j k = ∑ l : Fin r, c l * uL l j * uR l k)
    (a : Fin m) (b : Fin n) :
    ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * M * (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) a b =
      if h : (a : ℕ) = (b : ℕ) ∧ (a : ℕ) < r then c ⟨a.1, h.2⟩ else 0 := by
  rw [Matrix.mul_apply]
  have hleft : ∀ k : Fin n, ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * M) a k =
      ∑ l : Fin r, c l * uR l k * (if (a : ℕ) = (l : ℕ) then 1 else 0) := fun k ↦ by
    rw [Matrix.mul_apply]
    have hterm : ∀ j : Fin m, (P : Matrix (Fin m) (Fin m) ℂ)ᴴ a j * M j k =
        ∑ l : Fin r, c l * uR l k * (star ((P : Matrix (Fin m) (Fin m) ℂ) j a) *
          (P : Matrix (Fin m) (Fin m) ℂ) j ⟨l.1, lt_of_lt_of_le l.2 hm⟩) := fun j ↦ by
      rw [hM j k, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← hP l (lt_of_lt_of_le l.2 hm) j, Matrix.conjTranspose_apply]; ring
    simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_sum, conjTranspose_mul_unitary_entry_fin P a ⟨l.1, lt_of_lt_of_le l.2 hm⟩]
    simp [Fin.ext_iff]
  simp_rw [hleft, Finset.sum_mul]; rw [Finset.sum_comm]
  have hsum_r : ∑ l : Fin r, ∑ k : Fin n,
      c l * uR l k * (if (a : ℕ) = (l : ℕ) then (1 : ℂ) else 0) *
        (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ k b =
      ∑ l : Fin r, (if (a : ℕ) = (l : ℕ) then (1 : ℂ) else 0) * c l *
        (if (l : ℕ) = (b : ℕ) then 1 else 0) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hQterm : ∀ k : Fin n, c l * uR l k *
        (if (a : ℕ) = (l : ℕ) then (1 : ℂ) else 0) * (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ k b =
        ((if (a : ℕ) = (l : ℕ) then (1 : ℂ) else 0) * c l) *
          ((Q : Matrix (Fin n) (Fin n) ℂ) ⟨l.1, lt_of_lt_of_le l.2 hn⟩ k *
            star ((Q : Matrix (Fin n) (Fin n) ℂ) b k)) := fun k ↦ by
      rw [← hQ l (lt_of_lt_of_le l.2 hn) k, Matrix.conjTranspose_apply]; ring
    simp_rw [hQterm, ← Finset.mul_sum,
      unitary_mul_conjTranspose_entry_fin Q ⟨l.1, lt_of_lt_of_le l.2 hn⟩ b]
    simp [Fin.ext_iff]
  rw [hsum_r]; split_ifs with h
  · rw [Finset.sum_eq_single ⟨a.1, h.2⟩]
    · simp [h.1]
    · intro l _ hl; simp [show (a : ℕ) ≠ (l : ℕ) from fun heq ↦ hl (Fin.ext heq.symm)]
    · intro ha'; exact absurd (Finset.mem_univ _) ha'
  · refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hal : (a : ℕ) = (l : ℕ)
    · simp [show (l : ℕ) ≠ (b : ℕ) from fun heq ↦ h ⟨hal.trans heq, hal ▸ l.2⟩]
    · simp [hal]

/-- Any simultaneously bi-diagonalizable matrix family positively commutes. -/
theorem positivelyCommutes_of_isBidiagonalizingPair {ι : Type*} {m n : ℕ}
    {A : ι → Matrix (Fin m) (Fin n) ℂ}
    {P : Matrix.unitaryGroup (Fin m) ℂ} {Q : Matrix.unitaryGroup (Fin n) ℂ}
    (hbi : IsBidiagonalizingPair A P Q) : PositivelyCommutes A := by
  rw [isBidiagonalizingPair_iff] at hbi
  let R (i : ι) := (P : Matrix (Fin m) (Fin m) ℂ)ᴴ * A i * (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ
  have hP := unitary_mul_conj_fin P; have hP' := conj_mul_unitary_fin P
  have hQ := unitary_mul_conj_fin Q; have hQ' := conj_mul_unitary_fin Q
  have hA : ∀ i, A i = (P : Matrix (Fin m) (Fin m) ℂ) * R i *
      (Q : Matrix (Fin n) (Fin n) ℂ) := fun i ↦ by
    simp only [R, Matrix.mul_assoc]
    rw [hQ', Matrix.mul_one, ← Matrix.mul_assoc, hP, Matrix.one_mul]
  have hR_zero : ∀ (i : ι) (a : Fin m) (b : Fin n), (a : ℕ) ≠ (b : ℕ) → R i a b = 0 :=
    fun i ↦ (isRectDiagonal_iff (R i)).mp (hbi i)
  have hRHR_diag : ∀ i, (R i)ᴴ * R i = Matrix.diagonal (Matrix.diag ((R i)ᴴ * R i)) := by
    intro i; ext b₁ b₂; by_cases hb : b₁ = b₂
    · subst hb; simp
    · rw [Matrix.diagonal_apply_ne _ hb, Matrix.mul_apply]; refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases ha : (a : ℕ) = (b₁ : ℕ)
      · rw [hR_zero i a b₂ (fun h ↦ hb (Fin.ext (ha.symm.trans h))), mul_zero]
      · rw [Matrix.conjTranspose_apply, hR_zero i a b₁ ha, star_zero, zero_mul]
  have hRRH_diag : ∀ i, R i * (R i)ᴴ = Matrix.diagonal (Matrix.diag (R i * (R i)ᴴ)) := by
    intro i; ext a₁ a₂; by_cases ha : a₁ = a₂
    · subst ha; simp
    · rw [Matrix.diagonal_apply_ne _ ha, Matrix.mul_apply]; refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hb : (a₁ : ℕ) = (b : ℕ)
      · rw [Matrix.conjTranspose_apply, hR_zero i a₂ b (fun h ↦ ha (Fin.ext (hb.trans h.symm))),
          star_zero, mul_zero]
      · rw [hR_zero i a₁ b hb, zero_mul]
  rw [positivelyCommutes_iff]; constructor
  · intro i j
    have hgram (k : ι) : (A k)ᴴ * A k = (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        Matrix.diagonal (Matrix.diag ((R k)ᴴ * R k)) * (Q : Matrix (Fin n) (Fin n) ℂ) := by
      nth_rw 1 2 [hA k]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ), hP', Matrix.one_mul,
        ← Matrix.mul_assoc (R k)ᴴ, ← hRHR_diag k]
    rw [hgram i, hgram j, commute_iff_eq]
    have hmul (d₁ d₂ : Fin n → ℂ) :
        ((Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * Matrix.diagonal d₁ * (Q : Matrix (Fin n) (Fin n) ℂ)) *
          ((Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * Matrix.diagonal d₂ *
            (Q : Matrix (Fin n) (Fin n) ℂ)) =
          (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * Matrix.diagonal (d₁ * d₂) *
            (Q : Matrix (Fin n) (Fin n) ℂ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Q : Matrix (Fin n) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ, hQ,
        Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal d₁), Matrix.diagonal_mul_diagonal]
      rfl
    rw [hmul, hmul, mul_comm (Matrix.diag ((R i)ᴴ * R i)) (Matrix.diag ((R j)ᴴ * R j))]
  · intro i j
    have hgram (k : ι) : A k * (A k)ᴴ = (P : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal (Matrix.diag (R k * (R k)ᴴ)) * (P : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
      nth_rw 1 2 [hA k]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Q : Matrix (Fin n) (Fin n) ℂ), hQ, Matrix.one_mul,
        ← Matrix.mul_assoc (R k), ← hRRH_diag k]
    rw [hgram i, hgram j, commute_iff_eq]
    have hmul (d₁ d₂ : Fin m → ℂ) :
        ((P : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal d₁ * (P : Matrix (Fin m) (Fin m) ℂ)ᴴ) *
          ((P : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal d₂ *
            (P : Matrix (Fin m) (Fin m) ℂ)ᴴ) =
          (P : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal (d₁ * d₂) *
            (P : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P : Matrix (Fin m) (Fin m) ℂ)ᴴ (P : Matrix (Fin m) (Fin m) ℂ), hP',
        Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal d₁), Matrix.diagonal_mul_diagonal]
      rfl
    rw [hmul, hmul, mul_comm (Matrix.diag (R i * (R i)ᴴ)) (Matrix.diag (R j * (R j)ᴴ))]

end Papers.arxiv_2411_02473

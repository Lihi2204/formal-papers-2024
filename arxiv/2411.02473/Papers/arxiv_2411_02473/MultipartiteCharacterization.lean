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
public import Papers.arxiv_2411_02473.ReducedDensity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Multipartite Schmidt Decomposition Characterization and Counterexample

Formalizes Section 4 of `arXiv:2411.02473v5` (`main.tex`,
lines 322–379) inside `Papers.«arxiv-2411.02473»`:

1. Constructive multipartite algorithm reconstruction
   (`exists_hasSchmidtDecomp_of_bidiagonalizing`, `multipartiteAlgorithmReconstruct`) extracting
   nonnegative/positive Schmidt weights and orthonormal local bases from a simultaneously
   bi-diagonalizing unitary tuple `(P, Q)`.
2. Repaired multipartite characterization (`thm:main`):
   `isSchmidtDecomposable_iff_isSimultaneouslyBidiagonalizableFamily` for all `2 ≤ n`, arbitrary
   subsystem dimensions `d : Fin n → ℕ`, and states `ψ : (∀ j : Fin n, Fin (d j)) → ℂ`, plus
   the one-way implication to `IsCentralMatrixFamily` for uniform subsystem dimensions.
3. Counterexample to the literal `IsCentralMatrixFamily` formulation of `thm:main` using the
   three-qubit `wState`: `isCentralMatrixFamily_wState` holds (with `P 0 = P 1 = Q = 1`), yet
   `¬ IsSchmidtDecomposable wState`
   (`counterexample_centralMatrixFamily_not_schmidtDecomposable`).

## Source correspondence

- `main.tex` (`arXiv:2411.02473v5`): Section 4 (lines 322–379).
- `counterexample_centralMatrixFamily_not_schmidtDecomposable`: literal Theorem 7
  (`\label{thm:main}`) at `main.tex:334–336` (`IsCentralMatrixFamily`) fails for `wState` on
  `Fin 3 → Fin 2`; the sharp characterization is
  `isSchmidtDecomposable_iff_isSimultaneouslyBidiagonalizableFamily` using
  `IsSimultaneouslyBidiagonalizableFamily`.
-/

public section

namespace Papers.arxiv_2411_02473

open scoped BigOperators ComplexOrder Matrix

/-! ### 1. Unitary indexing, transformed tensor, and algorithm definitions -/

private theorem unitary_mul_conjTranspose_entry {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ)
    (a b : Fin m) :
    ∑ k : Fin m, (U : Matrix (Fin m) (Fin m) ℂ) a k *
      star ((U : Matrix (Fin m) (Fin m) ℂ) b k) = if a = b then 1 else 0 := by
  have h := congr_fun₂ (Matrix.mem_unitaryGroup_iff.mp U.prop) a b
  simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply] using h

private theorem conjTranspose_mul_unitary_entry {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ)
    (a b : Fin m) :
    ∑ k : Fin m, star ((U : Matrix (Fin m) (Fin m) ℂ) k a) *
      (U : Matrix (Fin m) (Fin m) ℂ) k b = if a = b then 1 else 0 := by
  have h := congr_fun₂ (Matrix.mem_unitaryGroup_iff'.mp U.prop) a b
  simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply] using h

private lemma phase_mul_norm (z : ℂ) :
    (‖z‖ : ℂ) * (if z = 0 then (1 : ℂ) else z / (‖z‖ : ℂ)) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    simp [hz, mul_div_cancel₀ _ hnorm]

private lemma star_phase_mul_self (z : ℂ) :
    star (if z = 0 then (1 : ℂ) else z / (‖z‖ : ℂ)) *
      (if z = 0 then (1 : ℂ) else z / (‖z‖ : ℂ)) = 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    simp only [hz, ↓reduceIte, star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
    exact div_self (mul_ne_zero hnorm hnorm)

private def complPairEquiv {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    Bool ⊕ ComplPairIdx n k ≃ Fin n where
  toFun := fun x ↦ match x with
    | Sum.inl true => ⟨k.1, by omega⟩
    | Sum.inl false => ⟨n - 1, by omega⟩
    | Sum.inr j => j.1
  invFun := fun j ↦
    if hk : j.1 = k.1 then Sum.inl true
    else if hlast : j.1 = n - 1 then Sum.inl false
    else Sum.inr ⟨j, hk, hlast⟩
  left_inv := fun x ↦ by
    rcases x with b | ⟨j, hj1, hj2⟩
    · cases b
      · dsimp only
        split_ifs with h1 h2
        · exfalso; omega
        · rfl
        · exfalso; omega
      · simp
    · simp [hj1, hj2]
  right_inv := fun j ↦ by
    dsimp only
    split_ifs with hk hlast
    · exact Fin.ext hk.symm
    · exact Fin.ext hlast.symm
    · rfl

private def complPairStateEquiv {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ} (k : Fin (n - 1)) :
    (∀ j : ComplPairIdx n k, Fin (d j.1)) × Fin (d ⟨k.1, by omega⟩) ×
      Fin (d ⟨n - 1, by omega⟩) ≃ (∀ j : Fin n, Fin (d j)) where
  toFun := fun p ↦ insertPairIdx hn k p.1 p.2.1 p.2.2
  invFun := fun x ↦ (fun j ↦ x j.1, x ⟨k.1, by omega⟩, x ⟨n - 1, by omega⟩)
  left_inv := fun ⟨s, xk, xn⟩ ↦ by
    refine Prod.ext (funext fun j ↦ ?_) (Prod.ext ?_ ?_)
    · exact insertPairIdx_compl hn k s xk xn j
    · exact insertPairIdx_self_left hn k s xk xn
    · exact insertPairIdx_self_right hn k s xk xn
  right_inv := fun x ↦ by
    funext j
    by_cases hk : j.1 = k.1
    · have hj : j = ⟨k.1, by omega⟩ := Fin.ext hk
      rw [hj]
      exact insertPairIdx_self_left hn k _ _ _
    · by_cases hlast : j.1 = n - 1
      · have hj : j = ⟨n - 1, by omega⟩ := Fin.ext hlast
        rw [hj]
        exact insertPairIdx_self_right hn k _ _ _
      · exact insertPairIdx_compl hn k _ _ _ ⟨j, hk, hlast⟩

private theorem prod_fin_eq_mul_complPair {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1))
    (f : Fin n → ℂ) :
    ∏ j : Fin n, f j =
      f ⟨k.1, by omega⟩ * f ⟨n - 1, by omega⟩ * ∏ j : ComplPairIdx n k, f j.1 := by
  rw [← Equiv.prod_comp (complPairEquiv hn k) f, Fintype.prod_sum_type, Fintype.prod_bool]
  rfl

/-- Minimum local Hilbert-space dimension `min_j d j` across all `n` subsystems (`2 ≤ n`). -/
def multipartiteMinDim {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ) : ℕ :=
  Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ d

/-- Definitional expansion of `multipartiteMinDim`. -/
theorem multipartiteMinDim_def {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ) :
    multipartiteMinDim hn d =
      Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ d := by rfl

/-- `multipartiteMinDim hn d` is at most every subsystem dimension `d j`. -/
theorem multipartiteMinDim_le {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ) (j : Fin n) :
    multipartiteMinDim hn d ≤ d j :=
  Finset.inf'_le d (Finset.mem_univ j)

/-- `m < multipartiteMinDim hn d` if and only if `m < d j` for every subsystem `j`. -/
theorem lt_multipartiteMinDim_iff {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ) (m : ℕ) :
    m < multipartiteMinDim hn d ↔ ∀ j : Fin n, m < d j := by
  constructor
  · intro hm j
    exact lt_of_lt_of_le hm (multipartiteMinDim_le hn d j)
  · intro h
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ d
    rw [multipartiteMinDim_def, hj₀]
    exact h j₀

/-- Assemble the local unitary matrices `(P_0, ..., P_{n-2}, Qᵀ)` for all `j : Fin n` from a
bi-diagonalizing family `(P, Q)`. -/
def multipartiteUnitaries {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ) (j : Fin n) :
    Matrix.unitaryGroup (Fin (d j)) ℂ :=
  if hj : j.1 < n - 1 then
    P ⟨j.1, hj⟩
  else
    ⟨(Q : Matrix (Fin (d ⟨n - 1, by omega⟩)) (Fin (d ⟨n - 1, by omega⟩)) ℂ)ᵀ.submatrix
        (Fin.cast (congrArg d (Fin.ext (show j.1 = n - 1 from by omega))))
        (Fin.cast (congrArg d (Fin.ext (show j.1 = n - 1 from by omega)))), by
      have hm : d j = d ⟨n - 1, by omega⟩ :=
        congrArg d (Fin.ext (show j.1 = n - 1 from by omega))
      have hQ := Matrix.mem_unitaryGroup_iff'.mp Q.prop
      rw [Matrix.mem_unitaryGroup_iff]
      ext a b
      rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
      have hmul := congr_fun₂ hQ (Fin.cast hm b) (Fin.cast hm a)
      rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply] at hmul
      have hsum :
          (∑ x : Fin (d j),
            ((Q : Matrix _ _ ℂ)ᵀ.submatrix (Fin.cast hm) (Fin.cast hm)) a x *
              ((Q : Matrix _ _ ℂ)ᵀ.submatrix (Fin.cast hm) (Fin.cast hm))ᴴ x b) =
            ∑ y : Fin (d ⟨n - 1, by omega⟩),
              (Q : Matrix _ _ ℂ)ᴴ (Fin.cast hm b) y * (Q : Matrix _ _ ℂ) y (Fin.cast hm a) := by
        refine Fintype.sum_equiv (Fin.castOrderIso hm).toEquiv _ _ fun x ↦ ?_
        simp [Matrix.submatrix_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
          mul_comm]
      rw [hsum, hmul]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : Fin.cast hm b ≠ Fin.cast hm a :=
          fun h ↦ hab (Fin.ext (congrArg Fin.val h).symm)
        simp [hab, hne]⟩

/-- Evaluation of `multipartiteUnitaries` at coordinate `k < n - 1`. -/
@[simp]
theorem multipartiteUnitaries_lt {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ) (k : Fin (n - 1)) :
    multipartiteUnitaries hn P Q ⟨k.1, by omega⟩ = P k := by
  simp [multipartiteUnitaries, k.2]

/-- Entrywise evaluation of `multipartiteUnitaries` at coordinate `n - 1` (equals `Qᵀ`). -/
@[simp]
theorem multipartiteUnitaries_last_apply {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ)
    (a b : Fin (d ⟨n - 1, by omega⟩)) :
    (multipartiteUnitaries hn P Q ⟨n - 1, by omega⟩ :
        Matrix (Fin (d ⟨n - 1, by omega⟩)) (Fin (d ⟨n - 1, by omega⟩)) ℂ) a b =
      (Q : Matrix (Fin (d ⟨n - 1, by omega⟩)) (Fin (d ⟨n - 1, by omega⟩)) ℂ) b a := by
  simp [multipartiteUnitaries]

/-- Transformed multipartite state `(P_0ᴴ ⊗ ... ⊗ P_{n-2}ᴴ ⊗ Q*) |ψ⟩` under `(P, Q)`. -/
def multipartiteTransform {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ)
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ)
    (a : ∀ j : Fin n, Fin (d j)) : ℂ :=
  ∑ x : (∀ j : Fin n, Fin (d j)),
    ψ x * ∏ j : Fin n,
      star ((multipartiteUnitaries hn P Q j : Matrix (Fin (d j)) (Fin (d j)) ℂ) (x j) (a j))

/-- Definitional expansion of `multipartiteTransform`. -/
theorem multipartiteTransform_def {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ)
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ) :
    multipartiteTransform hn ψ P Q = fun a ↦
      ∑ x : (∀ j : Fin n, Fin (d j)),
        ψ x * ∏ j : Fin n,
          star ((multipartiteUnitaries hn P Q j : Matrix (Fin (d j)) (Fin (d j)) ℂ)
            (x j) (a j)) := by rfl

/-- Entrywise evaluation of `multipartiteTransform`. -/
@[simp, grind =]
theorem multipartiteTransform_apply {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ)
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ)
    (a : ∀ j : Fin n, Fin (d j)) :
    multipartiteTransform hn ψ P Q a =
      ∑ x : (∀ j : Fin n, Fin (d j)),
        ψ x * ∏ j : Fin n,
          star ((multipartiteUnitaries hn P Q j : Matrix (Fin (d j)) (Fin (d j)) ℂ)
            (x j) (a j)) := by rfl

/-- Diagonal entry `(l, ..., l)` of the transformed multipartite state `multipartiteTransform`. -/
def multipartiteDiagCoeff {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ)
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ)
    (l : Fin (multipartiteMinDim hn d)) : ℂ :=
  multipartiteTransform hn ψ P Q
    (fun j ↦ ⟨l.1, lt_of_lt_of_le l.2 (multipartiteMinDim_le hn d j)⟩)

/-- Definitional expansion of `multipartiteDiagCoeff`. -/
theorem multipartiteDiagCoeff_def {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ)
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ) :
    multipartiteDiagCoeff hn ψ P Q = fun l ↦
      multipartiteTransform hn ψ P Q
        (fun j ↦ ⟨l.1, lt_of_lt_of_le l.2 (multipartiteMinDim_le hn d j)⟩) := by rfl

/-- Evaluation of `multipartiteDiagCoeff`. -/
theorem multipartiteDiagCoeff_apply {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ)
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ)
    (l : Fin (multipartiteMinDim hn d)) :
    multipartiteDiagCoeff hn ψ P Q l =
      multipartiteTransform hn ψ P Q
        (fun j ↦ ⟨l.1, lt_of_lt_of_le l.2 (multipartiteMinDim_le hn d j)⟩) := by rfl

/-- Nonnegative Schmidt weights `‖multipartiteDiagCoeff l‖` extracted by the multipartite
algorithm from `(P, Q)`. -/
noncomputable def multipartiteAlgorithmLam {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ)
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ)
    (l : Fin (multipartiteMinDim hn d)) : ℝ :=
  ‖multipartiteDiagCoeff hn ψ P Q l‖

/-- Definitional expansion of `multipartiteAlgorithmLam`. -/
theorem multipartiteAlgorithmLam_def {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ)
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ)
    (l : Fin (multipartiteMinDim hn d)) :
    multipartiteAlgorithmLam hn ψ P Q l = ‖multipartiteDiagCoeff hn ψ P Q l‖ := by rfl

/-- Full orthonormal basis vectors extracted from `(P, Q)` on `Fin (multipartiteMinDim hn d)`,
absorbing any complex diagonal phase into subsystem `0`. -/
noncomputable def multipartiteAlgorithmFullVecs {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ)
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ)
    (j : Fin n) (l : Fin (multipartiteMinDim hn d)) (i : Fin (d j)) : ℂ :=
  let col : Fin (d j) := ⟨l.1, lt_of_lt_of_le l.2 (multipartiteMinDim_le hn d j)⟩
  let base := (multipartiteUnitaries hn P Q j : Matrix (Fin (d j)) (Fin (d j)) ℂ) i col
  let c := multipartiteDiagCoeff hn ψ P Q l
  if j.1 = 0 then (if c = 0 then (1 : ℂ) else c / (‖c‖ : ℂ)) * base else base

/-- Definitional expansion of `multipartiteAlgorithmFullVecs`. -/
theorem multipartiteAlgorithmFullVecs_def {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ)
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ)
    (j : Fin n) (l : Fin (multipartiteMinDim hn d)) (i : Fin (d j)) :
    multipartiteAlgorithmFullVecs hn ψ P Q j l i =
      let c := multipartiteDiagCoeff hn ψ P Q l
      if j.1 = 0 then
        (if c = 0 then (1 : ℂ) else c / (‖c‖ : ℂ)) *
          (multipartiteUnitaries hn P Q j : Matrix (Fin (d j)) (Fin (d j)) ℂ) i
            ⟨l.1, lt_of_lt_of_le l.2 (multipartiteMinDim_le hn d j)⟩
      else
        (multipartiteUnitaries hn P Q j : Matrix (Fin (d j)) (Fin (d j)) ℂ) i
          ⟨l.1, lt_of_lt_of_le l.2 (multipartiteMinDim_le hn d j)⟩ := by rfl

/-- Support rank (number of strictly positive Schmidt coefficients) extracted from `(P, Q)`. -/
noncomputable def multipartiteAlgorithmRank {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ)
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ) : ℕ :=
  (Finset.univ.filter
    (fun l : Fin (multipartiteMinDim hn d) ↦ 0 < multipartiteAlgorithmLam hn ψ P Q l)).card

/-- Definitional expansion of `multipartiteAlgorithmRank`. -/
theorem multipartiteAlgorithmRank_def {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ)
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ) :
    multipartiteAlgorithmRank hn ψ P Q =
      (Finset.univ.filter
        (fun l : Fin (multipartiteMinDim hn d) ↦
          0 < multipartiteAlgorithmLam hn ψ P Q l)).card := by rfl

/-- Positive Schmidt weights produced by filtering `multipartiteAlgorithmLam` to its support. -/
noncomputable def multipartiteAlgorithmReconstructLam {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ)
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ) :
    Fin (multipartiteAlgorithmRank hn ψ P Q) → ℝ :=
  let s := Finset.univ.filter
    (fun l : Fin (multipartiteMinDim hn d) ↦ 0 < multipartiteAlgorithmLam hn ψ P Q l)
  fun a ↦ multipartiteAlgorithmLam hn ψ P Q ((Finset.equivFin s).symm a).1

/-- Orthonormal Schmidt basis vectors restricted to the positive-weight support. -/
noncomputable def multipartiteAlgorithmVecs {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ)
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ) :
    ∀ j : Fin n, Fin (multipartiteAlgorithmRank hn ψ P Q) → (Fin (d j) → ℂ) :=
  let s := Finset.univ.filter
    (fun l : Fin (multipartiteMinDim hn d) ↦ 0 < multipartiteAlgorithmLam hn ψ P Q l)
  fun j a ↦ multipartiteAlgorithmFullVecs hn ψ P Q j ((Finset.equivFin s).symm a).1

/-! ### 2. Constructive multipartite algorithm reconstruction (`main.tex:365–367`) -/

private theorem multipartiteTransform_inversion {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ)
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ)
    (y : ∀ j : Fin n, Fin (d j)) :
    ψ y = ∑ a : (∀ j : Fin n, Fin (d j)),
      multipartiteTransform hn ψ P Q a *
        ∏ j : Fin n,
          (multipartiteUnitaries hn P Q j : Matrix (Fin (d j)) (Fin (d j)) ℂ) (y j) (a j) := by
  let U (j : Fin n) := (multipartiteUnitaries hn P Q j : Matrix (Fin (d j)) (Fin (d j)) ℂ)
  symm
  calc ∑ a : (∀ j : Fin n, Fin (d j)),
          (∑ x : (∀ j : Fin n, Fin (d j)), ψ x * ∏ j : Fin n, star (U j (x j) (a j))) *
            ∏ j : Fin n, U j (y j) (a j)
      = ∑ a : (∀ j : Fin n, Fin (d j)), ∑ x : (∀ j : Fin n, Fin (d j)),
          ψ x * ∏ j : Fin n, (U j (y j) (a j) * star (U j (x j) (a j))) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ mul_comm _ _
    _ = ∑ x : (∀ j : Fin n, Fin (d j)), ψ x *
          ∑ a : (∀ j : Fin n, Fin (d j)),
            ∏ j : Fin n, (U j (y j) (a j) * star (U j (x j) (a j))) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ x : (∀ j : Fin n, Fin (d j)), ψ x * (if x = y then 1 else 0) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1
        rw [← Fintype.prod_sum (fun j b ↦ U j (y j) b * star (U j (x j) b))]
        have hfac : ∀ j : Fin n,
            (∑ b : Fin (d j), U j (y j) b * star (U j (x j) b)) =
              if y j = x j then 1 else 0 :=
          fun j ↦ unitary_mul_conjTranspose_entry (multipartiteUnitaries hn P Q j) (y j) (x j)
        simp_rw [hfac]
        by_cases hxy : x = y
        · subst hxy; simp
        · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
          rw [ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim)]
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [Ne.symm hj₀])
    _ = ψ y := by simp

private def bidiagSlice {m l : ℕ} (P : Matrix.unitaryGroup (Fin m) ℂ)
    (A : Matrix (Fin m) (Fin l) ℂ) (Q : Matrix.unitaryGroup (Fin l) ℂ) :
    Matrix (Fin m) (Fin l) ℂ :=
  (P : Matrix (Fin m) (Fin m) ℂ)ᴴ * A * (Q : Matrix (Fin l) (Fin l) ℂ)ᴴ

private theorem bidiagSlice_apply {m l : ℕ} (P : Matrix.unitaryGroup (Fin m) ℂ)
    (A : Matrix (Fin m) (Fin l) ℂ) (Q : Matrix.unitaryGroup (Fin l) ℂ)
    (i : Fin m) (j : Fin l) :
    bidiagSlice P A Q i j =
      ∑ x : Fin m, ∑ y : Fin l,
        star ((P : Matrix (Fin m) (Fin m) ℂ) x i) * A x y *
          star ((Q : Matrix (Fin l) (Fin l) ℂ) j y) := by
  dsimp only [bidiagSlice]
  rw [Matrix.mul_apply]
  have hrow (y : Fin l) :
      ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * A) i y * (Q : Matrix (Fin l) (Fin l) ℂ)ᴴ y j =
        ∑ x : Fin m, star ((P : Matrix (Fin m) (Fin m) ℂ) x i) * A x y *
          star ((Q : Matrix (Fin l) (Fin l) ℂ) j y) := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Matrix.conjTranspose_apply]
  simp_rw [hrow]
  exact Finset.sum_comm

private theorem multipartiteTransform_eq_slice_sum {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) → ℂ)
    (P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ)
    (Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ)
    (k : Fin (n - 1)) (a : ∀ j : Fin n, Fin (d j)) :
    multipartiteTransform hn ψ P Q a =
      ∑ s : (∀ j : ComplPairIdx n k, Fin (d j.1)),
        bidiagSlice (P k) (multipartiteSlice hn ψ k s) Q
            (a ⟨k.1, by omega⟩) (a ⟨n - 1, by omega⟩) *
          ∏ j : ComplPairIdx n k,
            star ((multipartiteUnitaries hn P Q j.1 : Matrix (Fin (d j.1)) (Fin (d j.1)) ℂ)
              (s j) (a j.1)) := by
  let U (j : Fin n) := (multipartiteUnitaries hn P Q j : Matrix (Fin (d j)) (Fin (d j)) ℂ)
  rw [multipartiteTransform_apply, ← Equiv.sum_comp (complPairStateEquiv hn k)]
  simp only [Fintype.sum_prod_type, complPairStateEquiv, Equiv.coe_fn_mk]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hterm : ∀ (xk : Fin (d ⟨k.1, by omega⟩)) (xn : Fin (d ⟨n - 1, by omega⟩)),
      ψ (insertPairIdx hn k s xk xn) *
          ∏ j : Fin n, star (U j (insertPairIdx hn k s xk xn j) (a j)) =
        (star ((P k : Matrix _ _ ℂ) xk (a ⟨k.1, by omega⟩)) *
          multipartiteSlice hn ψ k s xk xn *
          star ((Q : Matrix _ _ ℂ) (a ⟨n - 1, by omega⟩) xn)) *
          ∏ j : ComplPairIdx n k, star (U j.1 (s j) (a j.1)) := by
    intro xk xn
    rw [prod_fin_eq_mul_complPair hn k]
    simp only [insertPairIdx_self_left, insertPairIdx_self_right, insertPairIdx_compl,
      multipartiteSlice_apply]
    have hUk : U ⟨k.1, by omega⟩ xk (a ⟨k.1, by omega⟩) =
        (P k : Matrix _ _ ℂ) xk (a ⟨k.1, by omega⟩) := by
      dsimp only [U]
      rw [multipartiteUnitaries_lt]
    have hUn : U ⟨n - 1, by omega⟩ xn (a ⟨n - 1, by omega⟩) =
        (Q : Matrix _ _ ℂ) (a ⟨n - 1, by omega⟩) xn := by
      dsimp only [U]
      exact multipartiteUnitaries_last_apply hn P Q xn (a ⟨n - 1, by omega⟩)
    rw [hUk, hUn]
    ring
  have hsum_xk :
      (∑ xk : Fin (d ⟨k.1, by omega⟩), ∑ xn : Fin (d ⟨n - 1, by omega⟩),
        ψ (insertPairIdx hn k s xk xn) *
          ∏ j : Fin n, star (U j (insertPairIdx hn k s xk xn j) (a j))) =
      ∑ xk : Fin (d ⟨k.1, by omega⟩), ∑ xn : Fin (d ⟨n - 1, by omega⟩),
        (star ((P k : Matrix _ _ ℂ) xk (a ⟨k.1, by omega⟩)) *
          multipartiteSlice hn ψ k s xk xn *
          star ((Q : Matrix _ _ ℂ) (a ⟨n - 1, by omega⟩) xn)) *
          ∏ j : ComplPairIdx n k, star (U j.1 (s j) (a j.1)) :=
    Finset.sum_congr rfl fun xk _ ↦ Finset.sum_congr rfl fun xn _ ↦ hterm xk xn
  rw [hsum_xk]
  simp_rw [← Finset.sum_mul]
  congr 1
  exact (bidiagSlice_apply (P k) (multipartiteSlice hn ψ k s) Q
    (a ⟨k.1, by omega⟩) (a ⟨n - 1, by omega⟩)).symm

private theorem multipartiteTransform_eq_zero_of_ne {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    {ψ : (∀ j : Fin n, Fin (d j)) → ℂ}
    {P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ}
    {Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ}
    (hbi : ∀ k : Fin (n - 1), IsBidiagonalizingPair (multipartiteSlice hn ψ k) (P k) Q)
    {a : ∀ j : Fin n, Fin (d j)}
    (hne : ∃ k : Fin (n - 1), (a ⟨k.1, by omega⟩ : ℕ) ≠ (a ⟨n - 1, by omega⟩ : ℕ)) :
    multipartiteTransform hn ψ P Q a = 0 := by
  obtain ⟨k, hk⟩ := hne
  rw [multipartiteTransform_eq_slice_sum hn ψ P Q k a]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hdiag := (isBidiagonalizingPair_iff _ _ _).mp (hbi k) s
  have hzero : bidiagSlice (P k) (multipartiteSlice hn ψ k s) Q
      (a ⟨k.1, by omega⟩) (a ⟨n - 1, by omega⟩) = 0 :=
    (isRectDiagonal_iff _).mp hdiag (a ⟨k.1, by omega⟩) (a ⟨n - 1, by omega⟩) hk
  rw [hzero, zero_mul]

private theorem eq_last_of_multipartiteTransform_ne_zero {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    {ψ : (∀ j : Fin n, Fin (d j)) → ℂ}
    {P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ}
    {Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ}
    (hbi : ∀ k : Fin (n - 1), IsBidiagonalizingPair (multipartiteSlice hn ψ k) (P k) Q)
    {a : ∀ j : Fin n, Fin (d j)} (ha : multipartiteTransform hn ψ P Q a ≠ 0) (j : Fin n) :
    (a j : ℕ) = (a ⟨n - 1, by omega⟩ : ℕ) := by
  by_cases hj : j.1 < n - 1
  · by_contra hne
    exact ha (multipartiteTransform_eq_zero_of_ne hn hbi ⟨⟨j.1, hj⟩, hne⟩)
  · have hlast : j = ⟨n - 1, by omega⟩ := Fin.ext (show j.1 = n - 1 from by omega)
    rw [hlast]

/-- Constructive multipartite algorithm extraction (`main.tex:365–367`): given any explicit
simultaneously bi-diagonalizing unitary tuple `(P, Q)` for `ψ`, `multipartiteAlgorithmLam` and
`multipartiteAlgorithmFullVecs` explicitly witness `HasSchmidtDecompWithCoeffs ψ lam`. -/
theorem exists_hasSchmidtDecomp_of_bidiagonalizing {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    {ψ : (∀ j : Fin n, Fin (d j)) → ℂ}
    {P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ}
    {Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ}
    (hbi : ∀ k : Fin (n - 1), IsBidiagonalizingPair (multipartiteSlice hn ψ k) (P k) Q) :
    let lam := multipartiteAlgorithmLam hn ψ P Q
    let u := multipartiteAlgorithmFullVecs hn ψ P Q
    (∀ l, 0 ≤ lam l) ∧
    (∀ j, IsOrthonormalVecFamily (u j)) ∧
    (∀ x, ψ x = ∑ l : Fin (multipartiteMinDim hn d),
      (lam l : ℂ) * ∏ j : Fin n, u j l (x j)) ∧
    HasSchmidtDecompWithCoeffs ψ lam := by
  intro lam u
  have hlam : ∀ l, 0 ≤ lam l := fun _ ↦ norm_nonneg _
  have hu : ∀ j : Fin n, IsOrthonormalVecFamily (u j) := by
    intro j
    rw [isOrthonormalVecFamily_iff]
    intro l₁ l₂
    let col (l : Fin (multipartiteMinDim hn d)) : Fin (d j) :=
      ⟨l.1, lt_of_lt_of_le l.2 (multipartiteMinDim_le hn d j)⟩
    have hcol_inj : col l₁ = col l₂ ↔ l₁ = l₂ := by
      simp [col, Fin.ext_iff]
    have hbase :
        ∑ i : Fin (d j),
          star ((multipartiteUnitaries hn P Q j : Matrix (Fin (d j)) (Fin (d j)) ℂ) i (col l₁)) *
            (multipartiteUnitaries hn P Q j : Matrix (Fin (d j)) (Fin (d j)) ℂ) i (col l₂) =
          if l₁ = l₂ then 1 else 0 := by
      rw [conjTranspose_mul_unitary_entry (multipartiteUnitaries hn P Q j) (col l₁) (col l₂)]
      by_cases hl : l₁ = l₂
      · simp [hl]
      · simp [hl, mt hcol_inj.mp hl]
    by_cases hj0 : j.1 = 0
    · have hdot : dotProduct (star (u j l₁)) (u j l₂) =
          star (if multipartiteDiagCoeff hn ψ P Q l₁ = 0 then (1 : ℂ)
              else multipartiteDiagCoeff hn ψ P Q l₁ /
                (‖multipartiteDiagCoeff hn ψ P Q l₁‖ : ℂ)) *
            (if multipartiteDiagCoeff hn ψ P Q l₂ = 0 then (1 : ℂ)
              else multipartiteDiagCoeff hn ψ P Q l₂ /
                (‖multipartiteDiagCoeff hn ψ P Q l₂‖ : ℂ)) *
            ∑ i : Fin (d j),
              star ((multipartiteUnitaries hn P Q j : Matrix _ _ ℂ) i (col l₁)) *
                (multipartiteUnitaries hn P Q j : Matrix _ _ ℂ) i (col l₂) := by
        simp only [dotProduct, Pi.star_apply, u, multipartiteAlgorithmFullVecs_def, hj0,
          ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_mul']
        dsimp only [col]
        ring
      rw [hdot, hbase]
      by_cases hl : l₁ = l₂
      · subst hl
        simp only [↓reduceIte, mul_one]
        exact star_phase_mul_self _
      · simp [hl]
    · have hdot : dotProduct (star (u j l₁)) (u j l₂) =
          ∑ i : Fin (d j),
            star ((multipartiteUnitaries hn P Q j : Matrix _ _ ℂ) i (col l₁)) *
              (multipartiteUnitaries hn P Q j : Matrix _ _ ℂ) i (col l₂) := by
        simp only [dotProduct, Pi.star_apply, u, multipartiteAlgorithmFullVecs_def, hj0,
          ↓reduceIte]
        rfl
      rw [hdot, hbase]
  have hψ : ∀ x, ψ x = ∑ l : Fin (multipartiteMinDim hn d),
      (lam l : ℂ) * ∏ j : Fin n, u j l (x j) := by
    intro x
    rw [multipartiteTransform_inversion hn ψ P Q x]
    let diagTuple (l : Fin (multipartiteMinDim hn d)) : ∀ j : Fin n, Fin (d j) :=
      fun j ↦ ⟨l.1, lt_of_lt_of_le l.2 (multipartiteMinDim_le hn d j)⟩
    have hdiag_inj : Function.Injective diagTuple := fun l₁ l₂ heq ↦ by
      have h0 := congrArg (fun f ↦ (f ⟨0, by omega⟩).1) heq
      exact Fin.ext h0
    let s : Finset (∀ j : Fin n, Fin (d j)) := Finset.univ.image diagTuple
    have hsub :
        ∑ a : (∀ j : Fin n, Fin (d j)),
          multipartiteTransform hn ψ P Q a *
            ∏ j : Fin n, (multipartiteUnitaries hn P Q j : Matrix _ _ ℂ) (x j) (a j) =
        ∑ a ∈ s,
          multipartiteTransform hn ψ P Q a *
            ∏ j : Fin n, (multipartiteUnitaries hn P Q j : Matrix _ _ ℂ) (x j) (a j) := by
      refine (Finset.sum_subset (Finset.subset_univ s) fun a _ has ↦ ?_).symm
      by_contra hne
      have ha_ne : multipartiteTransform hn ψ P Q a ≠ 0 :=
        fun h0 ↦ hne (mul_eq_zero.mpr (Or.inl h0))
      have hdiag_eq := eq_last_of_multipartiteTransform_ne_zero hn hbi ha_ne
      have hm_lt : (a ⟨n - 1, by omega⟩ : ℕ) < multipartiteMinDim hn d :=
        (lt_multipartiteMinDim_iff hn d _).mpr fun j ↦ by
          rw [← hdiag_eq j]; exact (a j).2
      apply has
      rw [Finset.mem_image]
      refine ⟨⟨(a ⟨n - 1, by omega⟩ : ℕ), hm_lt⟩, Finset.mem_univ _, ?_⟩
      funext j
      exact Fin.ext (hdiag_eq j).symm
    rw [hsub, Finset.sum_image (fun l₁ _ l₂ _ h ↦ hdiag_inj h)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    let j₀ : Fin n := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n ↦ u j l (x j)) (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ
        (fun j : Fin n ↦ (multipartiteUnitaries hn P Q j : Matrix _ _ ℂ) (x j) (diagTuple l j))
        (Finset.mem_univ j₀)]
    have h0 : (lam l : ℂ) * u j₀ l (x j₀) =
        multipartiteDiagCoeff hn ψ P Q l *
          (multipartiteUnitaries hn P Q j₀ : Matrix _ _ ℂ) (x j₀) (diagTuple l j₀) := by
      simp only [u, multipartiteAlgorithmFullVecs_def, j₀, ↓reduceIte, lam,
        multipartiteAlgorithmLam_def, diagTuple]
      rw [← mul_assoc, phase_mul_norm]
    have hrest : ∏ j ∈ Finset.univ.erase j₀, u j l (x j) =
        ∏ j ∈ Finset.univ.erase j₀,
          (multipartiteUnitaries hn P Q j : Matrix _ _ ℂ) (x j) (diagTuple l j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjne : j.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0')
      simp [u, multipartiteAlgorithmFullVecs_def, hjne, diagTuple]
    have hcoeff : multipartiteTransform hn ψ P Q (diagTuple l) =
        multipartiteDiagCoeff hn ψ P Q l := rfl
    rw [hcoeff, ← mul_assoc, ← h0, hrest, mul_assoc]
  exact ⟨hlam, hu, hψ, (hasSchmidtDecompWithCoeffs_iff _ _).mpr ⟨hlam, u, hu, hψ⟩⟩

/-- Constructive rank-compressed multipartite algorithm reconstruction (`main.tex:365–367`):
filtering `multipartiteAlgorithmLam` to strictly positive coefficients yields a genuine
positive-coefficient `HasSchmidtDecompOfRank ψ (multipartiteAlgorithmRank hn ψ P Q)`. -/
theorem multipartiteAlgorithmReconstruct {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    {ψ : (∀ j : Fin n, Fin (d j)) → ℂ}
    {P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ}
    {Q : Matrix.unitaryGroup (Fin (d ⟨n - 1, by omega⟩)) ℂ}
    (hbi : ∀ k : Fin (n - 1), IsBidiagonalizingPair (multipartiteSlice hn ψ k) (P k) Q) :
    let r := multipartiteAlgorithmRank hn ψ P Q
    let lam := multipartiteAlgorithmReconstructLam hn ψ P Q
    let u := multipartiteAlgorithmVecs hn ψ P Q
    (∀ a, 0 < lam a) ∧
    (∀ j, IsOrthonormalVecFamily (u j)) ∧
    (∀ x, ψ x = ∑ a : Fin r, (lam a : ℂ) * ∏ j : Fin n, u j a (x j)) ∧
    HasSchmidtDecompOfRank ψ r := by
  intro r lam u
  obtain ⟨hnonneg, huFull, hψFull, _⟩ := exists_hasSchmidtDecomp_of_bidiagonalizing hn hbi
  let s := Finset.univ.filter
    (fun l : Fin (multipartiteMinDim hn d) ↦ 0 < multipartiteAlgorithmLam hn ψ P Q l)
  let e : Fin r ≃ s := (Finset.equivFin s).symm
  have hlam : ∀ a : Fin r, 0 < lam a := fun a ↦ (Finset.mem_filter.mp (e a).2).2
  have hu : ∀ j : Fin n, IsOrthonormalVecFamily (u j) := by
    intro j
    rw [isOrthonormalVecFamily_iff]
    intro a b
    have hinj : (e a).1 = (e b).1 ↔ a = b := by
      rw [Subtype.coe_inj, e.apply_eq_iff_eq]
    have h1 : u j a = multipartiteAlgorithmFullVecs hn ψ P Q j (e a).1 := rfl
    have h2 : u j b = multipartiteAlgorithmFullVecs hn ψ P Q j (e b).1 := rfl
    rw [h1, h2, (isOrthonormalVecFamily_iff _).mp (huFull j) (e a).1 (e b).1]
    simp only [hinj]
  have hψ : ∀ x, ψ x = ∑ a : Fin r, (lam a : ℂ) * ∏ j : Fin n, u j a (x j) := by
    intro x
    rw [hψFull x]
    have hsub :
        ∑ l : Fin (multipartiteMinDim hn d),
            (multipartiteAlgorithmLam hn ψ P Q l : ℂ) *
              ∏ j : Fin n, multipartiteAlgorithmFullVecs hn ψ P Q j l (x j) =
          ∑ l ∈ s,
            (multipartiteAlgorithmLam hn ψ P Q l : ℂ) *
              ∏ j : Fin n, multipartiteAlgorithmFullVecs hn ψ P Q j l (x j) := by
      refine (Finset.sum_subset (Finset.subset_univ s) fun l _ hls ↦ ?_).symm
      have hle : multipartiteAlgorithmLam hn ψ P Q l ≤ 0 := by simpa [s] using hls
      have hzero : multipartiteAlgorithmLam hn ψ P Q l = 0 := le_antisymm hle (hnonneg l)
      simp [hzero]
    rw [hsub, ← Finset.sum_coe_sort s]
    exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  exact ⟨hlam, hu, hψ, (hasSchmidtDecompOfRank_iff _ _).mpr ⟨lam, u, hlam, hu, hψ⟩⟩

/-! ### 3. Repaired multipartite characterization (`thm:main`, `main.tex:322–364`) -/

private theorem bidiagonalize_rank_sum {r m n : ℕ} (hm : r ≤ m) (hn : r ≤ n)
    (c : Fin r → ℂ) {uL : Fin r → Fin m → ℂ} {uR : Fin r → Fin n → ℂ}
    {P : Matrix.unitaryGroup (Fin m) ℂ} {Q : Matrix.unitaryGroup (Fin n) ℂ}
    (hP : ∀ (l : Fin r) (hl : l.1 < m) (j : Fin m),
      (P : Matrix (Fin m) (Fin m) ℂ) j ⟨l.1, hl⟩ = uL l j)
    (hQ : ∀ (l : Fin r) (hl : l.1 < n) (k : Fin n),
      (Q : Matrix (Fin n) (Fin n) ℂ) ⟨l.1, hl⟩ k = uR l k)
    (M : Matrix (Fin m) (Fin n) ℂ)
    (hM : ∀ j k, M j k = ∑ l : Fin r, c l * uL l j * uR l k)
    (a : Fin m) (b : Fin n) :
    ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * M * (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) a b =
      if h : (a : ℕ) = (b : ℕ) ∧ (a : ℕ) < r then c ⟨a.1, h.2⟩ else 0 := by
  rw [Matrix.mul_apply]
  have hleft : ∀ k : Fin n,
      ((P : Matrix (Fin m) (Fin m) ℂ)ᴴ * M) a k =
        ∑ l : Fin r, c l * uR l k * (if (a : ℕ) = (l : ℕ) then 1 else 0) := by
    intro k
    rw [Matrix.mul_apply]
    have hterm : ∀ j : Fin m,
        (P : Matrix (Fin m) (Fin m) ℂ)ᴴ a j * M j k =
        ∑ l : Fin r, c l * uR l k *
          (star ((P : Matrix (Fin m) (Fin m) ℂ) j a) *
            (P : Matrix (Fin m) (Fin m) ℂ) j ⟨l.1, lt_of_lt_of_le l.2 hm⟩) := fun j ↦ by
      rw [hM j k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← hP l (lt_of_lt_of_le l.2 hm) j, Matrix.conjTranspose_apply]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_sum, conjTranspose_mul_unitary_entry P a ⟨l.1, lt_of_lt_of_le l.2 hm⟩]
    simp [Fin.ext_iff]
  simp_rw [hleft, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsum_r : ∑ l : Fin r, ∑ k : Fin n,
      c l * uR l k * (if (a : ℕ) = (l : ℕ) then (1 : ℂ) else 0) *
        (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ k b =
      ∑ l : Fin r, (if (a : ℕ) = (l : ℕ) then (1 : ℂ) else 0) * c l *
        (if (l : ℕ) = (b : ℕ) then 1 else 0) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hQterm : ∀ k : Fin n,
        c l * uR l k * (if (a : ℕ) = (l : ℕ) then (1 : ℂ) else 0) *
          (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ k b =
        ((if (a : ℕ) = (l : ℕ) then (1 : ℂ) else 0) * c l) *
          ((Q : Matrix (Fin n) (Fin n) ℂ) ⟨l.1, lt_of_lt_of_le l.2 hn⟩ k *
            star ((Q : Matrix (Fin n) (Fin n) ℂ) b k)) := fun k ↦ by
      rw [← hQ l (lt_of_lt_of_le l.2 hn) k, Matrix.conjTranspose_apply]
      ring
    simp_rw [hQterm, ← Finset.mul_sum,
      unitary_mul_conjTranspose_entry Q ⟨l.1, lt_of_lt_of_le l.2 hn⟩ b]
    simp [Fin.ext_iff]
  rw [hsum_r]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a.1, h.2⟩]
    · simp [h.1]
    · intro l _ hl
      have hne : (a : ℕ) ≠ (l : ℕ) := fun heq ↦ hl (Fin.ext heq.symm)
      simp [hne]
    · intro ha'; exact absurd (Finset.mem_univ _) ha'
  · refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hal : (a : ℕ) = (l : ℕ)
    · have hlb : (l : ℕ) ≠ (b : ℕ) := fun heq ↦ h ⟨hal.trans heq, hal ▸ l.2⟩
      simp [hlb]
    · simp [hal]

/-- Forward direction of the repaired multipartite characterization (`thm:main`): every
Schmidt-decomposable state admits a simultaneously bi-diagonalizing unitary tuple `(P, Q)`. -/
theorem isSimultaneouslyBidiagonalizableFamily_of_isSchmidtDecomposable {n : ℕ} (hn : 2 ≤ n)
    {d : Fin n → ℕ} {ψ : (∀ j : Fin n, Fin (d j)) → ℂ} (hs : IsSchmidtDecomposable ψ) :
    IsSimultaneouslyBidiagonalizableFamily hn ψ := by
  rw [isSchmidtDecomposable_iff] at hs
  obtain ⟨r, hr⟩ := hs
  rw [hasSchmidtDecompOfRank_iff] at hr
  obtain ⟨lam, u, _, hu, hψ⟩ := hr
  choose Pfull hPfull using fun j : Fin n ↦
    exists_unitaryGroup_col_eq_of_isOrthonormalVecFamily (hu j)
  obtain ⟨Q, hQ⟩ := exists_unitaryGroup_row_eq_of_isOrthonormalVecFamily (hu ⟨n - 1, by omega⟩)
  let P : ∀ k : Fin (n - 1), Matrix.unitaryGroup (Fin (d ⟨k.1, by omega⟩)) ℂ :=
    fun k ↦ Pfull ⟨k.1, by omega⟩
  have hr_last : r ≤ d ⟨n - 1, by omega⟩ :=
    card_le_of_isOrthonormalVecFamily (hu ⟨n - 1, by omega⟩)
  rw [isSimultaneouslyBidiagonalizableFamily_iff]
  refine ⟨P, Q, fun k ↦ ?_⟩
  rw [isBidiagonalizingPair_iff]
  intro s
  have hr_k : r ≤ d ⟨k.1, by omega⟩ := card_le_of_isOrthonormalVecFamily (hu ⟨k.1, by omega⟩)
  let c (l : Fin r) : ℂ := (lam l : ℂ) * ∏ j : ComplPairIdx n k, u j.1 l (s j)
  have hM : ∀ a b,
      multipartiteSlice hn ψ k s a b =
        ∑ l : Fin r, c l * u ⟨k.1, by omega⟩ l a * u ⟨n - 1, by omega⟩ l b := by
    intro a b
    rw [multipartiteSlice_apply, hψ]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [prod_fin_eq_mul_complPair hn k]
    simp only [insertPairIdx_self_left, insertPairIdx_self_right, insertPairIdx_compl, c]
    ring
  rw [isRectDiagonal_iff]
  intro a b hab
  rw [bidiagonalize_rank_sum hr_k hr_last c (hPfull ⟨k.1, by omega⟩) hQ _ hM a b]
  simp [hab]

/-- Backward direction of the repaired multipartite characterization (`thm:main`): any state
admitting a simultaneously bi-diagonalizing unitary tuple `(P, Q)` is Schmidt decomposable. -/
theorem isSchmidtDecomposable_of_isSimultaneouslyBidiagonalizableFamily {n : ℕ} (hn : 2 ≤ n)
    {d : Fin n → ℕ} {ψ : (∀ j : Fin n, Fin (d j)) → ℂ}
    (hbi : IsSimultaneouslyBidiagonalizableFamily hn ψ) :
    IsSchmidtDecomposable ψ := by
  obtain ⟨P, Q, hPQ⟩ := (isSimultaneouslyBidiagonalizableFamily_iff hn ψ).mp hbi
  exact isSchmidtDecomposable_of_hasSchmidtDecompWithCoeffs
    (exists_hasSchmidtDecomp_of_bidiagonalizing hn hPQ).2.2.2

/-- Repaired multipartite Schmidt decomposition characterization (`thm:main`, `main.tex:322–364`):
for every `2 ≤ n` and subsystem dimension tuple `d : Fin n → ℕ`, a multipartite state `ψ` is
Schmidt decomposable if and only if its slice family is simultaneously bi-diagonalizable. -/
theorem isSchmidtDecomposable_iff_isSimultaneouslyBidiagonalizableFamily {n : ℕ} (hn : 2 ≤ n)
    {d : Fin n → ℕ} (ψ : (∀ j : Fin n, Fin (d j)) → ℂ) :
    IsSchmidtDecomposable ψ ↔ IsSimultaneouslyBidiagonalizableFamily hn ψ :=
  ⟨isSimultaneouslyBidiagonalizableFamily_of_isSchmidtDecomposable hn,
    isSchmidtDecomposable_of_isSimultaneouslyBidiagonalizableFamily hn⟩

/-- Every simultaneously bi-diagonalizable family on uniform subsystem dimensions `d₀` satisfies
the literal `IsCentralMatrixFamily` condition (`main.tex:312–345`). -/
theorem isCentralMatrixFamily_of_isSimultaneouslyBidiagonalizableFamily {n d₀ : ℕ} (hn : 2 ≤ n)
    {ψ : (∀ _ : Fin n, Fin d₀) → ℂ} (hbi : IsSimultaneouslyBidiagonalizableFamily hn ψ) :
    IsCentralMatrixFamily hn ψ := by
  obtain ⟨P, Q, hPQ⟩ := (isSimultaneouslyBidiagonalizableFamily_iff hn ψ).mp hbi
  rw [isCentralMatrixFamily_iff]
  refine ⟨P, Q, fun k ↦ ?_⟩
  let A := multipartiteSlice hn ψ k
  let R (s) : Matrix (Fin d₀) (Fin d₀) ℂ :=
    (P k : Matrix (Fin d₀) (Fin d₀) ℂ)ᴴ * A s * (Q : Matrix (Fin d₀) (Fin d₀) ℂ)ᴴ
  have hP : (P k : Matrix (Fin d₀) (Fin d₀) ℂ) * (P k : Matrix (Fin d₀) (Fin d₀) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (P k).prop
  have hP' : (P k : Matrix (Fin d₀) (Fin d₀) ℂ)ᴴ * (P k : Matrix (Fin d₀) (Fin d₀) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (P k).prop
  have hQ : (Q : Matrix (Fin d₀) (Fin d₀) ℂ) * (Q : Matrix (Fin d₀) (Fin d₀) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Q.prop
  have hQ' : (Q : Matrix (Fin d₀) (Fin d₀) ℂ)ᴴ * (Q : Matrix (Fin d₀) (Fin d₀) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q.prop
  have hRdiag : ∀ s, R s = Matrix.diagonal (Matrix.diag (R s)) := fun s ↦
    (isRectDiagonal_iff_eq_diagonal (R s)).mp ((isBidiagonalizingPair_iff _ _ _).mp (hPQ k) s)
  have hA : ∀ s, A s = (P k : Matrix _ _ ℂ) * R s * (Q : Matrix _ _ ℂ) := fun s ↦ by
    calc A s = ((P k : Matrix _ _ ℂ) * (P k : Matrix _ _ ℂ)ᴴ) * A s *
            ((Q : Matrix _ _ ℂ)ᴴ * (Q : Matrix _ _ ℂ)) := by
          rw [hP, hQ', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [R, Matrix.mul_assoc]
  have hR_gram (s) : (R s)ᴴ * R s = Matrix.diagonal (fun i ↦ ((‖R s i i‖ ^ 2 : ℝ) : ℂ)) := by
    conv_lhs => rw [hRdiag s]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [Pi.star_apply, Matrix.diag_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hL_gram (s) : R s * (R s)ᴴ = Matrix.diagonal (fun i ↦ ((‖R s i i‖ ^ 2 : ℝ) : ℂ)) := by
    conv_lhs => rw [hRdiag s]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [Pi.star_apply, Matrix.diag_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hAR (s) : (A s)ᴴ * A s = (Q : Matrix _ _ ℂ)ᴴ *
      Matrix.diagonal (fun i ↦ ((‖R s i i‖ ^ 2 : ℝ) : ℂ)) * (Q : Matrix _ _ ℂ) := by
    calc (A s)ᴴ * A s
        = (Q : Matrix _ _ ℂ)ᴴ * ((R s)ᴴ * ((P k : Matrix _ _ ℂ)ᴴ * (P k : Matrix _ _ ℂ)) * R s) *
            (Q : Matrix _ _ ℂ) := by
          nth_rw 1 2 [hA s]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (Q : Matrix _ _ ℂ)ᴴ * ((R s)ᴴ * R s) * (Q : Matrix _ _ ℂ) := by rw [hP', Matrix.mul_one]
      _ = _ := by rw [hR_gram s]
  have hAL (s) : A s * (A s)ᴴ = (P k : Matrix _ _ ℂ) *
      Matrix.diagonal (fun i ↦ ((‖R s i i‖ ^ 2 : ℝ) : ℂ)) * (P k : Matrix _ _ ℂ)ᴴ := by
    calc A s * (A s)ᴴ
        = (P k : Matrix _ _ ℂ) * (R s * ((Q : Matrix _ _ ℂ) * (Q : Matrix _ _ ℂ)ᴴ) * (R s)ᴴ) *
            (P k : Matrix _ _ ℂ)ᴴ := by
          nth_rw 1 2 [hA s]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (P k : Matrix _ _ ℂ) * (R s * (R s)ᴴ) * (P k : Matrix _ _ ℂ)ᴴ := by
          rw [hQ, Matrix.mul_one]
      _ = _ := by rw [hL_gram s]
  have hmulQ (d₁ d₂ : Fin d₀ → ℂ) :
      ((Q : Matrix _ _ ℂ)ᴴ * Matrix.diagonal d₁ * (Q : Matrix _ _ ℂ)) *
        ((Q : Matrix _ _ ℂ)ᴴ * Matrix.diagonal d₂ * (Q : Matrix _ _ ℂ)) =
        (Q : Matrix _ _ ℂ)ᴴ * Matrix.diagonal (d₁ * d₂) * (Q : Matrix _ _ ℂ) := by
    calc ((Q : Matrix _ _ ℂ)ᴴ * Matrix.diagonal d₁ * (Q : Matrix _ _ ℂ)) *
          ((Q : Matrix _ _ ℂ)ᴴ * Matrix.diagonal d₂ * (Q : Matrix _ _ ℂ))
        = (Q : Matrix _ _ ℂ)ᴴ * (Matrix.diagonal d₁ *
            ((Q : Matrix _ _ ℂ) * (Q : Matrix _ _ ℂ)ᴴ) * Matrix.diagonal d₂) *
            (Q : Matrix _ _ ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = (Q : Matrix _ _ ℂ)ᴴ * Matrix.diagonal (d₁ * d₂) * (Q : Matrix _ _ ℂ) := by
          rw [hQ, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          rfl
  have hmulP (d₁ d₂ : Fin d₀ → ℂ) :
      ((P k : Matrix _ _ ℂ) * Matrix.diagonal d₁ * (P k : Matrix _ _ ℂ)ᴴ) *
        ((P k : Matrix _ _ ℂ) * Matrix.diagonal d₂ * (P k : Matrix _ _ ℂ)ᴴ) =
        (P k : Matrix _ _ ℂ) * Matrix.diagonal (d₁ * d₂) * (P k : Matrix _ _ ℂ)ᴴ := by
    calc ((P k : Matrix _ _ ℂ) * Matrix.diagonal d₁ * (P k : Matrix _ _ ℂ)ᴴ) *
          ((P k : Matrix _ _ ℂ) * Matrix.diagonal d₂ * (P k : Matrix _ _ ℂ)ᴴ)
        = (P k : Matrix _ _ ℂ) * (Matrix.diagonal d₁ *
            ((P k : Matrix _ _ ℂ)ᴴ * (P k : Matrix _ _ ℂ)) * Matrix.diagonal d₂) *
            (P k : Matrix _ _ ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (P k : Matrix _ _ ℂ) * Matrix.diagonal (d₁ * d₂) * (P k : Matrix _ _ ℂ)ᴴ := by
          rw [hP', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          rfl
  refine ⟨?_, (isDiagonalizingPair_iff _ _ _).mpr
    fun s ↦ ⟨fun i ↦ ‖R s i i‖ ^ 2, fun _ ↦ sq_nonneg _, hAR s, hAL s⟩⟩
  rw [positivelyCommutes_iff]
  constructor
  · intro s₁ s₂
    rw [hAR s₁, hAR s₂, commute_iff_eq, hmulQ, hmulQ, mul_comm]
  · intro s₁ s₂
    rw [hAL s₁, hAL s₂, commute_iff_eq, hmulP, hmulP, mul_comm]

/-- Every Schmidt-decomposable state on uniform subsystem dimensions satisfies
`IsCentralMatrixFamily` (the valid forward half of literal `thm:main`). -/
theorem isCentralMatrixFamily_of_isSchmidtDecomposable {n d₀ : ℕ} (hn : 2 ≤ n)
    {ψ : (∀ _ : Fin n, Fin d₀) → ℂ} (hs : IsSchmidtDecomposable ψ) :
    IsCentralMatrixFamily hn ψ :=
  isCentralMatrixFamily_of_isSimultaneouslyBidiagonalizableFamily hn
    ((isSchmidtDecomposable_iff_isSimultaneouslyBidiagonalizableFamily hn ψ).mp hs)

/-! ### 4. Counterexample to literal centrality characterization (`main.tex:312–324`) -/

private lemma fin_two_eq_one_of_ne_zero {c : Fin 2} (h : c ≠ 0) : c = 1 :=
  Fin.ext (by have hval := Fin.val_ne_of_ne h; change c.1 ≠ 0 at hval; omega)

private lemma inv_sqrt3_sq : ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) = (1 / 3 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma gram_wState_swap :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![0, (Real.sqrt 3 : ℂ)⁻¹], ![(Real.sqrt 3 : ℂ)⁻¹, 0]]
    Mᴴ * M = Matrix.diagonal (fun i : Fin 2 ↦ ((![1 / 3, 1 / 3] : Fin 2 → ℝ) i : ℂ)) ∧
    M * Mᴴ = Matrix.diagonal (fun i : Fin 2 ↦ ((![1 / 3, 1 / 3] : Fin 2 → ℝ) i : ℂ)) := by
  intro M
  constructor <;>
    (ext a b; fin_cases a <;> fin_cases b <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, inv_sqrt3_sq])

private lemma gram_wState_e00 :
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(Real.sqrt 3 : ℂ)⁻¹, 0], ![0, 0]]
    Mᴴ * M = Matrix.diagonal (fun i : Fin 2 ↦ ((![1 / 3, 0] : Fin 2 → ℝ) i : ℂ)) ∧
    M * Mᴴ = Matrix.diagonal (fun i : Fin 2 ↦ ((![1 / 3, 0] : Fin 2 → ℝ) i : ℂ)) := by
  intro M
  constructor <;>
    (ext a b; fin_cases a <;> fin_cases b <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, inv_sqrt3_sq])

private lemma wState_slice_gram (k : Fin (3 - 1))
    (s : ComplPairIdx 3 k → Fin 2) :
    ∃ g : Fin 2 → ℝ, (∀ i, 0 ≤ g i) ∧
      (multipartiteSlice (by decide : 2 ≤ 3) wState k s)ᴴ *
          multipartiteSlice (by decide : 2 ≤ 3) wState k s =
        Matrix.diagonal (fun i ↦ (g i : ℂ)) ∧
      multipartiteSlice (by decide : 2 ≤ 3) wState k s *
          (multipartiteSlice (by decide : 2 ≤ 3) wState k s)ᴴ =
        Matrix.diagonal (fun i ↦ (g i : ℂ)) := by
  by_cases hk : k = 0
  · subst hk
    have hslice (a b : Fin 2) :
        multipartiteSlice (by decide : 2 ≤ 3) wState 0 s a b =
          wState ![a, s ⟨1, by decide⟩, b] := by
      rw [multipartiteSlice_apply]
      congr 1
      funext j
      fin_cases j
      · exact insertPairIdx_self_left _ _ _ _ _
      · exact insertPairIdx_compl _ _ _ _ _ ⟨1, by decide⟩
      · exact insertPairIdx_self_right _ _ _ _ _
    by_cases hc : s ⟨1, by decide⟩ = 0
    · have hmat : multipartiteSlice (by decide : 2 ≤ 3) wState 0 s =
          Matrix.of ![![0, (Real.sqrt 3 : ℂ)⁻¹], ![(Real.sqrt 3 : ℂ)⁻¹, 0]] := by
        ext a b; rw [hslice, hc]; fin_cases a <;> fin_cases b <;> simp
      rw [hmat]
      exact ⟨![1 / 3, 1 / 3], fun i ↦ by fin_cases i <;> norm_num, gram_wState_swap⟩
    · have hc1 : s ⟨1, by decide⟩ = 1 := fin_two_eq_one_of_ne_zero hc
      have hmat : multipartiteSlice (by decide : 2 ≤ 3) wState 0 s =
          Matrix.of ![![(Real.sqrt 3 : ℂ)⁻¹, 0], ![0, 0]] := by
        ext a b; rw [hslice, hc1]; fin_cases a <;> fin_cases b <;> simp
      rw [hmat]
      exact ⟨![1 / 3, 0], fun i ↦ by fin_cases i <;> norm_num, gram_wState_e00⟩
  · have hk1 : k = 1 := fin_two_eq_one_of_ne_zero hk
    subst hk1
    have hslice (a b : Fin 2) :
        multipartiteSlice (by decide : 2 ≤ 3) wState 1 s a b =
          wState ![s ⟨0, by decide⟩, a, b] := by
      rw [multipartiteSlice_apply]
      congr 1
      funext j
      fin_cases j
      · exact insertPairIdx_compl _ _ _ _ _ ⟨0, by decide⟩
      · exact insertPairIdx_self_left _ _ _ _ _
      · exact insertPairIdx_self_right _ _ _ _ _
    by_cases hc : s ⟨0, by decide⟩ = 0
    · have hmat : multipartiteSlice (by decide : 2 ≤ 3) wState 1 s =
          Matrix.of ![![0, (Real.sqrt 3 : ℂ)⁻¹], ![(Real.sqrt 3 : ℂ)⁻¹, 0]] := by
        ext a b; rw [hslice, hc]; fin_cases a <;> fin_cases b <;> simp
      rw [hmat]
      exact ⟨![1 / 3, 1 / 3], fun i ↦ by fin_cases i <;> norm_num, gram_wState_swap⟩
    · have hc1 : s ⟨0, by decide⟩ = 1 := fin_two_eq_one_of_ne_zero hc
      have hmat : multipartiteSlice (by decide : 2 ≤ 3) wState 1 s =
          Matrix.of ![![(Real.sqrt 3 : ℂ)⁻¹, 0], ![0, 0]] := by
        ext a b; rw [hslice, hc1]; fin_cases a <;> fin_cases b <;> simp
      rw [hmat]
      exact ⟨![1 / 3, 0], fun i ↦ by fin_cases i <;> norm_num, gram_wState_e00⟩

/-- The three-qubit `|W⟩` state satisfies the literal `IsCentralMatrixFamily` condition with
identity diagonalizing unitaries `P 0 = P 1 = Q = 1`. -/
theorem isCentralMatrixFamily_wState :
    IsCentralMatrixFamily (by decide : 2 ≤ 3) wState := by
  rw [isCentralMatrixFamily_iff]
  refine ⟨fun _ ↦ 1, 1, fun k ↦ ?_⟩
  have hgram : ∀ s, ∃ g : Fin 2 → ℝ, (∀ i, 0 ≤ g i) ∧
      (multipartiteSlice (by decide : 2 ≤ 3) wState k s)ᴴ *
          multipartiteSlice (by decide : 2 ≤ 3) wState k s =
        Matrix.diagonal (fun i ↦ (g i : ℂ)) ∧
      multipartiteSlice (by decide : 2 ≤ 3) wState k s *
          (multipartiteSlice (by decide : 2 ≤ 3) wState k s)ᴴ =
        Matrix.diagonal (fun i ↦ (g i : ℂ)) :=
    wState_slice_gram k
  choose g hg_nonneg hgR hgL using hgram
  refine ⟨?_, ?_⟩
  · rw [positivelyCommutes_iff]
    refine ⟨fun s₁ s₂ ↦ ?_, fun s₁ s₂ ↦ ?_⟩
    · rw [hgR s₁, hgR s₂, commute_iff_eq, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact mul_comm _ _
    · rw [hgL s₁, hgL s₂, commute_iff_eq, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact mul_comm _ _
  · rw [isDiagonalizingPair_iff]
    intro s
    exact ⟨g s, hg_nonneg s, by simp [hgR s], by simp [hgL s]⟩

/-- The three-qubit `|W⟩` state fails the repaired `IsSimultaneouslyBidiagonalizableFamily`
condition. -/
theorem not_isSimultaneouslyBidiagonalizableFamily_wState :
    ¬ IsSimultaneouslyBidiagonalizableFamily (by decide : 2 ≤ 3) wState := by
  rw [← isSchmidtDecomposable_iff_isSimultaneouslyBidiagonalizableFamily
    (by decide : 2 ≤ 3) wState]
  exact not_isSchmidtDecomposable_wState

/-- Erratum counterexample to literal `thm:main` (`main.tex:322–324`): the normalized three-qubit
`wState` has a central matrix family (`IsCentralMatrixFamily`) yet is not Schmidt decomposable. -/
theorem counterexample_centralMatrixFamily_not_schmidtDecomposable :
    ∃ ψ : (Fin 3 → Fin 2) → ℂ,
      IsNormalizedVec ψ ∧
      IsCentralMatrixFamily (by decide : 2 ≤ 3) ψ ∧
      ¬ IsSchmidtDecomposable ψ :=
  ⟨wState, isNormalizedVec_wState, isCentralMatrixFamily_wState, not_isSchmidtDecomposable_wState⟩

end Papers.arxiv_2411_02473

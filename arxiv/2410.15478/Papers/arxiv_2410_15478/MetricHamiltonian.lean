module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Bobadilla Osses, Mauricio Godoy
   Molina, "Left-invariant distributions and metric Hamiltonians on ${\rm SL}(n,{\mathbb R})$
   induced by its Killing form", arXiv:2410.15478, https://arxiv.org/abs/2410.15478. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15478.HamiltonianDefs

import TauCeti.Geometry.Lie.InvariantVectorField.Basic

/-!
# Coordinate Description of the Metric Quadratic Hamiltonian on `SL(n, ℝ)`

Formalization of the first subsection of Section `\label{sec:ham}` (coordinate description of the
metric quadratic Hamiltonian through Theorem `\label{th:Hamcoord}`) of Abraham Bobadilla Osses
and Mauricio Godoy Molina, *Left-invariant distributions and metric Hamiltonians on
$\mathrm{SL}(n, \mathbb{R})$ induced by its Killing form* (`arXiv:2410.15478v1`), under standard
Lean axioms:

1. **Explicit column formulas and left-invariant pushforwards (`\eqref{eq:XY}`, `\eqref{eq:Z}`)**:
   entrywise formulas `matPlus_apply`, `matMinus_apply`, `matZCol_apply`, matrix products
   `mul_vecX_eq_matPlus`, `mul_vecY_eq_matMinus`, `mul_vecZ_eq_neg_matZCol`, pushforwards
   `mfderiv_subtypeVal_slVecFieldX`, `mfderiv_subtypeVal_slVecFieldY`,
   `mfderiv_subtypeVal_slVecFieldZ`, and concrete sign-errata witnesses
   `mul_vecZ_three_zero_ne_matZCol` and `matMinus_two_zero_one_witness`.
2. **Inverse Gram matrix, frame equivalence, and smoothness (`\eqref{eq:Ham}` =
   `\eqref{eq:Hamnonorth}`)**:
   the ambient metric Gram identity `slAmbientMetric_slDistributionFrame`, the explicit block
   inverse `gramMatrixCIInv` of `gramMatrixCI`, the equivalence
   `slMetricHamiltonian_eq_frameMetricHamiltonian`, and `C^∞` smoothness
   `contMDiff_slMetricHamiltonian` and `contMDiff_slMetricHamiltonianZ` on `T^* SL(n, ℝ)`.
3. **Coordinate momenta and explicit coordinate Hamiltonian (`\label{th:Hamcoord}`,
   `\eqref{eq:Hamcoord}`)**:
   coordinate expressions `momentumFun_slVecFieldX_slCotangentRestrict`,
   `momentumFun_slVecFieldY_slCotangentRestrict`, `momentumFun_slVecFieldZ_slCotangentRestrict`,
   and the main coordinate theorem `slMetricHamiltonian_slCotangentRestrict` together with its
   `Z`-sector corollary `slMetricHamiltonianZ_slCotangentRestrict`.

## Main declarations

* `Papers.arxiv_2410_15478.matPlus_apply`, `matMinus_apply`, `matZCol_apply`
* `Papers.arxiv_2410_15478.mfderiv_subtypeVal_slVecFieldX`,
  `mfderiv_subtypeVal_slVecFieldY`, `mfderiv_subtypeVal_slVecFieldZ`
* `Papers.arxiv_2410_15478.mul_vecZ_three_zero_ne_matZCol`, `matMinus_two_zero_one_witness`
* `Papers.arxiv_2410_15478.slAmbientMetric_slDistributionFrame`
* `Papers.arxiv_2410_15478.gramMatrixCIInv`, `gramMatrixCI_inv_eq`
* `Papers.arxiv_2410_15478.slMetricHamiltonian_eq_frameMetricHamiltonian`
* `Papers.arxiv_2410_15478.contMDiff_slMetricHamiltonian`, `contMDiff_slMetricHamiltonianZ`
* `Papers.arxiv_2410_15478.momentumFun_slVecFieldX_slCotangentRestrict`,
  `momentumFun_slVecFieldY_slCotangentRestrict`, `momentumFun_slVecFieldZ_slCotangentRestrict`
* `Papers.arxiv_2410_15478.slMetricHamiltonian_slCotangentRestrict`,
  `slMetricHamiltonianZ_slCotangentRestrict`

## Source correspondence

* `main.tex` (`arXiv:2410.15478v1`), Section `\label{sec:ham}`,
  first subsection through the proof of `\label{th:Hamcoord}` (lines 373–450).

## Formalization Notes

* Equation `\eqref{eq:Z}` (line 404 of `main.tex`) writes `A (E_{l,l} - E_{n-1,n-1}) = A_l` to
  describe `A Z_l`, whereas Corollary `\label{cor:vecprop}` (line 223) defines
  `Z_l = e_l - e_{n-1} = E_{n-1,n-1} - E_{l,l}`, so `A Z_l = -A_l` (witnessed at `n = 3, l = 0,
  A = 1` by `mul_vecZ_three_zero_ne_matZCol`).
* In the prose following `\eqref{eq:XY}` (lines 402, 423, 432 of `main.tex`), the column
  description of `A^-_{p,q} = A (E_{p,q} - E_{q,p})` and the resulting coordinate formulas for
  `𝒴_{p,q}` and `P_{𝒴_{p,q}}` have the opposite sign: column `q` of `A (E_{p,q} - E_{q,p})` is
  `+A_{·,p}` and column `p` is `-A_{·,q}` (witnessed at `n = 2, p = 0, q = 1, A = 1` by
  `matMinus_two_zero_one_witness`). Both sign flips cancel in the quadratic terms `P_{𝒴_r}^2`
  and `P_{𝒵_k} P_{𝒵_l}`, leaving `\eqref{eq:Hamcoord}` unchanged.
-/

public section

namespace Papers.arxiv_2410_15478

open LieAlgebra.SpecialLinear Matrix Matrix.SpecialLinearGroup Manifold TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ## 1. Explicit matrix column formulas and left-invariant pushforwards -/

section ColumnFormulas

private lemma mul_matrixSingle_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p q i j : Fin n) :
    (A * Matrix.single p q (1 : ℝ)) i j = if j = q then A i p else 0 := by
  rw [Matrix.mul_apply]
  have hsingle : ∀ k : Fin n, A i k * Matrix.single p q (1 : ℝ) k j =
      if k = p then (if j = q then A i p else 0) else 0 := fun k ↦ by
    by_cases hkp : k = p
    · subst hkp
      by_cases hjq : j = q
      · subst hjq; simp [Matrix.single]
      · simp [Matrix.single, Ne.symm hjq, hjq]
    · simp [Matrix.single, Ne.symm hkp, hkp]
  simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Entrywise formula for `matPlus A p q = A * (E_{p,q} + E_{q,p})`. -/
@[simp, grind =]
theorem matPlus_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p q i j : Fin n) :
    matPlus A p q i j = (if j = p then A i q else 0) + (if j = q then A i p else 0) := by
  rw [matPlus_def, mul_add, Matrix.add_apply, mul_matrixSingle_apply, mul_matrixSingle_apply,
    add_comm]

/-- Piecewise column formula for `matPlus A p q` when `p ≠ q`: column `p` is column `q` of `A`,
column `q` is column `p` of `A`, and all other columns vanish. -/
theorem matPlus_apply_of_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {p q : Fin n} (hpq : p ≠ q)
    (i j : Fin n) :
    matPlus A p q i j = if j = p then A i q else if j = q then A i p else 0 := by
  rw [matPlus_apply]
  by_cases hjp : j = p
  · subst hjp; simp [hpq]
  · simp [hjp]

/-- Entrywise formula for `matMinus A p q = A * (E_{p,q} - E_{q,p})`. -/
@[simp, grind =]
theorem matMinus_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p q i j : Fin n) :
    matMinus A p q i j = (if j = q then A i p else 0) - (if j = p then A i q else 0) := by
  rw [matMinus_def, mul_sub, Matrix.sub_apply, mul_matrixSingle_apply, mul_matrixSingle_apply]

/-- Piecewise column formula for `matMinus A p q` when `p ≠ q`: column `q` is column `p` of `A`,
column `p` is minus column `q` of `A`, and all other columns vanish. -/
theorem matMinus_apply_of_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {p q : Fin n} (hpq : p ≠ q)
    (i j : Fin n) :
    matMinus A p q i j = if j = q then A i p else if j = p then -A i q else 0 := by
  rw [matMinus_apply]
  by_cases hjq : j = q
  · subst hjq; simp [hpq.symm]
  · by_cases hjp : j = p
    · subst hjp; simp [hpq]
    · simp [hjq, hjp]

/-- Entrywise formula for `matZCol A l = A * (E_{l,l} - E_{n-2,n-2})`: column `l` is column `l`
of `A`, column `n - 2` is minus column `n - 2` of `A`, and all other columns vanish. -/
@[simp, grind =]
theorem matZCol_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l : Fin (n - 2)) (i j : Fin n) :
    matZCol A l i j =
      if j = ⟨l.1, by have := l.2; omega⟩ then A i ⟨l.1, by have := l.2; omega⟩
      else if j = ⟨n - 2, by have := l.2; omega⟩ then -A i ⟨n - 2, by have := l.2; omega⟩
      else 0 := by
  rw [matZCol_def, mul_sub, Matrix.sub_apply, mul_matrixSingle_apply, mul_matrixSingle_apply]
  have hne : (⟨l.1, by have := l.2; omega⟩ : Fin n) ≠ ⟨n - 2, by have := l.2; omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; have := l.2; omega
  by_cases hjl : j = ⟨l.1, by have := l.2; omega⟩
  · subst hjl; simp [hne]
  · by_cases hjn : j = ⟨n - 2, by have := l.2; omega⟩
    · subst hjn; simp [hne.symm]
    · simp [hjl, hjn]

/-- Matrix product identity `A * vecX r = matPlus A p q`. -/
theorem mul_vecX_eq_matPlus {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin (n * (n - 1) / 2)) :
    A * (vecX r : Matrix (Fin n) (Fin n) ℝ) =
      matPlus A (lexUpperTriEquiv n r).1.1 (lexUpperTriEquiv n r).1.2 := by
  rw [val_vecX, val_eOne, val_eTwo, matPlus_def]

/-- Matrix product identity `A * vecY r = matMinus A p q`. -/
theorem mul_vecY_eq_matMinus {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin (n * (n - 1) / 2)) :
    A * (vecY r : Matrix (Fin n) (Fin n) ℝ) =
      matMinus A (lexUpperTriEquiv n r).1.1 (lexUpperTriEquiv n r).1.2 := by
  rw [val_vecY, val_eOne, val_eTwo, matMinus_def]

/-- Matrix product identity `A * vecZ hn l = -matZCol A l`. -/
theorem mul_vecZ_eq_neg_matZCol {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (l : Fin (n - 2)) :
    A * (vecZ hn l : Matrix (Fin n) (Fin n) ℝ) = -matZCol A l := by
  rw [val_vecZ, matZCol_def, ← mul_neg, neg_sub]

/-- Pushforward of `slVecFieldX n r` along `SL(n, ℝ) ↪ Matrix (Fin n) (Fin n) ℝ` at `A`:
`d_A ι (𝒳_r|_A) = A * X_r = matPlus A p q`. -/
theorem mfderiv_subtypeVal_slVecFieldX (n : ℕ) (r : Fin (n * (n - 1) / 2))
    (A : SpecialLinearGroup (Fin n) ℝ) :
    NormedSpace.fromTangentSpace (A : Matrix (Fin n) (Fin n) ℝ)
        (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
          (fun B : SpecialLinearGroup (Fin n) ℝ ↦ (B : Matrix (Fin n) (Fin n) ℝ)) A
          (slVecFieldX n r A)) =
      matPlus (A : Matrix (Fin n) (Fin n) ℝ)
        (lexUpperTriEquiv n r).1.1 (lexUpperTriEquiv n r).1.2 := by
  rw [slVecFieldX_apply, coe_mfderiv_subtypeVal_mulInvariantVectorField,
    LieEquiv.apply_symm_apply, mul_vecX_eq_matPlus]

/-- Pushforward of `slVecFieldY n r` along `SL(n, ℝ) ↪ Matrix (Fin n) (Fin n) ℝ` at `A`:
`d_A ι (𝒴_r|_A) = A * Y_r = matMinus A p q`. -/
theorem mfderiv_subtypeVal_slVecFieldY (n : ℕ) (r : Fin (n * (n - 1) / 2))
    (A : SpecialLinearGroup (Fin n) ℝ) :
    NormedSpace.fromTangentSpace (A : Matrix (Fin n) (Fin n) ℝ)
        (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
          (fun B : SpecialLinearGroup (Fin n) ℝ ↦ (B : Matrix (Fin n) (Fin n) ℝ)) A
          (slVecFieldY n r A)) =
      matMinus (A : Matrix (Fin n) (Fin n) ℝ)
        (lexUpperTriEquiv n r).1.1 (lexUpperTriEquiv n r).1.2 := by
  rw [slVecFieldY_apply, coe_mfderiv_subtypeVal_mulInvariantVectorField,
    LieEquiv.apply_symm_apply, mul_vecY_eq_matMinus]

/-- Pushforward of `slVecFieldZ n hn l` along `SL(n, ℝ) ↪ Matrix (Fin n) (Fin n) ℝ` at `A`:
`d_A ι (𝒵_l|_A) = A * Z_l = -matZCol A l`. -/
theorem mfderiv_subtypeVal_slVecFieldZ (n : ℕ) (hn : 2 ≤ n) (l : Fin (n - 2))
    (A : SpecialLinearGroup (Fin n) ℝ) :
    NormedSpace.fromTangentSpace (A : Matrix (Fin n) (Fin n) ℝ)
        (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
          (fun B : SpecialLinearGroup (Fin n) ℝ ↦ (B : Matrix (Fin n) (Fin n) ℝ)) A
          (slVecFieldZ n hn l A)) =
      -matZCol (A : Matrix (Fin n) (Fin n) ℝ) l := by
  rw [slVecFieldZ_apply, coe_mfderiv_subtypeVal_mulInvariantVectorField,
    LieEquiv.apply_symm_apply, mul_vecZ_eq_neg_matZCol]

/-- Concrete sign-erratum witness at `n = 3`, `l = 0`, `A = 1`:
`1 * Z_0 = -matZCol 1 0` and `1 * Z_0 ≠ matZCol 1 0`. -/
theorem mul_vecZ_three_zero_ne_matZCol :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) * (vecZ (by decide : 2 ≤ 3) (0 : Fin 1) :
        Matrix (Fin 3) (Fin 3) ℝ) = -matZCol (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Fin 1) ∧
    (1 : Matrix (Fin 3) (Fin 3) ℝ) * (vecZ (by decide : 2 ≤ 3) (0 : Fin 1) :
        Matrix (Fin 3) (Fin 3) ℝ) ≠ matZCol (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Fin 1) := by
  have heq : (1 : Matrix (Fin 3) (Fin 3) ℝ) * (vecZ (by decide : 2 ≤ 3) (0 : Fin 1) :
      Matrix (Fin 3) (Fin 3) ℝ) = -matZCol (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Fin 1) :=
    mul_vecZ_eq_neg_matZCol (by decide : 2 ≤ 3) 1 0
  refine ⟨heq, fun h ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) (heq.symm.trans h)
  have hval : matZCol (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Fin 1) 0 0 = 1 := by
    rw [matZCol_apply]
    split_ifs with h0
    · rw [← h0]; exact Matrix.one_apply_eq (0 : Fin 3)
    · exact absurd (Fin.ext rfl) h0
    · exact absurd (Fin.ext rfl) h0
  rw [Matrix.neg_apply, hval] at h00
  norm_num at h00

/-- Concrete sign-erratum witness for `matMinus` at `n = 2`, `p = 0`, `q = 1`, `A = 1`:
column `0` of `1 * (E_{0,1} - E_{1,0})` is `-e₁` (entry `(1, 0)` equals `-1`) and column `1` is
`+e₀` (entry `(0, 1)` equals `+1`), so `matMinus 1 0 1 ≠ -matMinus 1 0 1`. -/
theorem matMinus_two_zero_one_witness :
    matMinus (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 1 0 = -1 ∧
    matMinus (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 0 1 = 1 ∧
    matMinus (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ≠
      -matMinus (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by
  have h10 : matMinus (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 1 0 = -1 := by
    rw [matMinus_apply]; simp
  have h01 : matMinus (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 0 1 = 1 := by
    rw [matMinus_apply]; simp
  refine ⟨h10, h01, fun h ↦ ?_⟩
  have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
  rw [Matrix.neg_apply, h01] at h'
  norm_num at h'

end ColumnFormulas

/-! ## 2. Inverse Gram matrix, frame equivalence, and smoothness -/

section FrameEquivalence

/-- At every `x : SL(n, ℝ)`, the Gram matrix of `slAmbientMetric n x` on the global frame
`slDistributionFrame n hn I` is the constant block-diagonal matrix `gramMatrixCI n I.card`. -/
theorem slAmbientMetric_slDistributionFrame {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (x : SpecialLinearGroup (Fin n) ℝ)
    (idx₁ idx₂ : Fin (n * (n - 1) / 2) ⊕ Fin (n * (n - 1) / 2) ⊕ Fin I.card) :
    slAmbientMetric n x (slDistributionFrame n hn I idx₁ x)
        (slDistributionFrame n hn I idx₂ x) = gramMatrixCI n I.card idx₁ idx₂ := by
  rw [slDistributionFrame_apply, slDistributionFrame_apply, slAmbientMetric_mulInvariantVectorField,
    LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]
  have hG := congrArg (fun M ↦ M idx₁ idx₂) (toMatrix_traceBilinForm_basisCI hn I)
  simpa [LinearMap.BilinForm.toMatrix_apply, coe_basisCI_apply] using hG

/-- Explicit block-diagonal inverse `diag((1/2) I, -(1/2) I, P_m⁻¹)` of `gramMatrixCI n m`. -/
noncomputable def gramMatrixCIInv (n m : ℕ) :
    Matrix (Fin (n * (n - 1) / 2) ⊕ Fin (n * (n - 1) / 2) ⊕ Fin m)
      (Fin (n * (n - 1) / 2) ⊕ Fin (n * (n - 1) / 2) ⊕ Fin m) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦ match idx₁, idx₂ with
    | .inl r, .inl s => if r = s then (1 / 2 : ℝ) else 0
    | .inr (.inl r), .inr (.inl s) => if r = s then -(1 / 2 : ℝ) else 0
    | .inr (.inr k), .inr (.inr l) => pMatrixInv m k l
    | _, _ => 0

theorem gramMatrixCIInv_def (n m : ℕ) :
    gramMatrixCIInv n m = Matrix.of fun idx₁ idx₂ ↦ match idx₁, idx₂ with
      | .inl r, .inl s => if r = s then (1 / 2 : ℝ) else 0
      | .inr (.inl r), .inr (.inl s) => if r = s then -(1 / 2 : ℝ) else 0
      | .inr (.inr k), .inr (.inr l) => pMatrixInv m k l
      | _, _ => 0 := by rfl

@[simp, grind =]
theorem gramMatrixCIInv_apply_inl_inl (n m : ℕ) (r s : Fin (n * (n - 1) / 2)) :
    gramMatrixCIInv n m (.inl r) (.inl s) = if r = s then (1 / 2 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem gramMatrixCIInv_apply_inr_inl_inr_inl (n m : ℕ) (r s : Fin (n * (n - 1) / 2)) :
    gramMatrixCIInv n m (.inr (.inl r)) (.inr (.inl s)) =
      if r = s then -(1 / 2 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem gramMatrixCIInv_apply_inr_inr_inr_inr (n m : ℕ) (k l : Fin m) :
    gramMatrixCIInv n m (.inr (.inr k)) (.inr (.inr l)) = pMatrixInv m k l := by rfl

@[simp, grind =]
theorem gramMatrixCIInv_apply_inl_inr (n m : ℕ) (r : Fin (n * (n - 1) / 2))
    (y : Fin (n * (n - 1) / 2) ⊕ Fin m) : gramMatrixCIInv n m (.inl r) (.inr y) = 0 := by rfl

@[simp, grind =]
theorem gramMatrixCIInv_apply_inr_inl (n m : ℕ) (x : Fin (n * (n - 1) / 2) ⊕ Fin m)
    (s : Fin (n * (n - 1) / 2)) : gramMatrixCIInv n m (.inr x) (.inl s) = 0 := by
  rcases x with r | k <;> rfl

@[simp, grind =]
theorem gramMatrixCIInv_apply_inr_inl_inr_inr (n m : ℕ) (r : Fin (n * (n - 1) / 2)) (l : Fin m) :
    gramMatrixCIInv n m (.inr (.inl r)) (.inr (.inr l)) = 0 := by rfl

@[simp, grind =]
theorem gramMatrixCIInv_apply_inr_inr_inr_inl (n m : ℕ) (k : Fin m)
    (s : Fin (n * (n - 1) / 2)) :
    gramMatrixCIInv n m (.inr (.inr k)) (.inr (.inl s)) = 0 := by rfl

/-- `gramMatrixCIInv n m` is symmetric. -/
theorem gramMatrixCIInv_isSymm (n m : ℕ) : (gramMatrixCIInv n m).IsSymm := by
  ext idx₁ idx₂
  rcases idx₁ with r | (r | k) <;> rcases idx₂ with s | (s | l) <;> simp [eq_comm]

/-- Right inverse identity `gramMatrixCI n m * gramMatrixCIInv n m = 1`. -/
theorem gramMatrixCI_mul_gramMatrixCIInv (n m : ℕ) :
    gramMatrixCI n m * gramMatrixCIInv n m = 1 := by
  ext idx₁ idx₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases idx₁ with r | (r | k) <;> rcases idx₂ with s | (s | l)
  · simp only [Fintype.sum_sum_type, gramMatrixCI_apply_inl_inl, gramMatrixCIInv_apply_inl_inl,
      gramMatrixCI_apply_inl_inr, zero_mul, Finset.sum_const_zero, add_zero, Sum.inl.injEq]
    rw [Finset.sum_eq_single r (fun t _ htr ↦ by simp [Ne.symm htr])
      (fun hr ↦ absurd (Finset.mem_univ r) hr)]
    by_cases hrs : r = s <;> simp [hrs]
  · simp [Fintype.sum_sum_type]
  · simp [Fintype.sum_sum_type]
  · simp [Fintype.sum_sum_type]
  · simp only [Fintype.sum_sum_type, gramMatrixCI_apply_inr_inl, gramMatrixCI_apply_inr_inl_inr_inl,
      gramMatrixCIInv_apply_inr_inl_inr_inl, gramMatrixCI_apply_inr_inl_inr_inr, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, Sum.inr.injEq, Sum.inl.injEq]
    rw [Finset.sum_eq_single r (fun t _ htr ↦ by simp [Ne.symm htr])
      (fun hr ↦ absurd (Finset.mem_univ r) hr)]
    by_cases hrs : r = s <;> simp [hrs]
  · simp [Fintype.sum_sum_type]
  · simp [Fintype.sum_sum_type]
  · simp [Fintype.sum_sum_type]
  · simp only [Fintype.sum_sum_type, gramMatrixCI_apply_inr_inl, gramMatrixCI_apply_inr_inr_inr_inl,
      gramMatrixCI_apply_inr_inr_inr_inr, gramMatrixCIInv_apply_inr_inr_inr_inr, zero_mul,
      Finset.sum_const_zero, zero_add, Sum.inr.injEq]
    have hmul := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M k l) (pMatrix_mul_pMatrixInv m)
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmul

/-- Left inverse identity `gramMatrixCIInv n m * gramMatrixCI n m = 1`. -/
theorem gramMatrixCIInv_mul_gramMatrixCI (n m : ℕ) :
    gramMatrixCIInv n m * gramMatrixCI n m = 1 := by
  have h := congrArg Matrix.transpose (gramMatrixCI_mul_gramMatrixCIInv n m)
  rwa [Matrix.transpose_mul, (gramMatrixCI_isSymm n m).eq, (gramMatrixCIInv_isSymm n m).eq,
    Matrix.transpose_one] at h

/-- Explicit inverse equality `(gramMatrixCI n m)⁻¹ = gramMatrixCIInv n m`. -/
theorem gramMatrixCI_inv_eq (n m : ℕ) : (gramMatrixCI n m)⁻¹ = gramMatrixCIInv n m :=
  Matrix.inv_eq_right_inv (gramMatrixCI_mul_gramMatrixCIInv n m)

private lemma slDistributionFrame_inl {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (r : Fin (n * (n - 1) / 2)) :
    slDistributionFrame n hn I (.inl r) = slVecFieldX n r := by
  funext x; simp [slDistributionFrame_apply, slVecFieldX_apply]

private lemma slDistributionFrame_inr_inl {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (r : Fin (n * (n - 1) / 2)) :
    slDistributionFrame n hn I (.inr (.inl r)) = slVecFieldY n r := by
  funext x; simp [slDistributionFrame_apply, slVecFieldY_apply]

private lemma slDistributionFrame_inr_inr {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (k : Fin I.card) :
    slDistributionFrame n hn I (.inr (.inr k)) = slVecFieldZ n hn (I.orderEmbOfFin rfl k) := by
  funext x; simp [slDistributionFrame_apply, slVecFieldZ_apply]

private lemma sum_fin_orderEmbOfFin {α : Type*} [LinearOrder α] (I : Finset α) (f : α → ℝ) :
    ∑ k : Fin I.card, f (I.orderEmbOfFin rfl k) = ∑ k ∈ I, f k := by
  rw [← Finset.sum_coe_sort I f]
  exact Equiv.sum_comp (I.orderIsoOfFin rfl).toEquiv (fun x : I ↦ f x.1)

/-- Equivalence between `slMetricHamiltonian` and the general non-orthogonal frame formula
`frameMetricHamiltonian` evaluated on the global frame `slDistributionFrame n hn I` with inverse
Gram matrix `(gramMatrixCI n I.card)⁻¹`. -/
theorem slMetricHamiltonian_eq_frameMetricHamiltonian {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (n - 2)))
    (z : CotangentBundle 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) :
    slMetricHamiltonian n hn I z =
      frameMetricHamiltonian (slDistributionFrame n hn I)
        (fun _ ↦ (gramMatrixCI n I.card)⁻¹) z := by
  rw [frameMetricHamiltonian_apply, gramMatrixCI_inv_eq, slMetricHamiltonian_apply]
  simp only [Fintype.sum_sum_type, gramMatrixCIInv_apply_inl_inl, gramMatrixCIInv_apply_inl_inr,
    gramMatrixCIInv_apply_inr_inl, gramMatrixCIInv_apply_inr_inl_inr_inl,
    gramMatrixCIInv_apply_inr_inl_inr_inr, gramMatrixCIInv_apply_inr_inr_inr_inl,
    gramMatrixCIInv_apply_inr_inr_inr_inr, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    slDistributionFrame_inl, slDistributionFrame_inr_inl, slDistributionFrame_inr_inr]
  have hdiag : ∀ (c : ℝ) (f : Fin (n * (n - 1) / 2) → ℝ),
      ∑ r, ∑ s, (if r = s then c else 0) * f r * f s = c * ∑ r, f r ^ 2 := fun c f ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [Ne.symm hsr])
      (fun hr ↦ absurd (Finset.mem_univ r) hr)]
    simp [sq, mul_assoc]
  have hZ : ∑ k : Fin I.card, ∑ l : Fin I.card,
      pMatrixInv I.card k l * momentumFun (slVecFieldZ n hn (I.orderEmbOfFin rfl k)) z *
        momentumFun (slVecFieldZ n hn (I.orderEmbOfFin rfl l)) z =
      ∑ k ∈ I, ∑ l ∈ I, pInvWeight I.card k l * momentumFun (slVecFieldZ n hn k) z *
        momentumFun (slVecFieldZ n hn l) z := by
    have hinner : ∀ k : Fin I.card,
        ∑ l : Fin I.card,
          pMatrixInv I.card k l * momentumFun (slVecFieldZ n hn (I.orderEmbOfFin rfl k)) z *
            momentumFun (slVecFieldZ n hn (I.orderEmbOfFin rfl l)) z =
        ∑ l ∈ I, pInvWeight I.card (I.orderEmbOfFin rfl k) l *
          momentumFun (slVecFieldZ n hn (I.orderEmbOfFin rfl k)) z *
          momentumFun (slVecFieldZ n hn l) z := fun k ↦ by
      rw [← sum_fin_orderEmbOfFin I (fun l ↦ pInvWeight I.card (I.orderEmbOfFin rfl k) l *
        momentumFun (slVecFieldZ n hn (I.orderEmbOfFin rfl k)) z *
        momentumFun (slVecFieldZ n hn l) z)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [pMatrixInv_apply, pInvWeight_apply, (I.orderEmbOfFin rfl).injective.eq_iff]
    rw [Finset.sum_congr rfl fun k _ ↦ hinner k]
    exact sum_fin_orderEmbOfFin I (fun k ↦ ∑ l ∈ I, pInvWeight I.card k l *
      momentumFun (slVecFieldZ n hn k) z * momentumFun (slVecFieldZ n hn l) z)
  rw [hdiag (1 / 2) (fun r ↦ momentumFun (slVecFieldX n r) z),
    hdiag (-(1 / 2)) (fun r ↦ momentumFun (slVecFieldY n r) z), hZ, Finset.sum_sub_distrib]
  ring

private lemma contMDiff_momentumFun_slMulInvariant (n : ℕ)
    (v : GroupLieAlgebra 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) :
    ContMDiff (𝓘(ℝ, Model (Fin n) ℝ).prod 𝓘(ℝ, Model (Fin n) ℝ →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (momentumFun (mulInvariantVectorField v)) :=
  contMDiff_momentumFun (k := ∞) (contMDiff_mulInvariantVectorField_infty v)

/-- The intrinsic metric quadratic Hamiltonian `slMetricHamiltonian n hn I` is `C^∞` on
`T^* SL(n, ℝ)`. -/
theorem contMDiff_slMetricHamiltonian {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    ContMDiff (𝓘(ℝ, Model (Fin n) ℝ).prod 𝓘(ℝ, Model (Fin n) ℝ →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (slMetricHamiltonian n hn I) := by
  rw [slMetricHamiltonian_def]
  have hX : ∀ r, ContMDiff (𝓘(ℝ, Model (Fin n) ℝ).prod 𝓘(ℝ, Model (Fin n) ℝ →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (momentumFun (slVecFieldX n r)) := fun r ↦ by
    rw [slVecFieldX_def]; exact contMDiff_momentumFun_slMulInvariant n _
  have hY : ∀ r, ContMDiff (𝓘(ℝ, Model (Fin n) ℝ).prod 𝓘(ℝ, Model (Fin n) ℝ →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (momentumFun (slVecFieldY n r)) := fun r ↦ by
    rw [slVecFieldY_def]; exact contMDiff_momentumFun_slMulInvariant n _
  have hZ : ∀ k, ContMDiff (𝓘(ℝ, Model (Fin n) ℝ).prod 𝓘(ℝ, Model (Fin n) ℝ →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (momentumFun (slVecFieldZ n hn k)) := fun k ↦ by
    rw [slVecFieldZ_def]; exact contMDiff_momentumFun_slMulInvariant n _
  exact (contMDiff_const.mul (ContMDiff.sum fun r _ ↦ ((hX r).pow 2).sub ((hY r).pow 2))).add
    (contMDiff_const.mul
      (ContMDiff.sum fun k _ ↦ ContMDiff.sum fun l _ ↦ (contMDiff_const.mul (hZ k)).mul (hZ l)))

/-- The intrinsic `Z`-sector quadratic Hamiltonian `slMetricHamiltonianZ n hn I` is `C^∞` on
`T^* SL(n, ℝ)`. -/
theorem contMDiff_slMetricHamiltonianZ {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    ContMDiff (𝓘(ℝ, Model (Fin n) ℝ).prod 𝓘(ℝ, Model (Fin n) ℝ →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (slMetricHamiltonianZ n hn I) := by
  rw [slMetricHamiltonianZ_def]
  exact (contMDiff_slMetricHamiltonian hn I).sub (contMDiff_slMetricHamiltonian hn ∅)

end FrameEquivalence

/-! ## 3. Coordinate momenta and coordinate metric Hamiltonian -/

section CoordinateHamiltonian

private lemma momentumFun_slCotangentRestrict_eq (n : ℕ)
    (V : (x : SpecialLinearGroup (Fin n) ℝ) → TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) x)
    (A : SpecialLinearGroup (Fin n) ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ) :
    momentumFun V (slCotangentRestrict n A Λ) =
      matrixDualCLM n Λ
        (NormedSpace.fromTangentSpace (A : Matrix (Fin n) (Fin n) ℝ)
          (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
            (fun B : SpecialLinearGroup (Fin n) ℝ ↦ (B : Matrix (Fin n) (Fin n) ℝ)) A (V A))) := by
  rw [momentumFun_apply, slCotangentRestrict_def, NormedSpace.fromTangentSpace_apply]
  rfl

/-- Coordinate momentum formula for `𝒳_r = 𝒳_{p,q}`:
`P_{𝒳_r}(A; Λ) = ∑ i, (A_{i,q} Λ_{i,p} + A_{i,p} Λ_{i,q})`. -/
theorem momentumFun_slVecFieldX_slCotangentRestrict (n : ℕ) (r : Fin (n * (n - 1) / 2))
    (A : SpecialLinearGroup (Fin n) ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ) :
    momentumFun (slVecFieldX n r) (slCotangentRestrict n A Λ) =
      ∑ i : Fin n,
        (A.1 i (lexUpperTriEquiv n r).1.2 * Λ i (lexUpperTriEquiv n r).1.1 +
          A.1 i (lexUpperTriEquiv n r).1.1 * Λ i (lexUpperTriEquiv n r).1.2) := by
  rw [momentumFun_slCotangentRestrict_eq, mfderiv_subtypeVal_slVecFieldX, matrixDualCLM_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set p := (lexUpperTriEquiv n r).1.1
  set q := (lexUpperTriEquiv n r).1.2
  have hsum : ∑ j : Fin n, Λ i j * matPlus (A : Matrix (Fin n) (Fin n) ℝ) p q i j =
      ∑ j : Fin n,
        ((if j = p then Λ i j * A.1 i q else 0) + (if j = q then Λ i j * A.1 i p else 0)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [matPlus_apply, mul_add]; simp [mul_ite]
  rw [hsum, Finset.sum_add_distrib]
  simp [mul_comm]

/-- Coordinate momentum formula for `𝒴_r = 𝒴_{p,q}`:
`P_{𝒴_r}(A; Λ) = ∑ i, (A_{i,p} Λ_{i,q} - A_{i,q} Λ_{i,p})`. -/
theorem momentumFun_slVecFieldY_slCotangentRestrict (n : ℕ) (r : Fin (n * (n - 1) / 2))
    (A : SpecialLinearGroup (Fin n) ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ) :
    momentumFun (slVecFieldY n r) (slCotangentRestrict n A Λ) =
      ∑ i : Fin n,
        (A.1 i (lexUpperTriEquiv n r).1.1 * Λ i (lexUpperTriEquiv n r).1.2 -
          A.1 i (lexUpperTriEquiv n r).1.2 * Λ i (lexUpperTriEquiv n r).1.1) := by
  rw [momentumFun_slCotangentRestrict_eq, mfderiv_subtypeVal_slVecFieldY, matrixDualCLM_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set p := (lexUpperTriEquiv n r).1.1
  set q := (lexUpperTriEquiv n r).1.2
  have hsum : ∑ j : Fin n, Λ i j * matMinus (A : Matrix (Fin n) (Fin n) ℝ) p q i j =
      ∑ j : Fin n,
        ((if j = q then Λ i j * A.1 i p else 0) - (if j = p then Λ i j * A.1 i q else 0)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [matMinus_apply, mul_sub]; simp [mul_ite]
  rw [hsum, Finset.sum_sub_distrib]
  simp [mul_comm]

/-- Coordinate momentum formula for `𝒵_l`:
`P_{𝒵_l}(A; Λ) = -∑ i, (A_{i,l} Λ_{i,l} - A_{i,n-2} Λ_{i,n-2})`. -/
theorem momentumFun_slVecFieldZ_slCotangentRestrict (n : ℕ) (hn : 2 ≤ n) (l : Fin (n - 2))
    (A : SpecialLinearGroup (Fin n) ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ) :
    momentumFun (slVecFieldZ n hn l) (slCotangentRestrict n A Λ) =
      -∑ i : Fin n,
        (A.1 i ⟨l.1, by have := l.2; omega⟩ * Λ i ⟨l.1, by have := l.2; omega⟩ -
          A.1 i ⟨n - 2, by have := l.2; omega⟩ * Λ i ⟨n - 2, by have := l.2; omega⟩) := by
  rw [momentumFun_slCotangentRestrict_eq, mfderiv_subtypeVal_slVecFieldZ, matrixDualCLM_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set lIdx : Fin n := ⟨l.1, by have := l.2; omega⟩
  set nIdx : Fin n := ⟨n - 2, by have := l.2; omega⟩
  have hne : lIdx ≠ nIdx := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [lIdx, nIdx] at hv; have := l.2; omega
  have hneg : ∑ j : Fin n, Λ i j * (-matZCol (A : Matrix (Fin n) (Fin n) ℝ) l) i j =
      -∑ j : Fin n,
        ((if j = lIdx then Λ i j * A.1 i lIdx else 0) -
          (if j = nIdx then Λ i j * A.1 i nIdx else 0)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.neg_apply, matZCol_apply, mul_neg]
    congr 1
    by_cases hjl : j = lIdx
    · subst hjl; simp [lIdx, nIdx, hne]
    · by_cases hjn : j = nIdx
      · subst hjn; simp [lIdx, nIdx, hne.symm]
      · simp [lIdx, nIdx, hjl, hjn]
  rw [hneg, Finset.sum_sub_distrib]
  simp [mul_comm]

private lemma sum_upperTri_eq_half_sum_ne {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hsym : ∀ p q : Fin n, f p q = f q p) :
    ∑ r : Fin (n * (n - 1) / 2), f (lexUpperTriEquiv n r).1.1 (lexUpperTriEquiv n r).1.2 =
      (1 / 2 : ℝ) * ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, f p q := by
  have h1 := Equiv.sum_comp (lexUpperTriEquiv n)
    (fun pq : {pq : Fin n × Fin n // pq.1 < pq.2} ↦ f pq.1.1 pq.1.2)
  rw [h1]
  have hsub : ∑ pq : {pq : Fin n × Fin n // pq.1 < pq.2}, f pq.1.1 pq.1.2 =
      ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ p < q), f p q := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun pq : Fin n × Fin n ↦ pq.1 < pq.2))
      (fun _ ↦ by simp) (fun pq : Fin n × Fin n ↦ f pq.1 pq.2),
      Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_filter _ _).symm
  have hrev : ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ p < q), f p q =
      ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ q < p), f p q := by
    simp only [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hqp : q < p <;> simp [hqp, hsym q p]
  have hsplit : ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, f p q =
      (∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ p < q), f p q) +
      (∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ q < p), f p q) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_union]
    · congr 1; ext q
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      exact ⟨fun h ↦ (lt_or_gt_of_ne h).symm, fun h ↦ h.elim (fun h1 ↦ h1.ne') (fun h2 ↦ h2.ne)⟩
    · rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
  rw [hsub]; linarith

/-- Explicit Euclidean coordinate description of the metric quadratic Hamiltonian on
`T^* SL(n, ℝ)`: pulling back an ambient covector matrix `Λ` at `A : SL(n, ℝ)` via
`slCotangentRestrict` yields `slMetricHamiltonian n hn I (slCotangentRestrict n A Λ) =
coordHamiltonian n I A.1 Λ`. -/
theorem slMetricHamiltonian_slCotangentRestrict (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (A : SpecialLinearGroup (Fin n) ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ) :
    slMetricHamiltonian n hn I (slCotangentRestrict n A Λ) = coordHamiltonian n I A.1 Λ := by
  rw [slMetricHamiltonian_apply, coordHamiltonian_apply]
  congr 1
  · have hXY_term : ∀ r : Fin (n * (n - 1) / 2),
        (1 / 4 : ℝ) *
          (momentumFun (slVecFieldX n r) (slCotangentRestrict n A Λ) ^ 2 -
            momentumFun (slVecFieldY n r) (slCotangentRestrict n A Λ) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          A.1 i (lexUpperTriEquiv n r).1.1 * A.1 j (lexUpperTriEquiv n r).1.2 *
            Λ j (lexUpperTriEquiv n r).1.1 * Λ i (lexUpperTriEquiv n r).1.2 := fun r ↦ by
      rw [momentumFun_slVecFieldX_slCotangentRestrict, momentumFun_slVecFieldY_slCotangentRestrict]
      set p := (lexUpperTriEquiv n r).1.1
      set q := (lexUpperTriEquiv n r).1.2
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hsq : (1 / 4 : ℝ) *
          (((∑ i : Fin n, A.1 i q * Λ i p) + (∑ i : Fin n, A.1 i p * Λ i q)) ^ 2 -
            ((∑ i : Fin n, A.1 i p * Λ i q) - (∑ i : Fin n, A.1 i q * Λ i p)) ^ 2) =
          (∑ i : Fin n, A.1 i p * Λ i q) * (∑ j : Fin n, A.1 j q * Λ j p) := by ring
      rw [hsq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun r _ ↦ hXY_term r]
    refine sum_upperTri_eq_half_sum_ne
      (fun p q ↦ ∑ i : Fin n, ∑ j : Fin n, A.1 i p * A.1 j q * Λ j p * Λ i q) fun p q ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [momentumFun_slVecFieldZ_slCotangentRestrict, momentumFun_slVecFieldZ_slCotangentRestrict]
    set sK : ℝ := ∑ i : Fin n,
      (A.1 i ⟨k.1, by have := k.2; omega⟩ * Λ i ⟨k.1, by have := k.2; omega⟩ -
        A.1 i ⟨n - 2, by have := k.2; omega⟩ * Λ i ⟨n - 2, by have := k.2; omega⟩)
    set sL : ℝ := ∑ j : Fin n,
      (A.1 j ⟨l.1, by have := l.2; omega⟩ * Λ j ⟨l.1, by have := l.2; omega⟩ -
        A.1 j ⟨n - 2, by have := l.2; omega⟩ * Λ j ⟨n - 2, by have := l.2; omega⟩)
    have hsign : pInvWeight I.card k l * (-sK) * (-sL) = pInvWeight I.card k l * (sK * sL) := by
      ring
    rw [hsign]; dsimp only [sK, sL]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Coordinate formula for the `Z`-sector Hamiltonian:
`slMetricHamiltonianZ n hn I (slCotangentRestrict n A Λ) = coordHamiltonianZ n I A.1 Λ`. -/
theorem slMetricHamiltonianZ_slCotangentRestrict (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (A : SpecialLinearGroup (Fin n) ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ) :
    slMetricHamiltonianZ n hn I (slCotangentRestrict n A Λ) = coordHamiltonianZ n I A.1 Λ := by
  rw [slMetricHamiltonianZ_apply, coordHamiltonianZ_apply,
    slMetricHamiltonian_slCotangentRestrict, slMetricHamiltonian_slCotangentRestrict]

end CoordinateHamiltonian

end Papers.arxiv_2410_15478

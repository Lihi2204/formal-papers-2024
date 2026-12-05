module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex W. Neal Riasanovsky, Sarah El Kazdadi,
   "Efficient $1$-bit tensor approximations", arXiv:2410.01799,
   https://arxiv.org/abs/2410.01799. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01799.TensorGeneralization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-1 Neural Network Signed Cut Transformation and Witnesses (Section 6.3)

This module formalizes the Section 6.3 universal approximation schema transformation of
Alex W. Neal Riasanovsky and Sarah El Kazdadi,
*Efficient $1$-bit tensor approximations* (`arXiv:2410.01799`), together with explicit
finite-width exact signed cut factorizations and concrete non-degenerate intended-domain
witnesses for the main definitions and theorems of the paper.

## Main definitions and results

- `signBasisBitset`, `signBasisCoeff`, `sum_signBasisCoeff_smul_signBasisBitset`: explicit
  `{-1, 1}`-valued basis of `ℝ^m` of size `m` for every `m ∈ ℕ`.
- `exists_exact_signedCutDecomp_matrix`: every matrix `A ∈ ℝ^{m × n}` admits an exact signed
  cut decomposition of width `w = m * n`.
- `depthOneNN`, `IsSignMatrix`, `signedCutNN`, `depthOneNN_eq_signedCutNN`: Section 6.3 exact
  transformation of any depth-1 network `A₂ σ(b₁ + A₁ x)` into
  `L₂ C₂ σ(b₁' + L₁ C₁ R₁ x)` with `{-1, 1}`-valued matrices `L₁, R₁, L₂` and diagonal
  matrices `C₁, C₂` (for arbitrary activation `σ : ℝ → ℝ`), with exact parameter counts
  `n k + k ℓ + ℓ m` signs and `k + 2 ℓ` reals (`signedCutNN_signVarCount`,
  `signedCutNN_realVarCount`).
- `witness_matrix_cutNorms_and_decomp`, `witness_tensor_order3_nondegenerate`,
  `witness_depthOneNN_relu_exact`: concrete non-degenerate intended-domain witnesses.
-/

public section

namespace Papers.arxiv_2410_01799

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Explicit `{-1, 1}`-Basis of `ℝ^m` and Exact Matrix Signed Cut Factorization -/

/-- Explicit `m`-element family of sign bitsets in `σ(m)`: index `0` is all `+1`, and each
index `r ≠ 0` has `-1` at coordinate `r` and `+1` elsewhere. -/
def signBasisBitset (m : ℕ) (r : Fin m) : SignBitset m :=
  fun i ↦ decide (r.1 ≠ 0 ∧ i = r)

/-- Exact expansion coefficients of `v : Fin m → ℝ` in the `{-1, 1}`-basis `signBasisBitset m`. -/
noncomputable def signBasisCoeff {m : ℕ} (v : Fin m → ℝ) (r : Fin m) : ℝ :=
  let z : Fin m := ⟨0, Nat.zero_lt_of_lt r.2⟩
  if r.1 = 0 then
    v z * (1 - ((m - 1 : ℕ) : ℝ) / 2) +
      (1 / 2) * ∑ j ∈ Finset.univ.erase z, v j
  else
    (v z - v r) / 2

/-- Every vector `v : Fin m → ℝ` equals its exact linear combination in `signBasisBitset m`. -/
theorem sum_signBasisCoeff_smul_signBasisBitset {m : ℕ} (v : Fin m → ℝ) :
    (∑ r : Fin m, signBasisCoeff v r • signVecToReal (signBasisBitset m r)) = v := by
  ext i
  let z : Fin m := ⟨0, Nat.zero_lt_of_lt i.2⟩
  have hsum_coeff : ∑ r : Fin m, signBasisCoeff v r = v z := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    have hz_val : signBasisCoeff v z =
        v z * (1 - ((m - 1 : ℕ) : ℝ) / 2) +
          (1 / 2) * ∑ j ∈ Finset.univ.erase z, v j := by
      simp [signBasisCoeff, z]
    have herase : ∀ r ∈ Finset.univ.erase z,
        signBasisCoeff v r = (v z - v r) / 2 := by
      intro r hr
      have hrne : r.1 ≠ 0 := by
        intro h0
        apply Finset.ne_of_mem_erase hr
        exact Fin.ext h0
      simp [signBasisCoeff, hrne, z]
    rw [hz_val, Finset.sum_congr rfl herase]
    have hsplit :
        (∑ r ∈ Finset.univ.erase z, (v z - v r) / 2) =
          (((Finset.univ.erase z).card : ℕ) : ℝ) * (v z / 2) -
            (1 / 2) * ∑ r ∈ Finset.univ.erase z, v r := by
      have hterm : ∀ r ∈ Finset.univ.erase z,
          (v z - v r) / 2 = v z / 2 - (1 / 2) * v r := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    have hcard : (Finset.univ.erase z).card = m - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ z)]
    rw [hsplit, hcard]
    ring
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, signVecToReal_apply]
  by_cases hi : i.1 = 0
  · have hiz : i = z := Fin.ext hi
    rw [hiz]
    have hall : ∀ r : Fin m, signBitToReal (signBasisBitset m r z) = 1 := by
      intro r
      have hfalse : decide (r.1 ≠ 0 ∧ z = r) = false := by
        rw [decide_eq_false_iff_not]
        rintro ⟨hr0, hzr⟩
        exact hr0 (congrArg Fin.val hzr.symm)
      simp [signBasisBitset, hfalse]
    simp_rw [hall, mul_one]
    exact hsum_coeff
  · have hne_iz : i ≠ z := fun h ↦ hi (congrArg Fin.val h)
    have hterm : ∀ r : Fin m,
        signBasisCoeff v r * signBitToReal (signBasisBitset m r i) =
          signBasisCoeff v r - if r = i then 2 * signBasisCoeff v i else 0 := by
      intro r
      by_cases hri : r = i
      · subst hri
        have hbit : signBasisBitset m r r = true := by
          simp [signBasisBitset, hi]
        rw [hbit, signBitToReal_true]
        simp only [↓reduceIte]
        ring
      · have hbit : signBasisBitset m r i = false := by
          simp [signBasisBitset, Ne.symm hri]
        rw [hbit, signBitToReal_false]
        simp [hri]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, hsum_coeff]
    have hci : signBasisCoeff v i = (v z - v i) / 2 := by
      simp [signBasisCoeff, hi, z]
    rw [hci]
    ring

/-- Every real `m × n` matrix admits an exact width-`(m * n)` signed cut decomposition
`A = S C Tᵀ` with zero residual. -/
theorem exists_exact_signedCutDecomp_matrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ D : SignedCutDecomp m n (m * n),
      D.approxMatrix = A ∧ D.residual A = 0 ∧
        D.leftMatrix * D.diagMatrix * D.rightMatrixᵀ = A := by
  let coeff2 : Fin m → Fin n → ℝ :=
    fun p q ↦ signBasisCoeff (fun j ↦ signBasisCoeff (fun i ↦ A i j) p) q
  let D : SignedCutDecomp m n (m * n) :=
    { coeffs := fun idx ↦ coeff2 (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      leftSigns := fun idx ↦ signBasisBitset m (finProdFinEquiv.symm idx).1
      rightSigns := fun idx ↦ signBasisBitset n (finProdFinEquiv.symm idx).2 }
  have happrox : D.approxMatrix = A := by
    ext i j
    rw [SignedCutDecomp.approxMatrix_eq_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hreindex :
        (∑ idx : Fin (m * n),
          D.coeffs idx *
            (signVecToReal (D.leftSigns idx) i * signVecToReal (D.rightSigns idx) j)) =
        ∑ p : Fin m, ∑ q : Fin n,
          coeff2 p q *
            (signVecToReal (signBasisBitset m p) i * signVecToReal (signBasisBitset n q) j) := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv finProdFinEquiv
        (fun pq : Fin m × Fin n ↦
          coeff2 pq.1 pq.2 *
            (signVecToReal (signBasisBitset m pq.1) i * signVecToReal (signBasisBitset n pq.2) j))
        (fun idx : Fin (m * n) ↦
          D.coeffs idx *
            (signVecToReal (D.leftSigns idx) i * signVecToReal (D.rightSigns idx) j))
        (fun pq ↦ by simp [D])).symm
    rw [hreindex]
    have hinner : ∀ p : Fin m,
        (∑ q : Fin n, coeff2 p q *
          (signVecToReal (signBasisBitset m p) i * signVecToReal (signBasisBitset n q) j)) =
        signBasisCoeff (fun i' ↦ A i' j) p * signVecToReal (signBasisBitset m p) i := by
      intro p
      have hq := congrFun (sum_signBasisCoeff_smul_signBasisBitset
        (fun j' ↦ signBasisCoeff (fun i' ↦ A i' j') p)) j
      rw [Finset.sum_apply] at hq
      simp only [Pi.smul_apply, smul_eq_mul] at hq
      calc
        (∑ q : Fin n, coeff2 p q *
            (signVecToReal (signBasisBitset m p) i * signVecToReal (signBasisBitset n q) j))
          = (∑ q : Fin n, coeff2 p q * signVecToReal (signBasisBitset n q) j) *
              signVecToReal (signBasisBitset m p) i := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            ring
        _ = signBasisCoeff (fun i' ↦ A i' j) p * signVecToReal (signBasisBitset m p) i := by
            rw [hq]
    simp_rw [hinner]
    have hp := congrFun (sum_signBasisCoeff_smul_signBasisBitset (fun i' ↦ A i' j)) i
    rw [Finset.sum_apply] at hp
    simpa [Pi.smul_apply, smul_eq_mul] using hp
  refine ⟨D, happrox, ?_, ?_⟩
  · rw [SignedCutDecomp.residual_eq_sub, happrox, sub_self]
  · rw [D.matrixForm_eq_approxMatrix, happrox]

/-! ### Section 6.3: Depth-1 Universal Approximation Schema Transformation -/

/-- Predicate that every entry of a matrix lies in `{-1, 1}` (Section 6.3). -/
def IsSignMatrix {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  ∀ (i : Fin p) (j : Fin q), M i j = -1 ∨ M i j = 1

/-- Standard depth-1 feed-forward neural network `f_NN(x) = A₂ · σ(b₁ + A₁ · x)` with
activation `σ : ℝ → ℝ` applied entrywise (Section 6.3). -/
def depthOneNN {m h n : ℕ} (σ : ℝ → ℝ)
    (A₂ : Matrix (Fin m) (Fin h) ℝ) (b₁ : Fin h → ℝ) (A₁ : Matrix (Fin h) (Fin n) ℝ)
    (x : Fin n → ℝ) : Fin m → ℝ :=
  A₂ *ᵥ fun j ↦ σ (b₁ j + (A₁ *ᵥ x) j)

/-- Signed-cut depth-1 neural network architecture
`g_NN(x) = L₂ C₂ · σ(b₁' + L₁ C₁ R₁ · x)` where `C₁ = diag(c₁)`, `C₂ = diag(c₂)`, and
`L₁, R₁, L₂` are `{-1, 1}`-valued (Section 6.3, Figure 15). -/
def signedCutNN {m ℓ k n : ℕ} (σ : ℝ → ℝ)
    (L₂ : Matrix (Fin m) (Fin ℓ) ℝ) (c₂ : Fin ℓ → ℝ) (b₁' : Fin ℓ → ℝ)
    (L₁ : Matrix (Fin ℓ) (Fin k) ℝ) (c₁ : Fin k → ℝ) (R₁ : Matrix (Fin k) (Fin n) ℝ)
    (x : Fin n → ℝ) : Fin m → ℝ :=
  (L₂ * Matrix.diagonal c₂) *ᵥ fun j ↦
    σ (b₁' j + ((L₁ * Matrix.diagonal c₁ * R₁) *ᵥ x) j)

/-- Section 6.3 exact transformation theorem: any depth-1 feed-forward neural network
`f_NN(x) = A₂ · σ(b₁ + A₁ · x)` can be represented identically for all `x ∈ ℝ^n` and any
activation `σ : ℝ → ℝ` in the signed-cut architecture
`g_NN(x) = L₂ C₂ · σ(b₁' + L₁ C₁ R₁ · x)` with `{-1, 1}`-valued `L₁, R₁, L₂`, diagonal
`C₁, C₂`, and explicit layer widths `k = h n`, `ℓ = h m`. -/
theorem depthOneNN_eq_signedCutNN {m h n : ℕ} (σ : ℝ → ℝ)
    (A₂ : Matrix (Fin m) (Fin h) ℝ) (b₁ : Fin h → ℝ) (A₁ : Matrix (Fin h) (Fin n) ℝ) :
    ∃ (L₂ : Matrix (Fin m) (Fin (h * m)) ℝ)
      (c₂ : Fin (h * m) → ℝ) (b₁' : Fin (h * m) → ℝ)
      (L₁ : Matrix (Fin (h * m)) (Fin (h * n)) ℝ)
      (c₁ : Fin (h * n) → ℝ) (R₁ : Matrix (Fin (h * n)) (Fin n) ℝ),
      IsSignMatrix L₂ ∧ IsSignMatrix L₁ ∧ IsSignMatrix R₁ ∧
      ∀ x : Fin n → ℝ,
        signedCutNN σ L₂ c₂ b₁' L₁ c₁ R₁ x = depthOneNN σ A₂ b₁ A₁ x := by
  obtain ⟨D₁, hD₁approx, _, _⟩ := exists_exact_signedCutDecomp_matrix A₁
  let L₂ : Matrix (Fin m) (Fin (h * m)) ℝ :=
    Matrix.of fun p idx ↦ signVecToReal (signBasisBitset m (finProdFinEquiv.symm idx).2) p
  let c₂ : Fin (h * m) → ℝ :=
    fun idx ↦ signBasisCoeff (fun p ↦ A₂ p (finProdFinEquiv.symm idx).1)
      (finProdFinEquiv.symm idx).2
  let b₁' : Fin (h * m) → ℝ := fun idx ↦ b₁ (finProdFinEquiv.symm idx).1
  let L₁ : Matrix (Fin (h * m)) (Fin (h * n)) ℝ :=
    Matrix.of fun idx q ↦ signVecToReal (D₁.leftSigns q) (finProdFinEquiv.symm idx).1
  let c₁ : Fin (h * n) → ℝ := D₁.coeffs
  let R₁ : Matrix (Fin (h * n)) (Fin n) ℝ :=
    Matrix.of fun q r ↦ signVecToReal (D₁.rightSigns q) r
  refine ⟨L₂, c₂, b₁', L₁, c₁, R₁, ?_, ?_, ?_, fun x ↦ ?_⟩
  · intro p idx
    simp only [L₂, Matrix.of_apply, signVecToReal_apply]
    exact signBitToReal_eq_neg_one_or_one _
  · intro idx q
    simp only [L₁, Matrix.of_apply, signVecToReal_apply]
    exact signBitToReal_eq_neg_one_or_one _
  · intro q r
    simp only [R₁, Matrix.of_apply, signVecToReal_apply]
    exact signBitToReal_eq_neg_one_or_one _
  · have hrow : ∀ idx : Fin (h * m),
        ((L₁ * Matrix.diagonal c₁ * R₁) *ᵥ x) idx =
          (A₁ *ᵥ x) (finProdFinEquiv.symm idx).1 := by
      intro idx
      let j := (finProdFinEquiv.symm idx).1
      have hmat : ∀ r : Fin n, (L₁ * Matrix.diagonal c₁ * R₁) idx r = A₁ j r := by
        intro r
        rw [← hD₁approx, SignedCutDecomp.approxMatrix_eq_sum]
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, L₁, c₁, R₁, Matrix.of_apply, j]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        ring
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hmat r]
    have hL2mul : ∀ (p : Fin m) (idx : Fin (h * m)),
        (L₂ * Matrix.diagonal c₂) p idx = L₂ p idx * c₂ idx := by
      intro p idx
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ext p
    change ((L₂ * Matrix.diagonal c₂) *ᵥ fun idx ↦
        σ (b₁' idx + ((L₁ * Matrix.diagonal c₁ * R₁) *ᵥ x) idx)) p =
      (A₂ *ᵥ fun j ↦ σ (b₁ j + (A₁ *ᵥ x) j)) p
    simp_rw [hrow]
    change ∑ idx : Fin (h * m), (L₂ * Matrix.diagonal c₂) p idx *
        σ (b₁' idx + (A₁ *ᵥ x) (finProdFinEquiv.symm idx).1) =
      ∑ j : Fin h, A₂ p j * σ (b₁ j + (A₁ *ᵥ x) j)
    simp_rw [hL2mul]
    have hreindex :
        (∑ idx : Fin (h * m),
          L₂ p idx * c₂ idx * σ (b₁' idx + (A₁ *ᵥ x) (finProdFinEquiv.symm idx).1)) =
        ∑ j : Fin h, ∑ r : Fin m,
          signVecToReal (signBasisBitset m r) p * signBasisCoeff (fun p' ↦ A₂ p' j) r *
            σ (b₁ j + (A₁ *ᵥ x) j) := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv finProdFinEquiv
        (fun jr : Fin h × Fin m ↦
          signVecToReal (signBasisBitset m jr.2) p * signBasisCoeff (fun p' ↦ A₂ p' jr.1) jr.2 *
            σ (b₁ jr.1 + (A₁ *ᵥ x) jr.1))
        (fun idx : Fin (h * m) ↦
          L₂ p idx * c₂ idx * σ (b₁' idx + (A₁ *ᵥ x) (finProdFinEquiv.symm idx).1))
        (fun jr ↦ by simp only [L₂, c₂, b₁', Matrix.of_apply, Equiv.symm_apply_apply])).symm
    rw [hreindex]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcol := congrFun (sum_signBasisCoeff_smul_signBasisBitset (fun p' ↦ A₂ p' j)) p
    rw [Finset.sum_apply] at hcol
    simp only [Pi.smul_apply, smul_eq_mul] at hcol
    calc
      (∑ r : Fin m,
          signVecToReal (signBasisBitset m r) p * signBasisCoeff (fun p' ↦ A₂ p' j) r *
            σ (b₁ j + (A₁ *ᵥ x) j))
        = (∑ r : Fin m,
            signBasisCoeff (fun p' ↦ A₂ p' j) r * signVecToReal (signBasisBitset m r) p) *
            σ (b₁ j + (A₁ *ᵥ x) j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
      _ = A₂ p j * σ (b₁ j + (A₁ *ᵥ x) j) := by rw [hcol]

/-- Section 6.3 parameter count: the three sign matrices `R₁ ∈ {-1, 1}^{k × n}`,
`L₁ ∈ {-1, 1}^{ℓ × k}`, and `L₂ ∈ {-1, 1}^{m × ℓ}` comprise `n k + k ℓ + ℓ m` sign
variables. -/
theorem signedCutNN_signVarCount (m k ℓ n : ℕ) :
    Fintype.card (Fin k × Fin n) + Fintype.card (Fin ℓ × Fin k) + Fintype.card (Fin m × Fin ℓ) =
      n * k + k * ℓ + ℓ * m := by
  simp [Fintype.card_prod]
  ring

/-- Section 6.3 parameter count: the bias `b₁' ∈ ℝ^ℓ` and diagonal entries `c₁ ∈ ℝ^k`,
`c₂ ∈ ℝ^ℓ` comprise `k + 2 ℓ` real variables. -/
theorem signedCutNN_realVarCount (k ℓ : ℕ) :
    Fintype.card (Fin k) + Fintype.card (Fin ℓ) + Fintype.card (Fin ℓ) = k + 2 * ℓ := by
  simp
  ring

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Non-degenerate `2 × 2` matrix witness inhabiting `unsignedCutNorm`, `signedCutNorm` (with
strict separation `‖A‖_□ = 4 < 8 = ‖A‖_■`), Algorithm 5 strict error reduction, and exact
width-4 signed cut factorization. -/
theorem witness_matrix_cutNorms_and_decomp :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 3 else -1
    0 < unsignedCutNorm A ∧
      unsignedCutNorm A < signedCutNorm A ∧
      signedCutNorm A = 8 ∧
      ‖greedyResidualStep A ![false, true] ![false, true]‖ ^ 2 < ‖A‖ ^ 2 ∧
      ∃ D : SignedCutDecomp 2 2 4, D.residual A = 0 := by
  intro A
  have hA_sq : ‖A‖ ^ 2 = 20 := by
    rw [frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_eq_sum]
    simp [A, Fin.sum_univ_two]
    norm_num
  have hcut_val :
      signVecToReal (![false, true] : SignBitset 2) ⬝ᵥ
        (A *ᵥ signVecToReal (![false, true] : SignBitset 2)) = 8 := by
    simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  have hscn_ge : 8 ≤ signedCutNorm A := by
    rw [← hcut_val]
    exact dotProduct_mulVec_le_signedCutNorm A ![false, true] ![false, true]
  have hscn_le : signedCutNorm A ≤ 8 := by
    refine signedCutNorm_le_of_forall A fun s t ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, A, signVecToReal_apply]
    cases hs0 : s 0 <;> cases hs1 : s 1 <;> cases ht0 : t 0 <;> cases ht1 : t 1 <;>
      norm_num [signBitToReal_false, signBitToReal_true]
  have hscn : signedCutNorm A = 8 := le_antisymm hscn_le hscn_ge
  have hucn_pos : 0 < unsignedCutNorm A := by
    have h00 := abs_sum_le_unsignedCutNorm A {0} {0}
    have hval : |∑ i ∈ ({0} : Finset (Fin 2)), ∑ j ∈ ({0} : Finset (Fin 2)), A i j| = 3 := by
      simp [A]
    linarith
  have hucn_le : unsignedCutNorm A ≤ 4 := by
    obtain ⟨S, T, hST⟩ := exists_eq_unsignedCutNorm A
    rw [← hST]
    have hfin2_cases : ∀ U : Finset (Fin 2),
        U = {0, 1} ∨ U = {0} ∨ U = {1} ∨ U = ∅ := by
      intro U
      by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U
      · left; ext x; fin_cases x <;> simp [h0, h1]
      · right; left; ext x; fin_cases x <;> simp [h0, h1]
      · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
      · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
    rcases hfin2_cases S with rfl | rfl | rfl | rfl <;>
      rcases hfin2_cases T with rfl | rfl | rfl | rfl <;>
      simp [A] <;> norm_num
  have hdec : ‖greedyResidualStep A ![false, true] ![false, true]‖ ^ 2 < ‖A‖ ^ 2 := by
    rw [greedyStep_frobeniusNorm_sq (by norm_num) (by norm_num), greedyCutVal_eq, hcut_val]
    norm_num
  obtain ⟨D, _, hDres, _⟩ := exists_exact_signedCutDecomp_matrix A
  exact ⟨hucn_pos, by linarith, hscn, hdec, ⟨D, hDres⟩⟩

/-- Non-degenerate order-3 (`2 × 2 × 2`) tensor witness inhabiting `tensorSignedCutNorm`,
`axialGreedyCut`, and strict residual norm reduction under Algorithm 13. -/
theorem witness_tensor_order3_nondegenerate :
    let n3 : Fin 3 → ℕ := ![2, 2, 2]
    let a : Tensor n3 := WithLp.toLp 2 fun α : TensorIndex n3 ↦
      if (α 0).1 = 0 ∧ (α 1).1 = 0 ∧ (α 2).1 = 0 then 2 else 1
    let s0 : SignTensorFactors n3 := fun _ _ ↦ false
    0 < ‖a‖ ∧ 0 < tensorSignedCutNorm a ∧
      ‖tensorGreedyStep a s0‖ ^ 2 < ‖a‖ ^ 2 := by
  intro n3 a s0
  have hinner : ⟪rankOneSignTensor s0, a⟫ = 9 := by
    rw [PiLp.inner_apply]
    let e : (Fin 2 × Fin 2 × Fin 2) ≃ TensorIndex n3 :=
      { toFun := fun p r ↦ match r with
          | ⟨0, _⟩ => p.1
          | ⟨1, _⟩ => p.2.1
          | ⟨2, _⟩ => p.2.2
        invFun := fun α ↦ (α 0, α 1, α 2)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun α ↦ by funext r; fin_cases r <;> rfl }
    rw [← Fintype.sum_equiv e (fun p ↦
      ⟪(rankOneSignTensor s0).ofLp (e p), a.ofLp (e p)⟫) _ (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      rankOneSignTensor_apply, Fin.prod_univ_three, s0, signBitToReal_false, mul_one, a, e]
    norm_num
  have hprod : ∏ i : Fin 3, (n3 i : ℝ) = 8 := by
    simp [n3, Fin.prod_univ_three]
    norm_num
  have hnorm_pos : 0 < ‖a‖ := by
    have hle := abs_real_inner_le_norm (rankOneSignTensor s0) a
    have hns : ‖rankOneSignTensor s0‖ = Real.sqrt 8 := by
      rw [← Real.sqrt_sq (norm_nonneg _), rankOneSignTensor_norm_sq, hprod]
    rw [hinner, hns] at hle
    have hsq8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith [abs_of_pos (show (0 : ℝ) < 9 by norm_num)]
  have hcut_pos : 0 < tensorSignedCutNorm a := by
    have hle := inner_rankOneSignTensor_le_tensorSignedCutNorm a s0
    linarith
  have hdec : ‖tensorGreedyStep a s0‖ ^ 2 < ‖a‖ ^ 2 := by
    have hn : ∀ i : Fin 3, 0 < n3 i := by
      intro i; fin_cases i <;> simp [n3]
    rw [tensorGreedyStep_norm_sq hn, hinner, hprod]
    norm_num
  exact ⟨hnorm_pos, hcut_pos, hdec⟩

/-- Non-degenerate concrete depth-1 ReLU neural network witness (`m = 2, h = 2, n = 2`)
transformed exactly into the signed-cut architecture `signedCutNN` (Section 6.3). -/
theorem witness_depthOneNN_relu_exact :
    let relu : ℝ → ℝ := fun t ↦ max t 0
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let b₁ : Fin 2 → ℝ := ![1, -1]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 2
    ∃ (L₂ : Matrix (Fin 2) (Fin 4) ℝ) (c₂ b₁' : Fin 4 → ℝ)
      (L₁ : Matrix (Fin 4) (Fin 4) ℝ) (c₁ : Fin 4 → ℝ) (R₁ : Matrix (Fin 4) (Fin 2) ℝ),
      IsSignMatrix L₂ ∧ IsSignMatrix L₁ ∧ IsSignMatrix R₁ ∧
      (∀ x : Fin 2 → ℝ, signedCutNN relu L₂ c₂ b₁' L₁ c₁ R₁ x = depthOneNN relu A₂ b₁ A₁ x) ∧
      signedCutNN relu L₂ c₂ b₁' L₁ c₁ R₁ ![1, 0] ≠ 0 := by
  intro relu A₂ b₁ A₁
  obtain ⟨L₂, c₂, b₁', L₁, c₁, R₁, hL₂, hL₁, hR₁, heq⟩ :=
    depthOneNN_eq_signedCutNN relu A₂ b₁ A₁
  refine ⟨L₂, c₂, b₁', L₁, c₁, R₁, hL₂, hL₁, hR₁, heq, ?_⟩
  rw [heq]
  intro hzero
  have h0 := congrFun hzero 0
  simp [depthOneNN, relu, A₂, b₁, A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  norm_num at h0

end Papers.arxiv_2410_01799

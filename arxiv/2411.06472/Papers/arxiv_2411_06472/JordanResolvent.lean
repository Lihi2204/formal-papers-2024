module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saori Morimoto, Makoto Katori, Tomoyuki
   Shirai, "Generalized Eigenspaces and Pseudospectra of Nonnormal and Defective Matrix-Valued
   Dynamical Systems", arXiv:2411.06472 (v1), https://arxiv.org/abs/2411.06472. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Keldysh
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2411_06472.Eigenvalues
public import Papers.arxiv_2411_06472.GeneralizedEigenspace
public import Papers.arxiv_2411_06472.Model

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Jordan Normal Form, Resolvent Decomposition, and Condition Numbers

Unconditional Proposition 3.2 bridge for $\lambda_0 = 0$, explicit nonzero right-eigenvectors,
full Jordan basis $V(t)$ and biorthonormal dual $W(t)$ with $W(t)^\dagger = V(t)^{-1}$, similarity
to the canonical block-diagonal Jordan normal form, Jordan and resolvent expansions, rank-1
operator-norm identity, eigenvalue and generalized condition numbers, and sharp local resolvent
norm estimates with exact infimal constants, under standard Lean axioms.

## Source correspondence (`arXiv:2411.06472v1`, `MKS_KIAS_2024_e3a_submit.tex`)

- Proposition 3.2 (`thm:k0`): `finrank_maxGenEigenspace_zero_eq`,
  `genRightEigVec_span_eq_maxGenEigenspace_of_c0`, `jordanIndex_eq_maxGenEigenspaceIndex`,
  `finrank_ker_dynMat_pow_eq_of_c0`.
- Section 3.2 (`eq:general_VW`, `eq:Pk`, `thm:remark3_3`, `eq:resolvent1`, `eq:resolvent1b`):
  `nonZeroRightEigVec`, `jordanBasisMat`, `isUnit_jordanBasisMat`, `jordanDualMat`, `dynJordanForm`,
  `jordanDualMat_conjTranspose_mul_jordanBasisMat`,
  `jordanDualMat_conjTranspose_mul_dynMat_mul_jordanBasisMat`, `dynMat_isSimilar_jordanForm`,
  `dynMat_jordan_expansion_blocks`, `dynMat_jordan_expansion`,
  `resolvent_jordan_expansion_blocks`, `resolvent_jordan_expansion`, `leadingZeroPoleMat`.
- Proposition 3.6 (`thm:resolvent1`, `eq:generalCN`, `eq:resolvent3`, `eq:resolvent4`):
  `l2_opNorm_vecMulVec_star`, `eigCondNum`, `genCondNum`, `maxGenCondNum`,
  `resolvent_norm_bound_near_nonzero`, `resolvent_norm_lower_near_nonzero`,
  `sInf_resolvent_const_nonzero`, `resolvent_norm_bound_near_zero_sharp`,
  `resolvent_norm_lower_near_zero_sharp`, `sInf_resolvent_const_zero_sharp`,
  `resolvent_norm_bound_near_zero_paper`, `sInf_resolvent_const_zero_paper`.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2411_06472

open Matrix BigOperators Polynomial

/-! ### Unconditional Proposition 3.2 Bridge -/

/-- Under $\delta \ne 0$ and $c_0(n, t, b) \ne 0$, the maximal generalized $0$-eigenspace of
$S^{(b)}(t, \delta J)$ has dimension $a_0(t) = n - p_1(t) - 1$. -/
theorem finrank_maxGenEigenspace_zero_eq {n t : ℕ} (hn : 1 ≤ n)
    {b δ : ℂ} (hδ : δ ≠ 0) (hc0 : c0Const n t b ≠ 0) :
    Module.finrank ℂ (Module.End.maxGenEigenspace (dynMat n t b δ).mulVecLin 0) =
      a0Formula n t := by
  rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_mulVecLin,
    rootMultiplicity_zero_charpoly_dynMat hn hδ hc0]

/-- Unconditional Proposition 3.2 (spanning): under $\delta \ne 0$ and $c_0(n, t, b) \ne 0$, the
constructed generalized right-eigenvectors span the maximal generalized $0$-eigenspace. -/
theorem genRightEigVec_span_eq_maxGenEigenspace_of_c0 {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n - 2)
    {b δ : ℂ} (hδ : δ ≠ 0) (hc0 : c0Const n t b ≠ 0) :
    Submodule.span ℂ (Set.range fun p : (Σ ℓ : Fin t, Fin (jordanBlockSize n t ℓ)) ↦
        genRightEigVec n t (by omega) b p.1 p.2.1) =
      Module.End.maxGenEigenspace (dynMat n t b δ).mulVecLin 0 :=
  genRightEigVec_span_eq_maxGenEigenspace hn ht b δ
    (finrank_maxGenEigenspace_zero_eq (by omega) hδ hc0)

/-- Unconditional Proposition 3.2 (Jordan index): under $1 \le t \le n - 2$, $\delta \ne 0$, and
$c_0(n, t, b) \ne 0$, the stabilization index of the generalized $0$-eigenspace equals $k_0(t)$. -/
theorem jordanIndex_eq_maxGenEigenspaceIndex {n t : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t)
    (ht2 : t ≤ n - 2) {b δ : ℂ} (hδ : δ ≠ 0) (hc0 : c0Const n t b ≠ 0) :
    Module.End.maxGenEigenspaceIndex (dynMat n t b δ).mulVecLin 0 = jordanIndex n t :=
  jordanIndex_eq_maxGenEigenspaceIndex_of_finrank_eq hn ht2 b δ ht1
    (finrank_maxGenEigenspace_zero_eq (by omega) hδ hc0)

/-- Unconditional Proposition 3.2 (kernel dimensions): under $2 \le n$, $t \le n - 2$, $\delta \ne
0$, and $c_0(n, t, b) \ne 0$, $\dim \ker(S^{(b)}(t, \delta J)^m) = \sum_\ell \min(m,
d_0^{(\ell)}(t))$. -/
theorem finrank_ker_dynMat_pow_eq_of_c0 {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n - 2)
    {b δ : ℂ} (hδ : δ ≠ 0) (hc0 : c0Const n t b ≠ 0) (m : ℕ) :
    Module.finrank ℂ (LinearMap.ker (dynMat n t b δ ^ m).mulVecLin) =
      ∑ ℓ : Fin t, min m (jordanBlockSize n t ℓ) :=
  finrank_ker_dynMat_pow_eq hn ht b δ m (finrank_maxGenEigenspace_zero_eq (by omega) hδ hc0)

/-! ### Explicit Nonzero-Eigenvalue Right-Eigenvectors -/

/-- Explicit right-eigenvector $\sum_{k=0}^{p_1(t)} z^{-(k+1)} (S^{t+1} + b S^{t+2})^k \mathbf{1}$
for a nonzero root $z$ of `eigenPoly`. -/
def nonZeroRightEigVec (n t : ℕ) (b z : ℂ) : Fin n → ℂ :=
  ∑ k ∈ Finset.range (p1 n t + 1), z⁻¹ ^ (k + 1) • (nilpotentToeplitz n t b ^ k *ᵥ allOnesVec n)

/-- Definitional expansion of `nonZeroRightEigVec`. -/
theorem nonZeroRightEigVec_def (n t : ℕ) (b z : ℂ) :
    nonZeroRightEigVec n t b z =
      ∑ k ∈ Finset.range (p1 n t + 1),
        z⁻¹ ^ (k + 1) • (nilpotentToeplitz n t b ^ k *ᵥ allOnesVec n) := rfl

/-- For every nonzero root $z$ of `eigenPoly`, `vecSum (nonZeroRightEigVec n t b z) = δ⁻¹`. -/
theorem vecSum_nonZeroRightEigVec {n t : ℕ} {b δ z : ℂ} (hz0 : z ≠ 0)
    (hz : (eigenPoly n t b δ).IsRoot z) :
    vecSum (nonZeroRightEigVec n t b z) = δ⁻¹ := by
  have hsum : vecSum (nonZeroRightEigVec n t b z) =
      ∑ k ∈ Finset.range (p1 n t + 1), z⁻¹ ^ (k + 1) * eigenPolyCoeff n t b k := by
    rw [nonZeroRightEigVec_def, vecSum_def]; simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.mul_sum, ← vecSum_def, vecSum_nilpotentToeplitz_pow_allOnesVec]
  have hroot : δ * ∑ k ∈ Finset.range (p1 n t + 1), eigenPolyCoeff n t b k * z ^ (p1 n t - k) =
      z ^ (p1 n t + 1) := (sub_eq_zero.mp (eigenPoly_eval n t b δ z ▸ hz.eq_zero)).symm
  have hinner : z ^ (p1 n t + 1) * vecSum (nonZeroRightEigVec n t b z) =
      ∑ k ∈ Finset.range (p1 n t + 1), eigenPolyCoeff n t b k * z ^ (p1 n t - k) := by
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ p1 n t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : z ^ (p1 n t + 1) * z⁻¹ ^ (k + 1) = z ^ (p1 n t - k) := by
      rw [show p1 n t + 1 = (p1 n t - k) + (k + 1) by omega, pow_add, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hz0, one_pow, mul_one]
    calc z ^ (p1 n t + 1) * (z⁻¹ ^ (k + 1) * eigenPolyCoeff n t b k)
        = (z ^ (p1 n t + 1) * z⁻¹ ^ (k + 1)) * eigenPolyCoeff n t b k := by ring
      _ = eigenPolyCoeff n t b k * z ^ (p1 n t - k) := by rw [hpow, mul_comm]
  have hmul : (δ * vecSum (nonZeroRightEigVec n t b z)) * z ^ (p1 n t + 1) =
      1 * z ^ (p1 n t + 1) := by
    calc (δ * vecSum (nonZeroRightEigVec n t b z)) * z ^ (p1 n t + 1)
        = δ * (z ^ (p1 n t + 1) * vecSum (nonZeroRightEigVec n t b z)) := by ring
      _ = 1 * z ^ (p1 n t + 1) := by rw [hinner, hroot, one_mul]
  exact eq_inv_of_mul_eq_one_right (mul_right_cancel₀ (pow_ne_zero _ hz0) hmul)

/-- Every `nonZeroRightEigVec` at a nonzero root of `eigenPoly` is nonzero. -/
theorem nonZeroRightEigVec_ne_zero {n t : ℕ} {b δ z : ℂ} (hδ : δ ≠ 0) (hz0 : z ≠ 0)
    (hz : (eigenPoly n t b δ).IsRoot z) :
    nonZeroRightEigVec n t b z ≠ 0 := fun h0 ↦
  inv_ne_zero hδ ((vecSum_zero (n := n) ▸ h0 ▸ vecSum_nonZeroRightEigVec hz0 hz).symm)

/-- `nonZeroRightEigVec n t b z` is an exact right-eigenvector of $S^{(b)}(t, \delta J)$. -/
theorem dynMat_mulVec_nonZeroRightEigVec {n t : ℕ} (hn : 1 ≤ n) {b δ z : ℂ} (hδ : δ ≠ 0)
    (hz0 : z ≠ 0) (hz : (eigenPoly n t b δ).IsRoot z) :
    dynMat n t b δ *ᵥ nonZeroRightEigVec n t b z = z • nonZeroRightEigVec n t b z := by
  set A := nilpotentToeplitz n t b; set v := nonZeroRightEigVec n t b z
  have htele : z • v - A *ᵥ v = allOnesVec n := by
    simp only [v, nonZeroRightEigVec_def, Finset.smul_sum, Matrix.mulVec_sum,
      ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.range (p1 n t + 1),
        z • (z⁻¹ ^ (k + 1) • (A ^ k *ᵥ allOnesVec n)) -
          A *ᵥ (z⁻¹ ^ (k + 1) • (A ^ k *ᵥ allOnesVec n)) =
          z⁻¹ ^ k • (A ^ k *ᵥ allOnesVec n) - z⁻¹ ^ (k + 1) • (A ^ (k + 1) *ᵥ allOnesVec n) :=
      fun k _ ↦ by
        have h1 : z • (z⁻¹ ^ (k + 1) • (A ^ k *ᵥ allOnesVec n)) =
            z⁻¹ ^ k • (A ^ k *ᵥ allOnesVec n) := by
          rw [smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
        have h2 : A *ᵥ (z⁻¹ ^ (k + 1) • (A ^ k *ᵥ allOnesVec n)) =
            z⁻¹ ^ (k + 1) • (A ^ (k + 1) *ᵥ allOnesVec n) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ']
        rw [h1, h2]
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_range_sub' (fun k ↦ z⁻¹ ^ k • (A ^ k *ᵥ allOnesVec n)) (p1 n t + 1)]
    simp only [pow_zero, one_smul, Matrix.one_mulVec, A, nilpotentToeplitz_pow_eq_zero hn b,
      Matrix.zero_mulVec, smul_zero, sub_zero]
  rw [dynMat_mulVec, vecSum_nonZeroRightEigVec hz0 hz, mul_inv_cancel₀ hδ, one_smul,
    eq_sub_of_add_eq (by rw [← htele]; abel : A *ᵥ v + allOnesVec n = z • v), sub_add_cancel]

/-! ### Jordan Normal Form, Basis $V(t)$, Dual $W(t)$, and Resolvent Decomposition -/

/-- Combined index type for the full Jordan basis. -/
abbrev JordanIdx (n t : ℕ) :=
  (Σ ℓ : Fin t, Fin (jordanBlockSize n t ℓ)) ⊕ Fin (p1 n t + 1)

/-- Block sizes for the canonical Jordan normal form: $t$ zero blocks of sizes $d_0^{(\ell)}(t)$
followed by $p_1(t) + 1$ blocks of size $1$. -/
def dynBlockSizes (n t : ℕ) (k : Fin (t + (p1 n t + 1))) : ℕ :=
  if h : (k : ℕ) < t then jordanBlockSize n t ⟨k.1, h⟩ else 1

@[simp] theorem dynBlockSizes_castAdd (n t : ℕ) (ℓ : Fin t) :
    dynBlockSizes n t (Fin.castAdd (p1 n t + 1) ℓ) = jordanBlockSize n t ℓ := by
  simp [dynBlockSizes, ℓ.2]

@[simp] theorem dynBlockSizes_natAdd (n t : ℕ) (j : Fin (p1 n t + 1)) :
    dynBlockSizes n t (Fin.natAdd t j) = 1 := by simp [dynBlockSizes]

/-- The block sizes of the Jordan normal form sum to $n$. -/
theorem sum_dynBlockSizes {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) :
    ∑ k : Fin (t + (p1 n t + 1)), dynBlockSizes n t k = n := by
  rw [Fin.sum_univ_add]
  simp only [dynBlockSizes_castAdd, dynBlockSizes_natAdd, Finset.sum_const, Finset.card_fin,
    smul_eq_mul, mul_one, sum_jordanBlockSize hn ht2, a0Formula_def]
  have := p1_add_one_le (n := n) (t := t) (by omega); omega

/-- Block eigenvalues for the Jordan normal form: $0$ on the first $t$ blocks and $\lambda_j$ on
the remaining $p_1(t) + 1$ blocks. -/
def dynBlockEigs (n t : ℕ) (lam : Fin (p1 n t + 1) → ℂ) (k : Fin (t + (p1 n t + 1))) : ℂ :=
  if h : (k : ℕ) < t then 0 else lam ⟨(k : ℕ) - t, by omega⟩

@[simp] theorem dynBlockEigs_castAdd (n t : ℕ) (lam : Fin (p1 n t + 1) → ℂ) (ℓ : Fin t) :
    dynBlockEigs n t lam (Fin.castAdd (p1 n t + 1) ℓ) = 0 := by simp [dynBlockEigs, ℓ.2]

@[simp] theorem dynBlockEigs_natAdd (n t : ℕ) (lam : Fin (p1 n t + 1) → ℂ)
    (j : Fin (p1 n t + 1)) : dynBlockEigs n t lam (Fin.natAdd t j) = lam j := by
  simp [dynBlockEigs]

/-- Equivalence between `JordanIdx n t` and the sigma-index type of `dynBlockSizes n t`. -/
def jordanIdxEquivSigma (n t : ℕ) :
    JordanIdx n t ≃ Σ k : Fin (t + (p1 n t + 1)), Fin (dynBlockSizes n t k) where
  toFun
    | Sum.inl ⟨ℓ, q⟩ => ⟨Fin.castAdd (p1 n t + 1) ℓ, Fin.cast (dynBlockSizes_castAdd n t ℓ).symm q⟩
    | Sum.inr j => ⟨Fin.natAdd t j, ⟨0, by simp⟩⟩
  invFun
    | ⟨k, q⟩ =>
      if h : (k : ℕ) < t then Sum.inl ⟨⟨k.1, h⟩, Fin.cast (by simp [dynBlockSizes, h]) q⟩
      else Sum.inr ⟨k.1 - t, by omega⟩
  left_inv x := by
    rcases x with ⟨ℓ, q⟩ | j
    · dsimp only; simp [ℓ.2]
    · dsimp only; simp
  right_inv := by
    rintro ⟨k, q⟩
    by_cases h : (k : ℕ) < t
    · simp only [h, ↓reduceDIte]
      have hk : Fin.castAdd (p1 n t + 1) (⟨k.1, h⟩ : Fin t) = k := Fin.ext rfl
      exact Sigma.ext hk (Fin.heq_ext_iff (congrArg (dynBlockSizes n t) hk) |>.mpr (by simp))
    · simp only [h, ↓reduceDIte]
      have hk : Fin.natAdd t (⟨k.1 - t, by omega⟩ : Fin (p1 n t + 1)) = k :=
        Fin.ext (by simp; omega)
      have hsz : dynBlockSizes n t k = 1 := by simp [dynBlockSizes, h]
      exact Sigma.ext hk (Fin.heq_ext_iff (congrArg (dynBlockSizes n t) hk) |>.mpr (by simp; omega))

/-- Explicit equivalence `JordanIdx n t ≃ Fin n` aligned with `Matrix.jordanNormalMatrix`. -/
def jordanIdxEquiv {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) : JordanIdx n t ≃ Fin n :=
  (jordanIdxEquivSigma n t).trans (finSigmaFinEquiv.trans (finCongr (sum_dynBlockSizes hn ht2)))

/-- The canonical block-diagonal Jordan normal form $\mathbf{J}(t) \oplus \mathrm{diag}(\lambda_1,
\dots, \lambda_{p_1(t)+1})$ built from `Matrix.jordanNormalMatrix`. -/
def dynJordanForm {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2)
    (lam : Fin (p1 n t + 1) → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.jordanNormalMatrix (dynBlockSizes n t) (dynBlockEigs n t lam) (sum_dynBlockSizes hn ht2)

private lemma dynJordanForm_eq_jordanMatrix {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2)
    (lam : Fin (p1 n t + 1) → ℂ) :
    dynJordanForm hn ht2 lam =
      Matrix.jordanMatrix (dynBlockEigs n t lam) (dynBlockSizes n t)
        (finSigmaFinEquiv.trans (finCongr (sum_dynBlockSizes hn ht2))) := by
  ext a b
  rw [dynJordanForm, Matrix.jordanNormalMatrix_apply, Matrix.jordanMatrix_apply]
  dsimp only
  split_ifs with h
  · rw [Matrix.upperJordanBlock_apply, Matrix.jordanBlock_apply]
    simp only [eq_comm]
  · rfl

/-- Column vectors of the Jordan basis matrix $V(t)$ indexed by `JordanIdx n t`. -/
def jordanBasisCol {n t : ℕ} (ht : t + 1 ≤ n) (b : ℂ) (lam : Fin (p1 n t + 1) → ℂ) :
    JordanIdx n t → (Fin n → ℂ)
  | Sum.inl ⟨ℓ, q⟩ => genRightEigVec n t ht b ℓ q.1
  | Sum.inr j => nonZeroRightEigVec n t b (lam j)

/-- The $n \times n$ Jordan basis matrix $V(t)$ assembled from the generalized right-eigenvectors
for $\lambda_0 = 0$ and the right-eigenvectors for the simple nonzero eigenvalues. -/
def jordanBasisMat {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) (b : ℂ)
    (lam : Fin (p1 n t + 1) → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i c ↦ jordanBasisCol (by omega) b lam ((jordanIdxEquiv hn ht2).symm c) i

@[simp] theorem jordanBasisMat_col_equiv {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) (b : ℂ)
    (lam : Fin (p1 n t + 1) → ℂ) (x : JordanIdx n t) :
    (jordanBasisMat hn ht2 b lam).col (jordanIdxEquiv hn ht2 x) =
      jordanBasisCol (by omega) b lam x := by
  ext i; simp [jordanBasisMat, Matrix.col_apply]

/-- The biorthonormal dual matrix $W(t) := (V(t)^{-1})^\dagger$, so $W(t)^\dagger = V(t)^{-1}$. -/
def jordanDualMat {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) (b : ℂ)
    (lam : Fin (p1 n t + 1) → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (jordanBasisMat hn ht2 b lam)⁻¹ᴴ

/-- Generalized left-eigenvector $\mathbf{w}_0^{(\ell+1, p+1)}(t)$, extracted from $W(t)$. -/
def genLeftEigVec {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) (b : ℂ)
    (lam : Fin (p1 n t + 1) → ℂ) (ℓ : Fin t) (p : Fin (jordanBlockSize n t ℓ)) : Fin n → ℂ :=
  (jordanDualMat hn ht2 b lam).col (jordanIdxEquiv hn ht2 (Sum.inl ⟨ℓ, p⟩))

/-- Left-eigenvector $\mathbf{w}_j(t)$ for $\lambda_j$, extracted from $W(t)$. -/
def nonZeroLeftEigVec {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) (b : ℂ)
    (lam : Fin (p1 n t + 1) → ℂ) (j : Fin (p1 n t + 1)) : Fin n → ℂ :=
  (jordanDualMat hn ht2 b lam).col (jordanIdxEquiv hn ht2 (Sum.inr j))

/-- Spectral rank-1 projection $P_j(t) = \mathbf{v}_j(t) \mathbf{w}_j(t)^\dagger$. -/
def spectralProj {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) (b : ℂ)
    (lam : Fin (p1 n t + 1) → ℂ) (j : Fin (p1 n t + 1)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vecMulVec (nonZeroRightEigVec n t b (lam j)) (star (nonZeroLeftEigVec hn ht2 b lam j))

/-- Rectangular $n \times d_0^{(\ell)}(t)$ block matrix $V_{0, \ell}(t)$ of generalized
right-eigenvectors. -/
def rightJordanBlockMat {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) (b : ℂ) (ℓ : Fin t) :
    Matrix (Fin n) (Fin (jordanBlockSize n t ℓ)) ℂ :=
  Matrix.of fun i q ↦ genRightEigVec n t (by omega) b ℓ q.1 i

/-- Rectangular $n \times d_0^{(\ell)}(t)$ block matrix $W_{0, \ell}(t)$ of generalized
left-eigenvectors. -/
def leftJordanBlockMat {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) (b : ℂ)
    (lam : Fin (p1 n t + 1) → ℂ) (ℓ : Fin t) :
    Matrix (Fin n) (Fin (jordanBlockSize n t ℓ)) ℂ :=
  Matrix.of fun i q ↦ genLeftEigVec hn ht2 b lam ℓ q i

/-- The leading zero-pole matrix $N_0(t) = \sum_{\ell : d_0^{(\ell)}(t) = k_0(t)}
\mathbf{v}_0^{(\ell, 1)}(t) \mathbf{w}_0^{(\ell, d_0^{(\ell)}(t))}(t)^\dagger$. -/
def leadingZeroPoleMat {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) (b : ℂ)
    (lam : Fin (p1 n t + 1) → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ ℓ : Fin t,
    if jordanBlockSize n t ℓ = jordanIndex n t then
      Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ 0)
        (star (genLeftEigVec hn ht2 b lam ℓ ⟨jordanBlockSize n t ℓ - 1,
          by have := jordanBlockSize_pos hn ht2 ℓ; omega⟩))
    else 0

private lemma mul_mul_conjTranspose_eq_sum {m r : ℕ} (V W : Matrix (Fin m) (Fin r) ℂ)
    (A : Matrix (Fin r) (Fin r) ℂ) :
    V * A * Wᴴ = ∑ p : Fin r, ∑ q : Fin r, A p q • Matrix.vecMulVec (V.col p) (star (W.col q)) := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Matrix.col_apply, Matrix.conjTranspose_apply, Pi.star_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma rightJordanBlockMat_mul_mul_leftJordanBlockMat_conjTranspose {n t : ℕ} (hn : 2 ≤ n)
    (ht2 : t ≤ n - 2) (b : ℂ) (lam : Fin (p1 n t + 1) → ℂ) (ℓ : Fin t)
    (A : Matrix (Fin (jordanBlockSize n t ℓ)) (Fin (jordanBlockSize n t ℓ)) ℂ) :
    rightJordanBlockMat hn ht2 b ℓ * A * (leftJordanBlockMat hn ht2 b lam ℓ)ᴴ =
      ∑ p : Fin (jordanBlockSize n t ℓ), ∑ q : Fin (jordanBlockSize n t ℓ),
        A p q • Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ p.1)
          (star (genLeftEigVec hn ht2 b lam ℓ q)) := by
  rw [mul_mul_conjTranspose_eq_sum]; rfl

private lemma sigmaBlockDiag_apply_jordanIdxEquiv {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2)
    (F : ∀ k : Fin (t + (p1 n t + 1)), Matrix (Fin (dynBlockSizes n t k))
      (Fin (dynBlockSizes n t k)) ℂ) (x y : JordanIdx n t) :
    Matrix.sigmaBlockDiag (dynBlockSizes n t) (sum_dynBlockSizes hn ht2) F
        (jordanIdxEquiv hn ht2 x) (jordanIdxEquiv hn ht2 y) =
      if h : (jordanIdxEquivSigma n t x).1 = (jordanIdxEquivSigma n t y).1 then
        F (jordanIdxEquivSigma n t x).1 (jordanIdxEquivSigma n t x).2
          (Fin.cast (congrArg (dynBlockSizes n t) h.symm) (jordanIdxEquivSigma n t y).2)
      else 0 := by
  rw [Matrix.sigmaBlockDiag_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hx : (finSigmaFinEquiv.trans (finCongr (sum_dynBlockSizes hn ht2))).symm
      (jordanIdxEquiv hn ht2 x) = jordanIdxEquivSigma n t x :=
    (finSigmaFinEquiv.trans (finCongr (sum_dynBlockSizes hn ht2))).symm_apply_apply _
  have hy : (finSigmaFinEquiv.trans (finCongr (sum_dynBlockSizes hn ht2))).symm
      (jordanIdxEquiv hn ht2 y) = jordanIdxEquivSigma n t y :=
    (finSigmaFinEquiv.trans (finCongr (sum_dynBlockSizes hn ht2))).symm_apply_apply _
  rw [hx, hy, Matrix.blockDiagonal'_apply]
  split_ifs with h
  · congr 1; apply Fin.ext
    have hcast : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (z : Fin m₁),
        ((cast (congrArg Fin hm) z : Fin m₂) : ℕ) = z := by rintro m₁ _ rfl z; rfl
    exact (hcast (congrArg (dynBlockSizes n t) h.symm) _).trans (Fin.val_cast _ _).symm
  · rfl

private lemma mul_sigmaBlockDiag_mul_conjTranspose {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2)
    (b : ℂ) (lam : Fin (p1 n t + 1) → ℂ)
    (F : ∀ k : Fin (t + (p1 n t + 1)), Matrix (Fin (dynBlockSizes n t k))
      (Fin (dynBlockSizes n t k)) ℂ) :
    jordanBasisMat hn ht2 b lam *
        Matrix.sigmaBlockDiag (dynBlockSizes n t) (sum_dynBlockSizes hn ht2) F *
        (jordanDualMat hn ht2 b lam)ᴴ =
      (∑ ℓ : Fin t, ∑ p : Fin (jordanBlockSize n t ℓ), ∑ q : Fin (jordanBlockSize n t ℓ),
        F (Fin.castAdd (p1 n t + 1) ℓ) (Fin.cast (dynBlockSizes_castAdd n t ℓ).symm p)
            (Fin.cast (dynBlockSizes_castAdd n t ℓ).symm q) •
          Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ p.1)
            (star (genLeftEigVec hn ht2 b lam ℓ q))) +
      ∑ j : Fin (p1 n t + 1),
        F (Fin.natAdd t j) ⟨0, by simp⟩ ⟨0, by simp⟩ • spectralProj hn ht2 b lam j := by
  set V := jordanBasisMat hn ht2 b lam
  set W := jordanDualMat hn ht2 b lam
  set e := jordanIdxEquiv hn ht2
  rw [mul_mul_conjTranspose_eq_sum, ← e.sum_comp]
  simp_rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  · refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    have hright : ∑ j : Fin (p1 n t + 1),
        Matrix.sigmaBlockDiag (dynBlockSizes n t) (sum_dynBlockSizes hn ht2) F
          (e (Sum.inl ⟨ℓ, p⟩)) (e (Sum.inr j)) •
          Matrix.vecMulVec (V.col (e (Sum.inl ⟨ℓ, p⟩))) (star (W.col (e (Sum.inr j)))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [sigmaBlockDiag_apply_jordanIdxEquiv]
        have hne : Fin.castAdd (p1 n t + 1) ℓ ≠ Fin.natAdd t j := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [jordanIdxEquivSigma, hne]
    rw [hright, add_zero, Finset.sum_eq_single ℓ]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [sigmaBlockDiag_apply_jordanIdxEquiv]
      simp [jordanIdxEquivSigma, V, jordanBasisMat_col_equiv, jordanBasisCol, genLeftEigVec, W, e]
    · intro r _ hr
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [sigmaBlockDiag_apply_jordanIdxEquiv]
      have hne : Fin.castAdd (p1 n t + 1) ℓ ≠ Fin.castAdd (p1 n t + 1) r := fun h ↦
        hr (Fin.ext (by simpa using congrArg Fin.val h)).symm
      simp [jordanIdxEquivSigma, hne]
    · intro hmem; exact absurd (Finset.mem_univ ℓ) hmem
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hleft : ∑ ℓ : Fin t, ∑ q : Fin (jordanBlockSize n t ℓ),
        Matrix.sigmaBlockDiag (dynBlockSizes n t) (sum_dynBlockSizes hn ht2) F
          (e (Sum.inr j)) (e (Sum.inl ⟨ℓ, q⟩)) •
          Matrix.vecMulVec (V.col (e (Sum.inr j))) (star (W.col (e (Sum.inl ⟨ℓ, q⟩)))) = 0 :=
      Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun q _ ↦ by
        rw [sigmaBlockDiag_apply_jordanIdxEquiv]
        have hne : Fin.natAdd t j ≠ Fin.castAdd (p1 n t + 1) ℓ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [jordanIdxEquivSigma, hne]
    rw [hleft, zero_add, Finset.sum_eq_single j]
    · rw [sigmaBlockDiag_apply_jordanIdxEquiv]
      simp [jordanIdxEquivSigma, V, jordanBasisMat_col_equiv, jordanBasisCol, spectralProj,
        nonZeroLeftEigVec, W, e]
    · intro j' _ hj'
      rw [sigmaBlockDiag_apply_jordanIdxEquiv]
      have hne : Fin.natAdd t j ≠ Fin.natAdd t j' := fun h ↦
        hj' (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)).symm
      simp [jordanIdxEquivSigma, hne]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem

section SimpleNonzero

variable {n t : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (ht2 : t ≤ n - 2)
  {b δ : ℂ} (hδ : δ ≠ 0) (hc0 : c0Const n t b ≠ 0)
  (lam : Fin (p1 n t + 1) → ℂ) (hlam_inj : Function.Injective lam)
  (hlam_root : ∀ j, (eigenPoly n t b δ).IsRoot (lam j))

include hn ht2 hδ hc0 hlam_inj hlam_root

/-- All $n$ columns of $V(t)$ are linearly independent over $\mathbb{C}$ when the $p_1(t) + 1$
nonzero eigenvalues are simple. -/
theorem linearIndependent_jordanBasisCol :
    LinearIndependent ℂ (jordanBasisCol (n := n) (t := t) (by omega) b lam) := by
  classical
  set M := dynMat n t b δ
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hlam_ne0 : ∀ j, lam j ≠ 0 := fun j ↦ ne_zero_of_isRoot_eigenPoly hδ hc0 (hlam_root j)
  let μ : Option (Fin (p1 n t + 1)) → ℂ := Option.elim' 0 lam
  have hμ_inj : Function.Injective μ := by
    rintro (_ | j₁) (_ | j₂) hEq
    · rfl
    · exact absurd hEq.symm (hlam_ne0 j₂)
    · exact absurd hEq (hlam_ne0 j₁)
    · exact congrArg some (hlam_inj hEq)
  let u : Option (Fin (p1 n t + 1)) → (Fin n → ℂ)
    | none => ∑ p : (Σ ℓ : Fin t, Fin (jordanBlockSize n t ℓ)),
        c (Sum.inl p) • genRightEigVec n t (by omega) b p.1 p.2.1
    | some j => c (Sum.inr j) • nonZeroRightEigVec n t b (lam j)
  have hu_mem : ∀ o, u o ∈ Module.End.maxGenEigenspace M.mulVecLin (μ o) := fun o ↦ by
    cases o with
    | none =>
      exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _
        (genRightEigVec_mem_maxGenEigenspace (by omega) b δ p.1 p.2.2)
    | some j =>
      refine Submodule.smul_mem _ _ (Module.End.genEigenspace_le_maximal M.mulVecLin (lam j) 1 ?_)
      have heig : nonZeroRightEigVec n t b (lam j) ∈ Module.End.eigenspace M.mulVecLin (lam j) := by
        rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
        exact dynMat_mulVec_nonZeroRightEigVec (by omega) hδ (hlam_ne0 j) (hlam_root j)
      simpa [Module.End.genEigenspace_one] using heig
  have hsum_u : ∑ o : Option (Fin (p1 n t + 1)), u o = 0 := by
    rw [Fintype.sum_option]; simpa [u, Fintype.sum_sum_type, jordanBasisCol] using hc
  have hu_zero : ∀ o, u o = 0 := fun o₀ ↦ by
    have hnotMem : o₀ ∉ ((Finset.univ.erase o₀ : Finset (Option (Fin (p1 n t + 1)))) : Set _) :=
      by simp
    have hdisj :=
      ((Module.End.independent_maxGenEigenspace M.mulVecLin).comp hμ_inj).disjoint_biSup hnotMem
    have hmem_right : u o₀ ∈ ⨆ o ∈ ((Finset.univ.erase o₀ : Finset _) : Set _),
        Module.End.maxGenEigenspace M.mulVecLin (μ o) := by
      have hneg : u o₀ = -∑ o ∈ Finset.univ.erase o₀, u o :=
        eq_neg_of_add_eq_zero_left (by rw [Finset.add_sum_erase _ _ (Finset.mem_univ o₀), hsum_u])
      rw [hneg]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun o ho ↦ ?_)
      exact le_biSup (fun x ↦ Module.End.maxGenEigenspace M.mulVecLin (μ x))
        (by simpa using ho) (hu_mem o)
    exact Submodule.disjoint_def.mp hdisj _ (hu_mem o₀) hmem_right
  rintro (p | j)
  · exact Fintype.linearIndependent_iff.mp (linearIndependent_genRightEigVec hn ht2 b)
      (fun q ↦ c (Sum.inl q)) (hu_zero none) p
  · exact (smul_eq_zero.mp (hu_zero (some j))).resolve_right
      (nonZeroRightEigVec_ne_zero hδ (hlam_ne0 j) (hlam_root j))

/-- The Jordan basis matrix $V(t)$ is invertible. -/
theorem isUnit_jordanBasisMat : IsUnit (jordanBasisMat hn ht2 b lam) := by
  rw [← Matrix.linearIndependent_col_iff_isUnit]
  have hcol : (jordanBasisMat hn ht2 b lam).col =
      jordanBasisCol (by omega) b lam ∘ (jordanIdxEquiv hn ht2).symm := by
    ext c i; simp [jordanBasisMat, Matrix.col_apply]
  rw [hcol]
  exact (linearIndependent_jordanBasisCol hn ht2 hδ hc0 lam hlam_inj hlam_root).comp _
    (jordanIdxEquiv hn ht2).symm.injective

/-- Biorthonormality $W(t)^\dagger V(t) = I_n$ (repaired Remark 3.5 and eqs. `(2.9)`, `(3.16)`). -/
theorem jordanDualMat_conjTranspose_mul_jordanBasisMat :
    (jordanDualMat hn ht2 b lam)ᴴ * jordanBasisMat hn ht2 b lam = 1 := by
  rw [jordanDualMat, Matrix.conjTranspose_conjTranspose]
  exact Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_jordanBasisMat hn ht2 hδ hc0 lam hlam_inj hlam_root))

/-- Dual completeness relation $V(t) W(t)^\dagger = I_n$. -/
theorem jordanBasisMat_mul_jordanDualMat_conjTranspose :
    jordanBasisMat hn ht2 b lam * (jordanDualMat hn ht2 b lam)ᴴ = 1 := by
  rw [jordanDualMat, Matrix.conjTranspose_conjTranspose]
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_jordanBasisMat hn ht2 hδ hc0 lam hlam_inj hlam_root))

/-- Explicit columnwise biorthonormality for generalized $0$-eigenvectors (`eq:orthogonal2`). -/
theorem dotProduct_star_genLeftEigVec_genRightEigVec (ℓ r : Fin t)
    (p : Fin (jordanBlockSize n t ℓ)) (q : Fin (jordanBlockSize n t r)) :
    dotProduct (star (genLeftEigVec hn ht2 b lam ℓ p))
      (genRightEigVec n t (by omega) b r q.1) =
      if (⟨ℓ, p⟩ : Σ k : Fin t, Fin (jordanBlockSize n t k)) = ⟨r, q⟩ then 1 else 0 := by
  have h1 := congrFun (congrFun
    (jordanDualMat_conjTranspose_mul_jordanBasisMat hn ht2 hδ hc0 lam hlam_inj hlam_root)
    (jordanIdxEquiv hn ht2 (Sum.inl ⟨ℓ, p⟩))) (jordanIdxEquiv hn ht2 (Sum.inl ⟨r, q⟩))
  have hLHS : ((jordanDualMat hn ht2 b lam)ᴴ * jordanBasisMat hn ht2 b lam)
      (jordanIdxEquiv hn ht2 (Sum.inl ⟨ℓ, p⟩)) (jordanIdxEquiv hn ht2 (Sum.inl ⟨r, q⟩)) =
      dotProduct (star (genLeftEigVec hn ht2 b lam ℓ p))
        (genRightEigVec n t (by omega) b r q.1) := by
    simp [Matrix.mul_apply, dotProduct, genLeftEigVec, Matrix.col_apply,
      Matrix.conjTranspose_apply, jordanBasisMat, jordanBasisCol]
  have hRHS : (1 : Matrix (Fin n) (Fin n) ℂ)
      (jordanIdxEquiv hn ht2 (Sum.inl ⟨ℓ, p⟩)) (jordanIdxEquiv hn ht2 (Sum.inl ⟨r, q⟩)) =
      if (⟨ℓ, p⟩ : Σ k : Fin t, Fin (jordanBlockSize n t k)) = ⟨r, q⟩ then 1 else 0 := by
    simp only [Matrix.one_apply, (jordanIdxEquiv hn ht2).injective.eq_iff, Sum.inl.injEq]
  rwa [hLHS, hRHS] at h1

/-- Explicit biorthonormality for nonzero eigenvalues:
$\langle \mathbf{w}_j(t), \mathbf{v}_k(t) \rangle = \delta_{j, k}$. -/
theorem dotProduct_star_nonZeroLeftEigVec_nonZeroRightEigVec (j k : Fin (p1 n t + 1)) :
    dotProduct (star (nonZeroLeftEigVec hn ht2 b lam j)) (nonZeroRightEigVec n t b (lam k)) =
      if j = k then 1 else 0 := by
  have h1 := congrFun (congrFun
    (jordanDualMat_conjTranspose_mul_jordanBasisMat hn ht2 hδ hc0 lam hlam_inj hlam_root)
    (jordanIdxEquiv hn ht2 (Sum.inr j))) (jordanIdxEquiv hn ht2 (Sum.inr k))
  have hLHS : ((jordanDualMat hn ht2 b lam)ᴴ * jordanBasisMat hn ht2 b lam)
      (jordanIdxEquiv hn ht2 (Sum.inr j)) (jordanIdxEquiv hn ht2 (Sum.inr k)) =
      dotProduct (star (nonZeroLeftEigVec hn ht2 b lam j)) (nonZeroRightEigVec n t b (lam k)) := by
    simp [Matrix.mul_apply, dotProduct, nonZeroLeftEigVec, Matrix.col_apply,
      Matrix.conjTranspose_apply, jordanBasisMat, jordanBasisCol]
  have hRHS : (1 : Matrix (Fin n) (Fin n) ℂ)
      (jordanIdxEquiv hn ht2 (Sum.inr j)) (jordanIdxEquiv hn ht2 (Sum.inr k)) =
      if j = k then 1 else 0 := by
    simp [Matrix.one_apply, (jordanIdxEquiv hn ht2).apply_eq_iff_eq]
  rwa [hLHS, hRHS] at h1

omit hlam_inj in
/-- Intertwining identity $S^{(b)}(t, \delta J) V(t) = V(t) (\mathbf{J}(t) \oplus
\mathrm{diag}(\lambda_1, \dots, \lambda_{p_1(t)+1}))$. -/
theorem dynMat_mul_jordanBasisMat :
    dynMat n t b δ * jordanBasisMat hn ht2 b lam =
      jordanBasisMat hn ht2 b lam * dynJordanForm hn ht2 lam := by
  set V := jordanBasisMat hn ht2 b lam
  set e := jordanIdxEquiv hn ht2
  ext i c; obtain ⟨x, rfl⟩ := e.surjective c
  have hLHS : (dynMat n t b δ * V) i (e x) =
      (dynMat n t b δ *ᵥ jordanBasisCol (by omega) b lam x) i := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [V, jordanBasisMat, e]
  have hRHS : (V * dynJordanForm hn ht2 lam) i (e x) =
      ∑ y : JordanIdx n t, jordanBasisCol (by omega) b lam y i *
        dynJordanForm hn ht2 lam (e y) (e x) := by
    rw [Matrix.mul_apply, ← e.sum_comp]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [V, jordanBasisMat, e]
  rw [hLHS, hRHS]
  have hJ (y z : JordanIdx n t) : dynJordanForm hn ht2 lam (e y) (e z) =
      if h : (jordanIdxEquivSigma n t y).1 = (jordanIdxEquivSigma n t z).1 then
        Matrix.upperJordanBlock (dynBlockSizes n t (jordanIdxEquivSigma n t y).1)
          (dynBlockEigs n t lam (jordanIdxEquivSigma n t y).1) (jordanIdxEquivSigma n t y).2
          (Fin.cast (congrArg (dynBlockSizes n t) h.symm) (jordanIdxEquivSigma n t z).2)
      else 0 := sigmaBlockDiag_apply_jordanIdxEquiv hn ht2 _ y z
  rcases x with ⟨ℓ, q⟩ | j
  · rw [jordanBasisCol]
    cases hq : q.1 with
    | zero =>
      rw [genRightEigVec_zero, dynMat_mulVec_rightEigVecBase, Pi.zero_apply]; symm
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [hJ]; split_ifs with h
      · rcases y with ⟨ℓ', q'⟩ | j
        · have hℓ : ℓ' = ℓ := Fin.ext (by simpa [jordanIdxEquivSigma] using congrArg Fin.val h)
          subst hℓ; simp [jordanIdxEquivSigma, Matrix.upperJordanBlock_apply, hq]
        · have := congrArg Fin.val h; simp [jordanIdxEquivSigma] at this; omega
      · rw [mul_zero]
    | succ q' =>
      have hq_lt : q' + 1 < jordanBlockSize n t ℓ := hq ▸ q.2
      rw [dynMat_mulVec_genRightEigVec_succ (by omega) b δ ℓ hq_lt]; symm
      let y0 : JordanIdx n t := Sum.inl ⟨ℓ, ⟨q', Nat.lt_of_succ_lt hq_lt⟩⟩
      rw [Finset.sum_eq_single y0]
      · rw [hJ]; simp [y0, jordanIdxEquivSigma, Matrix.upperJordanBlock_apply, hq, jordanBasisCol,
          Fin.ext_iff]
      · intro y _ hne; rw [hJ]; split_ifs with h
        · rcases y with ⟨ℓ', q₁⟩ | j
          · have hℓ : ℓ' = ℓ := Fin.ext (by simpa [jordanIdxEquivSigma] using congrArg Fin.val h)
            subst hℓ
            have hqne : q' ≠ q₁.1 := fun h1 ↦ hne (by
              have hq1 : q₁ = ⟨q', Nat.lt_of_succ_lt hq_lt⟩ := Fin.ext h1.symm
              simp [y0, hq1])
            simp [jordanIdxEquivSigma, Matrix.upperJordanBlock_apply, hq, Fin.ext_iff, hqne]
          · have := congrArg Fin.val h; simp [jordanIdxEquivSigma] at this; omega
        · rw [mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ y0) hmem
  · have hlam_ne0 : lam j ≠ 0 := ne_zero_of_isRoot_eigenPoly hδ hc0 (hlam_root j)
    rw [jordanBasisCol, dynMat_mulVec_nonZeroRightEigVec (by omega) hδ hlam_ne0 (hlam_root j),
      Pi.smul_apply, smul_eq_mul, mul_comm]; symm
    rw [Finset.sum_eq_single (Sum.inr j)]
    · rw [hJ]; simp [jordanIdxEquivSigma, Matrix.upperJordanBlock_apply, jordanBasisCol]
    · intro y _ hne; rw [hJ]; split_ifs with h
      · rcases y with ⟨ℓ', q₁⟩ | j'
        · have := congrArg Fin.val h; simp [jordanIdxEquivSigma] at this; omega
        · exact absurd (congrArg Sum.inr (Fin.ext (by
            have := congrArg Fin.val h; simp [jordanIdxEquivSigma] at this; omega))) hne
      · rw [mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Repaired Remark 3.5 (`thm:remark3_3`):
$W(t)^\dagger S^{(b)}(t, \delta J) V(t) = \mathbf{J}(t) \oplus \mathrm{diag}(\lambda_1, \dots)$. -/
theorem jordanDualMat_conjTranspose_mul_dynMat_mul_jordanBasisMat :
    (jordanDualMat hn ht2 b lam)ᴴ * dynMat n t b δ * jordanBasisMat hn ht2 b lam =
      dynJordanForm hn ht2 lam := by
  rw [Matrix.mul_assoc, dynMat_mul_jordanBasisMat hn ht2 hδ hc0 lam hlam_root,
    ← Matrix.mul_assoc,
    jordanDualMat_conjTranspose_mul_jordanBasisMat hn ht2 hδ hc0 lam hlam_inj hlam_root, one_mul]

/-- Canonical similarity `Matrix.IsSimilar` between $S^{(b)}(t, \delta J)$ and `dynJordanForm`. -/
theorem dynMat_isSimilar_jordanForm :
    Matrix.IsSimilar (dynMat n t b δ) (dynJordanForm hn ht2 lam) := by
  let uV := (isUnit_jordanBasisMat hn ht2 hδ hc0 lam hlam_inj hlam_root).unit
  refine ⟨uV⁻¹, ?_⟩
  have hval : (uV⁻¹).val = (jordanDualMat hn ht2 b lam)ᴴ := by
    rw [jordanDualMat, Matrix.conjTranspose_conjTranspose]
    exact (Matrix.inv_eq_left_inv uV.inv_val).symm
  rw [hval, show (uV⁻¹).inv = jordanBasisMat hn ht2 b lam from rfl]
  exact jordanDualMat_conjTranspose_mul_dynMat_mul_jordanBasisMat
    hn ht2 hδ hc0 lam hlam_inj hlam_root

/-- Rectangular block expansion (`eq:general_VW`):
$S^{(b)}(t, \delta J) = \sum_\ell V_{0, \ell}(t) S_{d_0^{(\ell)}(t)} W_{0, \ell}(t)^\dagger +
\sum_j \lambda_j P_j(t)$. -/
theorem dynMat_jordan_expansion_blocks :
    dynMat n t b δ =
      (∑ ℓ : Fin t, rightJordanBlockMat hn ht2 b ℓ * shiftMat (jordanBlockSize n t ℓ) *
        (leftJordanBlockMat hn ht2 b lam ℓ)ᴴ) +
      ∑ j : Fin (p1 n t + 1), lam j • spectralProj hn ht2 b lam j := by
  have hM : dynMat n t b δ =
      jordanBasisMat hn ht2 b lam * dynJordanForm hn ht2 lam * (jordanDualMat hn ht2 b lam)ᴴ := by
    rw [← dynMat_mul_jordanBasisMat hn ht2 hδ hc0 lam hlam_root, Matrix.mul_assoc,
      jordanBasisMat_mul_jordanDualMat_conjTranspose hn ht2 hδ hc0 lam hlam_inj hlam_root, mul_one]
  rw [hM, dynJordanForm, Matrix.jordanNormalMatrix_def, mul_sigmaBlockDiag_mul_conjTranspose]
  congr 1
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [rightJordanBlockMat_mul_mul_leftJordanBlockMat_conjTranspose]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1; simp only [dynBlockEigs_castAdd, Matrix.upperJordanBlock_apply, shiftMat_apply,
      Fin.ext_iff, Fin.val_cast]
    split_ifs with h1 h2 <;> [omega; rfl; rfl; rfl]
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.upperJordanBlock_apply]

/-- Rank-1 Jordan expansion (`eq:general_VW` expanded entrywise along the superdiagonals). -/
theorem dynMat_jordan_expansion :
    dynMat n t b δ =
      (∑ ℓ : Fin t, ∑ q : Fin (jordanBlockSize n t ℓ),
        if hq : q.1 + 1 < jordanBlockSize n t ℓ then
          Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ q.1)
            (star (genLeftEigVec hn ht2 b lam ℓ ⟨q.1 + 1, hq⟩))
        else 0) +
      ∑ j : Fin (p1 n t + 1), lam j • spectralProj hn ht2 b lam j := by
  rw [dynMat_jordan_expansion_blocks hn ht2 hδ hc0 lam hlam_inj hlam_root]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [rightJordanBlockMat_mul_mul_leftJordanBlockMat_conjTranspose]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.1 + 1 < jordanBlockSize n t ℓ
  · simp only [hp, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨p.1 + 1, hp⟩]
    · simp [shiftMat_apply]
    · intro q _ hq; simp [shiftMat_apply, show q.1 ≠ p.1 + 1 from fun h ↦ hq (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hp, ↓reduceDIte]
    exact Finset.sum_eq_zero fun q _ ↦ by simp [shiftMat_apply, show q.1 ≠ p.1 + 1 by omega]

/-- Rectangular block resolvent decomposition (`eq:resolvent1`) via `Matrix.jordanBlockResolvent`.
-/
theorem resolvent_jordan_expansion_blocks {z : ℂ} (hz0 : z ≠ 0) (hzlam : ∀ j, z ≠ lam j) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹ =
      (∑ ℓ : Fin t, rightJordanBlockMat hn ht2 b ℓ *
        Matrix.jordanBlockResolvent 0 z (jordanBlockSize n t ℓ) *
        (leftJordanBlockMat hn ht2 b lam ℓ)ᴴ) +
      ∑ j : Fin (p1 n t + 1), (z - lam j)⁻¹ • spectralProj hn ht2 b lam j := by
  set V := jordanBasisMat hn ht2 b lam; set W := jordanDualMat hn ht2 b lam
  set e₀ := finSigmaFinEquiv.trans (finCongr (sum_dynBlockSizes hn ht2))
  have hz_notMem : z ∉ Set.range (dynBlockEigs n t lam) := by
    rintro ⟨k, hk⟩; by_cases h : (k : ℕ) < t
    · simp [dynBlockEigs, h] at hk; exact hz0 hk.symm
    · simp [dynBlockEigs, h] at hk; exact hzlam ⟨k.1 - t, by omega⟩ hk.symm
  have hV_W := jordanBasisMat_mul_jordanDualMat_conjTranspose hn ht2 hδ hc0 lam hlam_inj hlam_root
  have hW_V := jordanDualMat_conjTranspose_mul_jordanBasisMat hn ht2 hδ hc0 lam hlam_inj hlam_root
  have hsub : z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ =
      V * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynJordanForm hn ht2 lam) * Wᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hV_W,
      ← dynMat_mul_jordanBasisMat hn ht2 hδ hc0 lam hlam_root, Matrix.mul_assoc, hV_W,
      mul_one]
  set R := Matrix.jordanMatrixResolvent (dynBlockEigs n t lam) (dynBlockSizes n t) e₀ z
  have hinv_eq : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹ = V * R * Wᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    have hJR : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynJordanForm hn ht2 lam) * R = 1 := by
      rw [dynJordanForm_eq_jordanMatrix]
      exact Matrix.sub_jordanMatrix_mul_jordanMatrixResolvent _ _ e₀ hz_notMem
    calc (z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ) * (V * R * Wᴴ)
        = V * ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynJordanForm hn ht2 lam) *
            ((Wᴴ * V) * R)) * Wᴴ := by rw [hsub]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW_V, one_mul, hJR, mul_one, hV_W]
  have hR_sigma : R = Matrix.sigmaBlockDiag (dynBlockSizes n t) (sum_dynBlockSizes hn ht2)
      (fun k ↦ Matrix.jordanBlockResolvent (dynBlockEigs n t lam k) z (dynBlockSizes n t k)) := by
    ext a c
    change Matrix.jordanMatrixResolvent _ _ e₀ z a c = _
    rw [Matrix.jordanMatrixResolvent_apply, Matrix.sigmaBlockDiag_apply]
  rw [hinv_eq, hR_sigma, mul_sigmaBlockDiag_mul_conjTranspose]
  congr 1
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [rightJordanBlockMat_mul_mul_leftJordanBlockMat_conjTranspose]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [Matrix.jordanBlockResolvent_apply]
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.jordanBlockResolvent_apply]

/-- Expanded Laurent resolvent decomposition (`eq:resolvent1b`). -/
theorem resolvent_jordan_expansion {z : ℂ} (hz0 : z ≠ 0) (hzlam : ∀ j, z ≠ lam j) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹ =
      (∑ ℓ : Fin t, ∑ m ∈ Finset.range (jordanBlockSize n t ℓ),
        (z ^ (m + 1))⁻¹ • ∑ p : Fin (jordanBlockSize n t ℓ),
          if hp : p.1 + m < jordanBlockSize n t ℓ then
            Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ p.1)
              (star (genLeftEigVec hn ht2 b lam ℓ ⟨p.1 + m, hp⟩))
          else 0) +
      ∑ j : Fin (p1 n t + 1), (z - lam j)⁻¹ • spectralProj hn ht2 b lam j := by
  rw [resolvent_jordan_expansion_blocks hn ht2 hδ hc0 lam hlam_inj hlam_root hz0 hzlam]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [rightJordanBlockMat_mul_mul_leftJordanBlockMat_conjTranspose]
  have hdistrib : ∀ m ∈ Finset.range (jordanBlockSize n t ℓ),
      (z ^ (m + 1))⁻¹ • (∑ p : Fin (jordanBlockSize n t ℓ),
        if hp : p.1 + m < jordanBlockSize n t ℓ then
          Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ p.1)
            (star (genLeftEigVec hn ht2 b lam ℓ ⟨p.1 + m, hp⟩))
        else (0 : Matrix (Fin n) (Fin n) ℂ)) =
      ∑ p : Fin (jordanBlockSize n t ℓ), (z ^ (m + 1))⁻¹ •
        (if hp : p.1 + m < jordanBlockSize n t ℓ then
          Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ p.1)
            (star (genLeftEigVec hn ht2 b lam ℓ ⟨p.1 + m, hp⟩))
        else (0 : Matrix (Fin n) (Fin n) ℂ)) := fun _ _ ↦ Finset.smul_sum
  rw [Finset.sum_congr rfl hdistrib]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let f : Fin (jordanBlockSize n t ℓ) → Matrix (Fin n) (Fin n) ℂ := fun q ↦
    ((z ^ (q.1 - p.1 + 1))⁻¹ •
      Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ p.1)
        (star (genLeftEigVec hn ht2 b lam ℓ q)))
  let g : ℕ → Matrix (Fin n) (Fin n) ℂ := fun m ↦
    if hp : p.1 + m < jordanBlockSize n t ℓ then
      (z ^ (m + 1))⁻¹ • Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ p.1)
        (star (genLeftEigVec hn ht2 b lam ℓ ⟨p.1 + m, hp⟩))
    else 0
  have hL : (∑ q : Fin (jordanBlockSize n t ℓ),
      Matrix.jordanBlockResolvent 0 z (jordanBlockSize n t ℓ) p q •
        Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ p.1)
          (star (genLeftEigVec hn ht2 b lam ℓ q))) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin (jordanBlockSize n t ℓ) ↦ p.1 ≤ q.1), f q := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun q _ ↦ by
      simp only [Matrix.jordanBlockResolvent_apply, sub_zero, ite_smul, zero_smul, f]
  have hR : (∑ m ∈ Finset.range (jordanBlockSize n t ℓ), (z ^ (m + 1))⁻¹ •
      if hp : p.1 + m < jordanBlockSize n t ℓ then
        Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ p.1)
          (star (genLeftEigVec hn ht2 b lam ℓ ⟨p.1 + m, hp⟩))
      else (0 : Matrix (Fin n) (Fin n) ℂ)) =
      ∑ m ∈ (Finset.range (jordanBlockSize n t ℓ)).filter
        (fun m ↦ p.1 + m < jordanBlockSize n t ℓ), g m := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun m _ ↦ by
      by_cases hm : p.1 + m < jordanBlockSize n t ℓ <;> simp [g, hm]
  rw [hL, hR]
  refine Finset.sum_nbij' (fun q ↦ q.1 - p.1)
    (fun m ↦ if h : p.1 + m < jordanBlockSize n t ℓ then ⟨p.1 + m, h⟩ else p) ?_ ?_ ?_ ?_ ?_
  · intro q hq; have := (Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  · intro m hm; rcases Finset.mem_filter.mp hm with ⟨_, hpm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpm]⟩
  · intro q hq; have := (Finset.mem_filter.mp hq).2
    have hlt : p.1 + (q.1 - p.1) < jordanBlockSize n t ℓ := by omega
    apply Fin.ext; simp [hlt]; omega
  · intro m hm; simp [(Finset.mem_filter.mp hm).2]
  · intro q hq; have := (Finset.mem_filter.mp hq).2
    have hlt : p.1 + (q.1 - p.1) < jordanBlockSize n t ℓ := by omega
    have hqeq : (⟨p.1 + (q.1 - p.1), hlt⟩ : Fin (jordanBlockSize n t ℓ)) = q :=
      Fin.ext (by dsimp; omega)
    simp only [f, g, hlt, ↓reduceDIte, hqeq]

/-- For $1 \le t \le n - 2$, the leading zero-pole matrix $N_0(t)$ is nonzero. -/
theorem leadingZeroPoleMat_ne_zero (ht1 : 1 ≤ t) :
    leadingZeroPoleMat hn ht2 b lam ≠ 0 := by
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_jordanBlockSize_eq_jordanIndex (n := n) ht1
  have hd₀ : 1 ≤ jordanBlockSize n t ℓ₀ := jordanBlockSize_pos hn ht2 ℓ₀
  let q₀ : Fin (jordanBlockSize n t ℓ₀) := ⟨jordanBlockSize n t ℓ₀ - 1, by omega⟩
  have hvec_mul {u v w : Fin n → ℂ} : Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  intro h0
  have hact := congrArg (· *ᵥ genRightEigVec n t (by omega) b ℓ₀ q₀.1) h0
  rw [Matrix.zero_mulVec, leadingZeroPoleMat, Matrix.sum_mulVec, Finset.sum_eq_single ℓ₀] at hact
  · simp only [↓reduceIte, hℓ₀] at hact
    have hq₀_eq : (⟨jordanIndex n t - 1, by omega⟩ : Fin (jordanBlockSize n t ℓ₀)) = q₀ :=
      Fin.ext (by simp [q₀, hℓ₀])
    rw [hq₀_eq, hvec_mul] at hact
    have hdot := dotProduct_star_genLeftEigVec_genRightEigVec
      hn ht2 hδ hc0 lam hlam_inj hlam_root ℓ₀ ℓ₀ q₀ q₀
    simp only [↓reduceIte] at hdot
    rw [hdot, one_smul, genRightEigVec_zero] at hact
    exact rightEigVecBase_ne_zero (by omega) ℓ₀ hact
  · intro ℓ _ hne; split_ifs
    · rw [hvec_mul]
      let pℓ : Fin (jordanBlockSize n t ℓ) :=
        ⟨jordanBlockSize n t ℓ - 1, by have := jordanBlockSize_pos hn ht2 ℓ; omega⟩
      have hdot := dotProduct_star_genLeftEigVec_genRightEigVec
        hn ht2 hδ hc0 lam hlam_inj hlam_root ℓ ℓ₀ pℓ q₀
      have hne_sig : (⟨ℓ, pℓ⟩ : Σ k : Fin t, Fin (jordanBlockSize n t k)) ≠ ⟨ℓ₀, q₀⟩ :=
        fun h ↦ hne (congrArg Sigma.fst h)
      simp only [hne_sig, ↓reduceIte] at hdot
      rw [hdot, zero_smul]
    · rw [Matrix.zero_mulVec]
  · intro hmem; exact absurd (Finset.mem_univ ℓ₀) hmem

end SimpleNonzero

/-! ### Rank-1 2-Norm, Condition Numbers, and Proposition 3.6 -/

section ResolventBounds

open scoped Matrix.Norms.L2Operator

private lemma inner_toLp_eq_dotProduct_star {n : ℕ} (v u : Fin n → ℂ) :
    inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 u) = dotProduct (star v) u := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Exact rank-1 operator 2-norm identity:
$\|\mathbf{u} \mathbf{v}^\dagger\|_2 = \|\mathbf{u}\|_2 \|\mathbf{v}\|_2$. -/
theorem l2_opNorm_vecMulVec_star {n : ℕ} (u v : Fin n → ℂ) :
    ‖Matrix.vecMulVec u (star v)‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  set T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.vecMulVec u (star v))
  set u' : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 u
  set v' : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
  have hT (x : EuclideanSpace ℂ (Fin n)) : T x = inner ℂ v' x • u' := by
    apply WithLp.ofLp_injective 2; ext i
    simp only [T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      Pi.star_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, Complex.star_def, u', v', Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound (mul_nonneg (norm_nonneg u') (norm_nonneg v')) fun x ↦ ?_
    rw [hT x, norm_smul]
    calc ‖inner ℂ v' x‖ * ‖u'‖
        ≤ (‖v'‖ * ‖x‖) * ‖u'‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm v' x) (norm_nonneg _)
      _ = ‖u'‖ * ‖v'‖ * ‖x‖ := by ring
  · by_cases hv : v' = 0
    · simp [hv]
    · have hvpos : 0 < ‖v'‖ := norm_pos_iff.mpr hv
      have hbound := T.le_opNorm v'
      have hinner : ‖inner ℂ v' v'‖ = ‖v'‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow]; congr 1; simp
      rw [hT v', norm_smul, hinner] at hbound
      exact le_of_mul_le_mul_right (by nlinarith [hbound]) hvpos

/-- Eigenvalue condition number $\kappa_j(t) = \|\mathbf{v}_j(t)\|_2 \|\mathbf{w}_j(t)\|_2$. -/
def eigCondNum {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) (b : ℂ)
    (lam : Fin (p1 n t + 1) → ℂ) (j : Fin (p1 n t + 1)) : ℝ :=
  ‖WithLp.toLp 2 (nonZeroRightEigVec n t b (lam j))‖ *
    ‖WithLp.toLp 2 (nonZeroLeftEigVec hn ht2 b lam j)‖

/-- The 2-norm of the spectral projection $P_j(t)$ equals $\kappa_j(t)$. -/
theorem l2_opNorm_spectralProj {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) (b : ℂ)
    (lam : Fin (p1 n t + 1) → ℂ) (j : Fin (p1 n t + 1)) :
    ‖spectralProj hn ht2 b lam j‖ = eigCondNum hn ht2 b lam j :=
  l2_opNorm_vecMulVec_star _ _

/-- Generalized condition number $\kappa_0^{(\ell)}(t) = \|\mathbf{v}_0^{(\ell, 1)}(t)\|_2
\|\mathbf{w}_0^{(\ell, d_0^{(\ell)}(t))}(t)\|_2$ (`eq:generalCN`). -/
def genCondNum {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) (b : ℂ)
    (lam : Fin (p1 n t + 1) → ℂ) (ℓ : Fin t) : ℝ :=
  ‖WithLp.toLp 2 (genRightEigVec n t (by omega) b ℓ 0)‖ *
    ‖WithLp.toLp 2 (genLeftEigVec hn ht2 b lam ℓ ⟨jordanBlockSize n t ℓ - 1,
      by have := jordanBlockSize_pos hn ht2 ℓ; omega⟩)‖

/-- The 2-norm of $\mathbf{v}_0^{(\ell, 1)}(t) \mathbf{w}_0^{(\ell, d_0^{(\ell)}(t))}(t)^\dagger$
equals $\kappa_0^{(\ell)}(t)$. -/
theorem l2_opNorm_genLeadTerm {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) (b : ℂ)
    (lam : Fin (p1 n t + 1) → ℂ) (ℓ : Fin t) :
    ‖Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ 0)
        (star (genLeftEigVec hn ht2 b lam ℓ ⟨jordanBlockSize n t ℓ - 1,
          by have := jordanBlockSize_pos hn ht2 ℓ; omega⟩))‖ =
      genCondNum hn ht2 b lam ℓ :=
  l2_opNorm_vecMulVec_star _ _

/-- Maximal generalized condition number
$\kappa_0(t) = \max_{\ell : d_0^{(\ell)}(t) = k_0(t)} \kappa_0^{(\ell)}(t)$. -/
def maxGenCondNum {n t : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (ht2 : t ≤ n - 2) (b : ℂ)
    (lam : Fin (p1 n t + 1) → ℂ) : ℝ :=
  Finset.sup' (Finset.univ.filter fun ℓ : Fin t ↦ jordanBlockSize n t ℓ = jordanIndex n t)
    (by
      obtain ⟨ℓ, hℓ⟩ := exists_jordanBlockSize_eq_jordanIndex (n := n) ht1
      exact ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hℓ⟩⟩)
    (genCondNum hn ht2 b lam)

/-- Triangle-inequality bound $\|N_0(t)\|_2 \le t \kappa_0(t)$. -/
theorem l2_opNorm_leadingZeroPoleMat_le {n t : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (ht2 : t ≤ n - 2)
    (b : ℂ) (lam : Fin (p1 n t + 1) → ℂ) :
    ‖leadingZeroPoleMat hn ht2 b lam‖ ≤ (t : ℝ) * maxGenCondNum hn ht1 ht2 b lam := by
  let S := Finset.univ.filter fun ℓ : Fin t ↦ jordanBlockSize n t ℓ = jordanIndex n t
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_jordanBlockSize_eq_jordanIndex (n := n) ht1
  have hℓ₀S : ℓ₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ₀, hℓ₀⟩
  have hgen_nn : 0 ≤ genCondNum hn ht2 b lam ℓ₀ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hmax_nonneg : 0 ≤ maxGenCondNum hn ht1 ht2 b lam :=
    hgen_nn.trans (Finset.le_sup' (genCondNum hn ht2 b lam) hℓ₀S)
  let term : Fin t → Matrix (Fin n) (Fin n) ℂ := fun ℓ ↦
    Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ 0)
      (star (genLeftEigVec hn ht2 b lam ℓ ⟨jordanBlockSize n t ℓ - 1,
        by have := jordanBlockSize_pos hn ht2 ℓ; omega⟩))
  have hlead : leadingZeroPoleMat hn ht2 b lam = ∑ ℓ ∈ S, term ℓ := by
    rw [leadingZeroPoleMat, ← Finset.sum_filter]
  rw [hlead]
  calc ‖∑ ℓ ∈ S, term ℓ‖
      ≤ ∑ ℓ ∈ S, genCondNum hn ht2 b lam ℓ :=
        (norm_sum_le S term).trans_eq
          (Finset.sum_congr rfl fun ℓ _ ↦ l2_opNorm_genLeadTerm hn ht2 b lam ℓ)
    _ ≤ ∑ _ℓ ∈ S, maxGenCondNum hn ht1 ht2 b lam :=
        Finset.sum_le_sum fun _ hℓ ↦ Finset.le_sup' (genCondNum hn ht2 b lam) hℓ
    _ = (S.card : ℝ) * maxGenCondNum hn ht1 ht2 b lam := by simp
    _ ≤ (t : ℝ) * maxGenCondNum hn ht1 ht2 b lam :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin t)) hmax_nonneg

private lemma csInf_eq_of_gt_mem_and_lt_notMem {S : Set ℝ} {L : ℝ}
    (hgt : ∀ C > L, C ∈ S) (hlt : ∀ C ∈ S, L ≤ C) : sInf S = L := by
  have hne : S.Nonempty := ⟨L + 1, hgt (L + 1) (by linarith)⟩
  have hbdd : BddBelow S := ⟨L, hlt⟩
  refine le_antisymm ?_ (le_csInf hne hlt)
  by_contra h; push Not at h
  linarith [csInf_le hbdd (hgt ((L + sInf S) / 2) (by linarith))]

private lemma pole_upper_of_rem {m : ℕ} {P : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {M₀ : Matrix (Fin m) (Fin m) ℂ} {g : ℂ → ℝ} {w : ℂ → ℂ} {r₀ B C : ℝ}
    (hr₀ : 0 < r₀) (hB : 0 ≤ B) (hC : ‖M₀‖ < C) (hw_le : ∀ z, ‖w z‖ ≤ r₀ → 0 ≤ g z)
    (hrem : ∀ z, w z ≠ 0 → ‖w z‖ ≤ r₀ → ‖P z‖ ≤ ‖M₀‖ * g z + B * ‖w z‖ * g z) :
    ∃ r > 0, ∀ z, w z ≠ 0 → ‖w z‖ ≤ r → ‖P z‖ ≤ C * g z := by
  have hε : 0 < C - ‖M₀‖ := sub_pos.mpr hC
  refine ⟨min r₀ ((C - ‖M₀‖) / (B + 1)), lt_min hr₀ (by positivity), fun z hw0 hwr ↦ ?_⟩
  have h1 := hrem z hw0 (hwr.trans (min_le_left _ _))
  have h2 : ‖w z‖ ≤ (C - ‖M₀‖) / (B + 1) := hwr.trans (min_le_right _ _)
  have hle1 : B / (B + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hBw : B * ‖w z‖ ≤ C - ‖M₀‖ := calc
    B * ‖w z‖ ≤ B * ((C - ‖M₀‖) / (B + 1)) := mul_le_mul_of_nonneg_left h2 hB
    _ = (B / (B + 1)) * (C - ‖M₀‖) := by ring
    _ ≤ 1 * (C - ‖M₀‖) := mul_le_mul_of_nonneg_right hle1 hε.le
    _ = C - ‖M₀‖ := one_mul _
  calc ‖P z‖ ≤ (‖M₀‖ + B * ‖w z‖) * g z := by linarith
    _ ≤ C * g z := mul_le_mul_of_nonneg_right (by linarith) (hw_le z (hwr.trans (min_le_left _ _)))

private lemma pole_lower_of_rem {m : ℕ} {P : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {M₀ : Matrix (Fin m) (Fin m) ℂ} {g : ℝ → ℝ} {r₀ B C r : ℝ} (zOf : ℝ → ℂ)
    (hr₀ : 0 < r₀) (hB : 0 ≤ B) (hC : C < ‖M₀‖) (hr : 0 < r)
    (hg_pos : ∀ ρ > 0, 0 < g ρ)
    (hrem : ∀ ρ > 0, ρ ≤ r₀ → ‖M₀‖ * g ρ - B * ρ * g ρ ≤ ‖P (zOf ρ)‖) :
    ∃ ρ > 0, ρ ≤ r ∧ C * g ρ < ‖P (zOf ρ)‖ := by
  have hε : 0 < ‖M₀‖ - C := sub_pos.mpr hC
  let ρ : ℝ := min r (min r₀ ((‖M₀‖ - C) / (2 * (B + 1))))
  have hρ : 0 < ρ := lt_min hr (lt_min hr₀ (by positivity))
  refine ⟨ρ, hρ, min_le_left _ _, ?_⟩
  have h2 : ρ ≤ (‖M₀‖ - C) / (2 * (B + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hlt1 : B / (2 * (B + 1)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hBρ : B * ρ < ‖M₀‖ - C := calc
    B * ρ ≤ B * ((‖M₀‖ - C) / (2 * (B + 1))) := mul_le_mul_of_nonneg_left h2 hB
    _ = (B / (2 * (B + 1))) * (‖M₀‖ - C) := by ring
    _ < 1 * (‖M₀‖ - C) := mul_lt_mul_of_pos_right hlt1 hε
    _ = ‖M₀‖ - C := one_mul _
  calc C * g ρ < (‖M₀‖ - B * ρ) * g ρ := mul_lt_mul_of_pos_right (by linarith) (hg_pos ρ hρ)
    _ = ‖M₀‖ * g ρ - B * ρ * g ρ := by ring
    _ ≤ ‖P (zOf ρ)‖ := hrem ρ hρ ((min_le_right _ _).trans (min_le_left _ _))

section Prop36

variable {n t : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (ht2 : t ≤ n - 2)
  {b δ : ℂ} (hδ : δ ≠ 0) (hc0 : c0Const n t b ≠ 0)
  (lam : Fin (p1 n t + 1) → ℂ) (hlam_inj : Function.Injective lam)
  (hlam_root : ∀ j, (eigenPoly n t b δ).IsRoot (lam j))

include hn ht2 hδ hc0 hlam_inj hlam_root

/-- Every simple nonzero eigenvalue condition number satisfies $\kappa_j(t) \ge 1$. -/
theorem one_le_eigCondNum (j : Fin (p1 n t + 1)) :
    1 ≤ eigCondNum hn ht2 b lam j := by
  have hdot := dotProduct_star_nonZeroLeftEigVec_nonZeroRightEigVec
    hn ht2 hδ hc0 lam hlam_inj hlam_root j j
  simp only [↓reduceIte] at hdot
  have h1 : (1 : ℝ) = ‖inner ℂ (WithLp.toLp 2 (nonZeroLeftEigVec hn ht2 b lam j))
      (WithLp.toLp 2 (nonZeroRightEigVec n t b (lam j)))‖ := by
    rw [inner_toLp_eq_dotProduct_star, hdot, norm_one]
  rw [h1, eigCondNum, mul_comm]
  exact norm_inner_le_norm _ _

/-- Every simple nonzero eigenvalue condition number is strictly positive. -/
theorem eigCondNum_pos (j : Fin (p1 n t + 1)) :
    0 < eigCondNum hn ht2 b lam j :=
  lt_of_lt_of_le zero_lt_one (one_le_eigCondNum hn ht2 hδ hc0 lam hlam_inj hlam_root j)

private lemma resolvent_remainder_bound_near_nonzero (j : Fin (p1 n t + 1)) :
    ∃ r₀ > 0, ∃ B ≥ 0, ∀ z : ℂ, z ≠ lam j → ‖z - lam j‖ ≤ r₀ →
      ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹ -
        (z - lam j)⁻¹ • spectralProj hn ht2 b lam j‖ ≤ B := by
  classical
  have hlam_ne0 : ∀ i, lam i ≠ 0 := fun i ↦ ne_zero_of_isRoot_eigenPoly hδ hc0 (hlam_root i)
  let S : Finset ℂ := insert 0 ((Finset.univ.erase j).image lam)
  let sep : ℝ := S.inf' (Finset.insert_nonempty _ _) fun w ↦ ‖lam j - w‖
  have hsep_pos : 0 < sep := by
    rw [Finset.lt_inf'_iff]; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · simpa using norm_pos_iff.mpr (hlam_ne0 j)
    · rcases Finset.mem_image.mp hw' with ⟨i, hi, rfl⟩
      exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
        (Finset.mem_erase.mp hi).1 (hlam_inj h.symm))
  let r₀ : ℝ := sep / 2
  have hr₀_pos : 0 < r₀ := by positivity
  let term0 : (ℓ : Fin t) → ℕ → Matrix (Fin n) (Fin n) ℂ := fun ℓ m ↦
    ∑ p : Fin (jordanBlockSize n t ℓ),
      if hp : p.1 + m < jordanBlockSize n t ℓ then
        Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ p.1)
          (star (genLeftEigVec hn ht2 b lam ℓ ⟨p.1 + m, hp⟩))
      else 0
  let B : ℝ :=
    (∑ ℓ : Fin t, ∑ m ∈ Finset.range (jordanBlockSize n t ℓ), (r₀ ^ (m + 1))⁻¹ * ‖term0 ℓ m‖) +
      ∑ i ∈ Finset.univ.erase j, r₀⁻¹ * ‖spectralProj hn ht2 b lam i‖
  refine ⟨r₀, hr₀_pos, B, by positivity, fun z hzj hzle ↦ ?_⟩
  have hdist : ∀ w ∈ S, r₀ ≤ ‖z - w‖ := fun w hw ↦ by
    have h1 : sep ≤ ‖lam j - w‖ := Finset.inf'_le (f := fun x ↦ ‖lam j - x‖) hw
    have htri : ‖lam j - w‖ ≤ ‖z - lam j‖ + ‖z - w‖ := by
      have := norm_add_le (lam j - z) (z - w)
      rwa [sub_add_sub_cancel, norm_sub_rev (lam j) z] at this
    linarith [show sep = 2 * r₀ by simp [r₀]; ring]
  have hz0 : z ≠ 0 := fun h ↦ by
    have := hdist 0 (Finset.mem_insert_self _ _); rw [h, sub_zero, norm_zero] at this; linarith
  have hzlam : ∀ i, z ≠ lam i := fun i ↦ by
    by_cases hij : i = j
    · exact hij ▸ hzj
    · intro h
      have := hdist (lam i) (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩, rfl⟩))
      rw [h, sub_self, norm_zero] at this; linarith
  have hsplit : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹ -
      (z - lam j)⁻¹ • spectralProj hn ht2 b lam j =
      (∑ ℓ : Fin t, ∑ m ∈ Finset.range (jordanBlockSize n t ℓ), (z ^ (m + 1))⁻¹ • term0 ℓ m) +
      ∑ i ∈ Finset.univ.erase j, (z - lam i)⁻¹ • spectralProj hn ht2 b lam i := by
    rw [resolvent_jordan_expansion hn ht2 hδ hc0 lam hlam_inj hlam_root hz0 hzlam,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [norm_smul, norm_inv, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (pow_pos hr₀_pos _) (pow_le_pow_left₀ hr₀_pos.le
        (by simpa using hdist 0 (Finset.mem_insert_self _ _)) _)) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [norm_smul, norm_inv]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ hr₀_pos (hdist (lam i) (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i, hi, rfl⟩)))) (norm_nonneg _)

/-- Proposition 3.6 (`eq:resolvent4`): upper resolvent bound near every simple nonzero eigenvalue
$\lambda_j$ for every $C > \kappa_j(t)$. -/
theorem resolvent_norm_bound_near_nonzero (j : Fin (p1 n t + 1)) {C : ℝ}
    (hC : eigCondNum hn ht2 b lam j < C) :
    ∃ r > 0, ∀ z : ℂ, z ≠ lam j → ‖z - lam j‖ ≤ r →
      ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖ ≤ C * ‖z - lam j‖⁻¹ := by
  obtain ⟨r₀, hr₀, B, hB, hrem⟩ :=
    resolvent_remainder_bound_near_nonzero hn ht2 hδ hc0 lam hlam_inj hlam_root j
  obtain ⟨r, hr, hbound⟩ := pole_upper_of_rem
    (P := fun z ↦ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹)
    (M₀ := spectralProj hn ht2 b lam j) (g := fun z ↦ ‖z - lam j‖⁻¹) (w := fun z ↦ z - lam j)
    hr₀ hB (by rwa [l2_opNorm_spectralProj]) (fun z _ ↦ inv_nonneg.mpr (norm_nonneg _))
    (fun z hw0 hwr ↦ by
      have hzj : z ≠ lam j := sub_ne_zero.mp hw0
      have h1 := hrem z hzj hwr
      have htri := norm_add_le ((z - lam j)⁻¹ • spectralProj hn ht2 b lam j)
        ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹ -
          (z - lam j)⁻¹ • spectralProj hn ht2 b lam j)
      rw [add_sub_cancel, norm_smul, norm_inv] at htri
      have hB1 : B = B * ‖z - lam j‖ * ‖z - lam j‖⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0), mul_one]
      have hcomm : ‖z - lam j‖⁻¹ * ‖spectralProj hn ht2 b lam j‖ =
          ‖spectralProj hn ht2 b lam j‖ * ‖z - lam j‖⁻¹ := mul_comm _ _
      linarith)
  exact ⟨r, hr, fun z hzj hzr ↦ hbound z (sub_ne_zero.mpr hzj) hzr⟩

/-- Sharpness of $\kappa_j(t)$ in Proposition 3.6 near $\lambda_j$. -/
theorem resolvent_norm_lower_near_nonzero (j : Fin (p1 n t + 1)) {C : ℝ}
    (hC : C < eigCondNum hn ht2 b lam j) {r : ℝ} (hr : 0 < r) :
    ∃ z : ℂ, z ≠ lam j ∧ ‖z - lam j‖ ≤ r ∧
      C * ‖z - lam j‖⁻¹ < ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖ := by
  obtain ⟨r₀, hr₀, B, hB, hrem⟩ :=
    resolvent_remainder_bound_near_nonzero hn ht2 hδ hc0 lam hlam_inj hlam_root j
  obtain ⟨ρ, hρ, hρr, hgt⟩ := pole_lower_of_rem
    (P := fun z ↦ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹)
    (M₀ := spectralProj hn ht2 b lam j) (g := fun x ↦ x⁻¹) (zOf := fun x ↦ lam j + (x : ℂ))
    hr₀ hB (by rwa [l2_opNorm_spectralProj]) hr (fun _ hx ↦ inv_pos.mpr hx)
    (fun x hx hxr₀ ↦ by
      have hnorm : ‖lam j + (x : ℂ) - lam j‖ = x := by
        rw [show lam j + (x : ℂ) - lam j = (x : ℂ) by ring, Complex.norm_real,
          Real.norm_of_nonneg hx.le]
      have hne : lam j + (x : ℂ) ≠ lam j := fun h ↦ by
        rw [h, sub_self, norm_zero] at hnorm; linarith
      have hxr₀' : ‖lam j + (x : ℂ) - lam j‖ ≤ r₀ := by rwa [hnorm]
      have h1 := hrem _ hne hxr₀'
      have hrev := norm_sub_norm_le ((lam j + (x : ℂ) - lam j)⁻¹ • spectralProj hn ht2 b lam j)
        ((lam j + (x : ℂ) - lam j)⁻¹ • spectralProj hn ht2 b lam j -
          ((lam j + (x : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹)
      rw [sub_sub_cancel, norm_sub_rev, norm_smul, norm_inv, hnorm] at hrev
      have hB1 : B * x * x⁻¹ = B := by rw [mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]
      have hcomm : x⁻¹ * ‖spectralProj hn ht2 b lam j‖ =
          ‖spectralProj hn ht2 b lam j‖ * x⁻¹ := mul_comm _ _
      linarith)
  have hnorm : ‖lam j + (ρ : ℂ) - lam j‖ = ρ := by
    rw [show lam j + (ρ : ℂ) - lam j = (ρ : ℂ) by ring, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
  refine ⟨lam j + (ρ : ℂ), fun h ↦ by rw [h, sub_self, norm_zero] at hnorm; linarith, ?_, ?_⟩
  · rwa [hnorm]
  · rwa [hnorm]

/-- Exact infimum in Proposition 3.6 near $\lambda_j$: $\inf C_j(t) = \kappa_j(t)$. -/
theorem sInf_resolvent_const_nonzero (j : Fin (p1 n t + 1)) :
    sInf {C : ℝ | 0 < C ∧ ∃ r > 0, ∀ z : ℂ, z ≠ lam j → ‖z - lam j‖ ≤ r →
      ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖ ≤ C * ‖z - lam j‖⁻¹} =
      eigCondNum hn ht2 b lam j := by
  refine csInf_eq_of_gt_mem_and_lt_notMem (fun C hC ↦ ?_) (fun C ⟨_, r, hr, hbound⟩ ↦ ?_)
  · exact ⟨lt_trans (eigCondNum_pos hn ht2 hδ hc0 lam hlam_inj hlam_root j) hC,
      resolvent_norm_bound_near_nonzero hn ht2 hδ hc0 lam hlam_inj hlam_root j hC⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨z, hzj, hzr, hgt⟩ :=
      resolvent_norm_lower_near_nonzero hn ht2 hδ hc0 lam hlam_inj hlam_root j hlt hr
    exact not_lt_of_ge (hbound z hzj hzr) hgt

include ht1

private lemma resolvent_remainder_bound_near_zero :
    ∃ r₀ > 0, ∃ B ≥ 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r₀ →
      ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹ -
        (z ^ jordanIndex n t)⁻¹ • leadingZeroPoleMat hn ht2 b lam‖ ≤
        B * ‖z‖ * ‖z‖ ^ (-(jordanIndex n t : ℤ)) := by
  classical
  have hlam_ne0 : ∀ j, lam j ≠ 0 := fun j ↦ ne_zero_of_isRoot_eigenPoly hδ hc0 (hlam_root j)
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_jordanBlockSize_eq_jordanIndex (n := n) ht1
  have hk₀_pos : 1 ≤ jordanIndex n t := hℓ₀ ▸ jordanBlockSize_pos hn ht2 ℓ₀
  have hne_fin : (Finset.univ : Finset (Fin (p1 n t + 1))).Nonempty :=
    ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  let sep : ℝ := Finset.univ.inf' hne_fin fun j ↦ ‖lam j‖
  have hsep_pos : 0 < sep := (Finset.lt_inf'_iff _).mpr fun j _ ↦ norm_pos_iff.mpr (hlam_ne0 j)
  let r₀ : ℝ := min 1 (sep / 2)
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (by positivity)
  let term0 : (ℓ : Fin t) → ℕ → Matrix (Fin n) (Fin n) ℂ := fun ℓ m ↦
    ∑ p : Fin (jordanBlockSize n t ℓ),
      if hp : p.1 + m < jordanBlockSize n t ℓ then
        Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ p.1)
          (star (genLeftEigVec hn ht2 b lam ℓ ⟨p.1 + m, hp⟩))
      else 0
  let B : ℝ :=
    (∑ ℓ : Fin t, ∑ m ∈ Finset.range (min (jordanBlockSize n t ℓ) (jordanIndex n t - 1)),
      ‖term0 ℓ m‖) +
    ∑ j : Fin (p1 n t + 1), (sep / 2)⁻¹ * ‖spectralProj hn ht2 b lam j‖
  refine ⟨r₀, hr₀_pos, B, by positivity, fun z hz0 hzr ↦ ?_⟩
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hzle1 : ‖z‖ ≤ 1 := hzr.trans (min_le_left _ _)
  have hzlam_ge : ∀ j, sep / 2 ≤ ‖z - lam j‖ := fun j ↦ by
    have h1 : sep ≤ ‖lam j‖ := Finset.inf'_le (f := fun i ↦ ‖lam i‖) (Finset.mem_univ j)
    have htri : ‖lam j‖ ≤ ‖z‖ + ‖z - lam j‖ := by
      simpa [norm_sub_rev] using norm_add_le z (lam j - z)
    have h2 : ‖z‖ ≤ sep / 2 := hzr.trans (min_le_right _ _)
    linarith
  have hzlam : ∀ j, z ≠ lam j := fun j h ↦ by
    have := hzlam_ge j; rw [h, sub_self, norm_zero] at this; linarith
  have hlead_term (ℓ : Fin t) :
      ∑ m ∈ Finset.range (jordanBlockSize n t ℓ), (z ^ (m + 1))⁻¹ • term0 ℓ m =
        (if jordanBlockSize n t ℓ = jordanIndex n t then
          (z ^ jordanIndex n t)⁻¹ •
            Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ 0)
              (star (genLeftEigVec hn ht2 b lam ℓ ⟨jordanBlockSize n t ℓ - 1,
                by have := jordanBlockSize_pos hn ht2 ℓ; omega⟩))
        else 0) +
        ∑ m ∈ Finset.range (min (jordanBlockSize n t ℓ) (jordanIndex n t - 1)),
          (z ^ (m + 1))⁻¹ • term0 ℓ m := by
    have hle := jordanBlockSize_le_jordanIndex n t ℓ
    by_cases heq : jordanBlockSize n t ℓ = jordanIndex n t
    · simp only [heq, ↓reduceIte, show min (jordanIndex n t) (jordanIndex n t - 1) =
        jordanIndex n t - 1 from min_eq_right (by omega)]
      have hsum_split : ∑ m ∈ Finset.range (jordanIndex n t), (z ^ (m + 1))⁻¹ • term0 ℓ m =
          ∑ m ∈ Finset.range (jordanIndex n t - 1), (z ^ (m + 1))⁻¹ • term0 ℓ m +
            (z ^ jordanIndex n t)⁻¹ • term0 ℓ (jordanIndex n t - 1) := by
        conv_lhs => rw [show jordanIndex n t = (jordanIndex n t - 1) + 1 by omega]
        rw [Finset.sum_range_succ, show (jordanIndex n t - 1) + 1 = jordanIndex n t by omega]
      rw [hsum_split, add_comm]; congr 2
      dsimp only [term0]
      let p₀ : Fin (jordanBlockSize n t ℓ) := ⟨0, by omega⟩
      rw [Finset.sum_eq_single p₀]
      · have hlt0 : p₀.1 + (jordanIndex n t - 1) < jordanBlockSize n t ℓ := by simp [p₀]; omega
        simp only [hlt0, ↓reduceDIte]
        have hidx : (⟨p₀.1 + (jordanIndex n t - 1), hlt0⟩ : Fin (jordanBlockSize n t ℓ)) =
            ⟨jordanIndex n t - 1, by omega⟩ := Fin.ext (by simp [p₀])
        rw [hidx]
      · intro p _ hp0
        have hp_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h ↦ hp0 (Fin.ext h)
        have hnlt : ¬ (p.1 + (jordanIndex n t - 1) < jordanBlockSize n t ℓ) := by omega
        simp [hnlt]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [heq, ↓reduceIte, zero_add,
        show min (jordanBlockSize n t ℓ) (jordanIndex n t - 1) = jordanBlockSize n t ℓ from
          min_eq_left (by omega)]
  have hsplit : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹ -
      (z ^ jordanIndex n t)⁻¹ • leadingZeroPoleMat hn ht2 b lam =
      (∑ ℓ : Fin t, ∑ m ∈ Finset.range (min (jordanBlockSize n t ℓ) (jordanIndex n t - 1)),
        (z ^ (m + 1))⁻¹ • term0 ℓ m) +
      ∑ j : Fin (p1 n t + 1), (z - lam j)⁻¹ • spectralProj hn ht2 b lam j := by
    rw [resolvent_jordan_expansion hn ht2 hδ hc0 lam hlam_inj hlam_root hz0 hzlam]
    have hsum_lead : ∑ ℓ : Fin t, ∑ m ∈ Finset.range (jordanBlockSize n t ℓ),
        (z ^ (m + 1))⁻¹ • term0 ℓ m =
        (∑ ℓ : Fin t, if jordanBlockSize n t ℓ = jordanIndex n t then
          (z ^ jordanIndex n t)⁻¹ •
            Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ 0)
              (star (genLeftEigVec hn ht2 b lam ℓ ⟨jordanBlockSize n t ℓ - 1,
                by have := jordanBlockSize_pos hn ht2 ℓ; omega⟩))
        else 0) +
        ∑ ℓ : Fin t, ∑ m ∈ Finset.range (min (jordanBlockSize n t ℓ) (jordanIndex n t - 1)),
          (z ^ (m + 1))⁻¹ • term0 ℓ m := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ _ ↦ hlead_term ℓ
    rw [hsum_lead, leadingZeroPoleMat, Finset.smul_sum]
    have hlead_eq : ∑ ℓ : Fin t, (if jordanBlockSize n t ℓ = jordanIndex n t then
        (z ^ jordanIndex n t)⁻¹ •
          Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ 0)
            (star (genLeftEigVec hn ht2 b lam ℓ ⟨jordanBlockSize n t ℓ - 1,
              by have := jordanBlockSize_pos hn ht2 ℓ; omega⟩))
        else 0) = ∑ ℓ : Fin t, (z ^ jordanIndex n t)⁻¹ •
        (if jordanBlockSize n t ℓ = jordanIndex n t then
          Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ 0)
            (star (genLeftEigVec hn ht2 b lam ℓ ⟨jordanBlockSize n t ℓ - 1,
              by have := jordanBlockSize_pos hn ht2 ℓ; omega⟩))
        else 0) := Finset.sum_congr rfl fun ℓ _ ↦ by
      by_cases h : jordanBlockSize n t ℓ = jordanIndex n t
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte, smul_zero]
    rw [hlead_eq]; abel
  have hzpow_factor : ‖z‖ * ‖z‖ ^ (-(jordanIndex n t : ℤ)) = (‖z‖ ^ (jordanIndex n t - 1))⁻¹ := by
    set k := jordanIndex n t - 1
    have hk : jordanIndex n t = k + 1 := by omega
    rw [hk, _root_.zpow_neg, zpow_natCast, pow_succ', mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hzpos.ne', one_mul]
  have hpow_le (m : ℕ) (hm : m < jordanIndex n t - 1) :
      (‖z‖ ^ (m + 1))⁻¹ ≤ ‖z‖ * ‖z‖ ^ (-(jordanIndex n t : ℤ)) := by
    rw [hzpow_factor]
    exact inv_anti₀ (pow_pos hzpos _) (pow_le_pow_of_le_one hzpos.le hzle1 (by omega))
  have hone_le : (1 : ℝ) ≤ ‖z‖ * ‖z‖ ^ (-(jordanIndex n t : ℤ)) := by
    rw [hzpow_factor]
    exact (one_le_inv₀ (pow_pos hzpos _)).mpr (pow_le_one₀ hzpos.le hzle1)
  rw [hsplit, add_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
    rw [Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hm_lt : m < jordanIndex n t - 1 :=
      lt_of_lt_of_le (Finset.mem_range.mp hm) (min_le_right _ _)
    rw [norm_smul, norm_inv, norm_pow, mul_assoc, mul_comm ‖term0 ℓ m‖]
    exact mul_le_mul_of_nonneg_right (hpow_le m hm_lt) (norm_nonneg _)
  · rw [Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, norm_inv, mul_assoc]
    have h1 : ‖z - lam j‖⁻¹ * ‖spectralProj hn ht2 b lam j‖ ≤
        (sep / 2)⁻¹ * ‖spectralProj hn ht2 b lam j‖ :=
      mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (hzlam_ge j)) (norm_nonneg _)
    calc ‖z - lam j‖⁻¹ * ‖spectralProj hn ht2 b lam j‖
        ≤ (sep / 2)⁻¹ * ‖spectralProj hn ht2 b lam j‖ * 1 := by linarith
      _ ≤ (sep / 2)⁻¹ * ‖spectralProj hn ht2 b lam j‖ * (‖z‖ * ‖z‖ ^ (-(jordanIndex n t : ℤ))) :=
          mul_le_mul_of_nonneg_left hone_le (by positivity)

/-- Sharp Proposition 3.6 near $\lambda_0 = 0$: upper resolvent bound with exact exponent
$-k_0(t)$ for every $C > \|N_0(t)\|_2$ (hence in particular for every $C > t \kappa_0(t)$). -/
theorem resolvent_norm_bound_near_zero_sharp {C : ℝ}
    (hC : ‖leadingZeroPoleMat hn ht2 b lam‖ < C) :
    ∃ r > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r →
      ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖ ≤
        C * ‖z‖ ^ (-(jordanIndex n t : ℤ)) := by
  obtain ⟨r₀, hr₀, B, hB, hrem⟩ :=
    resolvent_remainder_bound_near_zero hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root
  exact pole_upper_of_rem
    (P := fun z ↦ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹)
    (M₀ := leadingZeroPoleMat hn ht2 b lam) (g := fun z ↦ ‖z‖ ^ (-(jordanIndex n t : ℤ)))
    (w := fun z ↦ z) hr₀ hB hC (fun z _ ↦ zpow_nonneg (norm_nonneg z) _)
    (fun z hz0 hzr ↦ by
      have h1 := hrem z hz0 hzr
      have htri := norm_add_le ((z ^ jordanIndex n t)⁻¹ • leadingZeroPoleMat hn ht2 b lam)
        ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹ -
          (z ^ jordanIndex n t)⁻¹ • leadingZeroPoleMat hn ht2 b lam)
      rw [add_sub_cancel, norm_smul, norm_inv, norm_pow, ← zpow_natCast, ← _root_.zpow_neg] at htri
      have hcomm : ‖z‖ ^ (-(jordanIndex n t : ℤ)) * ‖leadingZeroPoleMat hn ht2 b lam‖ =
          ‖leadingZeroPoleMat hn ht2 b lam‖ * ‖z‖ ^ (-(jordanIndex n t : ℤ)) := mul_comm _ _
      linarith)

/-- Sharpness of $\|N_0(t)\|_2$ near $\lambda_0 = 0$ for exponent $-k_0(t)$. -/
theorem resolvent_norm_lower_near_zero_sharp {C : ℝ}
    (hC : C < ‖leadingZeroPoleMat hn ht2 b lam‖) {r : ℝ} (hr : 0 < r) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ ≤ r ∧
      C * ‖z‖ ^ (-(jordanIndex n t : ℤ)) <
        ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖ := by
  obtain ⟨r₀, hr₀, B, hB, hrem⟩ :=
    resolvent_remainder_bound_near_zero hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root
  obtain ⟨ρ, hρ, hρr, hgt⟩ := pole_lower_of_rem
    (P := fun z ↦ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹)
    (M₀ := leadingZeroPoleMat hn ht2 b lam) (g := fun x ↦ x ^ (-(jordanIndex n t : ℤ)))
    (zOf := fun x ↦ (x : ℂ)) hr₀ hB hC hr (fun _ hx ↦ zpow_pos hx _)
    (fun x hx hxr₀ ↦ by
      have hnorm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
      have hne : (x : ℂ) ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnorm; linarith
      have hxr₀' : ‖(x : ℂ)‖ ≤ r₀ := by rwa [hnorm]
      have h1 := hrem _ hne hxr₀'
      have hrev := norm_sub_norm_le (((x : ℂ) ^ jordanIndex n t)⁻¹ •
          leadingZeroPoleMat hn ht2 b lam)
        ((((x : ℂ) ^ jordanIndex n t)⁻¹ • leadingZeroPoleMat hn ht2 b lam) -
          ((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹)
      rw [sub_sub_cancel, norm_sub_rev, norm_smul, norm_inv, norm_pow, hnorm, ← zpow_natCast,
        ← _root_.zpow_neg] at hrev
      rw [hnorm] at h1
      have hcomm : x ^ (-(jordanIndex n t : ℤ)) * ‖leadingZeroPoleMat hn ht2 b lam‖ =
          ‖leadingZeroPoleMat hn ht2 b lam‖ * x ^ (-(jordanIndex n t : ℤ)) := mul_comm _ _
      linarith)
  have hnorm : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]
  refine ⟨(ρ : ℂ), fun h ↦ by rw [h, norm_zero] at hnorm; linarith, ?_, ?_⟩
  · rwa [hnorm]
  · rwa [hnorm]

/-- Exact infimal constant near $\lambda_0 = 0$ for the sharp exponent $-k_0(t)$:
$\inf C = \|N_0(t)\|_2 \le t \kappa_0(t)$. -/
theorem sInf_resolvent_const_zero_sharp :
    sInf {C : ℝ | 0 < C ∧ ∃ r > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r →
      ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖ ≤
        C * ‖z‖ ^ (-(jordanIndex n t : ℤ))} =
      ‖leadingZeroPoleMat hn ht2 b lam‖ := by
  have hpos : 0 < ‖leadingZeroPoleMat hn ht2 b lam‖ :=
    norm_pos_iff.mpr (leadingZeroPoleMat_ne_zero hn ht2 hδ hc0 lam hlam_inj hlam_root ht1)
  refine csInf_eq_of_gt_mem_and_lt_notMem (fun C hC ↦ ?_) (fun C ⟨_, r, hr, hbound⟩ ↦ ?_)
  · exact ⟨lt_trans hpos hC,
      resolvent_norm_bound_near_zero_sharp hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root hC⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨z, hz0, hzr, hgt⟩ :=
      resolvent_norm_lower_near_zero_sharp hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root hlt hr
    exact not_lt_of_ge (hbound z hz0 hzr) hgt

/-- Proposition 3.6 (`eq:resolvent3`): for the paper's exponent $-(n + t + 1)/(t + 1) < -k_0(t)$,
every $C > 0$ holds on a sufficiently small punctured disk around $0$. -/
theorem resolvent_norm_bound_near_zero_paper {C : ℝ} (hC : 0 < C) :
    ∃ r > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r →
      ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖ ≤
        C * ‖z‖ ^ (-(((n + t + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ))) := by
  set α : ℝ := ((n + t + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)
  set θ : ℝ := α - (jordanIndex n t : ℝ)
  have hθ : 0 < θ := sub_pos.mpr (jordanIndex_lt_bound n t)
  set C₁ : ℝ := ‖leadingZeroPoleMat hn ht2 b lam‖ + 1
  have hC₁_pos : 0 < C₁ := by positivity
  obtain ⟨r₁, hr₁, hbound₁⟩ :=
    resolvent_norm_bound_near_zero_sharp hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root
      (show ‖leadingZeroPoleMat hn ht2 b lam‖ < C₁ by linarith)
  let r₂ : ℝ := (C / C₁) ^ θ⁻¹
  have hr₂ : 0 < r₂ := Real.rpow_pos_of_pos (div_pos hC hC₁_pos) _
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz0 hzr ↦ ?_⟩
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h1 := hbound₁ z hz0 (hzr.trans (min_le_left _ _))
  have h2 : ‖z‖ ^ θ ≤ C / C₁ :=
    (Real.rpow_le_rpow hzpos.le (hzr.trans (min_le_right _ _)) hθ.le).trans_eq
      (Real.rpow_inv_rpow (div_pos hC hC₁_pos).le hθ.ne')
  have hpow : ‖z‖ ^ (-(jordanIndex n t : ℤ)) = ‖z‖ ^ θ * ‖z‖ ^ (-α) := by
    rw [← Real.rpow_add hzpos, ← Real.rpow_intCast]
    exact congrArg (‖z‖ ^ ·) (by push_cast; dsimp [θ]; ring)
  calc ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖
      ≤ C₁ * ‖z‖ ^ (-(jordanIndex n t : ℤ)) := h1
    _ = (C₁ * ‖z‖ ^ θ) * ‖z‖ ^ (-α) := by rw [hpow]; ring
    _ ≤ C * ‖z‖ ^ (-α) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀' hC₁_pos).mp h2) (Real.rpow_nonneg hzpos.le _)

/-- Exact infimal constant for eq. `(3.23)` (`eq:resolvent3`) with exponent
$-(n + t + 1)/(t + 1)$: the infimum is $0$. -/
theorem sInf_resolvent_const_zero_paper :
    sInf {C : ℝ | 0 < C ∧ ∃ r > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r →
      ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖ ≤
        C * ‖z‖ ^ (-(((n + t + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)))} = 0 := by
  have hset : {C : ℝ | 0 < C ∧ ∃ r > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r →
      ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖ ≤
        C * ‖z‖ ^ (-(((n + t + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)))} = Set.Ioi 0 :=
    Set.ext fun C ↦
      ⟨And.left, fun hC ↦
        ⟨hC, resolvent_norm_bound_near_zero_paper hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root hC⟩⟩
  rw [hset, csInf_Ioi]

end Prop36

end ResolventBounds

end Papers.arxiv_2411_06472

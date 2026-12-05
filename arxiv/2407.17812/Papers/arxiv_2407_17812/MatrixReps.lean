module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Moeckel, "Partially rigid motions
   in the n-body problem", arXiv:2407.17812 (v1), https://arxiv.org/abs/2407.17812. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NBody.WintnerConley
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Reduced Matrix Representatives, Gram Matrices, and Force Matrix

Algebraic framework for the Lagrange–Albouy–Chenciner reduced $n$-body equations: the
translation-invariant hyperplane $\Delta^* = L^\perp$, canonical symmetric and antisymmetric matrix
representatives (Lemma 1), Gram matrices $B, C, D, G, R$, the gravitational force matrix $A(q)$
(`-Dynamics.wintnerConleyMatrix`), and replacement identities on $\Delta^*$.

## Main declarations

- `Papers.arxiv_2407_17812.deltaStar`, `Papers.arxiv_2407_17812.eVec`,
  `Papers.arxiv_2407_17812.MatrixEquivOnDeltaStar`: the hyperplane $\Delta^* = \{u \in
  \mathbb{R}^n : \sum_i u_i = 0\}$, difference basis vectors $e_{ij} = e_i - e_j$, and bilinear
  equivalence on $\Delta^*$.
- `Papers.arxiv_2407_17812.symmRep`, `Papers.arxiv_2407_17812.skewRep`,
  `Papers.arxiv_2407_17812.existsUnique_symmRep_equivOnDeltaStar`,
  `Papers.arxiv_2407_17812.existsUnique_skewRep_equivOnDeltaStar`: canonical zero-diagonal
  symmetric and zero-last-border antisymmetric representatives (Lemma 1).
- `Papers.arxiv_2407_17812.gramB`, `Papers.arxiv_2407_17812.gramC`,
  `Papers.arxiv_2407_17812.gramD`, `Papers.arxiv_2407_17812.gramG`,
  `Papers.arxiv_2407_17812.gramR`: configuration and velocity Gram matrices and their symmetric /
  antisymmetric splitting.
- `Papers.arxiv_2407_17812.coordB`, `Papers.arxiv_2407_17812.coordG`,
  `Papers.arxiv_2407_17812.coordD`, `Papers.arxiv_2407_17812.coordRho`: standard reduced
  coordinates $b_{ij}, g_{ij}, d_{ij}, \rho_{ij}$.
- `Papers.arxiv_2407_17812.albouyChencinerA`,
  `Papers.arxiv_2407_17812.sum_albouyChencinerA_eq_zero`,
  `Papers.arxiv_2407_17812.newtonianGrad_eq_sum_albouyChencinerA`: gravitational force matrix
  $A(q) = -W(m, q)$, column-sum identity $L^T A = 0$, and matrix form of Newton's equations.

## Source correspondence

From `Unhinged8.tex` (`arXiv:2407.17812v1`):
- Section 2 (`Unhinged8.tex:287-306`): `gramB`, `gramC`, `gramD`, `gramG`, `gramR`,
  `albouyChencinerA`, `sum_albouyChencinerA_eq_zero`, `newtonianGrad_eq_sum_albouyChencinerA`.
- `\label{lemma_reps}` (`Unhinged8.tex:323-334`): `deltaStar`, `MatrixEquivOnDeltaStar`,
  `symmRep`, `skewRep`, `existsUnique_symmRep_equivOnDeltaStar`,
  `existsUnique_skewRep_equivOnDeltaStar`.
- Example (`Unhinged8.tex:338-342`): `eVec_dotProduct_gramB_eVec`, `symmRep_gramB_apply`.
- Standard coordinates (`Unhinged8.tex:346-347`): `coordB`, `coordG`, `coordD`, `coordRho`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_17812

open Dynamics

open scoped InnerProductSpace Matrix

/-! ### Hyperplane $\Delta^*$, difference vectors, and equivalence of matrices -/

section DeltaStar

variable {n : ℕ}

/-- The $(n-1)$-dimensional hyperplane $\Delta^* = \{u \in \mathbb{R}^n : \sum_i u_i = 0\} =
L^\perp$. -/
def deltaStar (n : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := { u : Fin n → ℝ | ∑ i, u i = 0 }
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hu hv ⊢
    rw [hu, hv, add_zero]
  zero_mem' := by simp
  smul_mem' c {u} hu := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hu ⊢
    rw [hu, mul_zero]

lemma mem_deltaStar_iff {u : Fin n → ℝ} : u ∈ deltaStar n ↔ ∑ i, u i = 0 := Iff.rfl

/-- Difference basis vector $e_{ij} = e_i - e_j \in \mathbb{R}^n$. -/
def eVec (i j : Fin n) : Fin n → ℝ :=
  Pi.single i 1 - Pi.single j 1

lemma eVec_def (i j : Fin n) : eVec i j = Pi.single i 1 - Pi.single j 1 := by rfl

@[simp, grind =]
lemma eVec_apply (i j k : Fin n) :
    eVec i j k = (if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0) := by
  simp [eVec, Pi.single_apply, eq_comm]

@[simp]
lemma eVec_self (i : Fin n) : eVec i i = 0 := by
  simp [eVec]

lemma eVec_mem_deltaStar (i j : Fin n) : eVec i j ∈ deltaStar n := by
  rw [mem_deltaStar_iff]
  simp only [eVec, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, sub_self]

/-- Any $u \in \Delta^*$ expands as $u = \sum_i u_i e_{ik}$ for any reference index $k$. -/
lemma eq_sum_smul_eVec_of_mem_deltaStar {u : Fin n → ℝ} (hu : u ∈ deltaStar n) (k : Fin n) :
    u = ∑ i : Fin n, u i • eVec i k := by
  rw [mem_deltaStar_iff] at hu
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eVec_apply, mul_sub,
    Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin n, u i * (if j = i then (1 : ℝ) else 0) = u j := by
    simp
  have h2 : ∑ i : Fin n, u i * (if j = k then (1 : ℝ) else 0) =
      (∑ i : Fin n, u i) * (if j = k then 1 else 0) := by
    rw [Finset.sum_mul]
  rw [h1, h2, hu, zero_mul, sub_zero]

/-- Two $n \times n$ matrices are equivalent on $\Delta^*$ if they induce the same bilinear form on
$\Delta^*$. -/
def MatrixEquivOnDeltaStar (M N : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ u ∈ deltaStar n, ∀ v ∈ deltaStar n, u ⬝ᵥ M *ᵥ v = u ⬝ᵥ N *ᵥ v

lemma matrixEquivOnDeltaStar_def (M N : Matrix (Fin n) (Fin n) ℝ) :
    MatrixEquivOnDeltaStar M N =
      (∀ u ∈ deltaStar n, ∀ v ∈ deltaStar n, u ⬝ᵥ M *ᵥ v = u ⬝ᵥ N *ᵥ v) := by rfl

lemma matrixEquivOnDeltaStar_refl (M : Matrix (Fin n) (Fin n) ℝ) :
    MatrixEquivOnDeltaStar M M := fun _ _ _ _ ↦ rfl

lemma matrixEquivOnDeltaStar_symm {M N : Matrix (Fin n) (Fin n) ℝ}
    (h : MatrixEquivOnDeltaStar M N) : MatrixEquivOnDeltaStar N M :=
  fun u hu v hv ↦ (h u hu v hv).symm

lemma matrixEquivOnDeltaStar_trans {M N P : Matrix (Fin n) (Fin n) ℝ}
    (h1 : MatrixEquivOnDeltaStar M N) (h2 : MatrixEquivOnDeltaStar N P) :
    MatrixEquivOnDeltaStar M P :=
  fun u hu v hv ↦ (h1 u hu v hv).trans (h2 u hu v hv)

/-- Bilinear expansion of $e_{ij}^T M e_{kl}$ in terms of matrix entries. -/
lemma eVec_dotProduct_mulVec_eVec (M : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :
    eVec i j ⬝ᵥ M *ᵥ eVec k l = M i k - M i l - M j k + M j l := by
  simp only [dotProduct, Matrix.mulVec, eVec_apply]
  have hrow : ∀ a : Fin n,
      (∑ b : Fin n, M a b * ((if b = k then (1 : ℝ) else 0) - (if b = l then 1 else 0))) =
        M a k - M a l := by
    intro a
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hrow]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Canonical last index `n - 1` for `[NeZero n]`. -/
def lastIdx (n : ℕ) [NeZero n] : Fin n :=
  ⟨n - 1, Nat.pred_lt (NeZero.ne n)⟩

lemma lastIdx_def (n : ℕ) [NeZero n] :
    lastIdx n = ⟨n - 1, Nat.pred_lt (NeZero.ne n)⟩ := by rfl

end DeltaStar

/-! ### Lemma 1: Canonical symmetric and antisymmetric matrix representatives -/

section CanonicalReps

variable {n : ℕ}

/-- Canonical zero-diagonal symmetric representative $\hat{B}$ of a matrix $B$:
$\hat{B}_{ij} = B_{ij} - \frac{1}{2}(B_{ii} + B_{jj})$. -/
noncomputable def symmRep (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ B i j - (1 / 2 : ℝ) * (B i i + B j j)

lemma symmRep_def (B : Matrix (Fin n) (Fin n) ℝ) :
    symmRep B = Matrix.of fun i j ↦ B i j - (1 / 2 : ℝ) * (B i i + B j j) := by rfl

lemma symmRep_apply (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    symmRep B i j = B i j - (1 / 2 : ℝ) * (B i i + B j j) := by rfl

@[simp]
lemma symmRep_diag (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    symmRep B i i = 0 := by
  simp only [symmRep_apply]
  ring

lemma symmRep_isSymm {B : Matrix (Fin n) (Fin n) ℝ} (hB : Bᵀ = B) :
    (symmRep B)ᵀ = symmRep B := by
  ext i j
  simp only [Matrix.transpose_apply, symmRep_apply]
  have hij : B j i = B i j := congrFun (congrFun hB i) j
  rw [hij]
  ring

lemma eVec_dotProduct_symm_eVec {B : Matrix (Fin n) (Fin n) ℝ} (hB : Bᵀ = B) (i j : Fin n) :
    eVec i j ⬝ᵥ B *ᵥ eVec i j = B i i + B j j - 2 * B i j := by
  rw [eVec_dotProduct_mulVec_eVec]
  have hji : B j i = B i j := congrFun (congrFun hB i) j
  rw [hji]
  ring

lemma symmRep_apply_eq_neg_half_eVec {B : Matrix (Fin n) (Fin n) ℝ} (hB : Bᵀ = B) (i j : Fin n) :
    symmRep B i j = -(1 / 2 : ℝ) * (eVec i j ⬝ᵥ B *ᵥ eVec i j) := by
  rw [eVec_dotProduct_symm_eVec hB, symmRep_apply]
  ring

lemma symmRep_equivOnDeltaStar (B : Matrix (Fin n) (Fin n) ℝ) :
    MatrixEquivOnDeltaStar (symmRep B) B := by
  intro u hu v hv
  rw [mem_deltaStar_iff] at hu hv
  simp only [dotProduct, Matrix.mulVec, symmRep_apply]
  have hrhs : ∀ i : Fin n,
      ∑ j : Fin n, (B i j - (1 / 2 : ℝ) * (B i i + B j j)) * v j =
        (∑ j : Fin n, B i j * v j) - (1 / 2 : ℝ) * ∑ j : Fin n, B j j * v j := by
    intro i
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_add]
    have h1 : ∑ j : Fin n, (1 / 2 : ℝ) * B i i * v j = 0 := by
      rw [← Finset.mul_sum, hv, mul_zero]
    have h2 : ∑ j : Fin n, (1 / 2 : ℝ) * B j j * v j =
        (1 / 2 : ℝ) * ∑ j : Fin n, B j j * v j := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    linarith
  simp_rw [hrhs]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hlast : ∑ i : Fin n, u i * ((1 / 2 : ℝ) * ∑ j : Fin n, B j j * v j) = 0 := by
    rw [← Finset.sum_mul, hu, zero_mul]
  rw [hlast, sub_zero]

/-- **Lemma 1 (symmetric part)**: every symmetric $n \times n$ matrix is equivalent on $\Delta^*$
to a unique symmetric matrix with zero diagonal. -/
theorem existsUnique_symmRep_equivOnDeltaStar {B : Matrix (Fin n) (Fin n) ℝ} (hB : Bᵀ = B) :
    ∃! B' : Matrix (Fin n) (Fin n) ℝ,
      B'ᵀ = B' ∧ (∀ i, B' i i = 0) ∧ MatrixEquivOnDeltaStar B' B := by
  refine ⟨symmRep B, ⟨symmRep_isSymm hB, symmRep_diag B, symmRep_equivOnDeltaStar B⟩, ?_⟩
  rintro B' ⟨hB'sym, hB'diag, hB'eq⟩
  ext i j
  have heq : eVec i j ⬝ᵥ B' *ᵥ eVec i j = eVec i j ⬝ᵥ B *ᵥ eVec i j :=
    hB'eq (eVec i j) (eVec_mem_deltaStar i j) (eVec i j) (eVec_mem_deltaStar i j)
  rw [eVec_dotProduct_symm_eVec hB'sym, hB'diag i, hB'diag j, zero_add, zero_sub] at heq
  rw [symmRep_apply_eq_neg_half_eVec hB, ← heq]
  ring

/-- Canonical antisymmetric representative $\hat{R}$ of a matrix $R$ with zero last row and
column: $\hat{R}_{ij} = R_{ij} - R_{i,n-1} - R_{n-1,j}$. -/
def skewRep [NeZero n] (R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ R i j - R i (lastIdx n) - R (lastIdx n) j

lemma skewRep_def [NeZero n] (R : Matrix (Fin n) (Fin n) ℝ) :
    skewRep R = Matrix.of fun i j ↦ R i j - R i (lastIdx n) - R (lastIdx n) j := by rfl

lemma skewRep_apply [NeZero n] (R : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    skewRep R i j = R i j - R i (lastIdx n) - R (lastIdx n) j := by rfl

lemma skew_diag_eq_zero {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ = -R) (i : Fin n) :
    R i i = 0 := by
  have h : R i i = -R i i := by simpa using congrFun (congrFun hR i) i
  linarith

lemma skewRep_isSkew [NeZero n] {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ = -R) :
    (skewRep R)ᵀ = -skewRep R := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewRep_apply]
  have h1 : R j i = -R i j := by simpa using congrFun (congrFun hR i) j
  have h2 : R j (lastIdx n) = -R (lastIdx n) j := by
    simpa using congrFun (congrFun hR (lastIdx n)) j
  have h3 : R (lastIdx n) i = -R i (lastIdx n) := by
    simpa using congrFun (congrFun hR i) (lastIdx n)
  rw [h1, h2, h3]
  ring

@[simp]
lemma skewRep_last_right [NeZero n] {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ = -R) (i : Fin n) :
    skewRep R i (lastIdx n) = 0 := by
  simp only [skewRep_apply, skew_diag_eq_zero hR, sub_self]

@[simp]
lemma skewRep_last_left [NeZero n] {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ = -R) (j : Fin n) :
    skewRep R (lastIdx n) j = 0 := by
  simp only [skewRep_apply, skew_diag_eq_zero hR, sub_zero, sub_self]

lemma eVec_dotProduct_skew_eVec_last [NeZero n] {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ = -R)
    (i j : Fin n) :
    eVec i (lastIdx n) ⬝ᵥ R *ᵥ eVec j (lastIdx n) = skewRep R i j := by
  rw [eVec_dotProduct_mulVec_eVec, skew_diag_eq_zero hR, skewRep_apply, add_zero]

lemma skewRep_equivOnDeltaStar [NeZero n] (R : Matrix (Fin n) (Fin n) ℝ) :
    MatrixEquivOnDeltaStar (skewRep R) R := by
  intro u hu v hv
  rw [mem_deltaStar_iff] at hu hv
  simp only [dotProduct, Matrix.mulVec, skewRep_apply]
  have hrhs : ∀ i : Fin n,
      ∑ j : Fin n, (R i j - R i (lastIdx n) - R (lastIdx n) j) * v j =
        (∑ j : Fin n, R i j * v j) - ∑ j : Fin n, R (lastIdx n) j * v j := by
    intro i
    simp only [sub_mul, Finset.sum_sub_distrib]
    have hconst : ∑ j : Fin n, R i (lastIdx n) * v j = 0 := by
      rw [← Finset.mul_sum, hv, mul_zero]
    rw [hconst, sub_zero]
  simp_rw [hrhs]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hleft : ∑ i : Fin n, u i * ∑ j : Fin n, R (lastIdx n) j * v j = 0 := by
    rw [← Finset.sum_mul, hu, zero_mul]
  rw [hleft, sub_zero]

/-- **Lemma 1 (antisymmetric part)**: for $n \ge 1$, every antisymmetric $n \times n$ matrix is
equivalent on $\Delta^*$ to a unique antisymmetric matrix with zero last row and column. -/
theorem existsUnique_skewRep_equivOnDeltaStar [NeZero n] {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : Rᵀ = -R) :
    ∃! R' : Matrix (Fin n) (Fin n) ℝ,
      R'ᵀ = -R' ∧ (∀ i, R' i (lastIdx n) = 0 ∧ R' (lastIdx n) i = 0) ∧
        MatrixEquivOnDeltaStar R' R := by
  refine ⟨skewRep R, ⟨skewRep_isSkew hR, fun i ↦ ⟨skewRep_last_right hR i,
    skewRep_last_left hR i⟩, skewRep_equivOnDeltaStar R⟩, ?_⟩
  rintro R' ⟨hR'skew, hR'last, hR'eq⟩
  ext i j
  have heq : eVec i (lastIdx n) ⬝ᵥ R' *ᵥ eVec j (lastIdx n) =
      eVec i (lastIdx n) ⬝ᵥ R *ᵥ eVec j (lastIdx n) :=
    hR'eq (eVec i (lastIdx n)) (eVec_mem_deltaStar _ _) (eVec j (lastIdx n))
      (eVec_mem_deltaStar _ _)
  rw [eVec_dotProduct_mulVec_eVec, (hR'last i).1, (hR'last j).2, (hR'last (lastIdx n)).1,
    sub_zero, sub_zero, add_zero] at heq
  rw [heq, eVec_dotProduct_skew_eVec_last hR]

end CanonicalReps

/-! ### Gram matrices, standard coordinates, and the Albouy–Chenciner force matrix -/

section GramAndCoordinates

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Position Gram matrix $B = X^T X$ with entries $B_{ij} = \langle q_i, q_j \rangle$. -/
def gramB (q : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.gram ℝ q

lemma gramB_def (q : Fin n → E) : gramB q = Matrix.gram ℝ q := by rfl

@[simp, grind =]
lemma gramB_apply (q : Fin n → E) (i j : Fin n) : gramB q i j = ⟪q i, q j⟫_ℝ := by rfl

lemma gramB_isSymm (q : Fin n → E) : (gramB q)ᵀ = gramB q := by
  ext i j; simp [real_inner_comm]

/-- Mixed position-velocity Gram matrix $C = X^T V$ with entries $C_{ij} = \langle q_i, v_j
\rangle$. -/
def gramC (q v : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ⟪q i, v j⟫_ℝ

lemma gramC_def (q v : Fin n → E) : gramC q v = Matrix.of fun i j ↦ ⟪q i, v j⟫_ℝ := by rfl

@[simp, grind =]
lemma gramC_apply (q v : Fin n → E) (i j : Fin n) : gramC q v i j = ⟪q i, v j⟫_ℝ := by rfl

/-- Velocity Gram matrix $D = V^T V$ with entries $D_{ij} = \langle v_i, v_j \rangle$. -/
def gramD (v : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.gram ℝ v

lemma gramD_def (v : Fin n → E) : gramD v = Matrix.gram ℝ v := by rfl

@[simp, grind =]
lemma gramD_apply (v : Fin n → E) (i j : Fin n) : gramD v i j = ⟪v i, v j⟫_ℝ := by rfl

lemma gramD_isSymm (v : Fin n → E) : (gramD v)ᵀ = gramD v := by
  ext i j; simp [real_inner_comm]

/-- Symmetric part $G = \frac{1}{2}(C + C^T)$ of the mixed Gram matrix $C$. -/
noncomputable def gramG (q v : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (gramC q v + (gramC q v)ᵀ)

lemma gramG_def (q v : Fin n → E) :
    gramG q v = (1 / 2 : ℝ) • (gramC q v + (gramC q v)ᵀ) := by rfl

@[simp, grind =]
lemma gramG_apply (q v : Fin n → E) (i j : Fin n) :
    gramG q v i j = (1 / 2 : ℝ) * (⟪q i, v j⟫_ℝ + ⟪q j, v i⟫_ℝ) := by
  simp [gramG_def]

lemma gramG_isSymm (q v : Fin n → E) : (gramG q v)ᵀ = gramG q v := by
  ext i j; simp [add_comm]

/-- Antisymmetric part $R = \frac{1}{2}(C - C^T)$ of the mixed Gram matrix $C$. -/
noncomputable def gramR (q v : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (gramC q v - (gramC q v)ᵀ)

lemma gramR_def (q v : Fin n → E) :
    gramR q v = (1 / 2 : ℝ) • (gramC q v - (gramC q v)ᵀ) := by rfl

@[simp, grind =]
lemma gramR_apply (q v : Fin n → E) (i j : Fin n) :
    gramR q v i j = (1 / 2 : ℝ) * (⟪q i, v j⟫_ℝ - ⟪q j, v i⟫_ℝ) := by
  simp [gramR_def]

lemma gramR_isSkew (q v : Fin n → E) : (gramR q v)ᵀ = -gramR q v := by
  ext i j; simp; ring

lemma gramG_add_gramR (q v : Fin n → E) : gramG q v + gramR q v = gramC q v := by
  ext i j; simp; ring

/-- Standard coordinate $b_{ij} = e_{ij}^T B e_{ij} = \|q_i - q_j\|^2$. -/
def coordB (q : Fin n → E) (i j : Fin n) : ℝ :=
  eVec i j ⬝ᵥ gramB q *ᵥ eVec i j

lemma coordB_def (q : Fin n → E) (i j : Fin n) :
    coordB q i j = eVec i j ⬝ᵥ gramB q *ᵥ eVec i j := by rfl

/-- Standard coordinate $g_{ij} = e_{ij}^T G e_{ij} = \langle q_i - q_j, v_i - v_j \rangle$. -/
noncomputable def coordG (q v : Fin n → E) (i j : Fin n) : ℝ :=
  eVec i j ⬝ᵥ gramG q v *ᵥ eVec i j

lemma coordG_def (q v : Fin n → E) (i j : Fin n) :
    coordG q v i j = eVec i j ⬝ᵥ gramG q v *ᵥ eVec i j := by rfl

/-- Standard coordinate $d_{ij} = e_{ij}^T D e_{ij} = \|v_i - v_j\|^2$. -/
def coordD (v : Fin n → E) (i j : Fin n) : ℝ :=
  eVec i j ⬝ᵥ gramD v *ᵥ eVec i j

lemma coordD_def (v : Fin n → E) (i j : Fin n) :
    coordD v i j = eVec i j ⬝ᵥ gramD v *ᵥ eVec i j := by rfl

/-- Standard antisymmetric coordinate $\rho_{ij} = e_{i, n-1}^T R e_{j, n-1}$. -/
noncomputable def coordRho [NeZero n] (q v : Fin n → E) (i j : Fin n) : ℝ :=
  eVec i (lastIdx n) ⬝ᵥ gramR q v *ᵥ eVec j (lastIdx n)

lemma coordRho_def [NeZero n] (q v : Fin n → E) (i j : Fin n) :
    coordRho q v i j = eVec i (lastIdx n) ⬝ᵥ gramR q v *ᵥ eVec j (lastIdx n) := by rfl

/-- **Example**: for $B = X^T X$, $b_{ij} = e_{ij}^T B e_{ij} = \|q_i - q_j\|^2$. -/
@[simp, grind =]
lemma coordB_eq_norm_sq (q : Fin n → E) (i j : Fin n) :
    coordB q i j = ‖q i - q j‖ ^ 2 := by
  rw [coordB_def, eVec_dotProduct_symm_eVec (gramB_isSymm q), gramB_apply, gramB_apply, gramB_apply,
    norm_sub_sq_real]
  simp only [real_inner_self_eq_norm_sq]
  ring

/-- **Example**: the canonical symmetric representative $\hat{B}$ of $B = X^T X$ has entries
$\hat{B}_{ij} = -\frac{1}{2} \|q_i - q_j\|^2$. -/
@[simp, grind =]
lemma symmRep_gramB_apply (q : Fin n → E) (i j : Fin n) :
    symmRep (gramB q) i j = -(1 / 2 : ℝ) * ‖q i - q j‖ ^ 2 := by
  rw [symmRep_apply_eq_neg_half_eVec (gramB_isSymm q), ← coordB_def, coordB_eq_norm_sq]

@[simp, grind =]
lemma coordG_eq_inner (q v : Fin n → E) (i j : Fin n) :
    coordG q v i j = ⟪q i - q j, v i - v j⟫_ℝ := by
  rw [coordG_def, eVec_dotProduct_symm_eVec (gramG_isSymm q v)]
  simp only [gramG_apply, inner_sub_right, real_inner_comm (v i), real_inner_comm (v j)]
  ring

@[simp, grind =]
lemma symmRep_gramG_apply (q v : Fin n → E) (i j : Fin n) :
    symmRep (gramG q v) i j = -(1 / 2 : ℝ) * coordG q v i j := by
  rw [symmRep_apply_eq_neg_half_eVec (gramG_isSymm q v), coordG_def]

@[simp, grind =]
lemma coordD_eq_norm_sq (v : Fin n → E) (i j : Fin n) :
    coordD v i j = ‖v i - v j‖ ^ 2 := by
  rw [coordD_def, eVec_dotProduct_symm_eVec (gramD_isSymm v), gramD_apply, gramD_apply, gramD_apply,
    norm_sub_sq_real]
  simp only [real_inner_self_eq_norm_sq]
  ring

@[simp, grind =]
lemma symmRep_gramD_apply (v : Fin n → E) (i j : Fin n) :
    symmRep (gramD v) i j = -(1 / 2 : ℝ) * ‖v i - v j‖ ^ 2 := by
  rw [symmRep_apply_eq_neg_half_eVec (gramD_isSymm v), ← coordD_def, coordD_eq_norm_sq]

@[simp, grind =]
lemma skewRep_gramR_apply [NeZero n] (q v : Fin n → E) (i j : Fin n) :
    skewRep (gramR q v) i j = coordRho q v i j := by
  rw [coordRho_def, eVec_dotProduct_skew_eVec_last (gramR_isSkew q v)]

lemma coordRho_antisymm [NeZero n] (q v : Fin n → E) (i j : Fin n) :
    coordRho q v i j = -coordRho q v j i := by
  rw [← skewRep_gramR_apply, ← skewRep_gramR_apply]
  have h := congrFun (congrFun (skewRep_isSkew (gramR_isSkew q v)) j) i
  simpa using h

end GramAndCoordinates

section ForceMatrixAndReplacement

variable {n : ℕ}

/-- Gravitational force matrix $A(q)$ of the Albouy–Chenciner formulation, equal to the negation
of `Dynamics.wintnerConleyMatrix m q`. -/
noncomputable def albouyChencinerA {E : Type*} [NormedAddCommGroup E]
    (m : Fin n → ℝ) (q : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  -wintnerConleyMatrix m q

lemma albouyChencinerA_def {E : Type*} [NormedAddCommGroup E]
    (m : Fin n → ℝ) (q : Fin n → E) :
    albouyChencinerA m q = -wintnerConleyMatrix m q := by rfl

lemma albouyChencinerA_apply_self {E : Type*} [NormedAddCommGroup E]
    (m : Fin n → ℝ) (q : Fin n → E) (j : Fin n) :
    albouyChencinerA m q j j = -∑ i ∈ Finset.univ.erase j, m i / ‖q j - q i‖ ^ 3 := by
  simp [albouyChencinerA_def, wintnerConleyMatrix_apply_self]

lemma albouyChencinerA_apply_ne {E : Type*} [NormedAddCommGroup E]
    (m : Fin n → ℝ) (q : Fin n → E) {i j : Fin n} (hij : i ≠ j) :
    albouyChencinerA m q i j = m i / ‖q i - q j‖ ^ 3 := by
  simp [albouyChencinerA_def, wintnerConleyMatrix_apply_ne m q hij]

/-- Translation-invariance column-sum identity $L^T A(q) = 0$. -/
theorem sum_albouyChencinerA_eq_zero {E : Type*} [NormedAddCommGroup E]
    (m : Fin n → ℝ) (q : Fin n → E) (j : Fin n) :
    ∑ i : Fin n, albouyChencinerA m q i j = 0 := by
  have h := congrFun (ones_vecMul_wintnerConleyMatrix m q) j
  simp only [Matrix.vecMul, dotProduct, one_mul, Pi.zero_apply] at h
  simp [albouyChencinerA_def, h]

/-- Consequently, $A(q) u \in \Delta^*$ for every $u \in \mathbb{R}^n$. -/
theorem mulVec_albouyChencinerA_mem_deltaStar {E : Type*} [NormedAddCommGroup E]
    (m : Fin n → ℝ) (q : Fin n → E) (u : Fin n → ℝ) :
    albouyChencinerA m q *ᵥ u ∈ deltaStar n := by
  rw [mem_deltaStar_iff]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_mul, sum_albouyChencinerA_eq_zero, zero_mul]

/-- Matrix form $\dot{V} = X A(X)$ of the Newtonian gravitational acceleration:
`newtonianGrad m q j = ∑ i, albouyChencinerA m q i j • q i`. -/
theorem newtonianGrad_eq_sum_albouyChencinerA {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : Fin n → ℝ) (q : Fin n → E) (j : Fin n) :
    newtonianGrad m q j = ∑ i : Fin n, albouyChencinerA m q i j • q i := by
  rw [newtonianGrad_apply,
    ← Finset.add_sum_erase Finset.univ (fun i ↦ albouyChencinerA m q i j • q i)
      (Finset.mem_univ j),
    albouyChencinerA_apply_self, neg_smul, Finset.sum_smul, neg_add_eq_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  rw [albouyChencinerA_apply_ne m q hij, norm_sub_rev (q j) (q i), smul_sub]

private lemma dotProduct_transpose_mulVec_mulVec (A X : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) :
    u ⬝ᵥ (Aᵀ * X) *ᵥ v = (A *ᵥ u) ⬝ᵥ (X *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma dotProduct_mulVec_symm {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M)
    (u v : Fin n → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  calc u ⬝ᵥ (M *ᵥ v)
      = (M *ᵥ v) ⬝ᵥ u := dotProduct_comm _ _
    _ = (v ᵥ* Mᵀ) ⬝ᵥ u := by rw [Matrix.vecMul_transpose]
    _ = (v ᵥ* M) ⬝ᵥ u := by rw [hM]
    _ = v ⬝ᵥ (M *ᵥ u) := (Matrix.dotProduct_mulVec v M u).symm

/-- Replacement lemma for Proposition 1: if $M'$ is equivalent to $M$ on $\Delta^*$, and $A u,
A v \in \Delta^*$ for $u, v \in \Delta^*$, then $u^T (M A + A^T M) v = u^T (M' A + A^T M') v$.
-/
lemma dotProduct_symm_add_transpose_replace {M M' A : Matrix (Fin n) (Fin n) ℝ}
    (hMM' : MatrixEquivOnDeltaStar M M') (hM : Mᵀ = M) (hM' : M'ᵀ = M')
    {u v : Fin n → ℝ} (hu : u ∈ deltaStar n) (hv : v ∈ deltaStar n)
    (hAu : A *ᵥ u ∈ deltaStar n) (hAv : A *ᵥ v ∈ deltaStar n) :
    u ⬝ᵥ (M * A + Aᵀ * M) *ᵥ v = u ⬝ᵥ (M' * A + Aᵀ * M') *ᵥ v := by
  have h1 : u ⬝ᵥ (M * A) *ᵥ v = u ⬝ᵥ (M' * A) *ᵥ v := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hMM' u hu (A *ᵥ v) hAv
  have h2 : u ⬝ᵥ (Aᵀ * M) *ᵥ v = u ⬝ᵥ (Aᵀ * M') *ᵥ v := by
    rw [dotProduct_transpose_mulVec_mulVec, dotProduct_transpose_mulVec_mulVec,
      dotProduct_mulVec_symm hM, dotProduct_mulVec_symm hM']
    exact hMM' v hv (A *ᵥ u) hAu
  simp only [Matrix.add_mulVec, dotProduct_add]
  rw [h1, h2]

/-- Replacement lemma for antisymmetric matrices on $\Delta^*$: if $R'$ is equivalent to $R$ on
$\Delta^*$, $R^T = -R$, $R'^T = -R'$, and $A u, A v \in \Delta^*$ for $u, v \in \Delta^*$, then
$u^T (A^T R - R A) v = u^T (A^T R' - R' A) v$. -/
lemma dotProduct_transpose_skew_sub_replace {R R' A : Matrix (Fin n) (Fin n) ℝ}
    (hRR' : MatrixEquivOnDeltaStar R R')
    {u v : Fin n → ℝ} (hu : u ∈ deltaStar n) (hv : v ∈ deltaStar n)
    (hAu : A *ᵥ u ∈ deltaStar n) (hAv : A *ᵥ v ∈ deltaStar n) :
    u ⬝ᵥ (Aᵀ * R - R * A) *ᵥ v = u ⬝ᵥ (Aᵀ * R' - R' * A) *ᵥ v := by
  have h1 : u ⬝ᵥ (Aᵀ * R) *ᵥ v = u ⬝ᵥ (Aᵀ * R') *ᵥ v := by
    rw [dotProduct_transpose_mulVec_mulVec, dotProduct_transpose_mulVec_mulVec]
    exact hRR' (A *ᵥ u) hAu v hv
  have h2 : u ⬝ᵥ (R * A) *ᵥ v = u ⬝ᵥ (R' * A) *ᵥ v := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hRR' u hu (A *ᵥ v) hAv
  simp only [Matrix.sub_mulVec, dotProduct_sub]
  rw [h1, h2]

/-- Replacement lemma for $u^T (B A - A^T B) v$ when $B^T = B$, $B'^T = B'$, and $B'$ is
equivalent to $B$ on $\Delta^*$. -/
lemma dotProduct_symm_sub_transpose_replace {B B' A : Matrix (Fin n) (Fin n) ℝ}
    (hBB' : MatrixEquivOnDeltaStar B B') (hB : Bᵀ = B) (hB' : B'ᵀ = B')
    {u v : Fin n → ℝ} (hu : u ∈ deltaStar n) (hv : v ∈ deltaStar n)
    (hAu : A *ᵥ u ∈ deltaStar n) (hAv : A *ᵥ v ∈ deltaStar n) :
    u ⬝ᵥ (B * A - Aᵀ * B) *ᵥ v = u ⬝ᵥ (B' * A - Aᵀ * B') *ᵥ v := by
  have h1 : u ⬝ᵥ (B * A) *ᵥ v = u ⬝ᵥ (B' * A) *ᵥ v := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hBB' u hu (A *ᵥ v) hAv
  have h2 : u ⬝ᵥ (Aᵀ * B) *ᵥ v = u ⬝ᵥ (Aᵀ * B') *ᵥ v := by
    rw [dotProduct_transpose_mulVec_mulVec, dotProduct_transpose_mulVec_mulVec,
      dotProduct_mulVec_symm hB, dotProduct_mulVec_symm hB']
    exact hBB' v hv (A *ᵥ u) hAu
  simp only [Matrix.sub_mulVec, dotProduct_sub]
  rw [h1, h2]

/-- Translation invariance of the position Gram matrix $B$ on $\Delta^*$: translating all positions
by $c \in E$ preserves the restricted bilinear form on $\Delta^*$. -/
lemma matrixEquivOnDeltaStar_gramB_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (q : Fin n → E) (c : E) :
    MatrixEquivOnDeltaStar (gramB fun i ↦ q i + c) (gramB q) := by
  intro u hu v hv
  rw [mem_deltaStar_iff] at hu hv
  simp only [dotProduct, Matrix.mulVec, gramB_apply, inner_add_left, inner_add_right]
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, ((⟪q i, q j⟫_ℝ + ⟪c, q j⟫_ℝ) + (⟪q i, c⟫_ℝ + ⟪c, c⟫_ℝ)) * v j =
        (∑ j : Fin n, ⟪q i, q j⟫_ℝ * v j) + ∑ j : Fin n, ⟪c, q j⟫_ℝ * v j := by
    intro i
    simp only [add_mul, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin n, ⟪q i, c⟫_ℝ * v j = 0 := by rw [← Finset.mul_sum, hv, mul_zero]
    have h2 : ∑ j : Fin n, ⟪c, c⟫_ℝ * v j = 0 := by rw [← Finset.mul_sum, hv, mul_zero]
    linarith
  simp_rw [hrow, mul_add, Finset.sum_add_distrib]
  have hleft : ∑ i : Fin n, u i * ∑ j : Fin n, ⟪c, q j⟫_ℝ * v j = 0 := by
    rw [← Finset.sum_mul, hu, zero_mul]
  rw [hleft, add_zero]

/-- Translation invariance of the mixed Gram matrix $C$ (and hence $G$ and $R$) on $\Delta^*$. -/
lemma matrixEquivOnDeltaStar_gramC_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (q v : Fin n → E) (c w : E) :
    MatrixEquivOnDeltaStar (gramC (fun i ↦ q i + c) (fun i ↦ v i + w)) (gramC q v) := by
  intro x hx y hy
  rw [mem_deltaStar_iff] at hx hy
  simp only [dotProduct, Matrix.mulVec, gramC_apply, inner_add_left, inner_add_right]
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, ((⟪q i, v j⟫_ℝ + ⟪c, v j⟫_ℝ) + (⟪q i, w⟫_ℝ + ⟪c, w⟫_ℝ)) * y j =
        (∑ j : Fin n, ⟪q i, v j⟫_ℝ * y j) + ∑ j : Fin n, ⟪c, v j⟫_ℝ * y j := by
    intro i
    simp only [add_mul, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin n, ⟪q i, w⟫_ℝ * y j = 0 := by rw [← Finset.mul_sum, hy, mul_zero]
    have h2 : ∑ j : Fin n, ⟪c, w⟫_ℝ * y j = 0 := by rw [← Finset.mul_sum, hy, mul_zero]
    linarith
  simp_rw [hrow, mul_add, Finset.sum_add_distrib]
  have hleft : ∑ i : Fin n, x i * ∑ j : Fin n, ⟪c, v j⟫_ℝ * y j = 0 := by
    rw [← Finset.sum_mul, hx, zero_mul]
  rw [hleft, add_zero]

/-- Velocity-directional derivative matrix $\dot{A}(q, v)$ of the Albouy–Chenciner force matrix
$A(q)$ along $(q, v)$, with off-diagonal entries $-3 m_i g_{ij} / r_{ij}^5$ and column sum zero. -/
noncomputable def albouyChencinerADot {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin n → ℝ) (q v : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      ∑ k ∈ Finset.univ.erase j, 3 * m k * coordG q v j k / ‖q j - q k‖ ^ 5
    else
      -(3 * m i * coordG q v i j / ‖q i - q j‖ ^ 5)

lemma albouyChencinerADot_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin n → ℝ) (q v : Fin n → E) :
    albouyChencinerADot m q v = Matrix.of fun i j ↦
      if i = j then
        ∑ k ∈ Finset.univ.erase j, 3 * m k * coordG q v j k / ‖q j - q k‖ ^ 5
      else
        -(3 * m i * coordG q v i j / ‖q i - q j‖ ^ 5) := by rfl

lemma albouyChencinerADot_apply_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin n → ℝ) (q v : Fin n → E) (j : Fin n) :
    albouyChencinerADot m q v j j =
      ∑ k ∈ Finset.univ.erase j, 3 * m k * coordG q v j k / ‖q j - q k‖ ^ 5 := by
  simp [albouyChencinerADot_def]

lemma albouyChencinerADot_apply_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin n → ℝ) (q v : Fin n → E) {i j : Fin n} (hij : i ≠ j) :
    albouyChencinerADot m q v i j = -(3 * m i * coordG q v i j / ‖q i - q j‖ ^ 5) := by
  simp [albouyChencinerADot_def, hij]

lemma coordG_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q v : Fin n → E) (i j : Fin n) :
    coordG q v i j = coordG q v j i := by
  rw [coordG_eq_inner, coordG_eq_inner, ← neg_sub (q i) (q j), ← neg_sub (v i) (v j),
    inner_neg_left, inner_neg_right, neg_neg]

/-- Algebraic right-hand side of equation `\label{eq_Gddot}` for $\ddot{g}_{ij}$:
$2 e_{ij}^T (\hat{G} A + A^T \hat{G}) e_{ij} + e_{ij}^T (A^T \hat{R} - \hat{R} A) e_{ij} +
\frac{1}{2} e_{ij}^T (\hat{B} \dot{A} + \dot{A}^T \hat{B}) e_{ij}$. -/
noncomputable def coordGDdotRHS [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : Fin n → ℝ) (q v : Fin n → E) (i j : Fin n) : ℝ :=
  let A := albouyChencinerA m q
  let Adot := albouyChencinerADot m q v
  let Bhat := symmRep (gramB q)
  let Ghat := symmRep (gramG q v)
  let Rhat := skewRep (gramR q v)
  2 * (eVec i j ⬝ᵥ (Ghat * A + Aᵀ * Ghat) *ᵥ eVec i j) +
    (eVec i j ⬝ᵥ (Aᵀ * Rhat - Rhat * A) *ᵥ eVec i j) +
    (1 / 2 : ℝ) * (eVec i j ⬝ᵥ (Bhat * Adot + Adotᵀ * Bhat) *ᵥ eVec i j)

lemma coordGDdotRHS_def [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : Fin n → ℝ) (q v : Fin n → E) (i j : Fin n) :
    coordGDdotRHS m q v i j =
      2 * (eVec i j ⬝ᵥ (symmRep (gramG q v) * albouyChencinerA m q +
          (albouyChencinerA m q)ᵀ * symmRep (gramG q v)) *ᵥ eVec i j) +
        (eVec i j ⬝ᵥ ((albouyChencinerA m q)ᵀ * skewRep (gramR q v) -
          skewRep (gramR q v) * albouyChencinerA m q) *ᵥ eVec i j) +
        (1 / 2 : ℝ) * (eVec i j ⬝ᵥ (symmRep (gramB q) * albouyChencinerADot m q v +
          (albouyChencinerADot m q v)ᵀ * symmRep (gramB q)) *ᵥ eVec i j) := by rfl

end ForceMatrixAndReplacement

end Papers.arxiv_2407_17812

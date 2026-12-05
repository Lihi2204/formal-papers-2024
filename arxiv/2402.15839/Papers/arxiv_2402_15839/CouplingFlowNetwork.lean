module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel A. Serino, Allen Alvarez Loya,
   Joshua W. Burby, Ioannis G. Kevrekidis, Qi Tang, "Fast-Slow Neural Networks for Learning
   Singularly Perturbed Dynamical Systems", arXiv:2402.15839, https://arxiv.org/abs/2402.15839.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ShallowNetwork.UniversalApproximation
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.OrthogonalRiemannian
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Papers.arxiv_2402_15839.SchurBilinearNetwork


/-!
# The Invertible Coupling Flow Network

This module formalizes Section 3.1 (`\label{sec:inn}`, `main.tex:776–992`) of *Fast-Slow Neural
Networks for Learning Singularly Perturbed Dynamical Systems* (`arXiv:2402.15839`, May 2025):

1. **Bi-Lipschitz Affine Transformation (bLAT) Layers (`\label{def:blat}`, Definition 3.3 &
   Theorem 3.4)**:
   - `BLATLayer`: $f(x) = U \Sigma V^{\mathsf{T}} x + b$ with $r = \min(M, N)$, $U^{\mathsf{T}} U =
     V^{\mathsf{T}} V = I_r$, $L \ge 1$, and $L^{-1} \le \sigma_i \le L$.
   - `BLATLayer.invEval`, `BLATLayer.invEval_eval`, `BLATLayer.eval_invEval`, `BLATLayer.toEquiv`:
     explicit square inverse $f^{-1}(y) = V \Sigma^{-1} U^{\mathsf{T}}(y - b)$ (`M = N`, eq. 3.3).
   - `BLATLayer.ofSkewSymmetric`: skew-symmetric matrix exponential construction
     $U = \exp(S_U), V = \exp(S_V)$ (`main.tex:869–874`).
   - `BLATLayer.ofInvertibleMatrix`: exact realization of any invertible affine map $x \mapsto A x +
     b$ (`A.det ≠ 0`) via thin singular value decomposition (`main.tex:851–855`).
   - `BLATLayer.lipschitzWith`, `BLATLayer.biLipschitzWith_of_le`,
     `BLATLayer.square_biLipschitzWith`, `erratum_thm_blat_not_antilipschitz_of_gt`: Theorem 3.4
     ($L$-Lipschitz bound for all $N, M$, $L$-bi-Lipschitz bound for $N \le M$ and for square $f$
     and $f^{-1}$, plus non-injectivity counterexample when $M < N$).
2. **Affine Coupling Flow Layers (Definition 3.5)**:
   - `couplingScale`: squash map $\theta_L(s) = \exp(\log L \cdot \tanh s) \in [L^{-1}, L]$.
   - `AffineCouplingFlowLayer`, `AffineCouplingFlowLayer.eval`, `AffineCouplingFlowLayer.invEval`,
     `AffineCouplingFlowLayer.invEval_eval`, `AffineCouplingFlowLayer.eval_invEval`: two-stage
     diagonal-affine coupling transformation (eq. 3.4) and exact closed-form inverse (eq. 3.5).
   - `MLPCouplingParams`, `MLPCouplingParams.toLayer`: single-hidden-layer `Real.tanh` MLP
     realization of $F, B, G, C$ (`main.tex:940–945`), plus `erratum_def_coupling_dim_one` ($M = 1$
     split vacuity).
3. **Invertible Coupling Flow Networks (Definition 3.6 & Theorem 3.7)**:
   - `CouplingFlowBlock`, `InvertibleCouplingFlowNet`, `MLPCouplingFlowBlock`,
     `MLPInvertibleCouplingFlowNet`: alternating composition
     $h = g_K \circ f_K \circ \dots \circ g_1 \circ f_1$ and exact inverse
     $h^{-1} = f_1^{-1} \circ g_1^{-1} \circ \dots \circ f_K^{-1} \circ g_K^{-1}$ (eqs. 3.6–3.7).

## Source correspondence

* Source file: `main.tex` (`arXiv:2402.15839`).
* Section 3.1 (`\label{sec:inn}`, `\label{def:blat}`, `main.tex:776–992`): `BLATLayer`,
  `BLATLayer.lipschitzWith`, `BLATLayer.biLipschitzWith_of_le`, `BLATLayer.square_biLipschitzWith`,
  `erratum_thm_blat_not_antilipschitz_of_gt`, `couplingScale`, `AffineCouplingFlowLayer`,
  `MLPCouplingParams`, `erratum_def_coupling_dim_one`, `InvertibleCouplingFlowNet`,
  `MLPInvertibleCouplingFlowNet`.

## Formalization notes

1. Theorem 3.4 asserts that forward and inverse bLAT layers are $L$-bi-Lipschitz; the inverse layer
   is defined in eq. (3.3) for $M = N$, while for $M < N$ the forward map $f : \mathbb{R}^N \to
   \mathbb{R}^M$ has nontrivial kernel and cannot satisfy the lower $L^{-1}$-bi-Lipschitz bound
   (`erratum_thm_blat_not_antilipschitz_of_gt`). The upper $L$-Lipschitz bound holds for all $N, M$,
   and the two-sided $L$-bi-Lipschitz bound holds for all $N \le M$ (and for both $f$ and $f^{-1}$
   when $M = N$).
2. Definition 3.5 requires $1 \le d < M$, which requires ambient dimension $M \ge 2$
   (`erratum_def_coupling_dim_one`); Theorem 3.7 holds for $C^1$-diffeomorphisms of $\mathbb{R}^M$
   whenever $M \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2402_15839

open Filter Function Matrix Metric Set Topology
open scoped ContDiff NNReal Polynomial

/-! ### 1. Bi-Lipschitz Affine Transformation (bLAT) Layers (Definition 3.3 & Theorem 3.4) -/

section BLATLayer

/-- Bi-Lipschitz affine transformation (bLAT) layer $f : \mathbb{R}^N \to \mathbb{R}^M$
(`\label{def:blat}`, Definition 3.3): $f(x) = U \Sigma V^{\mathsf{T}} x + b$ with $r = \min(M, N)$,
orthonormal columns $U^{\mathsf{T}} U = V^{\mathsf{T}} V = I_r$, $L \ge 1$, and
$L^{-1} \le \sigma_i \le L$. -/
structure BLATLayer (N M : ℕ) (L : ℝ≥0) where
  /-- Left semi-orthogonal factor $U \in \mathbb{R}^{M \times \min(M, N)}$. -/
  U : Matrix (Fin M) (Fin (min M N)) ℝ
  /-- Right semi-orthogonal factor $V \in \mathbb{R}^{N \times \min(M, N)}$. -/
  V : Matrix (Fin N) (Fin (min M N)) ℝ
  /-- Singular values $\sigma_1, \dots, \sigma_r$. -/
  s : Fin (min M N) → ℝ
  /-- Shift vector $b \in \mathbb{R}^M$. -/
  b : EuclideanSpace ℝ (Fin M)
  /-- Regularization parameter satisfies $L \ge 1$. -/
  hL : 1 ≤ (L : ℝ)
  /-- Orthonormality $U^{\mathsf{T}} U = I_r$. -/
  hU : Uᵀ * U = 1
  /-- Orthonormality $V^{\mathsf{T}} V = I_r$. -/
  hV : Vᵀ * V = 1
  /-- Lower singular-value bound $L^{-1} \le \sigma_i$. -/
  hs_lo : ∀ i : Fin (min M N), (L : ℝ)⁻¹ ≤ s i
  /-- Upper singular-value bound $\sigma_i \le L$. -/
  hs_hi : ∀ i : Fin (min M N), s i ≤ L

/-- Linear matrix $U \Sigma V^{\mathsf{T}} \in \mathbb{R}^{M \times N}$ of a `BLATLayer`. -/
def BLATLayer.matrix {N M : ℕ} {L : ℝ≥0} (f : BLATLayer N M L) : Matrix (Fin M) (Fin N) ℝ :=
  f.U * Matrix.diagonal f.s * f.Vᵀ

/-- Definitional formula for `BLATLayer.matrix`. -/
theorem BLATLayer.matrix_def {N M : ℕ} {L : ℝ≥0} (f : BLATLayer N M L) :
    f.matrix = f.U * Matrix.diagonal f.s * f.Vᵀ := rfl

/-- Evaluates $f(x) = U \Sigma V^{\mathsf{T}} x + b$ (`main.tex:824`). -/
def BLATLayer.eval {N M : ℕ} {L : ℝ≥0} (f : BLATLayer N M L)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (f.matrix *ᵥ x.ofLp) + f.b

/-- Definitional formula for `BLATLayer.eval`. -/
theorem BLATLayer.eval_def {N M : ℕ} {L : ℝ≥0} (f : BLATLayer N M L)
    (x : EuclideanSpace ℝ (Fin N)) :
    f.eval x = WithLp.toLp 2 (f.matrix *ᵥ x.ofLp) + f.b := rfl

/-- Every singular value of a `BLATLayer` is strictly positive. -/
theorem BLATLayer.s_pos {N M : ℕ} {L : ℝ≥0} (f : BLATLayer N M L) (i : Fin (min M N)) :
    0 < f.s i :=
  lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le zero_lt_one f.hL)) (f.hs_lo i)

/-- Inverse matrix $V \Sigma^{-1} U^{\mathsf{T}} \in \mathbb{R}^{M \times M}$ of a square
`BLATLayer M M L` (`main.tex:849`, eq. 3.3). -/
noncomputable def BLATLayer.invMatrix {M : ℕ} {L : ℝ≥0} (f : BLATLayer M M L) :
    Matrix (Fin M) (Fin M) ℝ :=
  f.V * Matrix.diagonal (fun i ↦ (f.s i)⁻¹) * f.Uᵀ

/-- Evaluates the inverse $f^{-1}(y) = V \Sigma^{-1} U^{\mathsf{T}}(y - b)$ of a square
`BLATLayer M M L` (`main.tex:849`, eq. 3.3). -/
noncomputable def BLATLayer.invEval {M : ℕ} {L : ℝ≥0} (f : BLATLayer M M L)
    (y : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (f.invMatrix *ᵥ (y - f.b).ofLp)

private lemma mul_transpose_eq_one_of_transpose_mul_eq_one {M r : ℕ} (hr : r = M)
    {Q : Matrix (Fin M) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) : Q * Qᵀ = 1 := by
  let Qsq : Matrix (Fin M) (Fin M) ℝ := Q.submatrix id (Fin.cast hr.symm)
  have hsq : Qsqᵀ * Qsq = 1 := by
    ext i j
    have hij := congrFun (congrFun hQ (Fin.cast hr.symm i)) (Fin.cast hr.symm j)
    have h1 : ((1 : Matrix (Fin r) (Fin r) ℝ) (Fin.cast hr.symm i) (Fin.cast hr.symm j)) =
        (1 : Matrix (Fin M) (Fin M) ℝ) i j := by
      simp [Matrix.one_apply, Fin.ext_iff]
    simpa [Qsq, Matrix.mul_apply, h1] using hij
  have hcomm : Qsq * Qsqᵀ = 1 := mul_eq_one_comm.mp hsq
  ext i j
  have hij := congrFun (congrFun hcomm i) j
  rw [← hij]
  simp only [Qsq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  exact (Equiv.sum_comp (Fin.castOrderIso hr.symm).toEquiv _).symm

/-- Dual square `BLATLayer` representing $f^{-1}$ itself as a `BLATLayer M M L`. -/
noncomputable def BLATLayer.symm {M : ℕ} {L : ℝ≥0} (f : BLATLayer M M L) : BLATLayer M M L where
  U := f.V
  V := f.U
  s := fun i ↦ (f.s i)⁻¹
  b := -(WithLp.toLp 2 (f.invMatrix *ᵥ f.b.ofLp))
  hL := f.hL
  hU := f.hV
  hV := f.hU
  hs_lo i :=
    (inv_le_inv₀ (lt_of_lt_of_le zero_lt_one f.hL) (f.s_pos i)).mpr (f.hs_hi i)
  hs_hi i := by
    have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le zero_lt_one f.hL
    exact ((inv_le_inv₀ (f.s_pos i) (inv_pos.mpr hL_pos)).mpr (f.hs_lo i)).trans (by simp)

@[simp]
theorem BLATLayer.symm_eval {M : ℕ} {L : ℝ≥0} (f : BLATLayer M M L)
    (y : EuclideanSpace ℝ (Fin M)) : f.symm.eval y = f.invEval y := by
  have hsub : f.invMatrix *ᵥ (y - f.b).ofLp =
      f.invMatrix *ᵥ y.ofLp - f.invMatrix *ᵥ f.b.ofLp := Matrix.mulVec_sub _ _ _
  ext i
  simp only [BLATLayer.symm, BLATLayer.eval, BLATLayer.matrix, BLATLayer.invEval, hsub,
    WithLp.ofLp_add, WithLp.ofLp_neg, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  change (f.invMatrix *ᵥ y.ofLp) i + -(f.invMatrix *ᵥ f.b.ofLp) i =
    (f.invMatrix *ᵥ y.ofLp) i - (f.invMatrix *ᵥ f.b.ofLp) i
  ring

/-- Exact left inverse identity `f.invEval (f.eval x) = x` for square `BLATLayer`s. -/
@[simp]
theorem BLATLayer.invEval_eval {M : ℕ} {L : ℝ≥0} (f : BLATLayer M M L)
    (x : EuclideanSpace ℝ (Fin M)) : f.invEval (f.eval x) = x := by
  have hdiag : Matrix.diagonal (fun i ↦ (f.s i)⁻¹) * Matrix.diagonal f.s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext i
    exact inv_mul_cancel₀ (f.s_pos i).ne'
  have hVV : f.V * f.Vᵀ = 1 := mul_transpose_eq_one_of_transpose_mul_eq_one (min_self M) f.hV
  have hinv_mul : f.invMatrix * f.matrix = 1 := by
    calc f.invMatrix * f.matrix
        = f.V * (Matrix.diagonal (fun i ↦ (f.s i)⁻¹) *
            (f.Uᵀ * (f.U * (Matrix.diagonal f.s * f.Vᵀ)))) := by
          simp only [BLATLayer.invMatrix, BLATLayer.matrix, Matrix.mul_assoc]
      _ = f.V * (Matrix.diagonal (fun i ↦ (f.s i)⁻¹) *
            ((f.Uᵀ * f.U) * (Matrix.diagonal f.s * f.Vᵀ))) := by
          simp only [Matrix.mul_assoc]
      _ = f.V * ((Matrix.diagonal (fun i ↦ (f.s i)⁻¹) * Matrix.diagonal f.s) * f.Vᵀ) := by
          rw [f.hU, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.one_mul, hVV]
  have hvec : f.invMatrix *ᵥ (f.eval x - f.b).ofLp = x.ofLp := by
    have hsub : (f.eval x - f.b).ofLp = f.matrix *ᵥ x.ofLp := by
      simp [BLATLayer.eval]
    rw [hsub, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
  ext i
  exact congrFun hvec i

/-- Exact right inverse identity `f.eval (f.invEval y) = y` for square `BLATLayer`s. -/
@[simp]
theorem BLATLayer.eval_invEval {M : ℕ} {L : ℝ≥0} (f : BLATLayer M M L)
    (y : EuclideanSpace ℝ (Fin M)) : f.eval (f.invEval y) = y := by
  have hdiag : Matrix.diagonal f.s * Matrix.diagonal (fun i ↦ (f.s i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext i
    exact mul_inv_cancel₀ (f.s_pos i).ne'
  have hUU : f.U * f.Uᵀ = 1 := mul_transpose_eq_one_of_transpose_mul_eq_one (min_self M) f.hU
  have hmul_inv : f.matrix * f.invMatrix = 1 := by
    calc f.matrix * f.invMatrix
        = f.U * (Matrix.diagonal f.s *
            (f.Vᵀ * (f.V * (Matrix.diagonal (fun i ↦ (f.s i)⁻¹) * f.Uᵀ)))) := by
          simp only [BLATLayer.invMatrix, BLATLayer.matrix, Matrix.mul_assoc]
      _ = f.U * (Matrix.diagonal f.s *
            ((f.Vᵀ * f.V) * (Matrix.diagonal (fun i ↦ (f.s i)⁻¹) * f.Uᵀ))) := by
          simp only [Matrix.mul_assoc]
      _ = f.U * ((Matrix.diagonal f.s * Matrix.diagonal (fun i ↦ (f.s i)⁻¹)) * f.Uᵀ) := by
          rw [f.hV, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.one_mul, hUU]
  have hvec : f.matrix *ᵥ (f.invEval y).ofLp = (y - f.b).ofLp := by
    change f.matrix *ᵥ (f.invMatrix *ᵥ (y - f.b).ofLp) = _
    rw [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
  ext i
  have hi := congrFun hvec i
  simp only [BLATLayer.eval, WithLp.ofLp_add, Pi.add_apply, hi, WithLp.ofLp_sub, Pi.sub_apply,
    sub_add_cancel]

/-- Equivalence `EuclideanSpace ℝ (Fin M) ≃ EuclideanSpace ℝ (Fin M)` induced by a square
`BLATLayer`. -/
noncomputable def BLATLayer.toEquiv {M : ℕ} {L : ℝ≥0} (f : BLATLayer M M L) :
    Equiv.Perm (EuclideanSpace ℝ (Fin M)) where
  toFun := f.eval
  invFun := f.invEval
  left_inv := f.invEval_eval
  right_inv := f.eval_invEval

/-- Constructs a square `BLATLayer M M L` whose orthogonal factors are parameterized via the matrix
exponential of skew-symmetric matrices $S_U^{\mathsf{T}} = -S_U$ and $S_V^{\mathsf{T}} = -S_V$
(`main.tex:869–874`). -/
noncomputable def BLATLayer.ofSkewSymmetric {M : ℕ} {L : ℝ≥0} (hL : 1 ≤ (L : ℝ))
    {SU SV : Matrix (Fin M) (Fin M) ℝ} (hSU : SUᵀ = -SU) (hSV : SVᵀ = -SV)
    {s : Fin (min M M) → ℝ} (hs_lo : ∀ i, (L : ℝ)⁻¹ ≤ s i) (hs_hi : ∀ i, s i ≤ L)
    (b : EuclideanSpace ℝ (Fin M)) : BLATLayer M M L where
  U := (NormedSpace.exp SU).submatrix id (Fin.cast (min_self M))
  V := (NormedSpace.exp SV).submatrix id (Fin.cast (min_self M))
  s := s
  b := b
  hL := hL
  hU := by
    have hort := (Matrix.mem_orthogonalGroup_iff' (Fin M) ℝ).mp
      (Matrix.exp_mem_orthogonalGroup_of_skew hSU)
    ext i j
    have hij := congrFun (congrFun hort (Fin.cast (min_self M) i)) (Fin.cast (min_self M) j)
    have h1 : (1 : Matrix (Fin M) (Fin M) ℝ) (Fin.cast (min_self M) i) (Fin.cast (min_self M) j) =
        (1 : Matrix (Fin (min M M)) (Fin (min M M)) ℝ) i j := by
      simp [Matrix.one_apply, Fin.ext_iff]
    simpa [Matrix.mul_apply, h1] using hij
  hV := by
    have hort := (Matrix.mem_orthogonalGroup_iff' (Fin M) ℝ).mp
      (Matrix.exp_mem_orthogonalGroup_of_skew hSV)
    ext i j
    have hij := congrFun (congrFun hort (Fin.cast (min_self M) i)) (Fin.cast (min_self M) j)
    have h1 : (1 : Matrix (Fin M) (Fin M) ℝ) (Fin.cast (min_self M) i) (Fin.cast (min_self M) j) =
        (1 : Matrix (Fin (min M M)) (Fin (min M M)) ℝ) i j := by
      simp [Matrix.one_apply, Fin.ext_iff]
    simpa [Matrix.mul_apply, h1] using hij
  hs_lo := hs_lo
  hs_hi := hs_hi

/-- Every invertible affine transformation $x \mapsto A x + b$ on $\mathbb{R}^M$ ($\det A \ne 0$)
is realized **identically** by a square `BLATLayer M M L` via thin SVD (`main.tex:851–855`). -/
noncomputable def BLATLayer.ofInvertibleMatrix {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (hdet : A.det ≠ 0) (b : EuclideanSpace ℝ (Fin M)) :
    Σ L : ℝ≥0, {f : BLATLayer M M L // ∀ x, f.eval x = WithLp.toLp 2 (A *ᵥ x.ofLp) + b} := by
  let D := Matrix.canonicalThinSVD A
  have hord : D.IsOrderedThinSVD A := Matrix.isOrderedThinSVD_canonicalThinSVD A
  rcases (Matrix.CompactSVD.isCompactSVD_iff D A).mp hord.1 with ⟨hU, hV, hs_nn, hA_eq⟩
  have hs_pos : ∀ i : Fin (min M M), 0 < D.s i := by
    intro i
    refine lt_of_le_of_ne (hs_nn i) fun h0 ↦ ?_
    have hcol : D.Vᵀ *ᵥ (fun k ↦ D.V k i) = Pi.single i 1 := by
      ext j
      have hij := congrFun (congrFun hV j) i
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
        eq_comm] using hij
    have hv_ne : (fun k ↦ D.V k i) ≠ 0 := by
      intro hz
      have h1 := congrFun hcol i
      simp [hz] at h1
    have hAv : A *ᵥ (fun k ↦ D.V k i) = 0 := by
      rw [hA_eq, Matrix.CompactSVD.eval_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hcol]
      have hds : Matrix.diagonal D.s *ᵥ Pi.single i (1 : ℝ) = 0 := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [← h0]
        · simp [hji]
      rw [hds, Matrix.mulVec_zero]
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv_ne, hAv⟩)
  let L_max : ℝ := max 1 (∑ i : Fin (min M M), (D.s i + (D.s i)⁻¹))
  have hL_ge1 : 1 ≤ L_max := le_max_left _ _
  let L_nn : ℝ≥0 := ⟨L_max, le_trans zero_le_one hL_ge1⟩
  have term_nn : ∀ j : Fin (min M M), 0 ≤ D.s j + (D.s j)⁻¹ :=
    fun j ↦ add_nonneg (hs_pos j).le (inv_nonneg.mpr (hs_pos j).le)
  have hs_hi : ∀ i : Fin (min M M), D.s i ≤ (L_nn : ℝ) := by
    intro i
    change D.s i ≤ L_max
    have hle_sum : D.s i ≤ ∑ j : Fin (min M M), (D.s j + (D.s j)⁻¹) :=
      le_trans (le_add_of_nonneg_right (inv_nonneg.mpr (hs_pos i).le))
        (Finset.single_le_sum (fun j _ ↦ term_nn j) (Finset.mem_univ i))
    exact hle_sum.trans (le_max_right _ _)
  have hs_lo : ∀ i : Fin (min M M), (L_nn : ℝ)⁻¹ ≤ D.s i := by
    intro i
    have hinv_le : (D.s i)⁻¹ ≤ L_max := by
      have hle_sum : (D.s i)⁻¹ ≤ ∑ j : Fin (min M M), (D.s j + (D.s j)⁻¹) :=
        le_trans (le_add_of_nonneg_left (hs_pos i).le)
          (Finset.single_le_sum (fun j _ ↦ term_nn j) (Finset.mem_univ i))
      exact hle_sum.trans (le_max_right _ _)
    exact (inv_le_comm₀ (lt_of_lt_of_le zero_lt_one hL_ge1) (hs_pos i)).mpr hinv_le
  refine ⟨L_nn, ⟨⟨D.U, D.V, D.s, b, hL_ge1, hU, hV, hs_lo, hs_hi⟩, fun x ↦ ?_⟩⟩
  simp [BLATLayer.eval, BLATLayer.matrix, ← Matrix.CompactSVD.eval_def, ← hA_eq]

/-- Squared Euclidean norm of `WithLp.toLp 2 v` equals `dotProduct v v`. -/
theorem norm_sq_toLp_eq_dotProduct {n : ℕ} (v : Fin n → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 = dotProduct v v := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  simp [dotProduct, sq]

/-- Orthonormal-column matrices preserve Euclidean norms under `mulVec`. -/
theorem norm_mulVec_orthonormalCols {m r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (u : Fin r → ℝ) :
    ‖(WithLp.toLp 2 (U *ᵥ u) : EuclideanSpace ℝ (Fin m))‖ =
      ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin r))‖ := by
  have hsq : ‖(WithLp.toLp 2 (U *ᵥ u) : EuclideanSpace ℝ (Fin m))‖ ^ 2 =
      ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin r))‖ ^ 2 := by
    rw [norm_sq_toLp_eq_dotProduct, norm_sq_toLp_eq_dotProduct, Matrix.dotProduct_mulVec,
      Matrix.vecMul_mulVec, hU, Matrix.vecMul_one]
  nlinarith [norm_nonneg (WithLp.toLp 2 (U *ᵥ u) : EuclideanSpace ℝ (Fin m)),
    norm_nonneg (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin r))]

private lemma norm_transpose_mulVec_le_of_orthonormalCols {n r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) (w : Fin n → ℝ) :
    ‖(WithLp.toLp 2 (Vᵀ *ᵥ w) : EuclideanSpace ℝ (Fin r))‖ ≤
      ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))‖ := by
  let u := Vᵀ *ᵥ w
  let p := V *ᵥ u
  let q := w - p
  have horth : dotProduct p q = 0 := by
    have h1 : dotProduct p w = dotProduct u u := by
      dsimp [p, u]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose V,
        Matrix.vecMul_transpose, Matrix.transpose_transpose, dotProduct_comm]
    have h2 : dotProduct p p = dotProduct u u := by
      dsimp [p]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hV, Matrix.vecMul_one]
    calc dotProduct p q = dotProduct p w - dotProduct p p := dotProduct_sub p w p
      _ = 0 := by rw [h1, h2, sub_self]
  have hw_eq : w = p + q := (add_sub_cancel p w).symm
  have hsq : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin r))‖ ^ 2 ≤
      ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    have hp_norm : ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin n))‖ =
        ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin r))‖ :=
      norm_mulVec_orthonormalCols hV u
    rw [← hp_norm, norm_sq_toLp_eq_dotProduct, norm_sq_toLp_eq_dotProduct, hw_eq]
    have hexp : dotProduct (p + q) (p + q) =
        dotProduct p p + 2 * dotProduct p q + dotProduct q q := by
      simp only [add_dotProduct, dotProduct_add]
      rw [dotProduct_comm q p]
      ring
    have hqq : 0 ≤ dotProduct q q := by
      rw [← norm_sq_toLp_eq_dotProduct]; exact sq_nonneg _
    linarith
  nlinarith [norm_nonneg (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin r)),
    norm_nonneg (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))]

/-- **Upper $L$-Lipschitz Bound for All Dimensions (`BLATLayer`)**: for every `N, M : ℕ`,
`f.eval` is globally $L$-Lipschitz (`LipschitzWith L f.eval`). -/
theorem BLATLayer.lipschitzWith {N M : ℕ} {L : ℝ≥0} (f : BLATLayer N M L) :
    LipschitzWith L f.eval := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : f.eval x - f.eval y =
      WithLp.toLp 2 (f.U *ᵥ (Matrix.diagonal f.s *ᵥ (f.Vᵀ *ᵥ (x - y).ofLp))) := by
    have hm : f.matrix *ᵥ (x - y).ofLp =
        f.U *ᵥ (Matrix.diagonal f.s *ᵥ (f.Vᵀ *ᵥ (x - y).ofLp)) := by
      rw [BLATLayer.matrix, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hs : f.matrix *ᵥ x.ofLp - f.matrix *ᵥ y.ofLp = f.matrix *ᵥ (x - y).ofLp :=
      (Matrix.mulVec_sub _ _ _).symm
    ext i
    have hi := congrFun (hs.trans hm) i
    simpa [BLATLayer.eval, add_sub_add_right_eq_sub] using hi
  rw [hdiff, norm_mulVec_orthonormalCols f.hU]
  let u := f.Vᵀ *ᵥ (x - y).ofLp
  have hdiag_le : ‖(WithLp.toLp 2 (Matrix.diagonal f.s *ᵥ u) :
      EuclideanSpace ℝ (Fin (min M N)))‖ ≤
      (L : ℝ) * ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (min M N)))‖ := by
    have hsq : ‖(WithLp.toLp 2 (Matrix.diagonal f.s *ᵥ u) :
        EuclideanSpace ℝ (Fin (min M N)))‖ ^ 2 ≤
        ((L : ℝ) * ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (min M N)))‖) ^ 2 := by
      rw [norm_sq_toLp_eq_dotProduct, mul_pow, norm_sq_toLp_eq_dotProduct]
      simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h0 : 0 ≤ f.s i := (f.s_pos i).le
      have h1 : (f.s i) ^ 2 ≤ (L : ℝ) ^ 2 :=
        pow_le_pow_left₀ h0 (f.hs_hi i) 2
      calc f.s i * u i * (f.s i * u i) = (f.s i) ^ 2 * (u i * u i) := by ring
        _ ≤ (L : ℝ) ^ 2 * (u i * u i) := mul_le_mul_of_nonneg_right h1 (mul_self_nonneg _)
    have hL_nn : 0 ≤ (L : ℝ) := le_trans zero_le_one f.hL
    nlinarith [norm_nonneg (WithLp.toLp 2 (Matrix.diagonal f.s *ᵥ u) :
        EuclideanSpace ℝ (Fin (min M N))),
      mul_nonneg hL_nn (norm_nonneg (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (min M N))))]
  exact hdiag_le.trans (mul_le_mul_of_nonneg_left
    (norm_transpose_mulVec_le_of_orthonormalCols f.hV (x - y).ofLp)
    (le_trans zero_le_one f.hL))

/-- **Two-Sided $L$-Bi-Lipschitz Bound When $N \le M$ (Theorem 3.4)**: whenever $N \le M$,
`f.eval` satisfies both `AntilipschitzWith L f.eval` and `LipschitzWith L f.eval`
(`BiLipschitzWith L L f.eval`). -/
theorem BLATLayer.biLipschitzWith_of_le {N M : ℕ} {L : ℝ≥0} (f : BLATLayer N M L) (hNM : N ≤ M) :
    BiLipschitzWith L L f.eval := by
  refine ⟨?_, f.lipschitzWith⟩
  rw [antilipschitzWith_iff_le_mul_dist]
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : f.eval x - f.eval y =
      WithLp.toLp 2 (f.U *ᵥ (Matrix.diagonal f.s *ᵥ (f.Vᵀ *ᵥ (x - y).ofLp))) := by
    have hm : f.matrix *ᵥ (x - y).ofLp =
        f.U *ᵥ (Matrix.diagonal f.s *ᵥ (f.Vᵀ *ᵥ (x - y).ofLp)) := by
      rw [BLATLayer.matrix, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hs : f.matrix *ᵥ x.ofLp - f.matrix *ᵥ y.ofLp = f.matrix *ᵥ (x - y).ofLp :=
      (Matrix.mulVec_sub _ _ _).symm
    ext i
    have hi := congrFun (hs.trans hm) i
    simpa [BLATLayer.eval, add_sub_add_right_eq_sub] using hi
  rw [hdiff, norm_mulVec_orthonormalCols f.hU]
  let u := f.Vᵀ *ᵥ (x - y).ofLp
  have hVV : f.V * f.Vᵀ = 1 :=
    mul_transpose_eq_one_of_transpose_mul_eq_one (min_eq_right hNM) f.hV
  have hu_norm : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (min M N)))‖ = ‖x - y‖ := by
    have hsq : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (min M N)))‖ ^ 2 = ‖x - y‖ ^ 2 := by
      have hx_lp : x - y = WithLp.toLp 2 (x - y).ofLp := rfl
      rw [norm_sq_toLp_eq_dotProduct, hx_lp, norm_sq_toLp_eq_dotProduct]
      dsimp [u]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hVV,
        Matrix.one_mulVec]
    nlinarith [norm_nonneg (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (min M N))),
      norm_nonneg (x - y)]
  rw [← hu_norm]
  have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le zero_lt_one f.hL
  have hsq : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (min M N)))‖ ^ 2 ≤
      ((L : ℝ) * ‖(WithLp.toLp 2 (Matrix.diagonal f.s *ᵥ u) :
        EuclideanSpace ℝ (Fin (min M N)))‖) ^ 2 := by
    rw [norm_sq_toLp_eq_dotProduct, mul_pow, norm_sq_toLp_eq_dotProduct]
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : 1 ≤ (L : ℝ) * f.s i := (inv_le_iff_one_le_mul₀' hL_pos).mp (f.hs_lo i)
    have hsq1 : 1 ≤ ((L : ℝ) * f.s i) ^ 2 := by nlinarith
    calc u i * u i = 1 * (u i * u i) := (one_mul _).symm
      _ ≤ ((L : ℝ) * f.s i) ^ 2 * (u i * u i) :=
          mul_le_mul_of_nonneg_right hsq1 (mul_self_nonneg _)
      _ = (L : ℝ) ^ 2 * (f.s i * u i * (f.s i * u i)) := by ring
  nlinarith [norm_nonneg (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (min M N))),
    mul_nonneg hL_pos.le (norm_nonneg (WithLp.toLp 2 (Matrix.diagonal f.s *ᵥ u) :
      EuclideanSpace ℝ (Fin (min M N))))]

/-- **Square bLAT Bi-Lipschitz Theorem (Theorem 3.4, $M = N$)**: both the forward map `f.eval` and
the inverse map `f.invEval` of any square `BLATLayer M M L` are globally $L$-bi-Lipschitz. -/
theorem BLATLayer.square_biLipschitzWith {M : ℕ} {L : ℝ≥0} (f : BLATLayer M M L) :
    BiLipschitzWith L L f.eval ∧ BiLipschitzWith L L f.invEval := by
  refine ⟨f.biLipschitzWith_of_le (le_refl M), ?_⟩
  have hsym := f.symm.biLipschitzWith_of_le (le_refl M)
  have heq : f.symm.eval = f.invEval := funext f.symm_eval
  rwa [heq] at hsym

/-- **Dimensional Sharpness of Theorem 3.4 ($M < N$)**: whenever $M < N$, no `BLATLayer N M L` can
be `AntilipschitzWith K` (hence cannot be bi-Lipschitz) for any constant $K \ge 0$, and there
exists an explicit valid `BLATLayer 2 1 1` witnessing non-injectivity. -/
theorem erratum_thm_blat_not_antilipschitz_of_gt :
    (∀ {N M : ℕ} {L K : ℝ≥0}, M < N → ∀ f : BLATLayer N M L, ¬ AntilipschitzWith K f.eval) ∧
    (∃ f : BLATLayer 2 1 1, ∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ y ∧ f.eval x = f.eval y) := by
  refine ⟨fun {N M L K} hMN f hanti ↦ ?_, ?_⟩
  · have hinj : Injective f.eval := hanti.injective
    let linMap : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin M) :=
      Matrix.toEuclideanLin f.matrix
    have hlin_inj : Injective linMap := by
      intro x y hxy
      apply hinj
      have h : WithLp.toLp 2 (f.matrix *ᵥ x.ofLp) = WithLp.toLp 2 (f.matrix *ᵥ y.ofLp) := hxy
      simp only [BLATLayer.eval, h]
    have hle := LinearMap.finrank_le_finrank_of_injective hlin_inj
    simp only [finrank_euclideanSpace, Fintype.card_fin] at hle
    omega
  · let f : BLATLayer 2 1 1 :=
      { U := Matrix.of fun _ _ ↦ 1
        V := Matrix.of ![![1], ![0]]
        s := fun _ ↦ 1
        b := 0
        hL := le_rfl
        hU := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
        hV := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
        hs_lo := fun _ ↦ by norm_num
        hs_hi := fun _ ↦ by norm_num }
    refine ⟨f, 0, EuclideanSpace.single 1 1, ?_, ?_⟩
    · intro h0
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
      simp at h1
    · ext i
      fin_cases i; simp [f, BLATLayer.eval, BLATLayer.matrix, Matrix.mul_apply]

end BLATLayer

/-! ### 2. Affine Coupling Flow Layers (Definition 3.5) -/

section AffineCouplingFlowLayer

/-- Regularized positive scaling squash $\theta_L(s) = \exp(\log L \cdot \tanh s)$
(`main.tex:942–943`). -/
noncomputable def couplingScale (L : ℝ) (s : ℝ) : ℝ :=
  Real.exp (Real.log L * Real.tanh s)

/-- Definitional formula for `couplingScale`. -/
theorem couplingScale_def (L s : ℝ) :
    couplingScale L s = Real.exp (Real.log L * Real.tanh s) := rfl

/-- Evaluating `couplingScale L 0` yields `1`. -/
@[simp]
theorem couplingScale_zero (L : ℝ) : couplingScale L 0 = 1 := by simp [couplingScale]

/-- Range and positivity guarantee $\theta_L(s) \in [L^{-1}, L]$ for $L \ge 1$ (`main.tex:942–945`).
-/
theorem couplingScale_mem_Icc {L : ℝ} (hL : 1 ≤ L) (s : ℝ) :
    couplingScale L s ∈ Set.Icc L⁻¹ L ∧ 0 < couplingScale L s := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hlog_nn : 0 ≤ Real.log L := Real.log_nonneg hL
  rcases abs_lt.mp (Real.abs_tanh_lt_one s) with ⟨ht_lo, ht_hi⟩
  refine ⟨⟨?_, ?_⟩, Real.exp_pos _⟩
  · have hinv_eq : L⁻¹ = Real.exp (-Real.log L) := by
      rw [Real.exp_neg, Real.exp_log hL_pos]
    rw [hinv_eq, couplingScale]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · rw [couplingScale]
    calc Real.exp (Real.log L * Real.tanh s)
        ≤ Real.exp (Real.log L * 1) := Real.exp_le_exp.mpr (by nlinarith)
      _ = L := by rw [mul_one, Real.exp_log hL_pos]

/-- Leading-$d$ coordinate slice $x_1 \in \mathbb{R}^d$ of $x \in \mathbb{R}^M$ ($d \le M$). -/
def splitHead {M d : ℕ} (hd : d ≤ M) (x : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ x.ofLp ⟨i.1, i.2.trans_le hd⟩

/-- Definitional formula for `splitHead`. -/
theorem splitHead_def {M d : ℕ} (hd : d ≤ M) (x : EuclideanSpace ℝ (Fin M)) :
    splitHead hd x = WithLp.toLp 2 fun i ↦ x.ofLp ⟨i.1, i.2.trans_le hd⟩ := rfl

/-- Trailing-$(M - d)$ coordinate slice $x_2 \in \mathbb{R}^{M - d}$ of $x \in \mathbb{R}^M$. -/
def splitTail {M d : ℕ} (hd : d ≤ M) (x : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin (M - d)) :=
  WithLp.toLp 2 fun j ↦ x.ofLp ⟨d + j.1, by omega⟩

/-- Definitional formula for `splitTail`. -/
theorem splitTail_def {M d : ℕ} (hd : d ≤ M) (x : EuclideanSpace ℝ (Fin M)) :
    splitTail hd x = WithLp.toLp 2 fun j ↦ x.ofLp ⟨d + j.1, by omega⟩ := rfl

/-- Concatenates $x_1 \in \mathbb{R}^d$ and $x_2 \in \mathbb{R}^{M - d}$ into $\mathbb{R}^M$. -/
def joinSplit {M d : ℕ} (x₁ : EuclideanSpace ℝ (Fin d))
    (x₂ : EuclideanSpace ℝ (Fin (M - d))) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 fun k ↦
    if hk : k.1 < d then x₁.ofLp ⟨k.1, hk⟩
    else if hk2 : k.1 - d < M - d then x₂.ofLp ⟨k.1 - d, hk2⟩
    else 0

/-- Definitional formula for `joinSplit`. -/
theorem joinSplit_def {M d : ℕ} (x₁ : EuclideanSpace ℝ (Fin d))
    (x₂ : EuclideanSpace ℝ (Fin (M - d))) :
    joinSplit x₁ x₂ = WithLp.toLp 2 fun k ↦
      if hk : k.1 < d then x₁.ofLp ⟨k.1, hk⟩
      else if hk2 : k.1 - d < M - d then x₂.ofLp ⟨k.1 - d, hk2⟩
      else 0 := rfl

@[simp]
theorem splitHead_joinSplit {M d : ℕ} (hd : d ≤ M) (x₁ : EuclideanSpace ℝ (Fin d))
    (x₂ : EuclideanSpace ℝ (Fin (M - d))) :
    splitHead hd (joinSplit x₁ x₂) = x₁ := by
  ext i
  simp [splitHead, joinSplit]

@[simp]
theorem splitTail_joinSplit {M d : ℕ} (hd : d ≤ M) (x₁ : EuclideanSpace ℝ (Fin d))
    (x₂ : EuclideanSpace ℝ (Fin (M - d))) :
    splitTail hd (joinSplit x₁ x₂) = x₂ := by
  ext j
  have hnot : ¬ d + j.1 < d := by omega
  have hsub : d + j.1 - d < M - d := by omega
  dsimp only [splitTail, joinSplit]
  change (if hk : d + j.1 < d then x₁.ofLp ⟨d + j.1, hk⟩
    else if hk2 : d + j.1 - d < M - d then x₂.ofLp ⟨d + j.1 - d, hk2⟩ else 0) = x₂.ofLp j
  rw [dite_eq_right hnot, dite_eq_left hsub]
  have hj : (⟨d + j.1 - d, hsub⟩ : Fin (M - d)) = j := Fin.ext (by dsimp only; omega)
  rw [hj]

@[simp]
theorem joinSplit_split {M d : ℕ} (hd : d ≤ M) (x : EuclideanSpace ℝ (Fin M)) :
    joinSplit (splitHead hd x) (splitTail hd x) = x := by
  ext k
  change (if hk : k.1 < d then (splitHead hd x).ofLp ⟨k.1, hk⟩
    else if hk2 : k.1 - d < M - d then (splitTail hd x).ofLp ⟨k.1 - d, hk2⟩ else 0) = x.ofLp k
  by_cases hk : k.1 < d
  · rw [dite_eq_left hk]
    rfl
  · have hk2 : k.1 - d < M - d := by have := k.2; omega
    rw [dite_eq_right hk, dite_eq_left hk2]
    dsimp only [splitTail]
    have hk_eq : (⟨d + (k.1 - d), by omega⟩ : Fin M) = k := Fin.ext (by dsimp only; omega)
    exact congrArg x.ofLp hk_eq

/-- Affine coupling flow layer $g : \mathbb{R}^M \to \mathbb{R}^M$ (`main.tex:884–936`,
Definition 3.5) with split dimension $1 \le d < M$ and scaling bound $L \ge 1$. -/
structure AffineCouplingFlowLayer (M d : ℕ) (L : ℝ≥0) where
  /-- Split dimension satisfies $1 \le d$. -/
  hd_pos : 1 ≤ d
  /-- Split dimension satisfies $d < M$. -/
  hd_lt : d < M
  /-- Scaling regularizer satisfies $L \ge 1$. -/
  hL : 1 ≤ (L : ℝ)
  /-- First multiplicative scale conditioner $F : \mathbb{R}^{M - d} \to \mathbb{R}^d$. -/
  F : EuclideanSpace ℝ (Fin (M - d)) → EuclideanSpace ℝ (Fin d)
  /-- First shift conditioner $B : \mathbb{R}^{M - d} \to \mathbb{R}^d$. -/
  B : EuclideanSpace ℝ (Fin (M - d)) → EuclideanSpace ℝ (Fin d)
  /-- Second multiplicative scale conditioner $G : \mathbb{R}^d \to \mathbb{R}^{M - d}$. -/
  G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (M - d))
  /-- Second shift conditioner $C : \mathbb{R}^d \to \mathbb{R}^{M - d}$. -/
  C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (M - d))
  /-- Elementwise range bound $F(x_2)_i \in [L^{-1}, L]$. -/
  hF_range : ∀ x₂ i, (F x₂).ofLp i ∈ Set.Icc (L : ℝ)⁻¹ L
  /-- Elementwise range bound $G(y_1)_j \in [L^{-1}, L]$. -/
  hG_range : ∀ y₁ j, (G y₁).ofLp j ∈ Set.Icc (L : ℝ)⁻¹ L

/-- Forward evaluation $y = g(x)$ (`main.tex:890–905`, eq. 3.4):
$y_1 = \mathrm{diag}(F(x_2)) x_1 + B(x_2)$, $y_2 = \mathrm{diag}(G(y_1)) x_2 + C(y_1)$. -/
def AffineCouplingFlowLayer.eval {M d : ℕ} {L : ℝ≥0} (g : AffineCouplingFlowLayer M d L)
    (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  let x₁ := splitHead g.hd_lt.le x
  let x₂ := splitTail g.hd_lt.le x
  let y₁ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ (g.F x₂).ofLp i * x₁.ofLp i + (g.B x₂).ofLp i
  let y₂ : EuclideanSpace ℝ (Fin (M - d)) :=
    WithLp.toLp 2 fun j ↦ (g.G y₁).ofLp j * x₂.ofLp j + (g.C y₁).ofLp j
  joinSplit y₁ y₂

/-- Definitional formula for `AffineCouplingFlowLayer.eval`. -/
theorem AffineCouplingFlowLayer.eval_def {M d : ℕ} {L : ℝ≥0}
    (g : AffineCouplingFlowLayer M d L) (x : EuclideanSpace ℝ (Fin M)) :
    g.eval x =
      let x₁ := splitHead g.hd_lt.le x
      let x₂ := splitTail g.hd_lt.le x
      let y₁ : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun i ↦ (g.F x₂).ofLp i * x₁.ofLp i + (g.B x₂).ofLp i
      let y₂ : EuclideanSpace ℝ (Fin (M - d)) :=
        WithLp.toLp 2 fun j ↦ (g.G y₁).ofLp j * x₂.ofLp j + (g.C y₁).ofLp j
      joinSplit y₁ y₂ := rfl

/-- Closed-form inverse evaluation $x = g^{-1}(y)$ (`main.tex:919–935`, eq. 3.5):
$x_2 = \mathrm{diag}(G(y_1))^{-1}(y_2 - C(y_1))$,
$x_1 = \mathrm{diag}(F(x_2))^{-1}(y_1 - B(x_2))$. -/
noncomputable def AffineCouplingFlowLayer.invEval {M d : ℕ} {L : ℝ≥0}
    (g : AffineCouplingFlowLayer M d L) (y : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) :=
  let y₁ := splitHead g.hd_lt.le y
  let y₂ := splitTail g.hd_lt.le y
  let x₂ : EuclideanSpace ℝ (Fin (M - d)) :=
    WithLp.toLp 2 fun j ↦ ((g.G y₁).ofLp j)⁻¹ * (y₂.ofLp j - (g.C y₁).ofLp j)
  let x₁ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ ((g.F x₂).ofLp i)⁻¹ * (y₁.ofLp i - (g.B x₂).ofLp i)
  joinSplit x₁ x₂

/-- Exact left inverse identity `g.invEval (g.eval x) = x` (`main.tex:918–935`). -/
@[simp]
theorem AffineCouplingFlowLayer.invEval_eval {M d : ℕ} {L : ℝ≥0}
    (g : AffineCouplingFlowLayer M d L) (x : EuclideanSpace ℝ (Fin M)) :
    g.invEval (g.eval x) = x := by
  have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le zero_lt_one g.hL
  have hF_ne : ∀ x₂ i, (g.F x₂).ofLp i ≠ 0 := fun x₂ i ↦
    (lt_of_lt_of_le (inv_pos.mpr hL_pos) (g.hF_range x₂ i).1).ne'
  have hG_ne : ∀ y₁ j, (g.G y₁).ofLp j ≠ 0 := fun y₁ j ↦
    (lt_of_lt_of_le (inv_pos.mpr hL_pos) (g.hG_range y₁ j).1).ne'
  dsimp only [AffineCouplingFlowLayer.eval, AffineCouplingFlowLayer.invEval]
  rw [splitHead_joinSplit g.hd_lt.le, splitTail_joinSplit g.hd_lt.le]
  let x₁ := splitHead g.hd_lt.le x
  let x₂ := splitTail g.hd_lt.le x
  let y₁ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ (g.F x₂).ofLp i * x₁.ofLp i + (g.B x₂).ofLp i
  have hx₂_rec : (WithLp.toLp 2 fun j ↦
      ((g.G y₁).ofLp j)⁻¹ * (((g.G y₁).ofLp j * x₂.ofLp j + (g.C y₁).ofLp j) -
        (g.C y₁).ofLp j)) = x₂ := by
    ext j
    simp only [add_sub_cancel_right]
    exact inv_mul_cancel_left₀ (hG_ne y₁ j) _
  rw [hx₂_rec]
  have hx₁_rec : (WithLp.toLp 2 fun i ↦
      ((g.F x₂).ofLp i)⁻¹ * (y₁.ofLp i - (g.B x₂).ofLp i)) = x₁ := by
    ext i
    simp only [y₁, add_sub_cancel_right]
    exact inv_mul_cancel_left₀ (hF_ne x₂ i) _
  rw [hx₁_rec]
  exact joinSplit_split g.hd_lt.le x

/-- Exact right inverse identity `g.eval (g.invEval y) = y` (`main.tex:918–935`). -/
@[simp]
theorem AffineCouplingFlowLayer.eval_invEval {M d : ℕ} {L : ℝ≥0}
    (g : AffineCouplingFlowLayer M d L) (y : EuclideanSpace ℝ (Fin M)) :
    g.eval (g.invEval y) = y := by
  have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le zero_lt_one g.hL
  have hF_ne : ∀ x₂ i, (g.F x₂).ofLp i ≠ 0 := fun x₂ i ↦
    (lt_of_lt_of_le (inv_pos.mpr hL_pos) (g.hF_range x₂ i).1).ne'
  have hG_ne : ∀ y₁ j, (g.G y₁).ofLp j ≠ 0 := fun y₁ j ↦
    (lt_of_lt_of_le (inv_pos.mpr hL_pos) (g.hG_range y₁ j).1).ne'
  dsimp only [AffineCouplingFlowLayer.eval, AffineCouplingFlowLayer.invEval]
  rw [splitHead_joinSplit g.hd_lt.le, splitTail_joinSplit g.hd_lt.le]
  let y₁ := splitHead g.hd_lt.le y
  let y₂ := splitTail g.hd_lt.le y
  let x₂ : EuclideanSpace ℝ (Fin (M - d)) :=
    WithLp.toLp 2 fun j ↦ ((g.G y₁).ofLp j)⁻¹ * (y₂.ofLp j - (g.C y₁).ofLp j)
  have hy₁_rec : (WithLp.toLp 2 fun i ↦
      (g.F x₂).ofLp i * (((g.F x₂).ofLp i)⁻¹ * (y₁.ofLp i - (g.B x₂).ofLp i)) +
        (g.B x₂).ofLp i) = y₁ := by
    ext i
    dsimp only
    rw [mul_inv_cancel_left₀ (hF_ne x₂ i), sub_add_cancel]
  rw [hy₁_rec]
  have hy₂_rec : (WithLp.toLp 2 fun j ↦
      (g.G y₁).ofLp j * x₂.ofLp j + (g.C y₁).ofLp j) = y₂ := by
    ext j
    dsimp only [x₂]
    rw [mul_inv_cancel_left₀ (hG_ne y₁ j), sub_add_cancel]
  rw [hy₂_rec]
  exact joinSplit_split g.hd_lt.le y

/-- Permutation of `EuclideanSpace ℝ (Fin M)` induced by an `AffineCouplingFlowLayer`. -/
noncomputable def AffineCouplingFlowLayer.toEquiv {M d : ℕ} {L : ℝ≥0}
    (g : AffineCouplingFlowLayer M d L) : Equiv.Perm (EuclideanSpace ℝ (Fin M)) where
  toFun := g.eval
  invFun := g.invEval
  left_inv := g.invEval_eval
  right_inv := g.eval_invEval

/-- Parameter bundle for a single-hidden-layer `Real.tanh` MLP realization of an
`AffineCouplingFlowLayer` (`main.tex:940–945`). -/
structure MLPCouplingParams (M d : ℕ) where
  /-- Split dimension satisfies $1 \le d$. -/
  hd_pos : 1 ≤ d
  /-- Split dimension satisfies $d < M$. -/
  hd_lt : d < M
  /-- Scaling regularizer $L \ge 1$. -/
  L : ℝ≥0
  /-- Proof that $1 \le L$. -/
  hL : 1 ≤ (L : ℝ)
  /-- Hidden width of the single-hidden-layer $\tanh$-MLP for $\tilde{F}$. -/
  wF : ℕ
  /-- Hidden width of the single-hidden-layer $\tanh$-MLP for $B$. -/
  wB : ℕ
  /-- Hidden width of the single-hidden-layer $\tanh$-MLP for $\tilde{G}$. -/
  wG : ℕ
  /-- Hidden width of the single-hidden-layer $\tanh$-MLP for $C$. -/
  wC : ℕ
  /-- MLP parameters for pre-squash scale conditioner $\tilde{F} : \mathbb{R}^{M - d} \to
  \mathbb{R}^d$. -/
  θF : (ShallowNetwork.singleHiddenLayerSpec (M - d) wF d Real.tanh).Parameters
  /-- MLP parameters for shift conditioner $B : \mathbb{R}^{M - d} \to \mathbb{R}^d$. -/
  θB : (ShallowNetwork.singleHiddenLayerSpec (M - d) wB d Real.tanh).Parameters
  /-- MLP parameters for pre-squash scale conditioner $\tilde{G} : \mathbb{R}^d \to
  \mathbb{R}^{M - d}$. -/
  θG : (ShallowNetwork.singleHiddenLayerSpec d wG (M - d) Real.tanh).Parameters
  /-- MLP parameters for shift conditioner $C : \mathbb{R}^d \to \mathbb{R}^{M - d}$. -/
  θC : (ShallowNetwork.singleHiddenLayerSpec d wC (M - d) Real.tanh).Parameters

/-- Realizes `MLPCouplingParams M d` as an `AffineCouplingFlowLayer M d p.L` with
$F_i = \theta_L(\tilde{F}_i)$ and $G_j = \theta_L(\tilde{G}_j)$ (`main.tex:940–945`). -/
noncomputable def MLPCouplingParams.toLayer {M d : ℕ} (p : MLPCouplingParams M d) :
    AffineCouplingFlowLayer M d p.L where
  hd_pos := p.hd_pos
  hd_lt := p.hd_lt
  hL := p.hL
  F x₂ := WithLp.toLp 2 fun i ↦
    couplingScale p.L
      ((ShallowNetwork.singleHiddenLayerSpec (M - d) p.wF d Real.tanh).realize p.θF x₂.ofLp i)
  B x₂ := WithLp.toLp 2
    ((ShallowNetwork.singleHiddenLayerSpec (M - d) p.wB d Real.tanh).realize p.θB x₂.ofLp)
  G y₁ := WithLp.toLp 2 fun j ↦
    couplingScale p.L
      ((ShallowNetwork.singleHiddenLayerSpec d p.wG (M - d) Real.tanh).realize p.θG y₁.ofLp j)
  C y₁ := WithLp.toLp 2
    ((ShallowNetwork.singleHiddenLayerSpec d p.wC (M - d) Real.tanh).realize p.θC y₁.ofLp)
  hF_range _ _ := (couplingScale_mem_Icc p.hL _).1
  hG_range _ _ := (couplingScale_mem_Icc p.hL _).1

/-- Evaluation formula for `(p : MLPCouplingParams M d).toLayer.eval`. -/
theorem MLPCouplingParams.toLayer_eval {M d : ℕ} (p : MLPCouplingParams M d)
    (x : EuclideanSpace ℝ (Fin M)) :
    p.toLayer.eval x =
      let x₁ := splitHead p.hd_lt.le x
      let x₂ := splitTail p.hd_lt.le x
      let y₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦
        couplingScale p.L ((ShallowNetwork.singleHiddenLayerSpec (M - d) p.wF d Real.tanh).realize
          p.θF x₂.ofLp i) * x₁.ofLp i +
        (ShallowNetwork.singleHiddenLayerSpec (M - d) p.wB d Real.tanh).realize p.θB x₂.ofLp i
      let y₂ : EuclideanSpace ℝ (Fin (M - d)) := WithLp.toLp 2 fun j ↦
        couplingScale p.L ((ShallowNetwork.singleHiddenLayerSpec d p.wG (M - d) Real.tanh).realize
          p.θG y₁.ofLp j) * x₂.ofLp j +
        (ShallowNetwork.singleHiddenLayerSpec d p.wC (M - d) Real.tanh).realize p.θC y₁.ofLp j
      joinSplit y₁ y₂ := rfl

/-- **$M = 1$ Split-Dimension Boundary Note**: when $M = 1$, no split $1 \le d < 1$ exists, so
`AffineCouplingFlowLayer 1 d L` is empty (`erratum_def_coupling_dim_one`). -/
theorem erratum_def_coupling_dim_one (d : ℕ) (L : ℝ≥0) :
    IsEmpty (AffineCouplingFlowLayer 1 d L) :=
  ⟨fun g ↦ by have h1 := g.hd_pos; have h2 := g.hd_lt; omega⟩

end AffineCouplingFlowLayer

/-! ### 3. Invertible Coupling Flow Networks (Definition 3.6) -/

section InvertibleCouplingFlowNet

/-- Single paired block $(f_k, g_k)$ of an invertible coupling flow network on $\mathbb{R}^M$,
consisting of a square `BLATLayer` $f_k$ followed by an `AffineCouplingFlowLayer` $g_k$. -/
structure CouplingFlowBlock (M : ℕ) where
  /-- Regularization bound $L_{f,k} \ge 1$ of $f_k$. -/
  L_blat : ℝ≥0
  /-- Square bLAT layer $f_k : \mathbb{R}^M \to \mathbb{R}^M$. -/
  blat : BLATLayer M M L_blat
  /-- Split dimension $1 \le d_k < M$ of $g_k$. -/
  d_coup : ℕ
  /-- Regularization bound $L_{g,k} \ge 1$ of $g_k$. -/
  L_coup : ℝ≥0
  /-- Affine coupling flow layer $g_k : \mathbb{R}^M \to \mathbb{R}^M$. -/
  coup : AffineCouplingFlowLayer M d_coup L_coup

/-- Forward block evaluation $(g_k \circ f_k)(x)$. -/
def CouplingFlowBlock.eval {M : ℕ} (blk : CouplingFlowBlock M)
    (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  blk.coup.eval (blk.blat.eval x)

/-- Inverse block evaluation $(f_k^{-1} \circ g_k^{-1})(y)$. -/
noncomputable def CouplingFlowBlock.invEval {M : ℕ} (blk : CouplingFlowBlock M)
    (y : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  blk.blat.invEval (blk.coup.invEval y)

@[simp]
theorem CouplingFlowBlock.invEval_eval {M : ℕ} (blk : CouplingFlowBlock M)
    (x : EuclideanSpace ℝ (Fin M)) : blk.invEval (blk.eval x) = x := by
  simp [CouplingFlowBlock.eval, CouplingFlowBlock.invEval]

@[simp]
theorem CouplingFlowBlock.eval_invEval {M : ℕ} (blk : CouplingFlowBlock M)
    (y : EuclideanSpace ℝ (Fin M)) : blk.eval (blk.invEval y) = y := by
  simp [CouplingFlowBlock.eval, CouplingFlowBlock.invEval]

/-- Invertible coupling flow network of depth $K$ on $\mathbb{R}^M$ (`main.tex:955–970`,
Definition 3.6): alternating composition $h = g_K \circ f_K \circ \dots \circ g_1 \circ f_1$. -/
structure InvertibleCouplingFlowNet (M K : ℕ) where
  /-- Sequence of $K$ paired `(bLAT, AffineCouplingFlow)` blocks. -/
  blocks : Fin K → CouplingFlowBlock M

/-- Evaluates $h = g_K \circ f_K \circ \dots \circ g_1 \circ f_1$ (`main.tex:963`, eq. 3.6). -/
def InvertibleCouplingFlowNet.eval {M : ℕ} :
    ∀ {K : ℕ}, InvertibleCouplingFlowNet M K → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)
  | 0, _, x => x
  | _ + 1, net, x =>
      (⟨fun k ↦ net.blocks k.succ⟩ : InvertibleCouplingFlowNet M _).eval
        ((net.blocks 0).eval x)

/-- Evaluates $h^{-1} = f_1^{-1} \circ g_1^{-1} \circ \dots \circ f_K^{-1} \circ g_K^{-1}$
(`main.tex:968`, eq. 3.7). -/
noncomputable def InvertibleCouplingFlowNet.invEval {M : ℕ} :
    ∀ {K : ℕ}, InvertibleCouplingFlowNet M K → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)
  | 0, _, y => y
  | _ + 1, net, y =>
      (net.blocks 0).invEval
        ((⟨fun k ↦ net.blocks k.succ⟩ : InvertibleCouplingFlowNet M _).invEval y)

/-- Exact left inverse identity `net.invEval (net.eval x) = x` (`main.tex:963–969`). -/
@[simp]
theorem InvertibleCouplingFlowNet.invEval_eval {M : ℕ} :
    ∀ {K : ℕ} (net : InvertibleCouplingFlowNet M K) (x : EuclideanSpace ℝ (Fin M)),
      net.invEval (net.eval x) = x
  | 0, _, _ => rfl
  | _ + 1, net, x => by
      simp only [InvertibleCouplingFlowNet.eval, InvertibleCouplingFlowNet.invEval,
        invEval_eval, CouplingFlowBlock.invEval_eval]

/-- Exact right inverse identity `net.eval (net.invEval y) = y` (`main.tex:963–969`). -/
@[simp]
theorem InvertibleCouplingFlowNet.eval_invEval {M : ℕ} :
    ∀ {K : ℕ} (net : InvertibleCouplingFlowNet M K) (y : EuclideanSpace ℝ (Fin M)),
      net.eval (net.invEval y) = y
  | 0, _, _ => rfl
  | _ + 1, net, y => by
      simp only [InvertibleCouplingFlowNet.eval, InvertibleCouplingFlowNet.invEval,
        CouplingFlowBlock.eval_invEval, eval_invEval]

/-- Permutation induced by an `InvertibleCouplingFlowNet M K`. -/
noncomputable def InvertibleCouplingFlowNet.toEquiv {M K : ℕ}
    (net : InvertibleCouplingFlowNet M K) : Equiv.Perm (EuclideanSpace ℝ (Fin M)) where
  toFun := net.eval
  invFun := net.invEval
  left_inv := net.invEval_eval
  right_inv := net.eval_invEval

/-- Single-hidden-layer `Real.tanh`-MLP parameterized block $(f_k, g_k)$ on $\mathbb{R}^M$. -/
structure MLPCouplingFlowBlock (M : ℕ) where
  /-- Regularization bound $L_{f,k} \ge 1$ of $f_k$. -/
  L_blat : ℝ≥0
  /-- Square bLAT layer $f_k$. -/
  blat : BLATLayer M M L_blat
  /-- Split dimension $1 \le d_k < M$ of $g_k$. -/
  d_coup : ℕ
  /-- Single-hidden-layer `Real.tanh` MLP parameters for $g_k$. -/
  coupParams : MLPCouplingParams M d_coup

/-- Converts an `MLPCouplingFlowBlock M` into a `CouplingFlowBlock M`. -/
noncomputable def MLPCouplingFlowBlock.toBlock {M : ℕ} (b : MLPCouplingFlowBlock M) :
    CouplingFlowBlock M :=
  ⟨b.L_blat, b.blat, b.d_coup, b.coupParams.L, b.coupParams.toLayer⟩

/-- Single-hidden-layer `Real.tanh`-MLP parameterized invertible coupling flow network of depth $K$
on $\mathbb{R}^M$. -/
structure MLPInvertibleCouplingFlowNet (M K : ℕ) where
  /-- Sequence of $K$ MLP-parameterized `(bLAT, AffineCouplingFlow)` blocks. -/
  blocks : Fin K → MLPCouplingFlowBlock M

/-- Underlying `InvertibleCouplingFlowNet M K` of an `MLPInvertibleCouplingFlowNet M K`. -/
noncomputable def MLPInvertibleCouplingFlowNet.toNet {M K : ℕ}
    (net : MLPInvertibleCouplingFlowNet M K) : InvertibleCouplingFlowNet M K :=
  ⟨fun k ↦ (net.blocks k).toBlock⟩

/-- Evaluation of a 1-block `MLPInvertibleCouplingFlowNet M 1`. -/
@[simp]
theorem MLPInvertibleCouplingFlowNet.toNet_singleton_eval {M : ℕ}
    (b : MLPCouplingFlowBlock M) (x : EuclideanSpace ℝ (Fin M)) :
    (⟨fun _ ↦ b⟩ : MLPInvertibleCouplingFlowNet M 1).toNet.eval x =
      b.coupParams.toLayer.eval (b.blat.eval x) := rfl

/-- Casting the block-count index along `hK : K₁ = K₂` preserves `eval`. -/
theorem eval_cast_blocks {M K₁ K₂ : ℕ} (hK : K₁ = K₂) (net : InvertibleCouplingFlowNet M K₁)
    (x : EuclideanSpace ℝ (Fin M)) :
    (⟨fun idx ↦ net.blocks (Fin.cast hK.symm idx)⟩ : InvertibleCouplingFlowNet M K₂).eval x =
      net.eval x := by
  subst hK
  rfl

/-- Sequential composition (`net₂ ∘ net₁`) of two `MLPInvertibleCouplingFlowNet`s. -/
def MLPInvertibleCouplingFlowNet.append {M K₁ K₂ : ℕ}
    (net₁ : MLPInvertibleCouplingFlowNet M K₁) (net₂ : MLPInvertibleCouplingFlowNet M K₂) :
    MLPInvertibleCouplingFlowNet M (K₁ + K₂) :=
  ⟨Fin.append net₁.blocks net₂.blocks⟩

@[simp]
theorem MLPInvertibleCouplingFlowNet.toNet_append_eval {M : ℕ} :
    ∀ {K₁ K₂ : ℕ} (net₁ : MLPInvertibleCouplingFlowNet M K₁)
      (net₂ : MLPInvertibleCouplingFlowNet M K₂) (x : EuclideanSpace ℝ (Fin M)),
      (net₁.append net₂).toNet.eval x = net₂.toNet.eval (net₁.toNet.eval x)
  | 0, K₂, net₁, net₂, x => by
      have hcast : (net₁.append net₂).toNet =
          ⟨fun idx ↦ net₂.toNet.blocks (Fin.cast (Nat.zero_add K₂) idx)⟩ := by
        refine congrArg InvertibleCouplingFlowNet.mk (funext fun idx ↦ ?_)
        simp only [MLPInvertibleCouplingFlowNet.append, MLPInvertibleCouplingFlowNet.toNet]
        have hidx : idx = Fin.natAdd 0 (Fin.cast (Nat.zero_add K₂) idx) :=
          Fin.ext (by simp)
        conv_lhs => rw [hidx]
        rw [Fin.append_right]
      rw [hcast, eval_cast_blocks (Nat.zero_add K₂).symm net₂.toNet x]
      rfl
  | K₁ + 1, K₂, net₁, net₂, x => by
      let tail₁ : MLPInvertibleCouplingFlowNet M K₁ := ⟨fun k ↦ net₁.blocks k.succ⟩
      let stepped : InvertibleCouplingFlowNet M ((K₁ + K₂) + 1) :=
        ⟨fun idx ↦ (net₁.append net₂).toNet.blocks
          (Fin.cast (Nat.succ_add K₁ K₂).symm idx)⟩
      have hstep_eq : (net₁.append net₂).toNet.eval x = stepped.eval x :=
        (eval_cast_blocks (Nat.succ_add K₁ K₂) (net₁.append net₂).toNet x).symm
      rw [hstep_eq]
      simp only [InvertibleCouplingFlowNet.eval]
      have hb0 : stepped.blocks 0 = (net₁.blocks 0).toBlock := by
        simp only [stepped, MLPInvertibleCouplingFlowNet.append, MLPInvertibleCouplingFlowNet.toNet]
        have h0 : Fin.cast (Nat.succ_add K₁ K₂).symm (0 : Fin ((K₁ + K₂) + 1)) =
            Fin.castAdd K₂ (0 : Fin (K₁ + 1)) := Fin.ext rfl
        rw [h0, Fin.append_left]
      have hsucc : (⟨fun k : Fin (K₁ + K₂) ↦ stepped.blocks k.succ⟩ :
          InvertibleCouplingFlowNet M (K₁ + K₂)) = (tail₁.append net₂).toNet := by
        refine congrArg InvertibleCouplingFlowNet.mk (funext fun k ↦ ?_)
        simp only [stepped, MLPInvertibleCouplingFlowNet.append,
          MLPInvertibleCouplingFlowNet.toNet, tail₁]
        congr 1
        refine Fin.addCases (m := K₁) (n := K₂) (motive := fun idx ↦
            Fin.append net₁.blocks net₂.blocks
              (Fin.cast (Nat.succ_add K₁ K₂).symm idx.succ) =
            Fin.append (fun i : Fin K₁ ↦ net₁.blocks i.succ) net₂.blocks idx)
          (fun i ↦ by
            have hs : Fin.cast (Nat.succ_add K₁ K₂).symm (Fin.castAdd K₂ i).succ =
                Fin.castAdd K₂ i.succ := Fin.ext (by simp)
            rw [hs, Fin.append_left, Fin.append_left])
          (fun j ↦ by
            have hs : Fin.cast (Nat.succ_add K₁ K₂).symm (Fin.natAdd K₁ j).succ =
                Fin.natAdd (K₁ + 1) j := Fin.ext (by simp [Nat.add_right_comm, Nat.add_assoc])
            rw [hs, Fin.append_right, Fin.append_right]) k
      rw [hb0, hsucc]
      exact toNet_append_eval tail₁ net₂ _

/-- Concatenates a finite family `fseq : Fin N → MLPInvertibleCouplingFlowNet M K` of fixed-depth
networks in index order $0, 1, \dots, N - 1$. -/
def MLPInvertibleCouplingFlowNet.concatSeq {M K : ℕ} :
    ∀ {N : ℕ}, (Fin N → MLPInvertibleCouplingFlowNet M K) → MLPInvertibleCouplingFlowNet M (N * K)
  | 0, _ => ⟨fun idx ↦ Fin.elim0 (Fin.cast (Nat.zero_mul K) idx)⟩
  | N + 1, fseq =>
      let prev := (concatSeq (fun i : Fin N ↦ fseq i.castSucc)).append (fseq (Fin.last N))
      ⟨fun idx ↦ prev.blocks (Fin.cast (by ring) idx)⟩

@[simp]
theorem MLPInvertibleCouplingFlowNet.concatSeq_zero_eval {M K : ℕ}
    (fseq : Fin 0 → MLPInvertibleCouplingFlowNet M K) (x : EuclideanSpace ℝ (Fin M)) :
    (concatSeq fseq).toNet.eval x = x := by
  let emptyNet : InvertibleCouplingFlowNet M 0 := ⟨Fin.elim0⟩
  have hcast : (concatSeq fseq).toNet =
      ⟨fun idx ↦ emptyNet.blocks (Fin.cast (Nat.zero_mul K) idx)⟩ := by
    refine congrArg InvertibleCouplingFlowNet.mk (funext fun idx ↦ ?_)
    exact Fin.elim0 (Fin.cast (Nat.zero_mul K) idx)
  rw [hcast, eval_cast_blocks (Nat.zero_mul K).symm emptyNet x]
  rfl

theorem MLPInvertibleCouplingFlowNet.concatSeq_succ_eval {M K N : ℕ}
    (fseq : Fin (N + 1) → MLPInvertibleCouplingFlowNet M K) (x : EuclideanSpace ℝ (Fin M)) :
    (concatSeq fseq).toNet.eval x =
      (fseq (Fin.last N)).toNet.eval
        ((concatSeq (fun i : Fin N ↦ fseq i.castSucc)).toNet.eval x) := by
  let prev := (concatSeq (fun i : Fin N ↦ fseq i.castSucc)).append (fseq (Fin.last N))
  have hcast : (concatSeq fseq).toNet =
      ⟨fun idx ↦ prev.toNet.blocks (Fin.cast (by ring) idx)⟩ := by
    refine congrArg InvertibleCouplingFlowNet.mk (funext fun idx ↦ ?_)
    rfl
  rw [hcast, eval_cast_blocks (by ring) prev.toNet x]
  exact toNet_append_eval _ _ x

end InvertibleCouplingFlowNet

/-! ### 4. Canonical Identity and Invertible Affine MLP Flow Blocks -/

section CanonicalMLPBlocks

/-- Pointwise coordinate formula for `ShallowNetwork.singleHiddenLayerSpec.realize`. -/
theorem mlp_realize_apply {d_in W d_out : ℕ} {ψ : ℝ → ℝ}
    (θ : (ShallowNetwork.singleHiddenLayerSpec d_in W d_out ψ).Parameters)
    (x : Fin d_in → ℝ) (j : Fin d_out) :
    (ShallowNetwork.singleHiddenLayerSpec d_in W d_out ψ).realize θ x j =
      ∑ k : Fin W, (θ 1).1 j k * ψ (∑ l : Fin d_in, (θ 0).1 k l * x l + (θ 0).2 k) +
        (θ 1).2 j := by
  have hact : (ShallowNetwork.singleHiddenLayerSpec d_in W d_out ψ).layerActivation (0 : Fin 2) =
      ψ :=
    (ShallowNetwork.singleHiddenLayerSpec d_in W d_out ψ).layerActivation_castSucc (0 : Fin 1)
  have hpref0 :
      (ShallowNetwork.singleHiddenLayerSpec d_in W d_out ψ).evalPrefix θ x (0 : Fin 2).castSucc =
        x :=
    (ShallowNetwork.singleHiddenLayerSpec d_in W d_out ψ).evalPrefix_zero θ x
  have hpref1 :
      (ShallowNetwork.singleHiddenLayerSpec d_in W d_out ψ).evalPrefix θ x
        (Fin.last 1).castSucc =
      fun k : Fin W ↦ ψ (((θ 0).1 *ᵥ x) k + (θ 0).2 k) := by
    ext k
    have hs := congrFun
      ((ShallowNetwork.singleHiddenLayerSpec d_in W d_out ψ).evalPrefix_succ θ x 0) k
    exact hs.trans (by
      change (ShallowNetwork.singleHiddenLayerSpec d_in W d_out ψ).layerActivation 0
        (((θ 0).1 *ᵥ (ShallowNetwork.singleHiddenLayerSpec d_in W d_out ψ).evalPrefix θ x
          (0 : Fin 2).castSucc) k + (θ 0).2 k) = _
      rw [hact, hpref0])
  have hr := congrFun
    ((ShallowNetwork.singleHiddenLayerSpec d_in W d_out ψ).realize_succ θ x) j
  exact hr.trans (by
    change (((θ 1).1 *ᵥ (ShallowNetwork.singleHiddenLayerSpec d_in W d_out ψ).evalPrefix θ x
      (Fin.last 1).castSucc) j + (θ 1).2 j) = _
    rw [hpref1]
    simp only [Matrix.mulVec, dotProduct]
    rfl)

/-- Packages hidden and output layer weights/biases into `singleHiddenLayerSpec.Parameters`. -/
def mkMLPParams {d_in W d_out : ℕ}
    (W₁ : Matrix (Fin W) (Fin d_in) ℝ) (b₁ : Fin W → ℝ)
    (W₂ : Matrix (Fin d_out) (Fin W) ℝ) (b₂ : Fin d_out → ℝ) :
    (ShallowNetwork.singleHiddenLayerSpec d_in W d_out Real.tanh).Parameters :=
  Fin.cons (W₁, b₁) (Fin.cons (W₂, b₂) fun i ↦ Fin.elim0 i)

/-- First layer tuple of `mkMLPParams`. -/
@[simp]
theorem mkMLPParams_zero {d_in W d_out : ℕ}
    (W₁ : Matrix (Fin W) (Fin d_in) ℝ) (b₁ : Fin W → ℝ)
    (W₂ : Matrix (Fin d_out) (Fin W) ℝ) (b₂ : Fin d_out → ℝ) :
    mkMLPParams W₁ b₁ W₂ b₂ 0 = (W₁, b₁) := rfl

/-- Second layer tuple of `mkMLPParams`. -/
@[simp]
theorem mkMLPParams_one {d_in W d_out : ℕ}
    (W₁ : Matrix (Fin W) (Fin d_in) ℝ) (b₁ : Fin W → ℝ)
    (W₂ : Matrix (Fin d_out) (Fin W) ℝ) (b₂ : Fin d_out → ℝ) :
    mkMLPParams W₁ b₁ W₂ b₂ 1 = (W₂, b₂) := rfl

/-- All-zero width-1 `Real.tanh` MLP parameter tuple. -/
def zeroMLPParams (d_in d_out : ℕ) :
    (ShallowNetwork.singleHiddenLayerSpec d_in 1 d_out Real.tanh).Parameters :=
  mkMLPParams 0 0 0 0

/-- Evaluating `zeroMLPParams` yields identically `0`. -/
theorem realize_zeroMLPParams {d_in d_out : ℕ} (x : Fin d_in → ℝ) (j : Fin d_out) :
    (ShallowNetwork.singleHiddenLayerSpec d_in 1 d_out Real.tanh).realize
      (zeroMLPParams d_in d_out) x j = 0 := by
  rw [mlp_realize_apply]
  simp [zeroMLPParams]

/-- Identity `MLPCouplingParams M 1` for $M \ge 2$ (`F ≡ 1, B ≡ 0, G ≡ 1, C ≡ 0`). -/
def idMLPCouplingParams {M : ℕ} (hM : 2 ≤ M) : MLPCouplingParams M 1 where
  hd_pos := le_rfl
  hd_lt := by omega
  L := 1
  hL := by norm_num
  wF := 1
  wB := 1
  wG := 1
  wC := 1
  θF := zeroMLPParams (M - 1) 1
  θB := zeroMLPParams (M - 1) 1
  θG := zeroMLPParams 1 (M - 1)
  θC := zeroMLPParams 1 (M - 1)

@[simp]
theorem idMLPCouplingParams_eval {M : ℕ} (hM : 2 ≤ M) (x : EuclideanSpace ℝ (Fin M)) :
    (idMLPCouplingParams hM).toLayer.eval x = x := by
  rw [MLPCouplingParams.toLayer_eval]
  ext k
  simp only [idMLPCouplingParams, joinSplit, WithLp.ofLp_toLp]
  by_cases hk0 : k.1 < 1
  · rw [dite_eq_left hk0]
    simp only [realize_zeroMLPParams, couplingScale_zero, one_mul, add_zero, splitHead,
      WithLp.ofLp_toLp]
  · have hk2 : k.1 - 1 < M - 1 := by have := k.2; omega
    rw [dite_eq_right hk0, dite_eq_left hk2]
    simp only [WithLp.ofLp_toLp, realize_zeroMLPParams, couplingScale_zero, one_mul, add_zero,
      splitTail]
    exact congrArg x.ofLp (Fin.ext (by dsimp only; omega))

/-- Wraps any invertible affine map $x \mapsto A x + b$ (`A.det ≠ 0`) into a 1-block
`MLPInvertibleCouplingFlowNet M 1` (`M ≥ 2`). -/
noncomputable def affineMLPFlowNet {M : ℕ} (hM : 2 ≤ M) (A : Matrix (Fin M) (Fin M) ℝ)
    (hdet : A.det ≠ 0) (b : EuclideanSpace ℝ (Fin M)) : MLPInvertibleCouplingFlowNet M 1 :=
  let S := BLATLayer.ofInvertibleMatrix A hdet b
  ⟨fun _ ↦ ⟨S.1, S.2.1, 1, idMLPCouplingParams hM⟩⟩

@[simp]
theorem affineMLPFlowNet_eval {M : ℕ} (hM : 2 ≤ M) (A : Matrix (Fin M) (Fin M) ℝ)
    (hdet : A.det ≠ 0) (b x : EuclideanSpace ℝ (Fin M)) :
    (affineMLPFlowNet hM A hdet b).toNet.eval x = WithLp.toLp 2 (A *ᵥ x.ofLp) + b := by
  simp [affineMLPFlowNet, MLPInvertibleCouplingFlowNet.toNet, InvertibleCouplingFlowNet.eval,
    MLPCouplingFlowBlock.toBlock, CouplingFlowBlock.eval,
    (BLATLayer.ofInvertibleMatrix A hdet b).2.2]

end CanonicalMLPBlocks

end Papers.arxiv_2402_15839

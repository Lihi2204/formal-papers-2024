module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mataigne, P.-A. Absil, Nina Miolane,
   "Bounds on the geodesic distances on the Stiefel manifold for a family of Riemannian
   metrics", arXiv:2408.07072, https://arxiv.org/abs/2408.07072, DOI:
   https://doi.org/10.1016/j.laa.2025.10.003. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.StiefelBetaMetric
public import PaperLib.Geometry.Riemannian.StiefelGeodesic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2408_07072.Defs
public import Papers.arxiv_2408_07072.MatrixExpIdentities
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# Closed-Form $\beta$-Geodesics, Bilipschitz Equivalence, and Frobenius Diameter

Formalizes Sections 2.2, 3, and 4 of `Bounds on the geodesic distances on the Stiefel manifold for
a family of Riemannian metrics` (`arXiv:2408.07072v3`), including:

* **Theorem 2.1 (`thm_geodesics`, `thm_geodesics_smul`, `thm_geodesics_rectId`,
  `thm_geodesics_reduced`)**: closed-form matrix-exponential parameterization of the Riemannian
  exponential $\mathrm{Exp}_{\beta, U}(\Delta)$ in both full and reduced $2p \times 2p$ forms.
* **Problem 2.2 (`exists_isRiemannianLog`)**: existence of a minimal Riemannian logarithm
  $\Delta \in \mathrm{Log}_{\beta, U}(\tilde{U})$ when $p < n$.
* **Lemma 3.1 (`lem_firstlem_edist`, `lem_firstlem`)**: metric-comparison monotonicity for
  geodesic distances under pointwise tangent-norm bounds.
* **Theorem 3.2, Corollaries 3.3 and 3.4 (`thm_equivalence_a`, `thm_equivalence_b`,
  `cor_allbounds`, `cor_special`)**: sharp bilipschitz equivalence among all $\beta$-geodesic
  distances, and between the canonical ($\beta = 1/2$) and Euclidean ($\beta = 1$) distances.
* **Theorem 3.5 (`thm_tightness_a`, `thm_tightness_b`, `thm_tightness`)**: repaired attainment of
  the bilipschitz constants on nontrivial pairs $U \ne \tilde{U}$, together with boundary
  counterexamples (`erratum_thm_tightness_a_p_eq_one`, `erratum_thm_tightness_b_n_eq_p`,
  `erratum_thm_tightness_b_p_eq_zero`) at the excluded boundaries $p = 1$, $p = 0$, and $n = p$.
* **Lemma 4.1 (`norm_sub_toMatrix_mem_Icc`, `lem_frobenius_diameter`)**: surjectivity of the
  Frobenius distance onto $[0, 2\sqrt{p}]$ when $p < n$.

## Source correspondence

* `Bounds_on_Stiefel_SM_PA_NM_V3.tex` (`arXiv:2408.07072v3`):
  Section 2.2 (`\label{thm:geodesics}`, `\label{eq:paramgeogeneral}`,
  `\label{prob:truelogproblem}`), Section 3 (`\label{lem:firstlem}`, `\label{thm:equivalence}`,
  `\label{cor:allbounds}`, `\label{cor:special}`, `\label{thm:tightness}`), and Section 4
  (`\label{lem:frobenius_diameter}`).

## Formalization notes

* Theorem 3.5 (`\label{thm:tightness}`) requires $p \ge 2$ in part (a) and $0 < p < n$ in
  part (b) for nontrivial pairs $U \ne \tilde{U}$ (see `Papers/arxiv-2408.07072/README.md`,
  `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2408_07072

open Bundle Manifold Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Manifold Topology

noncomputable section

/-! ### 1. Closed-form Riemannian exponential and logarithm (Section 2.2) -/

private lemma exp_stiefelTop_eq {m : Type*} [Fintype m] [DecidableEq m]
    {ht : @IsTopologicalRing (Matrix m m ℝ)
      (Stiefel.instMatrixFrobeniusTopologicalSpace m m ℝ) _}
    (M : Matrix m m ℝ) :
    @NormedSpace.exp (Matrix m m ℝ) _
        (Stiefel.instMatrixFrobeniusTopologicalSpace m m ℝ) ht M =
      NormedSpace.exp M := by
  convert rfl; rfl

private lemma exp_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α α ℝ) (e : α ≃ β) :
    NormedSpace.exp (M.submatrix e.symm e.symm) = (NormedSpace.exp M).submatrix e.symm e.symm := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := ℝ)
  have hpow : ∀ k : ℕ, (M.submatrix e.symm e.symm) ^ k = (M ^ k).submatrix e.symm e.symm := by
    intro k
    induction k with
    | zero =>
      ext i j
      simp [Matrix.one_apply, e.symm.injective.eq_iff]
    | succ k ih =>
      rw [pow_succ, ih, Matrix.submatrix_mul_equiv (M ^ k) M e.symm e.symm e.symm, ← pow_succ]
  ext i j
  rw [Matrix.submatrix_apply]
  exact Matrix.exp_apply_eq_of_forall_pow_apply_eq _ _ i j (e.symm i) (e.symm j) fun k ↦ by
    rw [hpow k, Matrix.submatrix_apply]

private lemma fromCols_exp_fromRows_submatrix {n p q m : ℕ} (hm : p + q = m)
    (U : Matrix (Fin n) (Fin p) ℝ) (Q : Matrix (Fin n) (Fin q) ℝ)
    (K : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (M : Matrix (Fin n) (Fin m) ℝ)
    (hM : ∀ i j, M i j =
      if h : (j : ℕ) < p then U i ⟨j, h⟩ else Q i ⟨(j : ℕ) - p, by omega⟩) :
    let e : Fin p ⊕ Fin q ≃ Fin m := finSumFinEquiv.trans (finCongr hm)
    M * NormedSpace.exp (K.submatrix e.symm e.symm) * rectId m p =
      Matrix.fromCols U Q * NormedSpace.exp K *
        Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin q) (Fin p) ℝ) := by
  intro e
  have hcol : M = (Matrix.fromCols U Q).submatrix id e.symm := by
    ext i j
    rw [Matrix.submatrix_apply, id_eq, hM i j]
    by_cases hj : (j : ℕ) < p
    · have hes : e.symm j = Sum.inl ⟨j, hj⟩ := e.symm_apply_eq.mpr (Fin.ext (by simp [e]))
      simp [hj, hes]
    · have hes : e.symm j = Sum.inr ⟨(j : ℕ) - p, by omega⟩ :=
        e.symm_apply_eq.mpr (Fin.ext (by simp [e]; omega))
      simp [hj, hes]
  have hrow : rectId m p =
      (Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ)
        (0 : Matrix (Fin q) (Fin p) ℝ)).submatrix e.symm id := by
    ext i j
    simp only [rectId_apply, Matrix.submatrix_apply, id_eq]
    by_cases hi : (i : ℕ) < p
    · have hes : e.symm i = Sum.inl ⟨i, hi⟩ := e.symm_apply_eq.mpr (Fin.ext (by simp [e]))
      rw [hes, Matrix.fromRows_apply_inl, Matrix.one_apply]
      simp [Fin.ext_iff]
    · have hes : e.symm i = Sum.inr ⟨(i : ℕ) - p, by omega⟩ :=
        e.symm_apply_eq.mpr (Fin.ext (by simp [e]; omega))
      rw [hes, Matrix.fromRows_apply_inr, Matrix.zero_apply, ite_eq_right_iff]
      intro hij
      omega
  rw [hcol, hrow, exp_submatrix_equiv _ e,
    Matrix.submatrix_mul_equiv (Matrix.fromCols U Q) (NormedSpace.exp K) id e.symm e.symm,
    Matrix.submatrix_mul_equiv _ (Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) 0) id e.symm id,
    Matrix.submatrix_id_id]

/-- **Theorem 2.1 (`\label{thm:geodesics}`, `\label{eq:paramgeogeneral}`), full form.**
For $U \in \mathrm{St}(n, p)$, $\beta > 0$, $\Delta \in T_U \mathrm{St}(n, p)$, and any
orthogonal completion $Q \in \mathrm{St}(n, n - p)$ with $Q^\top U = 0$ and
$Q B = (I - U U^\top)\Delta$, letting $A := U^\top \Delta$, the Riemannian exponential satisfies
$\mathrm{Exp}_{\beta, U}(\Delta) = [U\ Q]\exp(\dots)[I_p; 0]\exp((1 - 2\beta)A)$. -/
theorem thm_geodesics {n p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ U))
    {Q : Matrix (Fin n) (Fin (n - p)) ℝ} {B : Matrix (Fin (n - p)) (Fin p) ℝ}
    (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * Stiefel.toMatrix U = 0)
    (hQB : Q * B = (1 - Stiefel.toMatrix U * (Stiefel.toMatrix U)ᵀ) *
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ) :
    let A := (Stiefel.toMatrix U)ᵀ *
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ
    Stiefel.toMatrix (TauCeti.Manifold.riemannianExp
        (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
        (Stiefel.WithBetaMetric (Fin n) p β hβ) (Stiefel.toWithBeta hβ U) Δ).ofWithMetric =
      Matrix.fromCols (Stiefel.toMatrix U) Q *
        NormedSpace.exp (Matrix.fromBlocks ((2 * β) • A) (-Bᵀ) B 0) *
        Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ)
          (0 : Matrix (Fin (n - p)) (Fin p) ℝ) *
        NormedSpace.exp ((1 - 2 * β) • A) := by
  intro A
  have h := Stiefel.toMatrix_riemannianExp_withBetaMetric hβ (Stiefel.toWithBeta hβ U) Δ
    (A := A) hQ (by simpa [Stiefel.ofWithMetric_toWithBeta] using hQU)
    (by rw [Stiefel.ofWithMetric_toWithBeta]) (by simpa [Stiefel.ofWithMetric_toWithBeta] using hQB)
  simpa only [Stiefel.betaGeodesicMatrix_def, Stiefel.betaGeodesicGenerator_def,
    Stiefel.ofWithMetric_toWithBeta, one_smul, mul_one, exp_stiefelTop_eq] using h

/-- **Theorem 2.1 (`\label{thm:geodesics}`), geodesic ray $t \mapsto \mathrm{Exp}_{\beta, U}(t
\Delta)$.** -/
theorem thm_geodesics_smul {n p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ U))
    {Q : Matrix (Fin n) (Fin (n - p)) ℝ} {B : Matrix (Fin (n - p)) (Fin p) ℝ}
    (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * Stiefel.toMatrix U = 0)
    (hQB : Q * B = (1 - Stiefel.toMatrix U * (Stiefel.toMatrix U)ᵀ) *
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ) (t : ℝ) :
    let A := (Stiefel.toMatrix U)ᵀ *
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ
    Stiefel.toMatrix (TauCeti.Manifold.riemannianExp
        (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
        (Stiefel.WithBetaMetric (Fin n) p β hβ) (Stiefel.toWithBeta hβ U)
        (t • Δ)).ofWithMetric =
      Matrix.fromCols (Stiefel.toMatrix U) Q *
        NormedSpace.exp (t • Matrix.fromBlocks ((2 * β) • A) (-Bᵀ) B 0) *
        Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ)
          (0 : Matrix (Fin (n - p)) (Fin p) ℝ) *
        NormedSpace.exp (((1 - 2 * β) * t) • A) := by
  intro A
  have h := Stiefel.toMatrix_riemannianExp_smul_withBetaMetric hβ (Stiefel.toWithBeta hβ U) Δ
    (A := A) hQ (by simpa [Stiefel.ofWithMetric_toWithBeta] using hQU)
    (by rw [Stiefel.ofWithMetric_toWithBeta])
    (by simpa [Stiefel.ofWithMetric_toWithBeta] using hQB) t
  simpa only [Stiefel.betaGeodesicMatrix_def, Stiefel.betaGeodesicGenerator_def,
    Stiefel.ofWithMetric_toWithBeta, exp_stiefelTop_eq] using h

/-- **Theorem 2.1 (`\label{eq:paramgeogeneral}`), `rectId n p` form for $p \le n$.**
Reindexes the block matrix in `thm_geodesics` to $\mathbb{R}^{n \times n}$ and identifies
$[I_p; 0]$ with $I_{n \times p}$ (`rectId n p`). -/
theorem thm_geodesics_rectId {n p : ℕ} (hpn : p ≤ n) {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ U))
    {Q : Matrix (Fin n) (Fin (n - p)) ℝ} {B : Matrix (Fin (n - p)) (Fin p) ℝ}
    (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * Stiefel.toMatrix U = 0)
    (hQB : Q * B = (1 - Stiefel.toMatrix U * (Stiefel.toMatrix U)ᵀ) *
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ) :
    let e : Fin p ⊕ Fin (n - p) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hpn))
    let A := (Stiefel.toMatrix U)ᵀ *
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ
    Stiefel.toMatrix (TauCeti.Manifold.riemannianExp
        (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
        (Stiefel.WithBetaMetric (Fin n) p β hβ) (Stiefel.toWithBeta hβ U) Δ).ofWithMetric =
      (appendCols (Stiefel.toMatrix U) Q).submatrix id
          (finCongr (Nat.add_sub_cancel' hpn).symm) *
        NormedSpace.exp
          ((Matrix.fromBlocks ((2 * β) • A) (-Bᵀ) B 0).submatrix e.symm e.symm) *
        rectId n p * NormedSpace.exp ((1 - 2 * β) • A) := by
  intro e A
  rw [fromCols_exp_fromRows_submatrix (Nat.add_sub_cancel' hpn) (Stiefel.toMatrix U) Q _ _
    (fun i j ↦ by simp [appendCols_apply])]
  exact thm_geodesics hβ U Δ hQ hQU hQB

/-- **Theorem 2.1, reduced $2p \times 2p$ form ($2p \le n$).**
Uses a reduced decomposition $Q B = (I - U U^\top) \Delta$ with $Q \in \mathrm{St}(n, p)$ and
$B \in \mathbb{R}^{p \times p}$, expressing $\mathrm{Exp}_{\beta, U}(\Delta)$ via a
$2p \times 2p$ matrix exponential and $I_{2p \times p}$. -/
theorem thm_geodesics_reduced {n p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ U))
    {Q : Matrix (Fin n) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * Stiefel.toMatrix U = 0)
    (hQB : Q * B = (1 - Stiefel.toMatrix U * (Stiefel.toMatrix U)ᵀ) *
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ) :
    let e := finTwoMulEquiv p
    let A := (Stiefel.toMatrix U)ᵀ *
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ
    Stiefel.toMatrix (TauCeti.Manifold.riemannianExp
        (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
        (Stiefel.WithBetaMetric (Fin n) p β hβ) (Stiefel.toWithBeta hβ U) Δ).ofWithMetric =
      horizontalConcat (Stiefel.toMatrix U) Q *
        NormedSpace.exp
          ((Matrix.fromBlocks ((2 * β) • A) (-Bᵀ) B 0).submatrix e.symm e.symm) *
        rectId (2 * p) p * NormedSpace.exp ((1 - 2 * β) • A) := by
  intro e A
  dsimp only [e]
  rw [finTwoMulEquiv_def,
    fromCols_exp_fromRows_submatrix (two_mul p).symm (Stiefel.toMatrix U) Q _ _
      (fun i j ↦ by simp [horizontalConcat_apply])]
  have h := Stiefel.toMatrix_riemannianExp_withBetaMetric hβ (Stiefel.toWithBeta hβ U) Δ
    (A := A) hQ (by simpa [Stiefel.ofWithMetric_toWithBeta] using hQU)
    (by rw [Stiefel.ofWithMetric_toWithBeta]) (by simpa [Stiefel.ofWithMetric_toWithBeta] using hQB)
  simpa only [Stiefel.betaGeodesicMatrix_def, Stiefel.betaGeodesicGenerator_def,
    Stiefel.ofWithMetric_toWithBeta, one_smul, mul_one, exp_stiefelTop_eq] using h

/-- **Existence of reduced $2p \times 2p$ exponential decomposition when $2p \le n$.** -/
theorem exists_thm_geodesics_reduced {n p : ℕ} (h2p : 2 * p ≤ n) {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ U)) :
    ∃ (Q : Matrix (Fin n) (Fin p) ℝ) (B : Matrix (Fin p) (Fin p) ℝ),
      Qᵀ * Q = 1 ∧ Qᵀ * Stiefel.toMatrix U = 0 ∧
      Q * B = (1 - Stiefel.toMatrix U * (Stiefel.toMatrix U)ᵀ) *
        Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ ∧
      Stiefel.toMatrix (TauCeti.Manifold.riemannianExp
          (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
          (Stiefel.WithBetaMetric (Fin n) p β hβ) (Stiefel.toWithBeta hβ U) Δ).ofWithMetric =
        horizontalConcat (Stiefel.toMatrix U) Q *
          NormedSpace.exp
            ((Matrix.fromBlocks ((2 * β) • ((Stiefel.toMatrix U)ᵀ *
              Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ))
              (-Bᵀ) B 0).submatrix (finTwoMulEquiv p).symm (finTwoMulEquiv p).symm) *
          rectId (2 * p) p *
          NormedSpace.exp ((1 - 2 * β) • ((Stiefel.toMatrix U)ᵀ *
            Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ)) := by
  obtain ⟨Q, B, hQ, hQU, hQB⟩ := Stiefel.exists_orth_decomp_fin
    (by simpa using h2p) (Stiefel.transpose_toMatrix_mul_self U)
    (Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ)
  exact ⟨Q, B, hQ, hQU, hQB, thm_geodesics_reduced hβ U Δ hQ hQU hQB⟩

/-- **Problem 2.2 (`\label{prob:truelogproblem}`): Existence of a Riemannian logarithm.**
When $p < n$ and $\beta > 0$, every pair $U, \tilde{U} \in \mathrm{St}(n, p)$ admits a minimal
tangent vector $\Delta \in T_U \mathrm{St}(n, p)$ satisfying `IsRiemannianLog hβ U Ũ Δ`. -/
theorem exists_isRiemannianLog {n p : ℕ} (hpn : p < n) {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    ∃ Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ U), IsRiemannianLog hβ U Ũ Δ := by
  let _ := Stiefel.preconnectedSpace_withBetaMetric (ι := Fin n) (by simpa using hpn) β hβ
  obtain ⟨Δ, hΔ_exp, hΔ_norm⟩ :=
    TauCeti.Manifold.exists_riemannianExp_eq_and_enorm_eq_riemannianEDist_of_compactSpace
      (I := Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ U) (Stiefel.toWithBeta hβ Ũ)
  refine ⟨Δ, (isRiemannianLog_iff hβ).mpr ⟨hΔ_exp, ?_⟩⟩
  have h1 := congrArg ENNReal.toReal hΔ_norm
  rwa [toReal_eNorm, ← Stiefel.betaEDist_def, ← Stiefel.betaDist_def] at h1

/-! ### 2. Metric comparison and bilipschitz equivalence (Section 3) -/

private lemma pathELength_toWithMetric_le_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {nₐ n_b : ℕ∞ω}
    (gₐ : ContMDiffRiemannianMetric I nₐ E (fun x : M ↦ TangentSpace I x))
    (g_b : ContMDiffRiemannianMetric I n_b E (fun x : M ↦ TangentSpace I x))
    {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ (x : M) (v : TangentSpace I x),
      Real.sqrt (gₐ.inner x v v) ≤ μ * Real.sqrt (g_b.inner x v v))
    {γ : ℝ → TauCeti.WithMetric g_b}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1)) :
    Manifold.pathELength I
        (fun t ↦ TauCeti.WithMetric.toWithMetric gₐ (γ t).ofWithMetric) 0 1 ≤
      ENNReal.ofReal μ * Manifold.pathELength I γ 0 1 := by
  set γₐ : ℝ → TauCeti.WithMetric gₐ :=
    fun t ↦ TauCeti.WithMetric.toWithMetric gₐ (γ t).ofWithMetric
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
    Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
    ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall ?_)
  intro t ht
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
  have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := (hγ.contMDiffAt hnhds).mdifferentiableAt one_ne_zero
  have hγₐt : MDifferentiableAt 𝓘(ℝ, ℝ) I γₐ t :=
    ((TauCeti.WithMetric.hasMFDerivAt_toWithMetric (γ t).ofWithMetric).mdifferentiableAt.comp t
      ((TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (γ t)).mdifferentiableAt.comp t hγt))
  have hcomp_eq : TauCeti.WithMetric.ofWithMetric ∘ γₐ = TauCeti.WithMetric.ofWithMetric ∘ γ :=
    funext fun _ ↦ rfl
  have hu :
      mfderiv I I TauCeti.WithMetric.ofWithMetric (γₐ t) (mfderiv 𝓘(ℝ, ℝ) I γₐ t 1) =
        mfderiv I I TauCeti.WithMetric.ofWithMetric (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) := by
    have h1 := DFunLike.congr_fun
      (mfderiv_comp t
        (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (γₐ t)).mdifferentiableAt hγₐt) 1
    have h2 := DFunLike.congr_fun
      (mfderiv_comp t
        (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (γ t)).mdifferentiableAt hγt) 1
    simp only [← ContinuousLinearMap.comp_apply, ← h1, ← h2]
    exact DFunLike.congr_fun
      (Filter.EventuallyEq.mfderiv_eq (Filter.Eventually.of_forall (congrFun hcomp_eq))) 1
  set u := mfderiv I I TauCeti.WithMetric.ofWithMetric (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
  have hna : ‖mfderiv 𝓘(ℝ, ℝ) I γₐ t 1‖ = Real.sqrt (gₐ.inner (γ t).ofWithMetric u u) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      TauCeti.WithMetric.inner_def, hu]
  have hnb : ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ = Real.sqrt (g_b.inner (γ t).ofWithMetric u u) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      TauCeti.WithMetric.inner_def]
  rw [← ofReal_norm, ← ofReal_norm, hna, hnb, ← ENNReal.ofReal_mul hμ0]
  exact ENNReal.ofReal_le_ofReal (hμ (γ t).ofWithMetric u)

/-- **Lemma 3.1 (`\label{lem:firstlem}`), finite-`edist` version for `0 ≤ μ`.** -/
theorem lem_firstlem_edist_of_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {nₐ n_b : ℕ∞ω}
    (gₐ : ContMDiffRiemannianMetric I nₐ E (fun x : M ↦ TangentSpace I x))
    (g_b : ContMDiffRiemannianMetric I n_b E (fun x : M ↦ TangentSpace I x))
    {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ (x : M) (v : TangentSpace I x),
      Real.sqrt (gₐ.inner x v v) ≤ μ * Real.sqrt (g_b.inner x v v))
    {x y : M}
    (hfin : Manifold.riemannianEDist I (TauCeti.WithMetric.toWithMetric g_b x)
      (TauCeti.WithMetric.toWithMetric g_b y) < ⊤) :
    Manifold.riemannianEDist I (TauCeti.WithMetric.toWithMetric gₐ x)
        (TauCeti.WithMetric.toWithMetric gₐ y) ≤
      ENNReal.ofReal μ * Manifold.riemannianEDist I (TauCeti.WithMetric.toWithMetric g_b x)
        (TauCeti.WithMetric.toWithMetric g_b y) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have hlt : Manifold.riemannianEDist I (TauCeti.WithMetric.toWithMetric g_b x)
      (TauCeti.WithMetric.toWithMetric g_b y) <
      Manifold.riemannianEDist I (TauCeti.WithMetric.toWithMetric g_b x)
        (TauCeti.WithMetric.toWithMetric g_b y) +
        (if μ = 0 then (1 : ℝ≥0∞) else (ε : ℝ≥0∞) / ENNReal.ofReal μ) := by
    refine ENNReal.lt_add_right hfin.ne ?_
    split_ifs with h0
    · exact one_ne_zero
    · exact (ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofReal_ne_top).ne'
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlt
  let γₐ : ℝ → TauCeti.WithMetric gₐ :=
    fun t ↦ TauCeti.WithMetric.toWithMetric gₐ (γ t).ofWithMetric
  have hγₐ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γₐ (Icc 0 1) :=
    (TauCeti.WithMetric.contMDiff_toWithMetric.comp
      TauCeti.WithMetric.contMDiff_ofWithMetric).comp_contMDiffOn hγ
  have hda : Manifold.riemannianEDist I (TauCeti.WithMetric.toWithMetric gₐ x)
      (TauCeti.WithMetric.toWithMetric gₐ y) ≤ Manifold.pathELength I γₐ 0 1 :=
    Manifold.riemannianEDist_le_pathELength hγₐ
      (by simp [γₐ, h0]) (by simp [γₐ, h1]) zero_le_one
  refine hda.trans ((pathELength_toWithMetric_le_mul gₐ g_b hμ0 hμ hγ).trans ?_)
  by_cases hμz : μ = 0
  · subst hμz
    simp
  · have hμpos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμz)
    have hmul := mul_le_mul_right hlen.le (ENNReal.ofReal μ)
    rw [ite_eq_right_iff.mpr fun h ↦ (hμz h).elim, mul_add,
      ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hμpos).ne' ENNReal.ofReal_ne_top] at hmul
    exact hmul

/-- **Lemma 3.1 (`\label{lem:firstlem}`), extended-distance form for `0 < μ`.** -/
theorem lem_firstlem_edist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {nₐ n_b : ℕ∞ω}
    (gₐ : ContMDiffRiemannianMetric I nₐ E (fun x : M ↦ TangentSpace I x))
    (g_b : ContMDiffRiemannianMetric I n_b E (fun x : M ↦ TangentSpace I x))
    {μ : ℝ} (hμ0 : 0 < μ)
    (hμ : ∀ (x : M) (v : TangentSpace I x),
      Real.sqrt (gₐ.inner x v v) ≤ μ * Real.sqrt (g_b.inner x v v))
    (x y : M) :
    Manifold.riemannianEDist I (TauCeti.WithMetric.toWithMetric gₐ x)
        (TauCeti.WithMetric.toWithMetric gₐ y) ≤
      ENNReal.ofReal μ * Manifold.riemannianEDist I (TauCeti.WithMetric.toWithMetric g_b x)
        (TauCeti.WithMetric.toWithMetric g_b y) := by
  by_cases hfin : Manifold.riemannianEDist I (TauCeti.WithMetric.toWithMetric g_b x)
      (TauCeti.WithMetric.toWithMetric g_b y) < ⊤
  · exact lem_firstlem_edist_of_lt_top gₐ g_b hμ0.le hμ hfin
  · rw [not_lt, top_le_iff] at hfin
    rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hμ0).ne']
    exact le_top

/-- **Lemma 3.1 (`\label{lem:firstlem}`), real-valued geodesic distance form for all `0 ≤ μ`.** -/
theorem lem_firstlem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {nₐ n_b : ℕ∞ω}
    (gₐ : ContMDiffRiemannianMetric I nₐ E (fun x : M ↦ TangentSpace I x))
    (g_b : ContMDiffRiemannianMetric I n_b E (fun x : M ↦ TangentSpace I x))
    {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ (x : M) (v : TangentSpace I x),
      Real.sqrt (gₐ.inner x v v) ≤ μ * Real.sqrt (g_b.inner x v v))
    (x y : M) :
    (Manifold.riemannianEDist I (TauCeti.WithMetric.toWithMetric gₐ x)
        (TauCeti.WithMetric.toWithMetric gₐ y)).toReal ≤
      μ * (Manifold.riemannianEDist I (TauCeti.WithMetric.toWithMetric g_b x)
        (TauCeti.WithMetric.toWithMetric g_b y)).toReal := by
  by_cases hfin : Manifold.riemannianEDist I (TauCeti.WithMetric.toWithMetric g_b x)
      (TauCeti.WithMetric.toWithMetric g_b y) < ⊤
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)
      (lem_firstlem_edist_of_lt_top gₐ g_b hμ0 hμ hfin)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hμ0] at h
  · rw [not_lt, top_le_iff] at hfin
    have ha_top : Manifold.riemannianEDist I (TauCeti.WithMetric.toWithMetric gₐ x)
        (TauCeti.WithMetric.toWithMetric gₐ y) = ⊤ := by
      by_contra hne
      have hJ := (TauCeti.Manifold.joined_of_riemannianEDist_lt_top (lt_top_iff_ne_top.mpr hne)).map
        (TauCeti.WithMetric.continuous_ofWithMetric (g := gₐ))
      have hJb := hJ.map (TauCeti.WithMetric.continuous_toWithMetric (g := g_b))
      rw [TauCeti.WithMetric.ofWithMetric_toWithMetric,
        TauCeti.WithMetric.ofWithMetric_toWithMetric] at hJb
      have hlt : Manifold.riemannianEDist I (TauCeti.WithMetric.toWithMetric g_b x)
          (TauCeti.WithMetric.toWithMetric g_b y) < ⊤ :=
        (TauCeti.Manifold.riemannianEDist_lt_top_iff_mem_connectedComponent I).mpr
          (pathComponent_subset_component _ hJb)
      exact hlt.ne hfin
    simp [hfin, ha_top]

private lemma sqrt_betaMetric_inner_le_of_le {n p : ℕ} {β₁ β₂ : ℝ} (hβ₂ : 0 < β₂)
    (hβ : β₂ ≤ β₁) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (v : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) U) :
    Real.sqrt ((Stiefel.betaMetric (Fin n) p β₁ (lt_of_lt_of_le hβ₂ hβ)).inner U v v) ≤
      Real.sqrt (β₁ / β₂) * Real.sqrt ((Stiefel.betaMetric (Fin n) p β₂ hβ₂).inner U v v) := by
  have hratio : 1 ≤ β₁ / β₂ := (one_le_div hβ₂).mpr hβ
  rw [← Real.sqrt_mul (div_nonneg (lt_of_lt_of_le hβ₂ hβ).le hβ₂.le)]
  refine Real.sqrt_le_sqrt ?_
  simp only [Stiefel.betaMetric_inner,
    Stiefel.betaAmbientBilin_self_eq _ (Stiefel.transpose_toMatrix_mul_self U)]
  have hnorm2 : 0 ≤ ‖(1 - Stiefel.toMatrix U * (Stiefel.toMatrix U)ᵀ) *
      Stiefel.tangentToMatrix U v‖ ^ 2 := sq_nonneg _
  calc β₁ * ‖(Stiefel.toMatrix U)ᵀ * Stiefel.tangentToMatrix U v‖ ^ 2 +
        ‖(1 - Stiefel.toMatrix U * (Stiefel.toMatrix U)ᵀ) * Stiefel.tangentToMatrix U v‖ ^ 2
      ≤ β₁ * ‖(Stiefel.toMatrix U)ᵀ * Stiefel.tangentToMatrix U v‖ ^ 2 +
          (β₁ / β₂) * ‖(1 - Stiefel.toMatrix U * (Stiefel.toMatrix U)ᵀ) *
            Stiefel.tangentToMatrix U v‖ ^ 2 :=
        add_le_add_right (le_mul_of_one_le_left hnorm2 hratio) _
    _ = β₁ / β₂ *
          (β₂ * ‖(Stiefel.toMatrix U)ᵀ * Stiefel.tangentToMatrix U v‖ ^ 2 +
            ‖(1 - Stiefel.toMatrix U * (Stiefel.toMatrix U)ᵀ) *
              Stiefel.tangentToMatrix U v‖ ^ 2) := by
        field_simp

private lemma sqrt_betaMetric_inner_le_of_le_right {n p : ℕ} {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ : β₁ ≤ β₂) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (v : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) U) :
    Real.sqrt ((Stiefel.betaMetric (Fin n) p β₁ hβ₁).inner U v v) ≤
      1 * Real.sqrt ((Stiefel.betaMetric (Fin n) p β₂ (lt_of_lt_of_le hβ₁ hβ)).inner U v v) := by
  rw [one_mul]
  refine Real.sqrt_le_sqrt ?_
  simp only [Stiefel.betaMetric_inner,
    Stiefel.betaAmbientBilin_self_eq _ (Stiefel.transpose_toMatrix_mul_self U)]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hβ (sq_nonneg _)) _

/-- **Theorem 3.2(a) (`\label{thm:equivalence}`), extended distance.**
If $0 < \beta_2 \le \beta_1$, then $d_{\beta_1}^{\mathrm{ext}} \le \sqrt{\beta_1 / \beta_2} \,
d_{\beta_2}^{\mathrm{ext}}$. -/
theorem thm_equivalence_a_edist {n p : ℕ} {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : β₂ ≤ β₁) (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    Stiefel.betaEDist (Fin n) p β₁ hβ₁ U Ũ ≤
      ENNReal.ofReal (Real.sqrt (β₁ / β₂)) * Stiefel.betaEDist (Fin n) p β₂ hβ₂ U Ũ := by
  simp only [Stiefel.betaEDist_def, Stiefel.toWithBeta_def]
  exact lem_firstlem_edist (Stiefel.betaMetric (Fin n) p β₁ hβ₁)
    (Stiefel.betaMetric (Fin n) p β₂ hβ₂) (Real.sqrt_pos.mpr (div_pos hβ₁ hβ₂))
    (sqrt_betaMetric_inner_le_of_le hβ₂ hβ) U Ũ

/-- **Theorem 3.2(b) (`\label{thm:equivalence}`), extended distance.**
If $0 < \beta_1 \le \beta_2$, then $d_{\beta_1}^{\mathrm{ext}} \le d_{\beta_2}^{\mathrm{ext}}$. -/
theorem thm_equivalence_b_edist {n p : ℕ} {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : β₁ ≤ β₂) (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    Stiefel.betaEDist (Fin n) p β₁ hβ₁ U Ũ ≤ Stiefel.betaEDist (Fin n) p β₂ hβ₂ U Ũ := by
  simp only [Stiefel.betaEDist_def, Stiefel.toWithBeta_def]
  simpa using lem_firstlem_edist (Stiefel.betaMetric (Fin n) p β₁ hβ₁)
    (Stiefel.betaMetric (Fin n) p β₂ hβ₂) zero_lt_one
    (sqrt_betaMetric_inner_le_of_le_right hβ₁ hβ) U Ũ

/-- **Theorem 3.2(a) (`\label{thm:equivalence}`).**
If $0 < \beta_2 \le \beta_1$, then
$d_{\beta_1}(U, \tilde{U}) \le \sqrt{\beta_1 / \beta_2}\, d_{\beta_2}(U, \tilde{U})$. -/
theorem thm_equivalence_a {n p : ℕ} {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : β₂ ≤ β₁) (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    Stiefel.betaDist (Fin n) p β₁ hβ₁ U Ũ ≤
      Real.sqrt (β₁ / β₂) * Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ := by
  simp only [Stiefel.betaDist_def, Stiefel.betaEDist_def, Stiefel.toWithBeta_def]
  exact lem_firstlem (Stiefel.betaMetric (Fin n) p β₁ hβ₁) (Stiefel.betaMetric (Fin n) p β₂ hβ₂)
    (Real.sqrt_nonneg _) (sqrt_betaMetric_inner_le_of_le hβ₂ hβ) U Ũ

/-- **Theorem 3.2(b) (`\label{thm:equivalence}`).**
If $0 < \beta_1 \le \beta_2$, then $d_{\beta_1}(U, \tilde{U}) \le d_{\beta_2}(U, \tilde{U})$. -/
theorem thm_equivalence_b {n p : ℕ} {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : β₁ ≤ β₂) (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    Stiefel.betaDist (Fin n) p β₁ hβ₁ U Ũ ≤ Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ := by
  simp only [Stiefel.betaDist_def, Stiefel.betaEDist_def, Stiefel.toWithBeta_def]
  simpa using lem_firstlem (Stiefel.betaMetric (Fin n) p β₁ hβ₁)
    (Stiefel.betaMetric (Fin n) p β₂ hβ₂) zero_le_one
    (sqrt_betaMetric_inner_le_of_le_right hβ₁ hβ) U Ũ

/-- **Corollary 3.3 (`\label{cor:allbounds}`), extended distance.** -/
theorem cor_allbounds_edist {n p : ℕ} {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    ENNReal.ofReal (min 1 (Real.sqrt (β₁ / β₂))) * Stiefel.betaEDist (Fin n) p β₂ hβ₂ U Ũ ≤
        Stiefel.betaEDist (Fin n) p β₁ hβ₁ U Ũ ∧
      Stiefel.betaEDist (Fin n) p β₁ hβ₁ U Ũ ≤
        ENNReal.ofReal (max 1 (Real.sqrt (β₁ / β₂))) * Stiefel.betaEDist (Fin n) p β₂ hβ₂ U Ũ := by
  have hsq : ENNReal.ofReal (Real.sqrt (β₁ / β₂)) * ENNReal.ofReal (Real.sqrt (β₂ / β₁)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (div_pos hβ₁ hβ₂).le,
      div_mul_div_cancel₀ hβ₂.ne', div_self hβ₁.ne', Real.sqrt_one, ENNReal.ofReal_one]
  rcases le_total β₁ β₂ with h12 | h21
  · refine ⟨?_, ?_⟩
    · calc ENNReal.ofReal (min 1 (Real.sqrt (β₁ / β₂))) * Stiefel.betaEDist (Fin n) p β₂ hβ₂ U Ũ
          ≤ ENNReal.ofReal (Real.sqrt (β₁ / β₂)) *
              (ENNReal.ofReal (Real.sqrt (β₂ / β₁)) *
                Stiefel.betaEDist (Fin n) p β₁ hβ₁ U Ũ) := by
            gcongr
            · exact min_le_right _ _
            · exact thm_equivalence_a_edist hβ₂ hβ₁ h12 U Ũ
        _ = Stiefel.betaEDist (Fin n) p β₁ hβ₁ U Ũ := by rw [← mul_assoc, hsq, one_mul]
    · calc Stiefel.betaEDist (Fin n) p β₁ hβ₁ U Ũ
          ≤ ENNReal.ofReal 1 * Stiefel.betaEDist (Fin n) p β₂ hβ₂ U Ũ := by
            rw [ENNReal.ofReal_one, one_mul]; exact thm_equivalence_b_edist hβ₁ hβ₂ h12 U Ũ
        _ ≤ ENNReal.ofReal (max 1 (Real.sqrt (β₁ / β₂))) *
              Stiefel.betaEDist (Fin n) p β₂ hβ₂ U Ũ := by gcongr; exact le_max_left _ _
  · refine ⟨?_, ?_⟩
    · calc ENNReal.ofReal (min 1 (Real.sqrt (β₁ / β₂))) * Stiefel.betaEDist (Fin n) p β₂ hβ₂ U Ũ
          ≤ ENNReal.ofReal 1 * Stiefel.betaEDist (Fin n) p β₂ hβ₂ U Ũ := by
            gcongr; exact min_le_left _ _
        _ ≤ Stiefel.betaEDist (Fin n) p β₁ hβ₁ U Ũ := by
            rw [ENNReal.ofReal_one, one_mul]; exact thm_equivalence_b_edist hβ₂ hβ₁ h21 U Ũ
    · calc Stiefel.betaEDist (Fin n) p β₁ hβ₁ U Ũ
          ≤ ENNReal.ofReal (Real.sqrt (β₁ / β₂)) * Stiefel.betaEDist (Fin n) p β₂ hβ₂ U Ũ :=
            thm_equivalence_a_edist hβ₁ hβ₂ h21 U Ũ
        _ ≤ ENNReal.ofReal (max 1 (Real.sqrt (β₁ / β₂))) *
              Stiefel.betaEDist (Fin n) p β₂ hβ₂ U Ũ := by gcongr; exact le_max_right _ _

/-- **Corollary 3.3 (`\label{cor:allbounds}`).**
For all $U, \tilde{U} \in \mathrm{St}(n, p)$ and $\beta_1, \beta_2 > 0$,
$\min\{1, \sqrt{\beta_1 / \beta_2}\} d_{\beta_2}(U, \tilde{U}) \le d_{\beta_1}(U, \tilde{U}) \le
\max\{1, \sqrt{\beta_1 / \beta_2}\} d_{\beta_2}(U, \tilde{U})$. -/
theorem cor_allbounds {n p : ℕ} {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    min 1 (Real.sqrt (β₁ / β₂)) * Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ ≤
        Stiefel.betaDist (Fin n) p β₁ hβ₁ U Ũ ∧
      Stiefel.betaDist (Fin n) p β₁ hβ₁ U Ũ ≤
        max 1 (Real.sqrt (β₁ / β₂)) * Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ := by
  have hd₂ : 0 ≤ Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ := Stiefel.betaDist_nonneg hβ₂ U Ũ
  rcases le_total β₁ β₂ with h12 | h21
  · refine ⟨?_, ?_⟩
    · have hsq : Real.sqrt (β₁ / β₂) * Real.sqrt (β₂ / β₁) = 1 := by
        rw [← Real.sqrt_mul (div_pos hβ₁ hβ₂).le, div_mul_div_cancel₀ hβ₂.ne', div_self hβ₁.ne',
          Real.sqrt_one]
      calc min 1 (Real.sqrt (β₁ / β₂)) * Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ
          ≤ Real.sqrt (β₁ / β₂) * Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hd₂
        _ ≤ Real.sqrt (β₁ / β₂) * (Real.sqrt (β₂ / β₁) *
              Stiefel.betaDist (Fin n) p β₁ hβ₁ U Ũ) :=
            mul_le_mul_of_nonneg_left (thm_equivalence_a hβ₂ hβ₁ h12 U Ũ) (Real.sqrt_nonneg _)
        _ = Stiefel.betaDist (Fin n) p β₁ hβ₁ U Ũ := by rw [← mul_assoc, hsq, one_mul]
    · calc Stiefel.betaDist (Fin n) p β₁ hβ₁ U Ũ
          ≤ 1 * Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ := by
            rw [one_mul]; exact thm_equivalence_b hβ₁ hβ₂ h12 U Ũ
        _ ≤ max 1 (Real.sqrt (β₁ / β₂)) * Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hd₂
  · refine ⟨?_, ?_⟩
    · calc min 1 (Real.sqrt (β₁ / β₂)) * Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ
          ≤ 1 * Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hd₂
        _ ≤ Stiefel.betaDist (Fin n) p β₁ hβ₁ U Ũ := by
            rw [one_mul]; exact thm_equivalence_b hβ₂ hβ₁ h21 U Ũ
    · exact (thm_equivalence_a hβ₁ hβ₂ h21 U Ũ).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hd₂)

/-- **Corollary 3.4 (`\label{cor:special}`), extended distance.** -/
theorem cor_special_edist (n p : ℕ) (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    ENNReal.ofReal (Real.sqrt 2 / 2) * euclideanEDist n p U Ũ ≤ canonicalEDist n p U Ũ ∧
      canonicalEDist n p U Ũ ≤ euclideanEDist n p U Ũ ∧
      euclideanEDist n p U Ũ ≤ ENNReal.ofReal (Real.sqrt 2) * canonicalEDist n p U Ũ := by
  have h1 : canonicalEDist n p U Ũ ≤ euclideanEDist n p U Ũ := by
    rw [canonicalEDist_def, euclideanEDist_def]
    exact thm_equivalence_b_edist one_half_pos zero_lt_one (by norm_num) U Ũ
  have h2 : euclideanEDist n p U Ũ ≤ ENNReal.ofReal (Real.sqrt 2) * canonicalEDist n p U Ũ := by
    rw [canonicalEDist_def, euclideanEDist_def]
    simpa [one_div_one_div] using
      thm_equivalence_a_edist zero_lt_one one_half_pos (by norm_num) U Ũ
  have h0 : ENNReal.ofReal (Real.sqrt 2 / 2) * euclideanEDist n p U Ũ ≤ canonicalEDist n p U Ũ := by
    calc ENNReal.ofReal (Real.sqrt 2 / 2) * euclideanEDist n p U Ũ
        ≤ ENNReal.ofReal (Real.sqrt 2 / 2) *
            (ENNReal.ofReal (Real.sqrt 2) * canonicalEDist n p U Ũ) := by gcongr
      _ = canonicalEDist n p U Ũ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            show Real.sqrt 2 / 2 * Real.sqrt 2 = (Real.sqrt 2) ^ 2 / 2 by ring,
            Real.sq_sqrt (by norm_num), div_self (by norm_num), ENNReal.ofReal_one, one_mul]
  exact ⟨h0, h1, h2⟩

/-- **Corollary 3.4 (`\label{cor:special}`).**
For all $U, \tilde{U} \in \mathrm{St}(n, p)$,
$\frac{\sqrt{2}}{2} d_{\mathrm{E}}(U, \tilde{U}) \le d_{\mathrm{c}}(U, \tilde{U}) \le
d_{\mathrm{E}}(U, \tilde{U}) \le \sqrt{2} d_{\mathrm{c}}(U, \tilde{U})$. -/
theorem cor_special (n p : ℕ) (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    (Real.sqrt 2 / 2) * euclideanDist n p U Ũ ≤ canonicalDist n p U Ũ ∧
      canonicalDist n p U Ũ ≤ euclideanDist n p U Ũ ∧
      euclideanDist n p U Ũ ≤ Real.sqrt 2 * canonicalDist n p U Ũ := by
  have h1 : canonicalDist n p U Ũ ≤ euclideanDist n p U Ũ := by
    rw [canonicalDist_def, euclideanDist_def]
    exact thm_equivalence_b one_half_pos zero_lt_one (by norm_num) U Ũ
  have h2 : euclideanDist n p U Ũ ≤ Real.sqrt 2 * canonicalDist n p U Ũ := by
    rw [canonicalDist_def, euclideanDist_def]
    simpa [one_div_one_div] using
      thm_equivalence_a zero_lt_one one_half_pos (by norm_num) U Ũ
  have h0 : (Real.sqrt 2 / 2) * euclideanDist n p U Ũ ≤ canonicalDist n p U Ũ := by
    calc (Real.sqrt 2 / 2) * euclideanDist n p U Ũ
        ≤ (Real.sqrt 2 / 2) * (Real.sqrt 2 * canonicalDist n p U Ũ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = canonicalDist n p U Ũ := by
          rw [← mul_assoc, div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num),
            div_self (by norm_num), one_mul]
  exact ⟨h0, h1, h2⟩

/-! ### 3. Tightness of Lipschitz constants (Theorem 3.5) and boundary counterexamples -/

private lemma exists_radius_betaDist_riemannianExp_smul {n p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ U)) :
    ∃ r > 0, ∀ t : ℝ, 0 ≤ t → t < r →
      Stiefel.betaDist (Fin n) p β hβ U
        (TauCeti.Manifold.riemannianExp (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
          (Stiefel.WithBetaMetric (Fin n) p β hβ)
          (Stiefel.toWithBeta hβ U) (t • Δ)).ofWithMetric =
        t * ‖Δ‖ := by
  let _ : EMetricSpace (Stiefel.WithBetaMetric (Fin n) p β hβ) :=
    EMetricSpace.ofRiemannianMetric (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.WithBetaMetric (Fin n) p β hβ)
  obtain ⟨R, hR, hnorm⟩ := TauCeti.Manifold.exists_isNormalDomain_ball
    (I := Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) (Stiefel.toWithBeta hβ U)
  refine ⟨R / (‖Δ‖ + 1), div_pos hR (by positivity), fun t ht0 htr ↦ ?_⟩
  have hmem : t • Δ ∈ ball (0 : TangentSpace
      (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) (Stiefel.toWithBeta hβ U)) R := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0]
    calc t * ‖Δ‖ ≤ t * (‖Δ‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0
      _ < R := (lt_div_iff₀ (by positivity)).mp htr
  have hed := (IsRiemannianManifold.out
    (I := Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
    (Stiefel.toWithBeta hβ U) _).symm.trans
    (hnorm.edist_riemannianExp_eq_of_mem_ball subset_rfl hmem)
  rw [Stiefel.betaDist_def, Stiefel.betaEDist_def,
    Stiefel.toWithBeta_ofWithMetric (TauCeti.Manifold.riemannianExp _ _ _ _),
    hed, toReal_eNorm, norm_smul, Real.norm_of_nonneg ht0]

private lemma exp_betaGeodesic_vertical_eq {n p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    {A : Matrix (Fin p) (Fin p) ℝ}
    (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ U))
    (hΔ : Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ = Stiefel.toMatrix U * A)
    (t : ℝ) :
    Stiefel.toMatrix (TauCeti.Manifold.riemannianExp
        (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
        (Stiefel.WithBetaMetric (Fin n) p β hβ) (Stiefel.toWithBeta hβ U) (t • Δ)).ofWithMetric =
      Stiefel.toMatrix U * NormedSpace.exp (t • A) := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := ℝ)
  obtain ⟨_, Q, hQ, hQU, _⟩ :=
    Stiefel.exists_orthogonal_completion (Stiefel.transpose_toMatrix_mul_self U)
  have hU_eq : Stiefel.toMatrix (Stiefel.toWithBeta hβ U).ofWithMetric = Stiefel.toMatrix U := by
    rw [Stiefel.ofWithMetric_toWithBeta]
  have hA_def : A = (Stiefel.toMatrix (Stiefel.toWithBeta hβ U).ofWithMetric)ᵀ *
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ := by
    rw [hU_eq, hΔ, ← Matrix.mul_assoc, Stiefel.transpose_toMatrix_mul_self U, Matrix.one_mul]
  have hQB : Q * (0 : Matrix (Fin (Fintype.card (Fin n) - p)) (Fin p) ℝ) =
      (1 - Stiefel.toMatrix (Stiefel.toWithBeta hβ U).ofWithMetric *
        (Stiefel.toMatrix (Stiefel.toWithBeta hβ U).ofWithMetric)ᵀ) *
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ := by
    rw [Matrix.mul_zero, hU_eq, hΔ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Stiefel.toMatrix U)ᵀ, Stiefel.transpose_toMatrix_mul_self U,
      Matrix.one_mul, sub_self]
  rw [Stiefel.toMatrix_riemannianExp_smul_withBetaMetric hβ (Stiefel.toWithBeta hβ U) Δ
    hQ (by simpa [hU_eq] using hQU) hA_def hQB t,
    Stiefel.betaGeodesicMatrix_def, Stiefel.betaGeodesicGenerator_def, hU_eq]
  simp only [exp_stiefelTop_eq]
  have hsmul : t • Matrix.fromBlocks ((2 * β) • A)
        (-(0 : Matrix (Fin (Fintype.card (Fin n) - p)) (Fin p) ℝ)ᵀ) 0 0 =
      Matrix.fromBlocks (((2 * β) * t) • A) 0 0
        (0 : Matrix (Fin (Fintype.card (Fin n) - p)) (Fin (Fintype.card (Fin n) - p)) ℝ) := by
    simp [Matrix.fromBlocks_smul, smul_smul, mul_comm]
  rw [hsmul, Matrix.exp_fromBlocks_diagonal]
  have hblk : Matrix.fromCols (Stiefel.toMatrix U) Q *
      Matrix.fromBlocks (NormedSpace.exp (((2 * β) * t) • A)) 0 0
        (NormedSpace.exp (0 : Matrix (Fin (Fintype.card (Fin n) - p))
          (Fin (Fintype.card (Fin n) - p)) ℝ)) *
      Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ)
        (0 : Matrix (Fin (Fintype.card (Fin n) - p)) (Fin p) ℝ) =
      Stiefel.toMatrix U * NormedSpace.exp (((2 * β) * t) • A) := by
    simp [Matrix.mul_assoc, Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows]
  rw [hblk, Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _
    (((Commute.refl A).smul_left _).smul_right _), ← add_smul]
  congr 2
  ring_nf

private lemma exp_betaGeodesic_horizontal_eq {n p : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {β : ℝ} (hβ : 0 < β) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    {Q : Matrix (Fin n) κ ℝ} {B : Matrix κ (Fin p) ℝ}
    (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * Stiefel.toMatrix U = 0)
    (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ U))
    (hΔ : Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ = Q * B)
    (hU_proj : Stiefel.toMatrix U * (Stiefel.toMatrix U)ᵀ + Q * Qᵀ = 1) (t : ℝ) :
    Stiefel.toMatrix (TauCeti.Manifold.riemannianExp
        (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
        (Stiefel.WithBetaMetric (Fin n) p β hβ) (Stiefel.toWithBeta hβ U) (t • Δ)).ofWithMetric =
      Matrix.fromCols (Stiefel.toMatrix U) Q *
        NormedSpace.exp (t • Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) (-Bᵀ) B 0) *
        Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix κ (Fin p) ℝ) := by
  have hU_eq : Stiefel.toMatrix (Stiefel.toWithBeta hβ U).ofWithMetric = Stiefel.toMatrix U := by
    rw [Stiefel.ofWithMetric_toWithBeta]
  have hUQ : (Stiefel.toMatrix U)ᵀ * Q = 0 := by
    rw [← Matrix.transpose_transpose ((Stiefel.toMatrix U)ᵀ * Q), Matrix.transpose_mul,
      Matrix.transpose_transpose, hQU, Matrix.transpose_zero]
  have hA_def : (0 : Matrix (Fin p) (Fin p) ℝ) =
      (Stiefel.toMatrix (Stiefel.toWithBeta hβ U).ofWithMetric)ᵀ *
        Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ := by
    rw [hU_eq, hΔ, ← Matrix.mul_assoc, hUQ, Matrix.zero_mul]
  have hQB : Q * B =
      (1 - Stiefel.toMatrix (Stiefel.toWithBeta hβ U).ofWithMetric *
        (Stiefel.toMatrix (Stiefel.toWithBeta hβ U).ofWithMetric)ᵀ) *
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβ U) Δ := by
    rw [hU_eq, hΔ, ← eq_sub_of_add_eq' hU_proj, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q B, hQ,
      Matrix.one_mul]
  rw [Stiefel.toMatrix_riemannianExp_smul_withBetaMetric hβ (Stiefel.toWithBeta hβ U) Δ
    hQ (by simpa [hU_eq] using hQU) hA_def hQB t,
    Stiefel.betaGeodesicMatrix_def, Stiefel.betaGeodesicGenerator_def, hU_eq]
  simp [exp_stiefelTop_eq]

private lemma exists_tight_pair_of_exp_eq {n p : ℕ} {β₁ β₂ μ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (Δ₁ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ₁ U))
    (Δ₂ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ₂ U))
    (hΔ₂_pos : 0 < ‖Δ₂‖) (hnorm : ‖Δ₁‖ = μ * ‖Δ₂‖)
    (hexp : ∀ t : ℝ,
      (TauCeti.Manifold.riemannianExp
        (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
        (Stiefel.WithBetaMetric (Fin n) p β₁ hβ₁)
        (Stiefel.toWithBeta hβ₁ U) (t • Δ₁)).ofWithMetric =
      (TauCeti.Manifold.riemannianExp
        (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
        (Stiefel.WithBetaMetric (Fin n) p β₂ hβ₂)
        (Stiefel.toWithBeta hβ₂ U) (t • Δ₂)).ofWithMetric) :
    ∃ Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
      U ≠ Ũ ∧ 0 < Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ ∧
      Stiefel.betaDist (Fin n) p β₁ hβ₁ U Ũ = μ * Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ := by
  obtain ⟨r₁, hr₁, hexp₁⟩ := exists_radius_betaDist_riemannianExp_smul hβ₁ U Δ₁
  obtain ⟨r₂, hr₂, hexp₂⟩ := exists_radius_betaDist_riemannianExp_smul hβ₂ U Δ₂
  set t : ℝ := min r₁ r₂ / 2
  have ht0 : 0 < t := half_pos (lt_min hr₁ hr₂)
  have htr₁ : t < r₁ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left r₁ r₂)
  have htr₂ : t < r₂ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right r₁ r₂)
  let Ũ := (TauCeti.Manifold.riemannianExp
    (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
    (Stiefel.WithBetaMetric (Fin n) p β₁ hβ₁) (Stiefel.toWithBeta hβ₁ U) (t • Δ₁)).ofWithMetric
  have hd₁ : Stiefel.betaDist (Fin n) p β₁ hβ₁ U Ũ = t * (μ * ‖Δ₂‖) := by
    rw [← hnorm]; exact hexp₁ t ht0.le htr₁
  have hd₂ : Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ = t * ‖Δ₂‖ := by
    simpa [Ũ, hexp t] using hexp₂ t ht0.le htr₂
  have hd₂_pos : 0 < Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ := by rw [hd₂]; positivity
  refine ⟨Ũ, fun heq ↦ ?_, hd₂_pos, ?_⟩
  · rw [← heq, Stiefel.betaDist_self] at hd₂_pos
    exact lt_irrefl _ hd₂_pos
  · rw [hd₁, hd₂]; ring

/-- **Theorem 3.5(a) (`\label{thm:tightness}`), repaired with $2 \le p \le n$.**
There exist distinct $U \ne \tilde{U} \in \mathrm{St}(n, p)$ with $d_{\beta_2}(U, \tilde{U}) > 0$
attaining $d_{\beta_1}(U, \tilde{U}) = \sqrt{\beta_1 / \beta_2}\, d_{\beta_2}(U, \tilde{U})$. -/
theorem thm_tightness_a {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) :
    ∃ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
      U ≠ Ũ ∧ 0 < Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ ∧
      Stiefel.betaDist (Fin n) p β₁ hβ₁ U Ũ =
        Real.sqrt (β₁ / β₂) * Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ := by
  let U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p := rectIdStiefel hpn
  let A : Matrix (Fin p) (Fin p) ℝ := blockSkewA p 1
  have hA : Aᵀ = -A := transpose_blockSkewA p 1
  have hAne : A ≠ 0 := fun h0 ↦ by
    have h01 := congr_fun (congr_fun h0 ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [A, blockSkewA_apply, show (1 : ℕ) < p by omega] at h01
  have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  let Δ_mat : Matrix (Fin n) (Fin p) ℝ := Stiefel.toMatrix U * A
  have htan : (Stiefel.toMatrix U)ᵀ * Δ_mat + Δ_matᵀ * Stiefel.toMatrix U = 0 := by
    simp only [Δ_mat, Matrix.transpose_mul, ← Matrix.mul_assoc,
      Stiefel.transpose_toMatrix_mul_self U, Matrix.one_mul, hA, Matrix.neg_mul]
    rw [Matrix.mul_assoc, Stiefel.transpose_toMatrix_mul_self U, Matrix.mul_one, add_neg_cancel]
  obtain ⟨Δ₁, hΔ₁⟩ := (Stiefel.mem_range_withBetaTangentToMatrix_iff
    (x := Stiefel.toWithBeta hβ₁ U) (Δ := Δ_mat)).mpr
    (by simpa [Stiefel.ofWithMetric_toWithBeta] using htan)
  obtain ⟨Δ₂, hΔ₂⟩ := (Stiefel.mem_range_withBetaTangentToMatrix_iff
    (x := Stiefel.toWithBeta hβ₂ U) (Δ := Δ_mat)).mpr
    (by simpa [Stiefel.ofWithMetric_toWithBeta] using htan)
  have hnorm_eq : ∀ {β : ℝ} (hβp : 0 < β)
      (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
        (Stiefel.toWithBeta hβp U)),
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβp U) Δ = Δ_mat →
      ‖Δ‖ = Real.sqrt β * ‖A‖ := fun {β} hβp Δ hΔ ↦ by
    have hsq : ‖Δ‖ ^ 2 = (Real.sqrt β * ‖A‖) ^ 2 := by
      rw [Stiefel.norm_sq_withBetaMetric, Stiefel.ofWithMetric_toWithBeta, hΔ]
      have hv : (Stiefel.toMatrix U)ᵀ * Δ_mat = A := by
        simp [Δ_mat, ← Matrix.mul_assoc, Stiefel.transpose_toMatrix_mul_self U]
      have hh : (1 - Stiefel.toMatrix U * (Stiefel.toMatrix U)ᵀ) * Δ_mat = 0 := by
        simp [Δ_mat, Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Stiefel.toMatrix U)ᵀ,
          Stiefel.transpose_toMatrix_mul_self U]
      rw [hv, hh, norm_zero, zero_pow two_ne_zero, add_zero, mul_pow, Real.sq_sqrt hβp.le]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hΔ₁_norm : ‖Δ₁‖ = Real.sqrt β₁ * ‖A‖ := hnorm_eq hβ₁ Δ₁ hΔ₁
  have hΔ₂_norm : ‖Δ₂‖ = Real.sqrt β₂ * ‖A‖ := hnorm_eq hβ₂ Δ₂ hΔ₂
  refine ⟨U, ?_⟩
  refine exists_tight_pair_of_exp_eq hβ₁ hβ₂ U Δ₁ Δ₂ ?_ ?_ fun t ↦ ?_
  · rw [hΔ₂_norm]; exact mul_pos (Real.sqrt_pos.mpr hβ₂) hAnorm
  · rw [hΔ₁_norm, hΔ₂_norm, Real.sqrt_div hβ₁.le]; field_simp
  · apply Stiefel.toMatrix_injective
    rw [exp_betaGeodesic_vertical_eq hβ₁ U Δ₁ hΔ₁ t, exp_betaGeodesic_vertical_eq hβ₂ U Δ₂ hΔ₂ t]

/-- **Theorem 3.5(b) (`\label{thm:tightness}`), repaired with $0 < p < n$.**
There exist distinct $U \ne \tilde{U} \in \mathrm{St}(n, p)$ with $d_{\beta_2}(U, \tilde{U}) > 0$
attaining $d_{\beta_1}(U, \tilde{U}) = d_{\beta_2}(U, \tilde{U})$. -/
theorem thm_tightness_b {n p : ℕ} (hp : 0 < p) (hpn : p < n) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) :
    ∃ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
      U ≠ Ũ ∧ 0 < Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ ∧
      Stiefel.betaDist (Fin n) p β₁ hβ₁ U Ũ = Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ := by
  let U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p := rectIdStiefel hpn.le
  obtain ⟨_, Q, hQ, hQU, hU_proj⟩ :=
    Stiefel.exists_orthogonal_completion (Stiefel.transpose_toMatrix_mul_self U)
  let B : Matrix (Fin (Fintype.card (Fin n) - p)) (Fin p) ℝ :=
    Matrix.single ⟨0, by simpa using Nat.sub_pos_of_lt hpn⟩ ⟨0, hp⟩ (1 : ℝ)
  have hBne : B ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 ⟨0, by simpa using Nat.sub_pos_of_lt hpn⟩) ⟨0, hp⟩
    simp [B] at h00
  have hBnorm : 0 < ‖B‖ := norm_pos_iff.mpr hBne
  let Δ_mat : Matrix (Fin n) (Fin p) ℝ := Q * B
  have hUQ : (Stiefel.toMatrix U)ᵀ * Q = 0 := by
    rw [← Matrix.transpose_transpose ((Stiefel.toMatrix U)ᵀ * Q), Matrix.transpose_mul,
      Matrix.transpose_transpose, hQU, Matrix.transpose_zero]
  have htan : (Stiefel.toMatrix U)ᵀ * Δ_mat + Δ_matᵀ * Stiefel.toMatrix U = 0 := by
    rw [show Δ_mat = Q * B from rfl, Matrix.transpose_mul, ← Matrix.mul_assoc, hUQ,
      Matrix.zero_mul, Matrix.mul_assoc, hQU, Matrix.mul_zero, add_zero]
  obtain ⟨Δ₁, hΔ₁⟩ := (Stiefel.mem_range_withBetaTangentToMatrix_iff
    (x := Stiefel.toWithBeta hβ₁ U) (Δ := Δ_mat)).mpr
    (by simpa [Stiefel.ofWithMetric_toWithBeta] using htan)
  obtain ⟨Δ₂, hΔ₂⟩ := (Stiefel.mem_range_withBetaTangentToMatrix_iff
    (x := Stiefel.toWithBeta hβ₂ U) (Δ := Δ_mat)).mpr
    (by simpa [Stiefel.ofWithMetric_toWithBeta] using htan)
  have hnorm_eq : ∀ {β : ℝ} (hβp : 0 < β)
      (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
        (Stiefel.toWithBeta hβp U)),
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta hβp U) Δ = Δ_mat →
      ‖Δ‖ = ‖B‖ := fun {β} hβp Δ hΔ ↦ by
    have hsq : ‖Δ‖ ^ 2 = ‖B‖ ^ 2 := by
      rw [Stiefel.norm_sq_withBetaMetric, Stiefel.ofWithMetric_toWithBeta, hΔ]
      have hv : (Stiefel.toMatrix U)ᵀ * Δ_mat = 0 := by
        rw [show Δ_mat = Q * B from rfl, ← Matrix.mul_assoc, hUQ, Matrix.zero_mul]
      have hh : (1 - Stiefel.toMatrix U * (Stiefel.toMatrix U)ᵀ) * Δ_mat = Q * B := by
        rw [← eq_sub_of_add_eq' hU_proj, show Δ_mat = Q * B from rfl, Matrix.mul_assoc,
          ← Matrix.mul_assoc Qᵀ Q B, hQ, Matrix.one_mul]
      rw [hv, hh, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      congr 1
      calc (Q * B)ᵀ * (Q * B) = Bᵀ * (Qᵀ * Q) * B := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Bᵀ * B := by rw [hQ, Matrix.mul_one]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hΔ₁_norm : ‖Δ₁‖ = ‖B‖ := hnorm_eq hβ₁ Δ₁ hΔ₁
  have hΔ₂_norm : ‖Δ₂‖ = ‖B‖ := hnorm_eq hβ₂ Δ₂ hΔ₂
  obtain ⟨Ũ, hne, hpos, heq⟩ := exists_tight_pair_of_exp_eq hβ₁ hβ₂ U Δ₁ Δ₂
    (by rw [hΔ₂_norm]; exact hBnorm) (by rw [hΔ₁_norm, hΔ₂_norm, one_mul]) fun t ↦ by
      apply Stiefel.toMatrix_injective
      rw [exp_betaGeodesic_horizontal_eq hβ₁ U hQ hQU Δ₁ hΔ₁ hU_proj t,
        exp_betaGeodesic_horizontal_eq hβ₂ U hQ hQU Δ₂ hΔ₂ hU_proj t]
  exact ⟨U, Ũ, hne, hpos, by simpa using heq⟩

/-- **Theorem 3.5 (`\label{thm:tightness}`), combined tightness statement for $2 \le p < n$.** -/
theorem thm_tightness {n p : ℕ} (hp : 2 ≤ p) (hpn : p < n) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) :
    (β₂ ≤ β₁ → ∃ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
      U ≠ Ũ ∧ 0 < Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ ∧
      Stiefel.betaDist (Fin n) p β₁ hβ₁ U Ũ =
        Real.sqrt (β₁ / β₂) * Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ) ∧
    (β₁ ≤ β₂ → ∃ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
      U ≠ Ũ ∧ 0 < Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ ∧
      Stiefel.betaDist (Fin n) p β₁ hβ₁ U Ũ = Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ) :=
  ⟨fun _ ↦ thm_tightness_a hp hpn.le hβ₁ hβ₂,
    fun _ ↦ thm_tightness_b (by omega) hpn hβ₁ hβ₂⟩

/-- **Optimality of the bilipschitz constants in `cor_allbounds` when $2 \le p < n$.** -/
theorem cor_allbounds_optimal {n p : ℕ} (hp : 2 ≤ p) (hpn : p < n) {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    (∀ c : ℝ, (∀ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
        c * Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ ≤ Stiefel.betaDist (Fin n) p β₁ hβ₁ U Ũ) →
      c ≤ min 1 (Real.sqrt (β₁ / β₂))) ∧
    (∀ c : ℝ, (∀ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
        Stiefel.betaDist (Fin n) p β₁ hβ₁ U Ũ ≤ c * Stiefel.betaDist (Fin n) p β₂ hβ₂ U Ũ) →
      max 1 (Real.sqrt (β₁ / β₂)) ≤ c) := by
  constructor
  · intro c hc
    rcases le_total β₁ β₂ with h12 | h21
    · obtain ⟨U, Ũ, _, hd₁_pos, heq⟩ := thm_tightness_a hp hpn.le hβ₂ hβ₁
      have hc' := hc U Ũ
      rw [heq, ← mul_assoc] at hc'
      have hle : c * Real.sqrt (β₂ / β₁) ≤ 1 :=
        le_of_mul_le_mul_right (by simpa only [one_mul] using hc') hd₁_pos
      have hsq : Real.sqrt (β₂ / β₁) * Real.sqrt (β₁ / β₂) = 1 := by
        rw [← Real.sqrt_mul (div_pos hβ₂ hβ₁).le, div_mul_div_cancel₀ hβ₁.ne', div_self hβ₂.ne',
          Real.sqrt_one]
      have hle' : c ≤ Real.sqrt (β₁ / β₂) := by
        calc c = (c * Real.sqrt (β₂ / β₁)) * Real.sqrt (β₁ / β₂) := by
              rw [mul_assoc, hsq, mul_one]
          _ ≤ 1 * Real.sqrt (β₁ / β₂) := mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
          _ = Real.sqrt (β₁ / β₂) := one_mul _
      exact le_min (hle'.trans (Real.sqrt_le_one.mpr ((div_le_one hβ₂).mpr h12))) hle'
    · obtain ⟨U, Ũ, _, hd₂_pos, heq⟩ := thm_tightness_b (by omega) hpn hβ₂ hβ₁
      have hle : c ≤ 1 := le_of_mul_le_mul_right (by simpa [heq] using hc U Ũ) hd₂_pos
      exact le_min hle (hle.trans (Real.one_le_sqrt.mpr ((one_le_div hβ₂).mpr h21)))
  · intro c hc
    rcases le_total β₁ β₂ with h12 | h21
    · obtain ⟨U, Ũ, _, hd₂_pos, heq⟩ := thm_tightness_b (by omega) hpn hβ₁ hβ₂
      have hle : 1 ≤ c := le_of_mul_le_mul_right (by simpa [heq] using hc U Ũ) hd₂_pos
      exact max_le hle ((Real.sqrt_le_one.mpr ((div_le_one hβ₂).mpr h12)).trans hle)
    · obtain ⟨U, Ũ, _, hd₂_pos, heq⟩ := thm_tightness_a hp hpn.le hβ₁ hβ₂
      have hle : Real.sqrt (β₁ / β₂) ≤ c :=
        le_of_mul_le_mul_right (by simpa [heq] using hc U Ũ) hd₂_pos
      exact max_le ((Real.one_le_sqrt.mpr ((one_le_div hβ₂).mpr h21)).trans hle) hle

private lemma betaDist_pos_of_betaEDist_lt_top_of_ne {n p : ℕ} {β : ℝ} (hβ : 0 < β)
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p} (hne : U ≠ Ũ)
    (hlt : Stiefel.betaEDist (Fin n) p β hβ U Ũ < ⊤) :
    0 < Stiefel.betaDist (Fin n) p β hβ U Ũ := by
  let _ : EMetricSpace (Stiefel.WithBetaMetric (Fin n) p β hβ) :=
    EMetricSpace.ofRiemannianMetric (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.WithBetaMetric (Fin n) p β hβ)
  have hne_ed : Stiefel.betaEDist (Fin n) p β hβ U Ũ ≠ 0 := by
    rw [Stiefel.betaEDist_def,
      ← IsRiemannianManifold.out (I := Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)]
    exact edist_eq_zero.not.mpr fun h ↦ hne (Stiefel.toWithBeta_inj.mp h)
  rw [Stiefel.betaDist_def]
  exact ENNReal.toReal_pos hne_ed hlt.ne

/-- On $\mathrm{St}(n, 1)$, all $\beta$-extended geodesic distances coincide because
$\mathrm{Skew}(1) = \{0\}$. -/
theorem betaEDist_p_eq_one (n : ℕ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 1) :
    Stiefel.betaEDist (Fin n) 1 β₁ hβ₁ U Ũ = Stiefel.betaEDist (Fin n) 1 β₂ hβ₂ U Ũ := by
  have hinner : ∀ {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
      (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 1)
      (v : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) 1) W),
      Real.sqrt ((Stiefel.betaMetric (Fin n) 1 γ₁ hγ₁).inner W v v) ≤
        1 * Real.sqrt ((Stiefel.betaMetric (Fin n) 1 γ₂ hγ₂).inner W v v) := by
    intro γ₁ γ₂ hγ₁ hγ₂ W v
    have hA_skew : ((Stiefel.toMatrix W)ᵀ * Stiefel.tangentToMatrix W v)ᵀ =
        -((Stiefel.toMatrix W)ᵀ * Stiefel.tangentToMatrix W v) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      exact eq_neg_of_add_eq_zero_right (Stiefel.transpose_toMatrix_mul_tangentToMatrix_add W v)
    have hA_zero : (Stiefel.toMatrix W)ᵀ * Stiefel.tangentToMatrix W v = 0 := by
      ext i j
      have hij : i = 0 ∧ j = 0 := ⟨Subsingleton.elim i 0, Subsingleton.elim j 0⟩
      rcases hij with ⟨rfl, rfl⟩
      have h00 := congr_fun (congr_fun hA_skew 0) 0
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h00
      simp only [Matrix.zero_apply]
      linarith
    simp [Stiefel.betaMetric_inner,
      Stiefel.betaAmbientBilin_self_eq _ (Stiefel.transpose_toMatrix_mul_self W), hA_zero]
  simp only [Stiefel.betaEDist_def, Stiefel.toWithBeta_def]
  refine le_antisymm ?_ ?_
  · simpa using lem_firstlem_edist (Stiefel.betaMetric (Fin n) 1 β₁ hβ₁)
      (Stiefel.betaMetric (Fin n) 1 β₂ hβ₂) zero_lt_one (hinner hβ₁ hβ₂) U Ũ
  · simpa using lem_firstlem_edist (Stiefel.betaMetric (Fin n) 1 β₂ hβ₂)
      (Stiefel.betaMetric (Fin n) 1 β₁ hβ₁) zero_lt_one (hinner hβ₂ hβ₁) U Ũ

/-- On $\mathrm{St}(n, 1)$, all $\beta$-geodesic distances coincide. -/
theorem betaDist_p_eq_one (n : ℕ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 1) :
    Stiefel.betaDist (Fin n) 1 β₁ hβ₁ U Ũ = Stiefel.betaDist (Fin n) 1 β₂ hβ₂ U Ũ := by
  rw [Stiefel.betaDist_def, Stiefel.betaDist_def, betaEDist_p_eq_one]

/-- **Boundary counterexample for Theorem 3.5(a) at $p = 1$ (positive-distance pairs).**
When $p = 1$ and $0 < \beta_2 < \beta_1$, no pair with $d_{\beta_2}(U, \tilde{U}) > 0$ attains the
upper bound $d_{\beta_1} = \sqrt{\beta_1 / \beta_2}\, d_{\beta_2}$. -/
theorem erratum_thm_tightness_a_p_eq_one_of_pos (n : ℕ) {β₁ β₂ : ℝ} (hβ₂ : 0 < β₂)
    (hβ : β₂ < β₁) :
    ¬ ∃ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 1,
      0 < Stiefel.betaDist (Fin n) 1 β₂ hβ₂ U Ũ ∧
      Stiefel.betaDist (Fin n) 1 β₁ (hβ₂.trans hβ) U Ũ =
        Real.sqrt (β₁ / β₂) * Stiefel.betaDist (Fin n) 1 β₂ hβ₂ U Ũ := by
  rintro ⟨U, Ũ, hpos, heq⟩
  rw [betaDist_p_eq_one n (hβ₂.trans hβ) hβ₂ U Ũ] at heq
  have hgt : 1 < Real.sqrt (β₁ / β₂) :=
    (Real.lt_sqrt zero_le_one).mpr (by simpa using (one_lt_div hβ₂).mpr hβ)
  have hlt : 1 * Stiefel.betaDist (Fin n) 1 β₂ hβ₂ U Ũ <
      Real.sqrt (β₁ / β₂) * Stiefel.betaDist (Fin n) 1 β₂ hβ₂ U Ũ :=
    mul_lt_mul_of_pos_right hgt hpos
  linarith

/-- **Boundary counterexample for Theorem 3.5(a) at $p = 1$, $n \ge 2$.**
When $p = 1$, $n \ge 2$, and $0 < \beta_2 < \beta_1$, no distinct pair $U \ne \tilde{U}$ attains
$d_{\beta_1}(U, \tilde{U}) = \sqrt{\beta_1 / \beta_2}\, d_{\beta_2}(U, \tilde{U})$. -/
theorem erratum_thm_tightness_a_p_eq_one {n : ℕ} (hn : 2 ≤ n) {β₁ β₂ : ℝ} (hβ₂ : 0 < β₂)
    (hβ : β₂ < β₁) :
    ¬ ∃ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 1,
      U ≠ Ũ ∧
      Stiefel.betaDist (Fin n) 1 β₁ (hβ₂.trans hβ) U Ũ =
        Real.sqrt (β₁ / β₂) * Stiefel.betaDist (Fin n) 1 β₂ hβ₂ U Ũ := by
  rintro ⟨U, Ũ, hne, heq⟩
  have hlt : Stiefel.betaEDist (Fin n) 1 β₂ hβ₂ U Ũ < ⊤ :=
    Stiefel.betaEDist_lt_top_of_card_gt (by simpa using (by omega : 1 < n)) hβ₂ U Ũ
  exact erratum_thm_tightness_a_p_eq_one_of_pos n hβ₂ hβ
    ⟨U, Ũ, betaDist_pos_of_betaEDist_lt_top_of_ne hβ₂ hne hlt, heq⟩

/-- On $\mathrm{St}(n, n) = \mathrm{O}(n)$, $d_{\beta_1}^{\mathrm{ext}} =
\sqrt{\beta_1 / \beta_2}\, d_{\beta_2}^{\mathrm{ext}}$ identically. -/
theorem betaEDist_n_eq_p (n : ℕ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :
    Stiefel.betaEDist (Fin n) n β₁ hβ₁ U Ũ =
      ENNReal.ofReal (Real.sqrt (β₁ / β₂)) * Stiefel.betaEDist (Fin n) n β₂ hβ₂ U Ũ := by
  have hinner : ∀ {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
      (W : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n)
      (v : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) n) W),
      Real.sqrt ((Stiefel.betaMetric (Fin n) n γ₁ hγ₁).inner W v v) ≤
        Real.sqrt (γ₁ / γ₂) * Real.sqrt ((Stiefel.betaMetric (Fin n) n γ₂ hγ₂).inner W v v) := by
    intro γ₁ γ₂ hγ₁ hγ₂ W v
    have hWWt : Stiefel.toMatrix W * (Stiefel.toMatrix W)ᵀ = 1 :=
      (Matrix.mul_eq_one_comm_of_card_eq (Fin n) (Fin n) ℝ rfl).mp
        (Stiefel.transpose_toMatrix_mul_self W)
    have hhor : (1 - Stiefel.toMatrix W * (Stiefel.toMatrix W)ᵀ) *
        Stiefel.tangentToMatrix W v = 0 := by rw [hWWt, sub_self, Matrix.zero_mul]
    simp only [Stiefel.betaMetric_inner,
      Stiefel.betaAmbientBilin_self_eq _ (Stiefel.transpose_toMatrix_mul_self W), hhor, norm_zero,
      zero_pow two_ne_zero, add_zero]
    rw [← Real.sqrt_mul (div_pos hγ₁ hγ₂).le, ← mul_assoc, div_mul_cancel₀ _ hγ₂.ne']
  simp only [Stiefel.betaEDist_def, Stiefel.toWithBeta_def]
  refine le_antisymm
    (lem_firstlem_edist (Stiefel.betaMetric (Fin n) n β₁ hβ₁)
      (Stiefel.betaMetric (Fin n) n β₂ hβ₂) (Real.sqrt_pos.mpr (div_pos hβ₁ hβ₂))
      (hinner hβ₁ hβ₂) U Ũ) ?_
  have hrev := lem_firstlem_edist (Stiefel.betaMetric (Fin n) n β₂ hβ₂)
    (Stiefel.betaMetric (Fin n) n β₁ hβ₁) (Real.sqrt_pos.mpr (div_pos hβ₂ hβ₁))
    (hinner hβ₂ hβ₁) U Ũ
  calc ENNReal.ofReal (Real.sqrt (β₁ / β₂)) *
        Manifold.riemannianEDist (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) n)
          (TauCeti.WithMetric.toWithMetric (Stiefel.betaMetric (Fin n) n β₂ hβ₂) U)
          (TauCeti.WithMetric.toWithMetric (Stiefel.betaMetric (Fin n) n β₂ hβ₂) Ũ)
      ≤ ENNReal.ofReal (Real.sqrt (β₁ / β₂)) *
          (ENNReal.ofReal (Real.sqrt (β₂ / β₁)) *
            Manifold.riemannianEDist (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) n)
              (TauCeti.WithMetric.toWithMetric (Stiefel.betaMetric (Fin n) n β₁ hβ₁) U)
              (TauCeti.WithMetric.toWithMetric (Stiefel.betaMetric (Fin n) n β₁ hβ₁) Ũ)) := by
        gcongr
    _ = Manifold.riemannianEDist (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) n)
          (TauCeti.WithMetric.toWithMetric (Stiefel.betaMetric (Fin n) n β₁ hβ₁) U)
          (TauCeti.WithMetric.toWithMetric (Stiefel.betaMetric (Fin n) n β₁ hβ₁) Ũ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← Real.sqrt_mul (div_pos hβ₁ hβ₂).le, div_mul_div_cancel₀ hβ₂.ne', div_self hβ₁.ne',
          Real.sqrt_one, ENNReal.ofReal_one, one_mul]

/-- On $\mathrm{St}(n, n) = \mathrm{O}(n)$, $d_{\beta_1} = \sqrt{\beta_1 / \beta_2}\, d_{\beta_2}$
identically. -/
theorem betaDist_n_eq_p (n : ℕ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :
    Stiefel.betaDist (Fin n) n β₁ hβ₁ U Ũ =
      Real.sqrt (β₁ / β₂) * Stiefel.betaDist (Fin n) n β₂ hβ₂ U Ũ := by
  rw [Stiefel.betaDist_def, Stiefel.betaDist_def, betaEDist_n_eq_p n hβ₁ hβ₂ U Ũ,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- **Boundary counterexample for Theorem 3.5(b) at $n = p$.**
When $n = p$ and $0 < \beta_1 < \beta_2$, no joined distinct pair $U \ne \tilde{U}$ (or any pair
with $d_{\beta_2}(U, \tilde{U}) > 0$) attains $d_{\beta_1}(U, \tilde{U}) =
d_{\beta_2}(U, \tilde{U})$. -/
theorem erratum_thm_tightness_b_n_eq_p (n : ℕ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) :
    ¬ ∃ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n,
      Joined U Ũ ∧ U ≠ Ũ ∧
      Stiefel.betaDist (Fin n) n β₁ hβ₁ U Ũ =
        Stiefel.betaDist (Fin n) n β₂ (hβ₁.trans hβ) U Ũ := by
  rintro ⟨U, Ũ, hJ, hne, heq⟩
  have hpos : 0 < Stiefel.betaDist (Fin n) n β₂ (hβ₁.trans hβ) U Ũ :=
    betaDist_pos_of_betaEDist_lt_top_of_ne (hβ₁.trans hβ) hne
      (Stiefel.betaEDist_lt_top_of_joined (hβ₁.trans hβ) hJ)
  rw [betaDist_n_eq_p n hβ₁ (hβ₁.trans hβ) U Ũ] at heq
  have hlt1 : Real.sqrt (β₁ / β₂) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using (div_lt_one (hβ₁.trans hβ)).mpr hβ)
  have hlt : Real.sqrt (β₁ / β₂) * Stiefel.betaDist (Fin n) n β₂ (hβ₁.trans hβ) U Ũ <
      1 * Stiefel.betaDist (Fin n) n β₂ (hβ₁.trans hβ) U Ũ :=
    mul_lt_mul_of_pos_right hlt1 hpos
  linarith

/-- **Boundary counterexample for Theorem 3.5(b) at $p = 0$.**
When $p = 0$, $\mathrm{St}(n, 0)$ is a subsingleton, so no distinct pair $U \ne \tilde{U}$ exists.
-/
theorem erratum_thm_tightness_b_p_eq_zero (n : ℕ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    ¬ ∃ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 0,
      U ≠ Ũ ∧ 0 < Stiefel.betaDist (Fin n) 0 β₂ hβ₂ U Ũ ∧
      Stiefel.betaDist (Fin n) 0 β₁ hβ₁ U Ũ = Stiefel.betaDist (Fin n) 0 β₂ hβ₂ U Ũ := by
  rintro ⟨U, Ũ, hne, _⟩
  exact hne (Subsingleton.elim U Ũ)

/-! ### 4. Frobenius diameter of the Stiefel manifold (Lemma 4.1) -/

/-- **Lemma 4.1 (`\label{lem:frobenius_diameter}`), upper and lower range.**
For all $U, \tilde{U} \in \mathrm{St}(n, p)$, $\|U - \tilde{U}\|_{\mathrm{F}} \in
[0, 2\sqrt{p}]$. -/
theorem norm_sub_toMatrix_mem_Icc {n p : ℕ}
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ ∈ Set.Icc 0 (2 * Real.sqrt (p : ℝ)) :=
  ⟨norm_nonneg _, norm_sub_toMatrix_le Ũ U⟩

/-- **Lemma 4.1 (`\label{lem:frobenius_diameter}`), surjectivity onto $[0, 2\sqrt{p}]$.**
When $p < n$, every $\delta \in [0, 2\sqrt{p}]$ is realized as $\|U - \tilde{U}\|_{\mathrm{F}}$
for some $U, \tilde{U} \in \mathrm{St}(n, p)$. -/
theorem lem_frobenius_diameter {n p : ℕ} (hpn : p < n) {δ : ℝ}
    (hδ : δ ∈ Set.Icc 0 (2 * Real.sqrt (p : ℝ))) :
    ∃ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
      ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ = δ := by
  let _ := Stiefel.pathConnectedSpace_stiefel_euclidean hpn
  let U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p := rectIdStiefel hpn.le
  obtain ⟨γ⟩ := PathConnectedSpace.joined U (negStiefel U)
  have hcont : Continuous fun V : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p ↦
      ‖Stiefel.toMatrix U - Stiefel.toMatrix V‖ := by
    let _ := Stiefel.instMatrixFrobeniusTopologicalSpace (Fin n) (Fin p) ℝ
    exact (continuous_const.sub
      (Stiefel.contMDiff_toMatrix (ι := Fin n) (p := p) (r := 1)).continuous).norm
  let f : ℝ → ℝ := fun t ↦
    ‖Stiefel.toMatrix U - Stiefel.toMatrix (γ (projIcc 0 1 zero_le_one t))‖
  have hf : ContinuousOn f (Icc 0 1) :=
    (hcont.comp (γ.continuous.comp continuous_projIcc)).continuousOn
  have hf0 : f 0 = 0 := by simp [f, projIcc_left]
  have hf1 : f 1 = 2 * Real.sqrt (p : ℝ) := by
    rw [show f 1 = ‖Stiefel.toMatrix U - Stiefel.toMatrix (negStiefel U)‖ by simp [f],
      toMatrix_negStiefel, sub_neg_eq_add, ← two_smul ℝ (Stiefel.toMatrix U), norm_smul,
      Real.norm_of_nonneg (by positivity), norm_toMatrix_eq_sqrt]
  obtain ⟨t, _, hft⟩ := intermediate_value_Icc zero_le_one hf (hf0.symm ▸ hf1.symm ▸ hδ)
  exact ⟨U, γ (projIcc 0 1 zero_le_one t), hft⟩

end

end Papers.arxiv_2408_07072

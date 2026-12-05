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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2408_07072.Defs
public import Papers.arxiv_2408_07072.MatrixExpIdentities

import PaperLib.Geometry.Riemannian.StiefelGeodesic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Papers.arxiv_2408_07072.LowerBounds
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Higher-$\beta$ Lower Bound Attainment ($\beta \ge 1$) and Compatibility Counterexample

Formalizes the $\beta \ge 1$ lower-bound attainment results from Section 5.1 of `Bounds on the
geodesic distances on the Stiefel manifold for a family of Riemannian metrics`
(`arXiv:2408.07072v3`), including:

* **Symplectic frame orthogonality (`transpose_mul_conj_symplecticRotK_mul_rectId_mul_self`)**:
  orthogonality of $[U\ \widehat{U}] Q K(\theta) Q^\top I_{2p \times p}$.
* **Compatibility counterexample (`erratum_thm_lowerboundreachedEuclideanetal`)**: counterexample on
  $\mathrm{St}(4, 2)$ at $\beta = 2 > 1$ showing that horizontal-generator compatibility is
  required for general $Q \in \mathrm{O}(2p)$.
* **Sharp repairs and equality (`thm_lowerboundreachedEuclideanetal_of_commute`,
  `blockDiagOrth`, `thm_lowerboundreachedEuclideanetal_blockDiag`,
  `thm_lowerboundreachedEuclideanetal_beta_one`,
  `mHatBeta_eq_mBeta_of_two_mul_le_of_one_le`)**: attainment under
  $I_{2p \times p}^\top Q J_p(1) Q^\top I_{2p \times p} = 0$, for block-diagonal
  $Q = \mathrm{diag}(Q_1, Q_2)$, and for all $Q \in \mathrm{O}(2p)$ at $\beta = 1$, yielding
  $\widehat{m}_\beta(\delta) = m_\beta(\delta)$ for $2p \le n$ and $\beta \ge 1$.

## Source correspondence

* `Bounds_on_Stiefel_SM_PA_NM_V3.tex` (`arXiv:2408.07072v3`):
  Section 5.1 (`\label{thm:lowerboundreachedEuclideanetal}`).

## Formalization notes

* `\label{thm:lowerboundreachedEuclideanetal}` requires the horizontal-generator compatibility
  condition $I_{2p \times p}^\top Q J_p(1) Q^\top I_{2p \times p} = 0$ when $\beta > 1$
  (`erratum_thm_lowerboundreachedEuclideanetal`); see `Papers/arxiv-2408.07072/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2408_07072

open Bundle Manifold Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Manifold Topology

noncomputable section

section LowerBoundReachedBetaGeOne

private lemma exp_stiefelTop_eq {m : Type*} [Fintype m] [DecidableEq m]
    {ht : @IsTopologicalRing (Matrix m m ℝ)
      (Stiefel.instMatrixFrobeniusTopologicalSpace m m ℝ) _}
    (M : Matrix m m ℝ) :
    @NormedSpace.exp (Matrix m m ℝ) _
        (Stiefel.instMatrixFrobeniusTopologicalSpace m m ℝ) ht M =
      NormedSpace.exp M := by
  convert rfl; rfl

private lemma frobenius_norm_sq_eq_trace {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m k ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_sq_mul_left_of_stiefel {m k l : Type*}
    [Fintype m] [Fintype k] [DecidableEq k] [Fintype l]
    {W : Matrix m k ℝ} (hW : Wᵀ * W = 1) (X : Matrix k l ℝ) : ‖W * X‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ Wᵀ W, hW, Matrix.mul_one]

private lemma frobenius_norm_sq_mul_right_of_orth {m k : Type*}
    [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) {Q : Matrix k k ℝ} (hQ : Q * Qᵀ = 1) : ‖X * Q‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace,
    Matrix.trace_mul_comm (X * Q)ᵀ (X * Q), Matrix.transpose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc X Q Qᵀ, hQ, Matrix.mul_one, Matrix.trace_mul_comm]

private lemma exp_transpose_mul_self_of_skew {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix m m ℝ} (hX : Xᵀ = -X) (t : ℝ) :
    (NormedSpace.exp (t • X))ᵀ * NormedSpace.exp (t • X) = 1 := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, hX, smul_neg,
    ← Matrix.exp_add_of_commute (-(t • X)) (t • X) (Commute.refl (t • X)).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]

private lemma exp_mul_transpose_self_of_skew {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix m m ℝ} (hX : Xᵀ = -X) (t : ℝ) :
    NormedSpace.exp (t • X) * (NormedSpace.exp (t • X))ᵀ = 1 := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, hX, smul_neg,
    ← Matrix.exp_add_of_commute (t • X) (-(t • X)) (Commute.refl (t • X)).neg_right,
    add_neg_cancel, NormedSpace.exp_zero]

private def matMulLRCLM {a b c d : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    (A : Matrix a b ℝ) (B : Matrix c d ℝ) :
    Matrix b c ℝ →L[ℝ] Matrix a d ℝ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ A * X * B
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
    (‖A‖ * ‖B‖) fun X ↦ by
      calc ‖A * X * B‖ ≤ ‖A * X‖ * ‖B‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖A‖ * ‖X‖) * ‖B‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ = ‖A‖ * ‖B‖ * ‖X‖ := by ring

private lemma joined_and_betaDist_le_of_exp_curve {n p k : ℕ} {β : ℝ} (hβ : 0 < β)
    (A₀ : Matrix (Fin n) (Fin k) ℝ) (B₀ : Matrix (Fin k) (Fin p) ℝ)
    (X : Matrix (Fin k) (Fin k) ℝ)
    (hA₀ : A₀ᵀ * A₀ = 1) (hB₀ : B₀ᵀ * B₀ = 1) (hX : Xᵀ = -X) :
    let hM : ∀ t : ℝ, (A₀ * NormedSpace.exp (t • X) * B₀)ᵀ *
        (A₀ * NormedSpace.exp (t • X) * B₀) = 1 := fun t ↦ by
      calc (A₀ * NormedSpace.exp (t • X) * B₀)ᵀ * (A₀ * NormedSpace.exp (t • X) * B₀)
          = B₀ᵀ * ((NormedSpace.exp (t • X))ᵀ * (A₀ᵀ * A₀) * NormedSpace.exp (t • X)) * B₀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by
            rw [hA₀, Matrix.mul_one, exp_transpose_mul_self_of_skew hX t, Matrix.mul_one, hB₀]
    let U := Stiefel.ofMatrix (A₀ * B₀) (by simpa using hM 0)
    let Ũ := Stiefel.ofMatrix (A₀ * NormedSpace.exp X * B₀) (by simpa using hM 1)
    Joined U Ũ ∧ Stiefel.betaDist (Fin n) p β hβ U Ũ ≤
      Real.sqrt (β * ‖B₀ᵀ * (X * B₀)‖ ^ 2 + (‖X * B₀‖ ^ 2 - ‖B₀ᵀ * (X * B₀)‖ ^ 2)) := by
  intro hM U Ũ
  let _ := Stiefel.instMatrixFrobeniusTopologicalSpace (Fin n) (Fin p) ℝ
  let γ_mat : ℝ → Matrix (Fin n) (Fin p) ℝ := fun t ↦ A₀ * NormedSpace.exp (t • X) * B₀
  let γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p :=
    fun t ↦ Stiefel.ofMatrix (γ_mat t) (hM t)
  let L := matMulLRCLM A₀ B₀
  have hγ_cd : ContDiff ℝ 1 γ_mat := by
    have hexp_cd : ContDiff ℝ 1 (fun t : ℝ ↦ NormedSpace.exp (t • X)) :=
      (TauCeti.contDiff_exp_smul X).of_le le_top
    exact L.contDiff.comp hexp_cd
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) 1
      γ (Icc 0 1) :=
    (Stiefel.codRestrict_stiefel_of_matrix hγ_cd.contMDiff hM).contMDiffOn
  have hγ0 : γ 0 = U := Stiefel.toMatrix_injective <| by
    simp [γ, γ_mat, U, Stiefel.toMatrix_ofMatrix]
  have hγ1 : γ 1 = Ũ := Stiefel.toMatrix_injective <| by
    simp [γ, γ_mat, Ũ, Stiefel.toMatrix_ofMatrix]
  have hJ : Joined U Ũ :=
    ⟨{ toFun := fun t ↦ γ t.1
       continuous_toFun := hγ_smooth.continuousOn.comp_continuous continuous_subtype_val
         fun t ↦ t.2
       source' := hγ0
       target' := hγ1 }⟩
  refine ⟨hJ, (Stiefel.betaDist_le_betaCurveLength hβ hγ_smooth hγ0 hγ1).trans ?_⟩
  rw [Stiefel.betaCurveLength_def]
  have hderiv : ∀ t : ℝ,
      deriv (Stiefel.toMatrix ∘ γ) t = A₀ * NormedSpace.exp (t • X) * (X * B₀) := fun t ↦ by
    have hd : HasDerivAt (fun s ↦ Stiefel.toMatrix (γ s))
        (A₀ * (NormedSpace.exp (t • X) * X) * B₀) t :=
      ((L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const X t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by
          change Stiefel.toMatrix (γ s) = L (NormedSpace.exp (s • X))
          exact Stiefel.toMatrix_ofMatrix _ _)).congr_deriv rfl
    rw [show (Stiefel.toMatrix ∘ γ) = fun s ↦ Stiefel.toMatrix (γ s) from rfl, hd.deriv]
    simp only [Matrix.mul_assoc]
  have hintegrand : ∀ t : ℝ,
      Real.sqrt (Stiefel.betaAmbientBilin (Fin n) p β ((Stiefel.toMatrix ∘ γ) t)
        (deriv (Stiefel.toMatrix ∘ γ) t) (deriv (Stiefel.toMatrix ∘ γ) t)) =
        Real.sqrt (β * ‖B₀ᵀ * (X * B₀)‖ ^ 2 + (‖X * B₀‖ ^ 2 - ‖B₀ᵀ * (X * B₀)‖ ^ 2)) :=
      fun t ↦ by
    let Wt := A₀ * NormedSpace.exp (t • X)
    have hWt : Wtᵀ * Wt = 1 := by
      dsimp only [Wt]
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A₀ᵀ, hA₀, Matrix.one_mul,
        exp_transpose_mul_self_of_skew hX t]
    have hγt : (Stiefel.toMatrix ∘ γ) t = γ_mat t := Stiefel.toMatrix_ofMatrix _ _
    rw [hγt, hderiv t, Stiefel.betaAmbientBilin_self_eq β (hM t)]
    have hv : (γ_mat t)ᵀ * (Wt * (X * B₀)) = B₀ᵀ * (X * B₀) := by
      calc (γ_mat t)ᵀ * (Wt * (X * B₀))
          = B₀ᵀ * (Wtᵀ * Wt) * (X * B₀) := by
            dsimp [γ_mat, Wt]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = B₀ᵀ * (X * B₀) := by rw [hWt, Matrix.mul_one]
    have htot : ‖Wt * (X * B₀)‖ ^ 2 = ‖X * B₀‖ ^ 2 :=
      frobenius_norm_sq_mul_left_of_stiefel hWt (X * B₀)
    have hsplit := Stiefel.norm_sq_eq_vertical_add_horizontal (hM t) (Wt * (X * B₀))
    change ‖(γ_mat t)ᵀ * (Wt * (X * B₀))‖ ^ 2 +
        ‖(1 - γ_mat t * (γ_mat t)ᵀ) * (Wt * (X * B₀))‖ ^ 2 =
      ‖Wt * (X * B₀)‖ ^ 2 at hsplit
    rw [hv, htot] at hsplit
    have hh : ‖(1 - γ_mat t * (γ_mat t)ᵀ) * (Wt * (X * B₀))‖ ^ 2 =
        ‖X * B₀‖ ^ 2 - ‖B₀ᵀ * (X * B₀)‖ ^ 2 := by linarith
    change Real.sqrt (β * ‖(γ_mat t)ᵀ * (Wt * (X * B₀))‖ ^ 2 +
        ‖(1 - γ_mat t * (γ_mat t)ᵀ) * (Wt * (X * B₀))‖ ^ 2) = _
    rw [hv, hh]
  simp_rw [hintegrand]
  simp

private lemma transpose_conj_rectId_mul_self {p : ℕ}
    (Q : Matrix.orthogonalGroup (Fin (2 * p)) ℝ) :
    ((Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ)ᵀ * rectId (2 * p) p)ᵀ *
      ((Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ)ᵀ * rectId (2 * p) p) = 1 := by
  have hQr : (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) *
      (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin (2 * p)) ℝ).mp Q.2
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ)ᵀ, hQr, Matrix.one_mul,
    transpose_rectId_mul_self (by omega)]

/-- Orthogonality of $[U\ \widehat{U}] Q K(\theta) Q^\top I_{2p \times p}$ for mutually
orthogonal $U, \widehat{U} \in \mathrm{St}(n, p)$ and $Q \in \mathrm{O}(2p)$. -/
theorem transpose_mul_conj_symplecticRotK_mul_rectId_mul_self {n p : ℕ}
    {U Û : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p}
    (hÛU : (Stiefel.toMatrix Û)ᵀ * Stiefel.toMatrix U = 0)
    (Q : Matrix.orthogonalGroup (Fin (2 * p)) ℝ) (θ : ℝ) :
    (horizontalConcat (Stiefel.toMatrix U) (Stiefel.toMatrix Û) *
        (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) * symplecticRotK p θ *
        (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ)ᵀ * rectId (2 * p) p)ᵀ *
      (horizontalConcat (Stiefel.toMatrix U) (Stiefel.toMatrix Û) *
        (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) * symplecticRotK p θ *
        (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ)ᵀ * rectId (2 * p) p) = 1 := by
  let W := horizontalConcat (Stiefel.toMatrix U) (Stiefel.toMatrix Û)
  let Qm : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ := Q
  let V := Qmᵀ * rectId (2 * p) p
  have hW : Wᵀ * W = 1 := transpose_horizontalConcat_mul_self
    (Stiefel.transpose_toMatrix_mul_self U) (Stiefel.transpose_toMatrix_mul_self Û) hÛU
  have hQl : Qmᵀ * Qm = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (2 * p)) ℝ).mp Q.2
  have hV : Vᵀ * V = 1 := transpose_conj_rectId_mul_self Q
  have hmid : Qmᵀ * (Wᵀ * (W * Qm)) = 1 := by
    rw [← Matrix.mul_assoc Wᵀ W Qm, hW, Matrix.one_mul, hQl]
  calc (W * Qm * symplecticRotK p θ * Qmᵀ * rectId (2 * p) p)ᵀ *
        (W * Qm * symplecticRotK p θ * Qmᵀ * rectId (2 * p) p)
      = Vᵀ * ((symplecticRotK p θ)ᵀ * ((Qmᵀ * (Wᵀ * (W * Qm))) * (symplecticRotK p θ * V))) := by
        simp only [V, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = 1 := by
        rw [hmid, Matrix.one_mul, ← Matrix.mul_assoc (symplecticRotK p θ)ᵀ,
          transpose_symplecticRotK_mul_self, Matrix.one_mul, hV]

private lemma neg_symplecticSkewJ_sq (p : ℕ) :
    -(symplecticSkewJ p 1) * symplecticSkewJ p 1 = 1 := by
  rw [Matrix.neg_mul, symplecticSkewJ_def,
    Matrix.submatrix_mul_equiv _ _ _ (finTwoMulEquiv p).symm, Matrix.fromBlocks_multiply]
  ext i j
  simp only [Matrix.neg_apply, Matrix.submatrix_apply, Matrix.one_apply,
    ← (finTwoMulEquiv p).symm.injective.eq_iff]
  rcases (finTwoMulEquiv p).symm i with a | a <;>
    rcases (finTwoMulEquiv p).symm j with b | b <;> simp [Matrix.one_apply]

private lemma symplecticSkewJ_smul_one (p : ℕ) (θ : ℝ) :
    symplecticSkewJ p θ = θ • symplecticSkewJ p 1 := by
  ext i j
  rw [Matrix.smul_apply, symplecticSkewJ_apply, symplecticSkewJ_apply, smul_eq_mul]
  rcases (finTwoMulEquiv p).symm i with a | a <;>
    rcases (finTwoMulEquiv p).symm j with b | b <;> simp [Matrix.one_apply]

private lemma norm_sq_symplecticSkewJ_mul_stiefel {p : ℕ}
    {V : Matrix (Fin (2 * p)) (Fin p) ℝ} (hV : Vᵀ * V = 1) (θ : ℝ) :
    ‖symplecticSkewJ p θ * V‖ ^ 2 = (p : ℝ) * θ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (symplecticSkewJ p θ)ᵀ, transpose_symplecticSkewJ,
    symplecticSkewJ_smul_one p θ, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
    ← smul_neg, ← smul_neg, ← Matrix.neg_mul, neg_symplecticSkewJ_sq p,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_smul, hV, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  ring

private lemma erratum_block_symm_of_A_zero {B : Matrix (Fin 2) (Fin 2) ℝ} (i j : Fin 2) :
    NormedSpace.exp (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) (-Bᵀ) B 0)
        (Sum.inl i) (Sum.inl j) =
      NormedSpace.exp (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) (-Bᵀ) B 0)
        (Sum.inl j) (Sum.inl i) := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := ℝ)
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks 0 (-Bᵀ) B 0
  let S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks 1 0 0 (-1)
  have hS2 : S * S = 1 := by
    rw [← Matrix.fromBlocks_one]
    simp [S, Matrix.fromBlocks_multiply]
  have hMt : Mᵀ = S * M * S := by
    rw [Matrix.fromBlocks_transpose]
    simp only [M, S, Matrix.fromBlocks_multiply]
    ext (a | a) (b | b) <;> simp
  have hpow : ∀ k : ℕ, (Mᵀ) ^ k = S * M ^ k * S := fun k ↦ by
    induction k with
    | zero => simpa [pow_zero] using hS2.symm
    | succ k ih =>
      calc (Mᵀ) ^ (k + 1) = (Mᵀ) ^ k * Mᵀ := pow_succ _ _
        _ = (S * M ^ k * S) * (S * M * S) := by rw [ih, hMt]
        _ = S * M ^ k * (S * S) * M * S := by simp only [Matrix.mul_assoc]
        _ = S * (M ^ k * M) * S := by rw [hS2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = S * M ^ (k + 1) * S := by rw [← pow_succ]
  have hS_inl : ∀ k : ℕ, ((Mᵀ) ^ k) (Sum.inl i) (Sum.inl j) = (M ^ k) (Sum.inl i) (Sum.inl j) :=
      fun k ↦ by
    rw [hpow k, Matrix.mul_assoc, Matrix.mul_apply]
    rw [Finset.sum_eq_single (Sum.inl i)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl j)]
      · simp [S]
      · rintro (b | b) _ hb
        · simp [S, show b ≠ j from fun h ↦ hb (congrArg Sum.inl h)]
        · simp [S]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rintro (a | a) _ ha
      · simp [S, show i ≠ a from fun h ↦ ha (congrArg Sum.inl h.symm)]
      · simp [S]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hexp_eq := Matrix.exp_apply_eq_of_forall_pow_apply_eq Mᵀ M (Sum.inl i) (Sum.inl j)
    (Sum.inl i) (Sum.inl j) hS_inl
  rw [Matrix.exp_transpose, Matrix.transpose_apply] at hexp_eq
  exact hexp_eq.symm

private lemma erratum_eucl_dist_le
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin 4)) 2)
    (Q_geo : Matrix (Fin 4) (Fin 2) ℝ) (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ_orth : Q_geoᵀ * Q_geo = 1) (hQ_U : Q_geoᵀ * Stiefel.toMatrix U = 0)
    (hA_skew : Aᵀ = -A)
    (hgeo_end : Stiefel.betaGeodesicMatrix (Stiefel.toMatrix U) Q_geo A B 2 1 =
      Stiefel.toMatrix Ũ) :
    euclideanDist 4 2 U Ũ ≤ Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  let _ := Stiefel.instMatrixFrobeniusTopologicalSpace (Fin 4) (Fin 2) ℝ
  let γ_mat : ℝ → Matrix (Fin 4) (Fin 2) ℝ :=
    fun t ↦ Stiefel.betaGeodesicMatrix (Stiefel.toMatrix U) Q_geo A B 2 t
  have hγ_orth : ∀ t, (γ_mat t)ᵀ * γ_mat t = 1 :=
    Stiefel.transpose_betaGeodesicMatrix_mul_self B 2
      (Stiefel.transpose_toMatrix_mul_self U) hQ_orth hQ_U hA_skew
  let γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin 4)) 2 :=
    fun t ↦ Stiefel.ofMatrix (γ_mat t) (hγ_orth t)
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin 4)) 2) 1
      γ (Icc 0 1) :=
    (Stiefel.codRestrict_stiefel_of_matrix
      (Stiefel.contDiff_betaGeodesicMatrix _ _ _ _ _).contMDiff hγ_orth).contMDiffOn
  have hγ0 : γ 0 = U := Stiefel.toMatrix_injective <| by simp [γ, γ_mat]
  have hγ1 : γ 1 = Ũ := Stiefel.toMatrix_injective <| by simp [γ, γ_mat, hgeo_end]
  rw [euclideanDist_def]
  refine (Stiefel.betaDist_le_betaCurveLength zero_lt_one hγ_smooth hγ0 hγ1).trans ?_
  rw [Stiefel.betaCurveLength_def]
  have hcomp : (Stiefel.toMatrix ∘ γ) =
      Stiefel.betaGeodesicMatrix (Stiefel.toMatrix U) Q_geo A B 2 :=
    funext fun s ↦ Stiefel.toMatrix_ofMatrix _ _
  have hint : ∀ t : ℝ,
      Real.sqrt (Stiefel.betaAmbientBilin (Fin 4) 2 1 ((Stiefel.toMatrix ∘ γ) t)
        (deriv (Stiefel.toMatrix ∘ γ) t) (deriv (Stiefel.toMatrix ∘ γ) t)) =
        Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2) := fun t ↦ by
    rw [hcomp, Stiefel.betaAmbientBilin_one, real_inner_self_eq_norm_sq,
      Stiefel.deriv_betaGeodesicMatrix]
    let Wt := Matrix.fromCols (Stiefel.toMatrix U) Q_geo *
      NormedSpace.exp (t • Stiefel.betaGeodesicGenerator A B 2)
    let Et := NormedSpace.exp (((1 - 2 * (2 : ℝ)) * t) • A)
    have hUtQ : (Stiefel.toMatrix U)ᵀ * Q_geo = 0 := by
      rw [← Matrix.transpose_transpose ((Stiefel.toMatrix U)ᵀ * Q_geo), Matrix.transpose_mul,
        Matrix.transpose_transpose, hQ_U, Matrix.transpose_zero]
    have hFC : (Matrix.fromCols (Stiefel.toMatrix U) Q_geo)ᵀ *
        Matrix.fromCols (Stiefel.toMatrix U) Q_geo = 1 := by
      rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols,
        Stiefel.transpose_toMatrix_mul_self U, hUtQ, hQ_U, hQ_orth, Matrix.fromBlocks_one]
    have hWt : Wtᵀ * Wt = 1 := by
      dsimp only [Wt]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Matrix.fromCols (Stiefel.toMatrix U) Q_geo)ᵀ, hFC, Matrix.one_mul]
      exact exp_transpose_mul_self_of_skew
        (Stiefel.transpose_betaGeodesicGenerator hA_skew B 2) t
    have hEt : Et * Etᵀ = 1 := exp_mul_transpose_self_of_skew hA_skew ((1 - 2 * (2 : ℝ)) * t)
    have hnorm_ab : ‖Wt * Matrix.fromRows A B * Et‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
      rw [frobenius_norm_sq_mul_right_of_orth _ hEt,
        frobenius_norm_sq_mul_left_of_stiefel hWt,
        frobenius_norm_sq_eq_trace, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows,
        Matrix.trace_add, ← frobenius_norm_sq_eq_trace, ← frobenius_norm_sq_eq_trace]
    exact congrArg Real.sqrt hnorm_ab
  simp_rw [hint]
  simp

/-- **Compatibility counterexample for `\label{thm:lowerboundreachedEuclideanetal}`.**
For $n = 4$, $p = 2$, $\beta = 2 > 1$, and $\delta = 2$, taking standard $U = [e_1, e_2]$,
$\widehat{U} = [e_3, e_4]$, and the permutation matrix $Q$ swapping coordinates $2$ and $3$, any
$\theta \in \mathbb{R}$ with
$\|U - [U\ \widehat{U}] Q K(\theta) Q^\top I_{4 \times 2}\|_{\mathrm{F}} = 2$ yields
$U^\top \tilde{U} = B_\theta$ skew-symmetric and strictly exceeds the analytic lower bound
$\pi / \sqrt{2}$. -/
theorem erratum_thm_lowerboundreachedEuclideanetal :
    ∃ (U Û : TauCeti.stiefel (EuclideanSpace ℝ (Fin 4)) 2)
      (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
      ∃ hÛU : (Stiefel.toMatrix Û)ᵀ * Stiefel.toMatrix U = 0,
      ∀ θ : ℝ,
        let hM := transpose_mul_conj_symplecticRotK_mul_rectId_mul_self hÛU Q θ
        let Ũ := Stiefel.ofMatrix (horizontalConcat (Stiefel.toMatrix U) (Stiefel.toMatrix Û) *
          (Q : Matrix (Fin 4) (Fin 4) ℝ) * symplecticRotK 2 θ *
          (Q : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * rectId 4 2) hM
        ¬ (‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ = 2 ∧
          Stiefel.betaDist (Fin 4) 2 2 zero_lt_two U Ũ =
            2 * Real.sqrt 2 * Real.arcsin (2 / (2 * Real.sqrt 2))) := by
  let U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 4)) 2 := rectIdStiefel (by omega : 2 ≤ 4)
  let Û_mat : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + 2 then 1 else 0
  have hÛ_orth : Û_matᵀ * Û_mat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Û_mat, Matrix.mul_apply, Fin.sum_univ_four]
  let Û : TauCeti.stiefel (EuclideanSpace ℝ (Fin 4)) 2 := Stiefel.ofMatrix Û_mat hÛ_orth
  have hÛU : (Stiefel.toMatrix Û)ᵀ * Stiefel.toMatrix U = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Û, Û_mat, Stiefel.toMatrix_ofMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  let Qm : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ if Equiv.swap (1 : Fin 4) (2 : Fin 4) i = j then 1 else 0
  have hsw0 : Equiv.swap (1 : Fin 4) (2 : Fin 4) 0 = 0 := by decide
  have hsw1 : Equiv.swap (1 : Fin 4) (2 : Fin 4) 1 = 2 := by decide
  have hsw2 : Equiv.swap (1 : Fin 4) (2 : Fin 4) 2 = 1 := by decide
  have hsw3 : Equiv.swap (1 : Fin 4) (2 : Fin 4) 3 = 3 := by decide
  have hQm : Qm ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Qm, Matrix.mul_apply, Fin.sum_univ_four, hsw0, hsw1, hsw2, hsw3]
  let Q : Matrix.orthogonalGroup (Fin 4) ℝ := ⟨Qm, hQm⟩
  refine ⟨U, Û, Q, hÛU, fun θ ↦ ?_⟩
  dsimp only
  rintro ⟨hnorm, hdist⟩
  set Ũ_mat := horizontalConcat (Stiefel.toMatrix U) (Stiefel.toMatrix Û) * Qm *
    symplecticRotK 2 θ * Qmᵀ * rectId 4 2
  let Ũ := Stiefel.ofMatrix Ũ_mat (transpose_mul_conj_symplecticRotK_mul_rectId_mul_self hÛU Q θ)
  have hW_id : horizontalConcat (Stiefel.toMatrix U) (Stiefel.toMatrix Û) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Û, Û_mat, Stiefel.toMatrix_ofMatrix]
  have hŨ_eq : Ũ_mat = Qm * symplecticRotK 2 θ * Qmᵀ * rectId 4 2 := by
    simp [Ũ_mat, hW_id]
  have hf0 : (finTwoMulEquiv 2).symm 0 = Sum.inl 0 := by
    rw [Equiv.symm_apply_eq]; ext; rw [coe_finTwoMulEquiv_inl]; rfl
  have hf2 : (finTwoMulEquiv 2).symm 2 = Sum.inr 0 := by
    rw [Equiv.symm_apply_eq]; ext; rw [coe_finTwoMulEquiv_inr]; rfl
  have h01 : ((Stiefel.toMatrix U)ᵀ * Ũ_mat) 0 1 = Real.sin θ := by
    rw [hŨ_eq]
    simp [U, Qm, Matrix.mul_apply, Fin.sum_univ_four, symplecticRotK_apply,
      hsw0, hsw1, hf0, hf2]
  have h10 : ((Stiefel.toMatrix U)ᵀ * Ũ_mat) 1 0 = -Real.sin θ := by
    rw [hŨ_eq]
    simp [U, Qm, Matrix.mul_apply, Fin.sum_univ_four, symplecticRotK_apply,
      hsw0, hsw1, hf0, hf2]
  have hsin_sq : Real.sin (θ / 2) ^ 2 = 1 / 2 := by
    have h4 : ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ ^ 2 = 4 := by rw [hnorm]; norm_num
    rw [Stiefel.toMatrix_ofMatrix,
      norm_sq_sub_horizontalConcat_conj_symplecticRotK
        (Stiefel.transpose_toMatrix_mul_self U) (Stiefel.transpose_toMatrix_mul_self Û) hÛU Q θ]
      at h4
    linarith
  have hcos : Real.cos θ = 0 := by
    have h2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin_ne : Real.sin θ ≠ 0 := by
    intro h0
    have h1 := Real.sin_sq_add_cos_sq θ
    rw [h0, hcos] at h1
    norm_num at h1
  have hneq : ((Stiefel.toMatrix U)ᵀ * Ũ_mat) 0 1 ≠ ((Stiefel.toMatrix U)ᵀ * Ũ_mat) 1 0 := by
    rw [h01, h10]; intro h; apply hsin_ne; linarith
  obtain ⟨Q_geo, A, B, hQ_orth, hQ_U, hA_skew, hgeo_end, hgeo_sq⟩ :=
    Stiefel.exists_minimizing_betaGeodesic_fin_of_two_mul_le (ι := Fin 4) (p := 2)
      (by simp) (by simp) zero_lt_two U Ũ
  have hA_ne : A ≠ 0 := by
    intro hA0
    have hend0 := hgeo_end
    rw [hA0, Stiefel.betaGeodesicMatrix_def, Stiefel.betaGeodesicGenerator_def] at hend0
    simp only [smul_zero, one_smul, NormedSpace.exp_zero, Matrix.mul_one] at hend0
    have hUtQ : (Stiefel.toMatrix U)ᵀ * Q_geo = 0 := by
      rw [← Matrix.transpose_transpose ((Stiefel.toMatrix U)ᵀ * Q_geo), Matrix.transpose_mul,
        Matrix.transpose_transpose, hQ_U, Matrix.transpose_zero]
    have hprod : (Stiefel.toMatrix U)ᵀ * Ũ_mat =
        Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) *
          NormedSpace.exp (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) (-Bᵀ) B 0) *
          Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [← Stiefel.toMatrix_ofMatrix Ũ_mat
          (transpose_mul_conj_symplecticRotK_mul_rectId_mul_self hÛU Q θ),
        ← hend0, exp_stiefelTop_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_fromCols,
        Stiefel.transpose_toMatrix_mul_self U, hUtQ]
    have hent : ∀ i j : Fin 2, ((Stiefel.toMatrix U)ᵀ * Ũ_mat) i j =
        NormedSpace.exp (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) (-Bᵀ) B 0)
          (Sum.inl i) (Sum.inl j) := fun i j ↦ by
      rw [hprod, Matrix.mul_apply, Finset.sum_eq_single (Sum.inl j)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl i)]
        · simp
        · rintro (a | a) _ ha
          · simp [show i ≠ a from fun h ↦ ha (congrArg Sum.inl h.symm)]
          · simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rintro (b | b) _ hb
        · simp [show b ≠ j from fun h ↦ hb (congrArg Sum.inl h)]
        · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    exact hneq ((hent 0 1).trans ((erratum_block_symm_of_A_zero 0 1).trans (hent 1 0).symm))
  have hA_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hA_ne)
  have heucl_le := erratum_eucl_dist_le U Ũ Q_geo A B hQ_orth hQ_U hA_skew hgeo_end
  have hlb := thm_Euclideanlowerbound (by omega : 2 < 4) U Ũ
  rw [hnorm] at hlb
  have hlb0 : 0 ≤ 2 * Real.sqrt 2 * Real.arcsin (2 / (2 * Real.sqrt 2)) :=
    mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr (by positivity))
  have hsq1 : (2 * Real.sqrt 2 * Real.arcsin (2 / (2 * Real.sqrt 2))) ^ 2 ≤
      ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
    have h1 := sq_le_sq₀ hlb0 (Real.sqrt_nonneg _) |>.mpr (hlb.trans heucl_le)
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hsq2 : (2 * Real.sqrt 2 * Real.arcsin (2 / (2 * Real.sqrt 2))) ^ 2 <
      Stiefel.betaDist (Fin 4) 2 2 zero_lt_two U Ũ ^ 2 := by
    linarith [hgeo_sq, hA_pos]
  rw [hdist] at hsq2
  exact lt_irrefl _ hsq2

private lemma lowerboundreachedEuclideanetal_aux {n p : ℕ} {β : ℝ} (hβ : 1 ≤ β)
    {δ : ℝ} (hδ : δ ∈ Icc 0 (2 * Real.sqrt (p : ℝ)))
    (P : Matrix.orthogonalGroup (Fin (2 * p)) ℝ → Prop)
    (hquad : ∀ (θ : ℝ) (Q : Matrix.orthogonalGroup (Fin (2 * p)) ℝ), P Q →
      let B₀ : Matrix (Fin (2 * p)) (Fin p) ℝ :=
        (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ)ᵀ * rectId (2 * p) p
      β * ‖B₀ᵀ * (symplecticSkewJ p θ * B₀)‖ ^ 2 +
        (‖symplecticSkewJ p θ * B₀‖ ^ 2 - ‖B₀ᵀ * (symplecticSkewJ p θ * B₀)‖ ^ 2) =
        (p : ℝ) * θ ^ 2) :
    ∃ θ ∈ Icc (0 : ℝ) Real.pi,
      ∀ (U Û : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
        (hÛU : (Stiefel.toMatrix Û)ᵀ * Stiefel.toMatrix U = 0)
        (Q : Matrix.orthogonalGroup (Fin (2 * p)) ℝ), P Q →
        let Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p :=
          Stiefel.ofMatrix _ (transpose_mul_conj_symplecticRotK_mul_rectId_mul_self hÛU Q θ)
        ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ = δ ∧
          Stiefel.betaDist (Fin n) p β (zero_lt_one.trans_le hβ) U Ũ =
            2 * Real.sqrt (p : ℝ) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ))) := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  let θ : ℝ := 2 * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ)))
  have hθ : θ ∈ Icc (0 : ℝ) Real.pi := two_mul_arcsin_div_two_mul_sqrt_mem_Icc hδ
  refine ⟨θ, hθ, fun U Û hÛU Q hPQ ↦ ?_⟩
  intro Ũ
  have hsin0 : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hnorm_sq : ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ ^ 2 =
      (2 * Real.sqrt (p : ℝ) * Real.sin (θ / 2)) ^ 2 := by
    rw [Stiefel.toMatrix_ofMatrix,
      norm_sq_sub_horizontalConcat_conj_symplecticRotK
        (Stiefel.transpose_toMatrix_mul_self U) (Stiefel.transpose_toMatrix_mul_self Û) hÛU Q θ,
      mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hnorm_sin : ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ =
      2 * Real.sqrt (p : ℝ) * Real.sin (θ / 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq
  have hnorm : ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ = δ := by
    rw [hnorm_sin, show θ / 2 = Real.arcsin (δ / (2 * Real.sqrt (p : ℝ))) by dsimp [θ]; ring]
    exact two_mul_sqrt_mul_sin_arcsin hδ
  refine ⟨hnorm, ?_⟩
  let W := horizontalConcat (Stiefel.toMatrix U) (Stiefel.toMatrix Û)
  let Qm : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ := Q
  let A₀ : Matrix (Fin n) (Fin (2 * p)) ℝ := W * Qm
  let B₀ : Matrix (Fin (2 * p)) (Fin p) ℝ := Qmᵀ * rectId (2 * p) p
  have hW : Wᵀ * W = 1 := transpose_horizontalConcat_mul_self
    (Stiefel.transpose_toMatrix_mul_self U) (Stiefel.transpose_toMatrix_mul_self Û) hÛU
  have hQl : Qmᵀ * Qm = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (2 * p)) ℝ).mp Q.2
  have hQr : Qm * Qmᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (2 * p)) ℝ).mp Q.2
  have hA₀ : A₀ᵀ * A₀ = 1 := by
    dsimp [A₀]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ W, hW, Matrix.one_mul, hQl]
  have hB₀ : B₀ᵀ * B₀ = 1 := transpose_conj_rectId_mul_self Q
  obtain ⟨hJ_raw, hle_raw⟩ := joined_and_betaDist_le_of_exp_curve hβ0 A₀ B₀
    (symplecticSkewJ p θ) hA₀ hB₀ (transpose_symplecticSkewJ p θ)
  have hU_eq : Stiefel.ofMatrix (A₀ * B₀) (by
      calc (A₀ * B₀)ᵀ * (A₀ * B₀) = B₀ᵀ * (A₀ᵀ * A₀) * B₀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hA₀, Matrix.mul_one, hB₀]) = U := Stiefel.toMatrix_injective <| by
    rw [Stiefel.toMatrix_ofMatrix]
    dsimp [A₀, B₀, W]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qm Qmᵀ, hQr, Matrix.one_mul,
      horizontalConcat_mul_rectId]
  have hŨ_eq : Stiefel.ofMatrix (A₀ * NormedSpace.exp (symplecticSkewJ p θ) * B₀) (by
      calc (A₀ * NormedSpace.exp (symplecticSkewJ p θ) * B₀)ᵀ *
            (A₀ * NormedSpace.exp (symplecticSkewJ p θ) * B₀)
          = B₀ᵀ * ((NormedSpace.exp (symplecticSkewJ p θ))ᵀ * (A₀ᵀ * A₀) *
              NormedSpace.exp (symplecticSkewJ p θ)) * B₀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by
            rw [hA₀, Matrix.mul_one, exp_symplecticSkewJ, transpose_symplecticRotK_mul_self,
              Matrix.mul_one, hB₀]) = Ũ := Stiefel.toMatrix_injective <| by
    rw [Stiefel.toMatrix_ofMatrix, Stiefel.toMatrix_ofMatrix, exp_symplecticSkewJ]
    dsimp [A₀, B₀, W, Qm]
    simp only [Matrix.mul_assoc]
  rw [hU_eq, hŨ_eq] at hJ_raw hle_raw
  have hle : Stiefel.betaDist (Fin n) p β hβ0 U Ũ ≤ Real.sqrt (p : ℝ) * θ := by
    rw [hquad θ Q hPQ, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hθ.1] at hle_raw
    exact hle_raw
  have hlb := cor_betalowerbound_of_joined hβ0 hJ_raw
  have hmin : min 1 (Real.sqrt β) = 1 := min_eq_left (Real.one_le_sqrt.mpr hβ)
  rw [mHatBeta_def, hmin, one_mul, hnorm] at hlb
  have hrhs : Real.sqrt (p : ℝ) * θ =
      2 * Real.sqrt (p : ℝ) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ))) := by
    dsimp only [θ]; ring
  rw [hrhs] at hle
  exact le_antisymm hle hlb

private lemma exists_orthogonal_stiefel_pair {n p : ℕ} (h2p : 2 * p ≤ n) :
    ∃ U Û : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
      (Stiefel.toMatrix Û)ᵀ * Stiefel.toMatrix U = 0 := by
  let U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p := rectIdStiefel (by omega : p ≤ n)
  let Û_mat : Matrix (Fin n) (Fin p) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + p then 1 else 0
  have hÛ_orth : Û_matᵀ * Û_mat = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single ⟨(i : ℕ) + p, by omega⟩]
      · simp [Û_mat]
      · intro k _ hk; simp [Û_mat, show (k : ℕ) ≠ (i : ℕ) + p from fun h ↦ hk (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [Matrix.transpose_apply, Û_mat, Matrix.of_apply]
      split_ifs <;> simp_all
      omega
  let Û : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p := Stiefel.ofMatrix Û_mat hÛ_orth
  refine ⟨U, Û, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [U, Û, Û_mat, toMatrix_rectIdStiefel, Stiefel.toMatrix_ofMatrix,
    Matrix.transpose_apply, Matrix.of_apply, rectId_apply]
  split_ifs <;> simp_all
  omega

/-- **Sharp repair of Theorem 5.6 (`\label{thm:lowerboundreachedEuclideanetal}`) under horizontal
generator compatibility.**
When $2p \le n$, $\beta \ge 1$, $\delta \in [0, 2\sqrt{p}]$, and $Q \in \mathrm{O}(2p)$ satisfies
$I_{2p \times p}^\top Q J_p(1) Q^\top I_{2p \times p} = 0$, mutually orthogonal pairs
$(U, \widehat{U}) \in \mathrm{St}(n, p) \times \mathrm{St}(n, p)$ exist and there is
$\theta \in [0, \pi]$ such that for all such pairs,
$\tilde{U} = [U\ \widehat{U}] Q K(\theta) Q^\top I_{2p \times p}$ satisfies
$\|U - \tilde{U}\|_{\mathrm{F}} = \delta$ and
$d_\beta(U, \tilde{U}) = 2\sqrt{p}\arcsin(\delta / (2\sqrt{p}))$. -/
theorem thm_lowerboundreachedEuclideanetal_of_commute {n p : ℕ} (h2p : 2 * p ≤ n) {β : ℝ}
    (hβ : 1 ≤ β) {δ : ℝ} (hδ : δ ∈ Icc 0 (2 * Real.sqrt (p : ℝ)))
    (Q : Matrix.orthogonalGroup (Fin (2 * p)) ℝ)
    (hcomm : (rectId (2 * p) p)ᵀ * (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) *
      symplecticSkewJ p 1 * (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ)ᵀ * rectId (2 * p) p = 0) :
    (∃ U Û : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
      (Stiefel.toMatrix Û)ᵀ * Stiefel.toMatrix U = 0) ∧
    ∃ θ ∈ Icc (0 : ℝ) Real.pi,
      ∀ (U Û : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
        (hÛU : (Stiefel.toMatrix Û)ᵀ * Stiefel.toMatrix U = 0),
        let hM := transpose_mul_conj_symplecticRotK_mul_rectId_mul_self hÛU Q θ
        let Ũ := Stiefel.ofMatrix (horizontalConcat (Stiefel.toMatrix U) (Stiefel.toMatrix Û) *
          (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) * symplecticRotK p θ *
          (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ)ᵀ * rectId (2 * p) p) hM
        ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ = δ ∧
          Stiefel.betaDist (Fin n) p β (zero_lt_one.trans_le hβ) U Ũ =
            2 * Real.sqrt (p : ℝ) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ))) := by
  obtain ⟨θ, hθ, h⟩ := lowerboundreachedEuclideanetal_aux (n := n) hβ hδ (fun Q' ↦ Q' = Q) <| by
    rintro θ Q' rfl
    dsimp only
    let B₀ : Matrix (Fin (2 * p)) (Fin p) ℝ :=
      (Q' : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ)ᵀ * rectId (2 * p) p
    have hB₀ : B₀ᵀ * B₀ = 1 := transpose_conj_rectId_mul_self Q'
    have hvert : B₀ᵀ * (symplecticSkewJ p θ * B₀) = 0 := by
      rw [symplecticSkewJ_smul_one p θ, Matrix.smul_mul, Matrix.mul_smul]
      have h0 : B₀ᵀ * (symplecticSkewJ p 1 * B₀) = 0 := by
        dsimp [B₀]
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using hcomm
      rw [h0, smul_zero]
    rw [hvert, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero, zero_add,
      norm_sq_symplecticSkewJ_mul_stiefel hB₀ θ]
  exact ⟨exists_orthogonal_stiefel_pair h2p, θ, hθ, fun U Û hÛU ↦ h U Û hÛU Q rfl⟩

/-- Block-diagonal orthogonal matrix $\mathrm{diag}(Q_1, Q_2) \in \mathrm{O}(2p)$ for
$Q_1, Q_2 \in \mathrm{O}(p)$. -/
def blockDiagOrth {p : ℕ} (Q₁ Q₂ : Matrix.orthogonalGroup (Fin p) ℝ) :
    Matrix.orthogonalGroup (Fin (2 * p)) ℝ :=
  ⟨(Matrix.fromBlocks (Q₁ : Matrix (Fin p) (Fin p) ℝ) 0 0
      (Q₂ : Matrix (Fin p) (Fin p) ℝ)).submatrix
      (finTwoMulEquiv p).symm (finTwoMulEquiv p).symm, by
    rw [Matrix.mem_orthogonalGroup_iff']
    have h1 : (Q₁ : Matrix (Fin p) (Fin p) ℝ)ᵀ * Q₁ = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp Q₁.2
    have h2 : (Q₂ : Matrix (Fin p) (Fin p) ℝ)ᵀ * Q₂ = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp Q₂.2
    rw [Matrix.transpose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ (finTwoMulEquiv p).symm,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      h1, h2, Matrix.fromBlocks_one]
    ext i j
    simp [Matrix.submatrix_apply, Matrix.one_apply, (finTwoMulEquiv p).symm.injective.eq_iff]⟩

theorem blockDiagOrth_def {p : ℕ} (Q₁ Q₂ : Matrix.orthogonalGroup (Fin p) ℝ) :
    (blockDiagOrth Q₁ Q₂ : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) =
      (Matrix.fromBlocks (Q₁ : Matrix (Fin p) (Fin p) ℝ) 0 0
        (Q₂ : Matrix (Fin p) (Fin p) ℝ)).submatrix
        (finTwoMulEquiv p).symm (finTwoMulEquiv p).symm := by
  rfl

@[simp]
theorem coe_blockDiagOrth {p : ℕ} (Q₁ Q₂ : Matrix.orthogonalGroup (Fin p) ℝ) :
    (blockDiagOrth Q₁ Q₂ : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) =
      (Matrix.fromBlocks (Q₁ : Matrix (Fin p) (Fin p) ℝ) 0 0
        (Q₂ : Matrix (Fin p) (Fin p) ℝ)).submatrix
        (finTwoMulEquiv p).symm (finTwoMulEquiv p).symm := by
  rfl

/-- **Sharp repair of Theorem 5.6 (`\label{thm:lowerboundreachedEuclideanetal}`) for
block-diagonal $Q = \mathrm{diag}(Q_1, Q_2) \in \mathrm{O}(p) \times \mathrm{O}(p)$.** -/
theorem thm_lowerboundreachedEuclideanetal_blockDiag {n p : ℕ} (h2p : 2 * p ≤ n) {β : ℝ}
    (hβ : 1 ≤ β) {δ : ℝ} (hδ : δ ∈ Icc 0 (2 * Real.sqrt (p : ℝ)))
    (Q₁ Q₂ : Matrix.orthogonalGroup (Fin p) ℝ) :
    let Q := blockDiagOrth Q₁ Q₂
    (∃ U Û : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
      (Stiefel.toMatrix Û)ᵀ * Stiefel.toMatrix U = 0) ∧
    ∃ θ ∈ Icc (0 : ℝ) Real.pi,
      ∀ (U Û : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
        (hÛU : (Stiefel.toMatrix Û)ᵀ * Stiefel.toMatrix U = 0),
        let hM := transpose_mul_conj_symplecticRotK_mul_rectId_mul_self hÛU Q θ
        let Ũ := Stiefel.ofMatrix (horizontalConcat (Stiefel.toMatrix U) (Stiefel.toMatrix Û) *
          (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) * symplecticRotK p θ *
          (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ)ᵀ * rectId (2 * p) p) hM
        ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ = δ ∧
          Stiefel.betaDist (Fin n) p β (zero_lt_one.trans_le hβ) U Ũ =
            2 * Real.sqrt (p : ℝ) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ))) := by
  intro Q
  have hrect : rectId (2 * p) p =
      (Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ)
        (0 : Matrix (Fin p) (Fin p) ℝ)).submatrix (finTwoMulEquiv p).symm id := by
    ext i j
    rcases hi : (finTwoMulEquiv p).symm i with a | a
    · have ha : (i : ℕ) = (a : ℕ) := by
        have := congrArg Fin.val ((finTwoMulEquiv p).symm_apply_eq.mp hi); simpa using this
      simp [Matrix.submatrix_apply, hi, ha, Matrix.one_apply, Fin.ext_iff]
    · have ha : (i : ℕ) = p + (a : ℕ) := by
        have := congrArg Fin.val ((finTwoMulEquiv p).symm_apply_eq.mp hi); simpa using this
      simp [Matrix.submatrix_apply, hi, ha]; omega
  have hcomm : (rectId (2 * p) p)ᵀ * (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) *
      symplecticSkewJ p 1 * (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ)ᵀ * rectId (2 * p) p = 0 := by
    have hQm : (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) =
        (Matrix.fromBlocks (Q₁ : Matrix (Fin p) (Fin p) ℝ) 0 0
          (Q₂ : Matrix (Fin p) (Fin p) ℝ)).submatrix
          (finTwoMulEquiv p).symm (finTwoMulEquiv p).symm :=
      coe_blockDiagOrth Q₁ Q₂
    rw [hrect, Matrix.transpose_submatrix, Matrix.transpose_fromRows,
      Matrix.transpose_one, Matrix.transpose_zero, hQm, Matrix.transpose_submatrix,
      Matrix.fromBlocks_transpose, symplecticSkewJ_def,
      Matrix.submatrix_mul_equiv _ _ _ (finTwoMulEquiv p).symm,
      Matrix.submatrix_mul_equiv _ _ _ (finTwoMulEquiv p).symm,
      Matrix.submatrix_mul_equiv _ _ _ (finTwoMulEquiv p).symm,
      Matrix.submatrix_mul_equiv _ _ _ (finTwoMulEquiv p).symm]
    ext i j
    simp [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  exact thm_lowerboundreachedEuclideanetal_of_commute h2p hβ hδ Q hcomm

/-- **Sharp repair of Theorem 5.6 (`\label{thm:lowerboundreachedEuclideanetal}`) at $\beta = 1$
for all $Q \in \mathrm{O}(2p)$.** -/
theorem thm_lowerboundreachedEuclideanetal_beta_one {n p : ℕ} (h2p : 2 * p ≤ n)
    {δ : ℝ} (hδ : δ ∈ Icc 0 (2 * Real.sqrt (p : ℝ))) :
    (∃ U Û : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
      (Stiefel.toMatrix Û)ᵀ * Stiefel.toMatrix U = 0) ∧
    ∃ θ ∈ Icc (0 : ℝ) Real.pi,
      ∀ (U Û : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
        (hÛU : (Stiefel.toMatrix Û)ᵀ * Stiefel.toMatrix U = 0)
        (Q : Matrix.orthogonalGroup (Fin (2 * p)) ℝ),
        let hM := transpose_mul_conj_symplecticRotK_mul_rectId_mul_self hÛU Q θ
        let Ũ := Stiefel.ofMatrix (horizontalConcat (Stiefel.toMatrix U) (Stiefel.toMatrix Û) *
          (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) * symplecticRotK p θ *
          Matrix.transpose (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) * rectId (2 * p) p) hM
        ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ = δ ∧
          euclideanDist n p U Ũ =
            2 * Real.sqrt (p : ℝ) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ))) := by
  obtain ⟨θ, hθ, h⟩ := lowerboundreachedEuclideanetal_aux (n := n) le_rfl hδ (fun _ ↦ True) <| by
    intro θ Q _
    dsimp only
    rw [norm_sq_symplecticSkewJ_mul_stiefel (transpose_conj_rectId_mul_self Q) θ]
    ring
  refine ⟨exists_orthogonal_stiefel_pair h2p, θ, hθ, fun U Û hÛU Q ↦ ?_⟩
  dsimp only
  rw [euclideanDist_def]
  exact h U Û hÛU Q trivial

/-- **Equality $\widehat{m}_\beta(\delta) = m_\beta(\delta)$ for $2p \le n$ and $\beta \ge 1$
(Theorem 5.6, `\label{thm:lowerboundreachedEuclideanetal}`).** -/
theorem mHatBeta_eq_mBeta_of_two_mul_le_of_one_le {n p : ℕ} (h2p : 2 * p ≤ n) {β : ℝ}
    (hβ : 1 ≤ β) {δ : ℝ} (hδ : δ ∈ Icc 0 (2 * Real.sqrt (p : ℝ))) :
    mHatBeta p β δ = mBeta n p β (zero_lt_one.trans_le hβ) δ := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have hmin : min 1 (Real.sqrt β) = 1 := min_eq_left (Real.one_le_sqrt.mpr hβ)
  by_cases hp0 : p = 0
  · subst hp0
    obtain rfl := eq_zero_of_mem_Icc_two_mul_sqrt_zero hδ
    let U₀ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 0 := rectIdStiefel (by omega : 0 ≤ n)
    have hhat0 : mHatBeta 0 β 0 = 0 := by simp [mHatBeta_def]
    rw [hhat0]
    refine le_antisymm ?_ ?_
    · rw [mBeta_def]
      refine le_csInf ⟨0, U₀, U₀, by simp, (Stiefel.betaDist_self hβ0 U₀).symm⟩ ?_
      rintro d ⟨U, Ũ, _, rfl⟩
      exact Stiefel.betaDist_nonneg hβ0 U Ũ
    · have hm := mBeta_le_of_dist_eq (δ := 0) (U := U₀) (Ũ := U₀) hβ0 (by simp)
      rwa [Stiefel.betaDist_self hβ0] at hm
  · have hpn : p < n := by omega
    refine le_antisymm (mHatBeta_le_mBeta hpn hβ0 hδ) ?_
    obtain ⟨⟨U, Û, hÛU⟩, θ, _, hpair⟩ :=
      thm_lowerboundreachedEuclideanetal_blockDiag h2p hβ hδ 1 1
    obtain ⟨hnorm, hdist⟩ := hpair U Û hÛU
    have hm_le := mBeta_le_of_dist_eq (δ := δ) hβ0 (by rw [norm_sub_rev]; exact hnorm)
    have hhat : mHatBeta p β δ =
        2 * Real.sqrt (p : ℝ) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ))) := by
      rw [mHatBeta_def, hmin, one_mul]
    linarith

end LowerBoundReachedBetaGeOne

end

end Papers.arxiv_2408_07072

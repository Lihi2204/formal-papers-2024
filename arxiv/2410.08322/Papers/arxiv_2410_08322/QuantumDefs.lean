module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krumnow, Zoltán Zimborás, Jens
   Eisert, "Extendibility of fermionic states and rigorous ground state approximations of
   interacting fermionic systems", arXiv:2410.08322 (v1), https://arxiv.org/abs/2410.08322.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra

import PaperLib.Analysis.Matrix.SchattenDuhamel
import Mathlib.Analysis.Convex.Combination
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Quantum Matrix Norms, Reduced Density Matrices, Separable States, and Graph Helpers

Foundational quantum-information definitions and lemmas for *Extendibility of fermionic states and
rigorous ground state approximations of interacting fermionic systems* (`arXiv:2410.08322v1`),
proved under standard Lean axioms: complex trace norm (`Matrix.schattenNorm 1`) and duality,
`subsetRdm`/`twoSiteRdm`/`twoSiteLift`, `IsProductState`/`IsSeparableState`/`IsBipartiteSeparable`,
and `SimpleGraph` helpers (`IsVertexCover`, `starGraph`, `completeBipartiteGraph`).
-/

@[expose] public section
noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Kronecker InnerProductSpace ComplexOrder MatrixOrder

namespace Papers.arxiv_2410_08322

/-! ### 1. Complex Trace Norm (`Matrix.schattenNorm 1`) and Duality -/
section TraceNorm

private lemma schattenNorm_one_eq_finsupp_sum {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    Matrix.schattenNorm 1 A = A.toEuclideanLin.singularValues.sum fun _ s ↦ s := by
  rw [Matrix.schattenNorm_one, ← LinearMap.sum_fin_singularValues A.toEuclideanLin (fun s ↦ s) rfl]
  exact Fintype.sum_equiv (finCongr finrank_euclideanSpace.symm) _ _ fun _ ↦ rfl

private lemma toEuclideanLin_submatrix_equiv {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (A : Matrix m n ℂ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).toEuclideanLin =
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e₁.symm :
          EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m') ∘ₗ A.toEuclideanLin) ∘ₗ
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e₂ :
          EuclideanSpace ℂ n' →ₗ[ℂ] EuclideanSpace ℂ n) := by
  ext x i
  change ∑ j : n', A (e₁ i) (e₂ j) * x.ofLp j = ∑ j : n, A (e₁ i) j * x.ofLp (e₂.symm j)
  exact (Finset.sum_congr rfl fun j _ ↦ by simp).trans
    (Equiv.sum_comp e₂ fun j ↦ A (e₁ i) j * x.ofLp (e₂.symm j))

private lemma l2_opNorm_submatrix_equiv_le {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (M : Matrix m n ℂ) (f₁ : m' ≃ m) (f₂ : n' ≃ n) : ‖M.submatrix f₁ f₂‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let U₁ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ f₁.symm
  let U₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ f₂
  have hx : (M.submatrix f₁ f₂).toEuclideanLin x = U₁ (M.toEuclideanLin (U₂ x)) := by
    simpa [U₁, U₂] using congr_arg (fun f ↦ f x) (toEuclideanLin_submatrix_equiv M f₁ f₂)
  change ‖(M.submatrix f₁ f₂).toEuclideanLin x‖ ≤ _
  rw [hx, U₁.norm_map, ← U₂.norm_map x]
  exact ((Matrix.toEuclideanLin (𝕜 := ℂ).trans LinearMap.toContinuousLinearMap) M).le_opNorm (U₂ x)

/-- Reindexing rows and columns by equivalences preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_submatrix_equiv {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m']
    [Fintype n'] [DecidableEq n] [DecidableEq n'] (A : Matrix m n ℂ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    ‖A.submatrix e₁ e₂‖ = ‖A‖ := by
  have hge := l2_opNorm_submatrix_equiv_le (A.submatrix e₁ e₂) e₁.symm e₂.symm
  rw [show (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A by ext i j; simp] at hge
  exact le_antisymm (l2_opNorm_submatrix_equiv_le A e₁ e₂) hge
/-- Tensoring on the right by an identity matrix does not increase the `ℓ²` operator norm. -/
theorem l2_opNorm_kronecker_one_le {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (A : Matrix m n ℂ) : ‖A ⊗ₖ (1 : Matrix k k ℂ)‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let slice : k → EuclideanSpace ℂ n := fun r ↦ WithLp.toLp 2 fun j ↦ x.ofLp (j, r)
  have hmul (i : m) (r : k) : ((A ⊗ₖ (1 : Matrix k k ℂ)).toEuclideanLin x).ofLp (i, r) =
      (A.toEuclideanLin (slice r)).ofLp i := by
    change ∑ p : n × k, (A i p.1 * (1 : Matrix k k ℂ) r p.2) * x.ofLp p = _
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [slice, Matrix.one_apply]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  calc ‖(A ⊗ₖ (1 : Matrix k k ℂ)).toEuclideanLin x‖ ^ 2
      = ∑ r : k, ‖A.toEuclideanLin (slice r)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hmul i r]
    _ ≤ ∑ r : k, (‖A‖ * ‖slice r‖) ^ 2 := Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀
        (norm_nonneg _) (((Matrix.toEuclideanLin (𝕜 := ℂ) A).toContinuousLinearMap).le_opNorm _) 2
    _ = (‖A‖ * ‖x‖) ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
        rw [EuclideanSpace.norm_sq_eq x, Fintype.sum_prod_type_right]
        congr 1; exact Finset.sum_congr rfl fun r _ ↦ EuclideanSpace.norm_sq_eq (slice r)

section BasicTraceNorm
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Real scalar multiplication scales the trace norm by the absolute value of the scalar. -/
theorem schattenNorm_one_real_smul (r : ℝ) (A : Matrix m n ℂ) :
    Matrix.schattenNorm 1 (r • A) = |r| * Matrix.schattenNorm 1 A := by
  rw [show r • A = (r : ℂ) • A by ext i j; simp [Complex.real_smul],
    Matrix.schattenNorm_smul zero_lt_one (r : ℂ) A, Complex.norm_real, Real.norm_eq_abs]
/-- Negation preserves the trace norm. -/
theorem schattenNorm_one_neg (A : Matrix m n ℂ) :
    Matrix.schattenNorm 1 (-A) = Matrix.schattenNorm 1 A := by
  rw [show -A = (-1 : ℂ) • A by simp, Matrix.schattenNorm_smul zero_lt_one, norm_neg, norm_one,
    one_mul]
/-- Trace-norm distance is symmetric. -/
theorem schattenNorm_one_sub_comm (A B : Matrix m n ℂ) :
    Matrix.schattenNorm 1 (A - B) = Matrix.schattenNorm 1 (B - A) := by
  rw [← neg_sub B A, schattenNorm_one_neg]
/-- Reindexing rows and columns by equivalences preserves the trace norm. -/
theorem schattenNorm_one_submatrix_equiv {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq n'] (A : Matrix m n ℂ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    Matrix.schattenNorm 1 (A.submatrix e₁ e₂) = Matrix.schattenNorm 1 A := by
  rw [schattenNorm_one_eq_finsupp_sum, schattenNorm_one_eq_finsupp_sum,
    toEuclideanLin_submatrix_equiv A e₁ e₂, LinearMap.singularValues_comp_linearIsometryEquiv,
    LinearMap.singularValues_linearIsometryEquiv_comp]
/-- `Matrix.reindex` preserves the trace norm. -/
theorem schattenNorm_one_reindex {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq n']
    (A : Matrix m n ℂ) (e₁ : m ≃ m') (e₂ : n ≃ n') :
    Matrix.schattenNorm 1 (A.reindex e₁ e₂) = Matrix.schattenNorm 1 A :=
  schattenNorm_one_submatrix_equiv A e₁.symm e₂.symm
/-- For a positive semidefinite matrix `A`, `‖A‖₁ = Re(Tr A)`. -/
theorem schattenNorm_one_eq_re_trace_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    Matrix.schattenNorm 1 A = Complex.re A.trace := by
  rw [Matrix.schattenNorm_eq_re_trace_rpow, Matrix.abs_of_posSemidef hA,
    show (A ^ (1 : ℝ)) = A by rw [CFC.rpow_eq_cfc_real hA.nonneg]; simpa using cfc_id' ℝ A,
    div_one, Real.rpow_one]; rfl

private lemma schattenNorm_one_eq_re_trace_of_mul_self_eq {A : Matrix m n ℂ} {P : Matrix n n ℂ}
    (hP : P.PosSemidef) (hsq : P * P = Aᴴ * A) : Matrix.schattenNorm 1 A = Complex.re P.trace := by
  classical
  have hnorm (x : EuclideanSpace ℂ n) : ‖A.toEuclideanLin x‖ = ‖P.toEuclideanLin x‖ := by
    have hinner : ⟪A.toEuclideanLin x, A.toEuclideanLin x⟫_ℂ =
        ⟪P.toEuclideanLin x, P.toEuclideanLin x⟫_ℂ := by
      have hA := A.inner_toEuclideanLin_toEuclideanLin (1 : Matrix m m ℂ) x
      have hPi := P.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n ℂ) x
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
        Matrix.mul_one] at hA hPi
      rw [hA, hPi, hP.isHermitian.eq, hsq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simpa only [inner_self_eq_norm_sq] using congr_arg (RCLike.re (K := ℂ)) hinner
  rw [schattenNorm_one_eq_finsupp_sum, LinearMap.singularValues_eq_of_norm_apply_eq hnorm,
    ← schattenNorm_one_eq_finsupp_sum, schattenNorm_one_eq_re_trace_of_posSemidef hP]

/-- Every density matrix has trace norm equal to `1`. -/
theorem schattenNorm_one_of_isDensityMatrix {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.schattenNorm 1 ρ = 1 := by
  rw [schattenNorm_one_eq_re_trace_of_posSemidef hρ.posSemidef, hρ.trace, Complex.one_re]
/-- The trace-norm distance between any two density matrices is at most `2`. -/
theorem schattenNorm_one_sub_le_two_of_isDensityMatrix {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) : Matrix.schattenNorm 1 (ρ - σ) ≤ 2 := by
  rw [sub_eq_add_neg]
  exact (Matrix.schattenNorm_add_le le_rfl ρ (-σ)).trans_eq <| by
    rw [schattenNorm_one_neg, schattenNorm_one_of_isDensityMatrix hρ,
      schattenNorm_one_of_isDensityMatrix hσ]; norm_num
/-- For a Hermitian matrix `A`, `‖A‖₁` equals the sum of the absolute values of its eigenvalues. -/
theorem schattenNorm_one_eq_sum_abs_eigenvalues {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    Matrix.schattenNorm 1 A = ∑ i, |hA.eigenvalues i| := by
  have hAsa : IsSelfAdjoint A := Matrix.isHermitian_iff_isSelfAdjoint.mp hA
  have hP : (cfc (abs : ℝ → ℝ) A).PosSemidef :=
    Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ abs_nonneg t
  have hsq : cfc (abs : ℝ → ℝ) A * cfc (abs : ℝ → ℝ) A = Aᴴ * A := by
    rw [← cfc_mul (hf := continuous_abs.continuousOn) (hg := continuous_abs.continuousOn),
      cfc_congr (fun t _ ↦ abs_mul_abs_self t),
      cfc_mul (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ x)
        (hf := continuous_id.continuousOn) (hg := continuous_id.continuousOn),
      cfc_id' ℝ A, hA.eq]
  rw [schattenNorm_one_eq_re_trace_of_mul_self_eq hP hsq, hA.trace_cfc, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.coe_algebraMap]
/-- For any Hermitian matrix `A`, there is a Hermitian contraction `U` (`‖U‖ ≤ 1`) attaining
`Re(Tr(U * A)) = ‖A‖₁`. -/
theorem exists_isHermitian_opNorm_le_one_trace_mul_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ U : Matrix n n ℂ, U.IsHermitian ∧ ‖U‖ ≤ 1 ∧
      Complex.re (U * A).trace = Matrix.schattenNorm 1 A := by
  let s : ℝ → ℝ := fun x ↦ if 0 ≤ x then 1 else -1
  refine ⟨cfc s A, Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate s A), ?_, ?_⟩
  · rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    simp only [Function.comp_apply, s]; split_ifs <;> simp
  · rw [hA.cfc_mul, hA.trace_cfc, Complex.re_sum, schattenNorm_one_eq_sum_abs_eigenvalues hA]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.coe_algebraMap, Complex.ofReal_re, s]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
/-- Trace duality bound `|Re(Tr(A * B))| ≤ ‖A‖ * ‖B‖₁`. -/
theorem re_trace_mul_le_opNorm_mul_schattenNorm_one [DecidableEq m] (A : Matrix n m ℂ)
    (B : Matrix m n ℂ) : |Complex.re (A * B).trace| ≤ ‖A‖ * Matrix.schattenNorm 1 B :=
  (Complex.abs_re_le_norm _).trans <| (Matrix.norm_trace_le_schattenNorm_one (A * B)).trans
    (Matrix.schattenNorm_mul_le_l2_opNorm_mul zero_lt_one A B)
/-- Variational upper bound for the trace norm of a Hermitian matrix via Hermitian contractions. -/
theorem schattenNorm_one_le_of_forall_isHermitian_re_trace {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {c : ℝ} (h : ∀ U : Matrix n n ℂ, U.IsHermitian → ‖U‖ ≤ 1 → Complex.re (U * A).trace ≤ c) :
    Matrix.schattenNorm 1 A ≤ c := by
  obtain ⟨U, hU, hUnorm, hUeq⟩ := exists_isHermitian_opNorm_le_one_trace_mul_eq hA
  exact hUeq ▸ h U hU hUnorm
/-- Cauchy–Schwarz bound relating trace norm to Frobenius norm: `‖A‖₁ ≤ √|n| * ‖A‖₂`. -/
theorem schattenNorm_one_le_sqrt_card_mul_frobenius (A : Matrix m n ℂ) :
    Matrix.schattenNorm 1 A ≤ Real.sqrt (Fintype.card n : ℝ) * Matrix.schattenNorm 2 A := by
  refine (sq_le_sq₀ (Matrix.schattenNorm_nonneg 1 A)
    (mul_nonneg (Real.sqrt_nonneg _) (Matrix.schattenNorm_nonneg 2 A))).mp ?_
  rw [Matrix.schattenNorm_one, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Matrix.schattenNorm_two_sq]
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin (Fintype.card n))) (fun _ ↦ (1 : ℝ))
    (fun i ↦ A.toEuclideanLin.singularValues i)
/-- Triangle inequality for real-weighted finite sums in the trace norm. -/
theorem schattenNorm_one_sum_smul_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (A : ι → Matrix m n ℂ) :
    Matrix.schattenNorm 1 (∑ i ∈ s, w i • A i) ≤ ∑ i ∈ s, |w i| * Matrix.schattenNorm 1 (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.schattenNorm_zero zero_lt_one]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.schattenNorm_add_le le_rfl _ _).trans
      (add_le_add (le_of_eq (schattenNorm_one_real_smul (w a) (A a))) ih)
end BasicTraceNorm

private lemma trace_im_eq_zero_of_isHermitian {k : Type*} [Fintype k] {M : Matrix k k ℂ}
    (hM : M.IsHermitian) : M.trace.im = 0 := by
  have h := congr_arg (fun X : Matrix k k ℂ ↦ X.trace.im) hM.eq
  simp only [Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_im] at h; linarith

/-- Multiplicativity of the trace norm under Kronecker products. -/
theorem schattenNorm_one_kronecker {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    [Fintype m₂] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) :
    Matrix.schattenNorm 1 (A ⊗ₖ B) = Matrix.schattenNorm 1 A * Matrix.schattenNorm 1 B := by
  let PA := CFC.sqrt (Aᴴ * A); let PB := CFC.sqrt (Bᴴ * B)
  have hPA : PA.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hPB : PB.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hPAsq : PA * PA = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have hPBsq : PB * PB = Bᴴ * B :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self B).nonneg
  rw [schattenNorm_one_eq_re_trace_of_mul_self_eq (hPA.kronecker hPB) (by
      rw [← Matrix.mul_kronecker_mul, hPAsq, hPBsq, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul]),
    schattenNorm_one_eq_re_trace_of_mul_self_eq hPA hPAsq,
    schattenNorm_one_eq_re_trace_of_mul_self_eq hPB hPBsq, Matrix.trace_kronecker]
  simp [Complex.mul_re, trace_im_eq_zero_of_isHermitian hPA.isHermitian,
    trace_im_eq_zero_of_isHermitian hPB.isHermitian]

private lemma schattenNorm_one_ptp_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (Φ : Matrix n n ℂ → Matrix m m ℂ) (hsub : ∀ P Q, Φ (P - Q) = Φ P - Φ Q)
    (hpos : ∀ P, P.PosSemidef → (Φ P).PosSemidef) (htr : ∀ P, (Φ P).trace = P.trace)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    Matrix.schattenNorm 1 (Φ X) ≤ Matrix.schattenNorm 1 X := by
  have hXsa : IsSelfAdjoint X := Matrix.isHermitian_iff_isSelfAdjoint.mp hX
  let P := cfc (fun x : ℝ ↦ max x 0) X; let Q := cfc (fun x : ℝ ↦ max (-x) 0) X
  have hP : P.PosSemidef := Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ le_max_right t 0
  have hQ : Q.PosSemidef := Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ le_max_right (-t) 0
  have hPQ : X = P - Q := by
    dsimp only [P, Q]
    rw [← cfc_sub (f := fun x : ℝ ↦ max x 0) (g := fun x : ℝ ↦ max (-x) 0) (a := X)
      (hf := (continuous_id.max continuous_const).continuousOn)
      (hg := (continuous_neg.max continuous_const).continuousOn)]
    conv_lhs => rw [← cfc_id' ℝ X]
    exact cfc_congr fun t _ ↦ by simp only [max_def]; split_ifs <;> linarith
  have htrPQ : Complex.re P.trace + Complex.re Q.trace = Matrix.schattenNorm 1 X := by
    rw [hX.trace_cfc, hX.trace_cfc, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib,
      schattenNorm_one_eq_sum_abs_eigenvalues hX]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.coe_algebraMap, Complex.ofReal_re]
    rcases le_total 0 (hX.eigenvalues i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
  conv_lhs => rw [hPQ, hsub, sub_eq_add_neg]
  exact (Matrix.schattenNorm_add_le le_rfl (Φ P) (-Φ Q)).trans_eq <| by
    rw [schattenNorm_one_neg, schattenNorm_one_eq_re_trace_of_posSemidef (hpos P hP),
      schattenNorm_one_eq_re_trace_of_posSemidef (hpos Q hQ), htr P, htr Q, htrPQ]

/-- Right partial trace is contractive in the trace norm on Hermitian matrices. -/
theorem schattenNorm_one_partialTraceRight_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {X : Matrix (m × n) (m × n) ℂ} (hX : X.IsHermitian) :
    Matrix.schattenNorm 1 (Matrix.partialTraceRight X) ≤ Matrix.schattenNorm 1 X :=
  schattenNorm_one_ptp_le Matrix.partialTraceRight
    (fun P Q ↦ by ext i j; simp [Matrix.partialTraceRight_apply, Finset.sum_sub_distrib])
    (fun _ hP ↦ hP.partialTraceRight) Matrix.trace_partialTraceRight hX
/-- Left partial trace is contractive in the trace norm on Hermitian matrices. -/
theorem schattenNorm_one_partialTraceLeft_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {X : Matrix (m × n) (m × n) ℂ} (hX : X.IsHermitian) :
    Matrix.schattenNorm 1 (Matrix.partialTraceLeft X) ≤ Matrix.schattenNorm 1 X :=
  schattenNorm_one_ptp_le Matrix.partialTraceLeft
    (fun P Q ↦ by ext i j; simp [Matrix.partialTraceLeft_apply, Finset.sum_sub_distrib])
    (fun _ hP ↦ hP.partialTraceLeft) Matrix.trace_partialTraceLeft hX
/-- Quantum-spin subset partial trace is contractive in the trace norm on Hermitian matrices. -/
theorem schattenNorm_one_quantumSpinPartialTrace_le {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {Λ Λ' : Finset L} (h : Λ ⊆ Λ') {X : Matrix (Λ' → S) (Λ' → S) ℂ}
    (hX : X.IsHermitian) :
    Matrix.schattenNorm 1 (TauCeti.QuantumSpin.partialTrace h X) ≤ Matrix.schattenNorm 1 X :=
  schattenNorm_one_ptp_le (TauCeti.QuantumSpin.partialTrace h)
    (fun P Q ↦ by ext σ τ; simp [TauCeti.QuantumSpin.partialTrace_apply, Finset.sum_sub_distrib])
    (fun _ hP ↦ hP.quantumSpinPartialTrace h) (TauCeti.QuantumSpin.trace_partialTrace h) hX
/-- Completely positive trace-preserving (Kraus) maps are contractive in the trace norm on
Hermitian matrices. -/
theorem schattenNorm_one_kraus_le {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (K : ι → Matrix m n ℂ) (hK : ∑ s, (K s)ᴴ * K s = 1)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    Matrix.schattenNorm 1 (∑ s, K s * X * (K s)ᴴ) ≤ Matrix.schattenNorm 1 X := by
  refine schattenNorm_one_ptp_le (fun Y ↦ ∑ s, K s * Y * (K s)ᴴ)
    (fun P Q ↦ by simp [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib])
    (fun P hP ↦ Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ↦ Matrix.PosSemidef.add)
      Matrix.PosSemidef.zero fun s _ ↦ hP.mul_mul_conjTranspose_same (K s)) (fun P ↦ ?_) hX
  calc (∑ s, K s * P * (K s)ᴴ).trace = ∑ s, ((K s)ᴴ * K s * P).trace := by
        rw [Matrix.trace_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = ((∑ s, (K s)ᴴ * K s) * P).trace := by rw [← Matrix.trace_sum, Finset.sum_mul]
    _ = P.trace := by rw [hK, Matrix.one_mul]

end TraceNorm

/-! ### 2. Subset Partial Trace (`subsetRdm`) and Two-Site RDM (`twoSiteRdm`) -/

section ReducedDensityMatrices

/-- Equivalence identifying configurations on `Finset.univ : Finset V` with `V → S`. -/
def univFunEquiv (V S : Type*) [Fintype V] : (↥(Finset.univ : Finset V) → S) ≃ (V → S) :=
  Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ) (Equiv.refl S)
/-- Equivalence identifying configurations on `{i, j}` (`i ≠ j`) with `S × S`. -/
def pairSiteEquiv {V S : Type*} [DecidableEq V] {i j : V} (hij : i ≠ j) :
    (↥({i, j} : Finset V) → S) ≃ S × S where
  toFun f := (f ⟨i, by simp⟩, f ⟨j, by simp⟩)
  invFun p k := if k.1 = i then p.1 else p.2
  left_inv f := by
    funext ⟨k, hk⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [hij.symm]
  right_inv p := by simp [hij.symm]

private def complSiteEquiv {V : Type*} [Fintype V] (C : Finset V) :
    {v : ↥(Finset.univ : Finset V) // (v : V) ∉ C} ≃ {v : V // v ∉ C} where
  toFun v := ⟨v.1.1, v.2⟩
  invFun v := ⟨⟨v.1, Finset.mem_univ v.1⟩, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma trace_mul_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n]
    (M N : Matrix m m ℂ) (e : n ≃ m) :
    (M.submatrix e e * N.submatrix e e).trace = (M * N).trace := by
  have hmul : M.submatrix e e * N.submatrix e e = (M * N).submatrix e e := by
    ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e fun k ↦ M (e i) k * N k (e j)
  rw [hmul, Matrix.trace, Matrix.trace]; exact Equiv.sum_comp e fun i ↦ (M * N) i i

section SubsetRdm
variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]

/-- Reduced density matrix on `C ⊆ V`, via `TauCeti.QuantumSpin.partialTrace`. -/
def subsetRdm (C : Finset V) (ρ : Matrix (V → S) (V → S) ℂ) : Matrix (C → S) (C → S) ℂ :=
  TauCeti.QuantumSpin.partialTrace (Finset.subset_univ C)
    (ρ.submatrix (univFunEquiv V S) (univFunEquiv V S))
/-- Explicit entry formula for `subsetRdm` summing over configurations outside `C`. -/
theorem subsetRdm_apply (C : Finset V) (ρ : Matrix (V → S) (V → S) ℂ) (σ₀ τ₀ : C → S) :
    subsetRdm C ρ σ₀ τ₀ =
      ∑ ζ : {v : V // v ∉ C} → S,
        ρ (fun v ↦ if hv : v ∈ C then σ₀ ⟨v, hv⟩ else ζ ⟨v, hv⟩)
          (fun v ↦ if hv : v ∈ C then τ₀ ⟨v, hv⟩ else ζ ⟨v, hv⟩) := by
  unfold subsetRdm; rw [TauCeti.QuantumSpin.partialTrace_apply]
  let e := Equiv.arrowCongr (complSiteEquiv C) (Equiv.refl S)
  refine Fintype.sum_equiv e _ _ fun ζ ↦ ?_
  have hcfg (f : C → S) :
      univFunEquiv V S
        ((TauCeti.QuantumSpin.configurationEquiv (Finset.subset_univ C)).symm (f, ζ)) =
      fun v ↦ if hv : v ∈ C then f ⟨v, hv⟩ else e ζ ⟨v, hv⟩ := by
    funext v; by_cases hv : v ∈ C <;> simp only [hv, ↓reduceDIte]
    · exact TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem
        (Finset.subset_univ C) (f, ζ) (i := ⟨v, Finset.mem_univ v⟩) hv
    · exact TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem
        (Finset.subset_univ C) (f, ζ) (i := ⟨v, Finset.mem_univ v⟩) hv
  simp only [Matrix.submatrix_apply, hcfg]
/-- `subsetRdm` is additive. -/
theorem subsetRdm_add (C : Finset V) (ρ σ : Matrix (V → S) (V → S) ℂ) :
    subsetRdm C (ρ + σ) = subsetRdm C ρ + subsetRdm C σ := by
  simp [subsetRdm, Matrix.submatrix_add, TauCeti.QuantumSpin.partialTrace_add]
/-- `subsetRdm` preserves subtraction. -/
theorem subsetRdm_sub (C : Finset V) (ρ σ : Matrix (V → S) (V → S) ℂ) :
    subsetRdm C (ρ - σ) = subsetRdm C ρ - subsetRdm C σ := by
  ext σ₀ τ₀; simp [subsetRdm_apply, Finset.sum_sub_distrib]
/-- `subsetRdm` preserves scalar multiplication. -/
theorem subsetRdm_smul {R : Type*} [DistribSMul R ℂ] (C : Finset V) (c : R)
    (ρ : Matrix (V → S) (V → S) ℂ) : subsetRdm C (c • ρ) = c • subsetRdm C ρ := by
  simp [subsetRdm, Matrix.submatrix_smul, TauCeti.QuantumSpin.partialTrace_smul]
/-- `subsetRdm` preserves Hermiticity. -/
theorem subsetRdm_isHermitian {C : Finset V} {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : ρ.IsHermitian) : (subsetRdm C ρ).IsHermitian := by
  rw [Matrix.IsHermitian, subsetRdm, ← TauCeti.QuantumSpin.partialTrace_conjTranspose,
    Matrix.conjTranspose_submatrix, hρ.eq]
/-- `subsetRdm` preserves positive semidefiniteness. -/
theorem subsetRdm_posSemidef {C : Finset V} {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : ρ.PosSemidef) : (subsetRdm C ρ).PosSemidef :=
  (hρ.submatrix (univFunEquiv V S)).quantumSpinPartialTrace (Finset.subset_univ C)
/-- `subsetRdm` preserves the trace. -/
@[simp] theorem trace_subsetRdm (C : Finset V) (ρ : Matrix (V → S) (V → S) ℂ) :
    (subsetRdm C ρ).trace = ρ.trace := by
  rw [subsetRdm, TauCeti.QuantumSpin.trace_partialTrace, Matrix.trace, Matrix.trace]
  exact Equiv.sum_comp (univFunEquiv V S) fun σ ↦ ρ σ σ
/-- `subsetRdm` maps density matrices to density matrices. -/
theorem subsetRdm_isDensityMatrix {C : Finset V} {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : ρ.IsDensityMatrix) : (subsetRdm C ρ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨subsetRdm_posSemidef hρ.posSemidef, by rw [trace_subsetRdm, hρ.trace]⟩
/-- The subset RDM of a product matrix whose factors outside `C` have unit trace is the
restricted Kronecker product on `C`. -/
theorem subsetRdm_piKronecker (C : Finset V) (σ : V → Matrix S S ℂ)
    (htr : ∀ v, v ∉ C → (σ v).trace = 1) :
    subsetRdm C (Matrix.piKronecker σ) = Matrix.piKronecker (fun v : C ↦ σ v.1) := by
  ext σ₀ τ₀; rw [subsetRdm_apply, Matrix.piKronecker_apply]
  have hterm (ζ : {v : V // v ∉ C} → S) :
      Matrix.piKronecker σ (fun v ↦ if hv : v ∈ C then σ₀ ⟨v, hv⟩ else ζ ⟨v, hv⟩)
        (fun v ↦ if hv : v ∈ C then τ₀ ⟨v, hv⟩ else ζ ⟨v, hv⟩) =
      (∏ v : C, σ v.1 (σ₀ v) (τ₀ v)) * (∏ v : {v : V // v ∉ C}, σ v.1 (ζ v) (ζ v)) := by
    rw [Matrix.piKronecker_apply, ← Finset.prod_mul_prod_compl C]; congr 1
    · rw [← Finset.prod_coe_sort C]; exact Finset.prod_congr rfl fun v _ ↦ by simp [v.2]
    · rw [← Finset.prod_coe_sort Cᶜ]
      refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl) _ _ fun v ↦ ?_
      simp only [Finset.mem_compl.mp v.2, ↓reduceDIte]; rfl
  simp_rw [hterm, ← Finset.mul_sum,
    ← Fintype.prod_sum (fun (v : {v : V // v ∉ C}) (s : S) ↦ σ v.1 s s)]
  rw [show (∏ v : {v : V // v ∉ C}, ∑ s : S, σ v.1 s s) = 1 from Finset.prod_eq_one fun v _ ↦ by
    simpa [Matrix.trace, Matrix.diag_apply] using htr v.1 v.2, mul_one]
/-- `subsetRdm` is contractive in the trace norm on Hermitian matrices. -/
theorem schattenNorm_one_subsetRdm_le [DecidableEq S] (C : Finset V)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsHermitian) :
    Matrix.schattenNorm 1 (subsetRdm C ρ) ≤ Matrix.schattenNorm 1 ρ :=
  (schattenNorm_one_quantumSpinPartialTrace_le (Finset.subset_univ C)
    (hρ.submatrix (univFunEquiv V S))).trans_eq
    (schattenNorm_one_submatrix_equiv ρ (univFunEquiv V S) (univFunEquiv V S))
/-- Two-site reduced density matrix on distinct sites `i ≠ j`, reindexed to `S × S`. -/
def twoSiteRdm (ρ : Matrix (V → S) (V → S) ℂ) (i j : V) (hij : i ≠ j) :
    Matrix (S × S) (S × S) ℂ :=
  (subsetRdm {i, j} ρ).reindex (pairSiteEquiv hij) (pairSiteEquiv hij)
/-- Explicit entry formula for `twoSiteRdm`. -/
theorem twoSiteRdm_apply (ρ : Matrix (V → S) (V → S) ℂ) (i j : V) (hij : i ≠ j) (p q : S × S) :
    twoSiteRdm ρ i j hij p q =
      ∑ ζ : {v : V // v ∉ ({i, j} : Finset V)} → S,
        ρ (fun v ↦ if h₁ : v = i then p.1 else if h₂ : v = j then p.2
            else ζ ⟨v, by simp [h₁, h₂]⟩)
          (fun v ↦ if h₁ : v = i then q.1 else if h₂ : v = j then q.2
            else ζ ⟨v, by simp [h₁, h₂]⟩) := by
  simp only [twoSiteRdm, Matrix.reindex_apply, Matrix.submatrix_apply, subsetRdm_apply]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  have hcfg (r : S × S) :
      (fun v ↦ if hv : v ∈ ({i, j} : Finset V) then (pairSiteEquiv hij).symm r ⟨v, hv⟩
        else ζ ⟨v, hv⟩) =
      fun v ↦ if h₁ : v = i then r.1 else if h₂ : v = j then r.2
        else ζ ⟨v, by simp [h₁, h₂]⟩ := by
    funext v; by_cases h₁ : v = i
    · subst h₁; simp [pairSiteEquiv]
    · by_cases h₂ : v = j <;> simp [pairSiteEquiv, h₁, h₂]
  rw [hcfg p, hcfg q]
/-- `twoSiteRdm` is additive. -/
theorem twoSiteRdm_add (ρ σ : Matrix (V → S) (V → S) ℂ) (i j : V) (hij : i ≠ j) :
    twoSiteRdm (ρ + σ) i j hij = twoSiteRdm ρ i j hij + twoSiteRdm σ i j hij := by
  simp [twoSiteRdm, subsetRdm_add, Matrix.reindex_apply, Matrix.submatrix_add]
/-- `twoSiteRdm` preserves subtraction. -/
theorem twoSiteRdm_sub (ρ σ : Matrix (V → S) (V → S) ℂ) (i j : V) (hij : i ≠ j) :
    twoSiteRdm (ρ - σ) i j hij = twoSiteRdm ρ i j hij - twoSiteRdm σ i j hij := by
  simp [twoSiteRdm, subsetRdm_sub, Matrix.reindex_apply, Matrix.submatrix_sub]
/-- `twoSiteRdm` preserves scalar multiplication. -/
theorem twoSiteRdm_smul {R : Type*} [DistribSMul R ℂ] (c : R) (ρ : Matrix (V → S) (V → S) ℂ)
    (i j : V) (hij : i ≠ j) : twoSiteRdm (c • ρ) i j hij = c • twoSiteRdm ρ i j hij := by
  simp [twoSiteRdm, subsetRdm_smul, Matrix.reindex_apply, Matrix.submatrix_smul]
/-- `twoSiteRdm` preserves Hermiticity. -/
theorem twoSiteRdm_isHermitian {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsHermitian)
    (i j : V) (hij : i ≠ j) : (twoSiteRdm ρ i j hij).IsHermitian := by
  rw [Matrix.IsHermitian, twoSiteRdm, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    (subsetRdm_isHermitian hρ).eq]
/-- `twoSiteRdm` preserves positive semidefiniteness. -/
theorem twoSiteRdm_posSemidef {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.PosSemidef)
    (i j : V) (hij : i ≠ j) : (twoSiteRdm ρ i j hij).PosSemidef := by
  rw [twoSiteRdm, Matrix.reindex_apply]
  exact (subsetRdm_posSemidef hρ).submatrix (pairSiteEquiv hij).symm
/-- `twoSiteRdm` preserves the trace. -/
@[simp] theorem trace_twoSiteRdm (ρ : Matrix (V → S) (V → S) ℂ) (i j : V) (hij : i ≠ j) :
    (twoSiteRdm ρ i j hij).trace = ρ.trace := by
  rw [twoSiteRdm, Matrix.reindex_apply, Matrix.trace, Matrix.trace]
  exact (Equiv.sum_comp (pairSiteEquiv hij).symm fun σ ↦ subsetRdm {i, j} ρ σ σ).trans
    (trace_subsetRdm {i, j} ρ)
/-- `twoSiteRdm` maps density matrices to density matrices. -/
theorem twoSiteRdm_isDensityMatrix {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix)
    (i j : V) (hij : i ≠ j) : (twoSiteRdm ρ i j hij).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨twoSiteRdm_posSemidef hρ.posSemidef i j hij, by rw [trace_twoSiteRdm, hρ.trace]⟩
/-- `twoSiteRdm` is contractive in the trace norm on Hermitian matrices. -/
theorem schattenNorm_one_twoSiteRdm_le [DecidableEq S] {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : ρ.IsHermitian) (i j : V) (hij : i ≠ j) :
    Matrix.schattenNorm 1 (twoSiteRdm ρ i j hij) ≤ Matrix.schattenNorm 1 ρ := by
  rw [twoSiteRdm, schattenNorm_one_reindex]; exact schattenNorm_one_subsetRdm_le {i, j} hρ
/-- The two-site RDM of a product state whose factors outside `{i, j}` have unit trace is
`σ i ⊗ₖ σ j`. -/
theorem twoSiteRdm_piKronecker (σ : V → Matrix S S ℂ) (i j : V) (hij : i ≠ j)
    (htr : ∀ k, k ≠ i → k ≠ j → (σ k).trace = 1) :
    twoSiteRdm (Matrix.piKronecker σ) i j hij = σ i ⊗ₖ σ j := by
  rw [twoSiteRdm, subsetRdm_piKronecker {i, j} σ fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; exact htr k hk.1 hk.2]
  ext p q; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.piKronecker_apply,
    Matrix.kroneckerMap_apply]
  change (∏ k : ↥({i, j} : Finset V),
    σ k.1 (if k.1 = i then p.1 else p.2) (if k.1 = i then q.1 else q.2)) = _
  rw [Finset.prod_coe_sort ({i, j} : Finset V)
    (fun k ↦ σ k (if k = i then p.1 else p.2) (if k = i then q.1 else q.2)),
    Finset.prod_pair hij]; simp [hij.symm]
/-- Swapping the two sites reindexes `twoSiteRdm` by `Prod.swap`. -/
theorem twoSiteRdm_swap_eq (X : Matrix (V → S) (V → S) ℂ) (i j : V) (hij : i ≠ j) :
    twoSiteRdm X j i hij.symm = (twoSiteRdm X i j hij).submatrix Prod.swap Prod.swap := by
  ext p q; simp only [Matrix.submatrix_apply, twoSiteRdm_apply, Prod.fst_swap, Prod.snd_swap]
  let e : ({v : V // v ∉ ({j, i} : Finset V)} → S) ≃ ({v : V // v ∉ ({i, j} : Finset V)} → S) :=
    Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ ↦ by rw [Finset.pair_comm]) (Equiv.refl S)
  refine Fintype.sum_equiv e _ _ fun ζ ↦ ?_
  have hcfg (r : S × S) :
      (fun v ↦ if h₁ : v = j then r.1 else if h₂ : v = i then r.2 else ζ ⟨v, by simp [h₁, h₂]⟩) =
      fun v ↦ if h₁ : v = i then r.2 else if h₂ : v = j then r.1
        else e ζ ⟨v, by simp [h₁, h₂]⟩ := by
    funext v; by_cases h₁ : v = i
    · subst h₁; simp [hij]
    · by_cases h₂ : v = j
      · subst h₂; simp [h₁]
      · simp only [h₁, h₂, ↓reduceDIte]; rfl
  rw [hcfg p, hcfg q]
/-- Swapping the two sites preserves the trace norm of `twoSiteRdm`. -/
theorem twoSiteRdm_swap [DecidableEq S] (X : Matrix (V → S) (V → S) ℂ) (i j : V) (hij : i ≠ j) :
    Matrix.schattenNorm 1 (twoSiteRdm X j i hij.symm) =
      Matrix.schattenNorm 1 (twoSiteRdm X i j hij) := by
  rw [twoSiteRdm_swap_eq X i j hij]
  exact schattenNorm_one_submatrix_equiv _ (Equiv.prodComm S S) (Equiv.prodComm S S)
/-- Tracing out the second site of `twoSiteRdm ρ i j hij` yields the single-site marginal at `i`. -/
theorem partialTraceRight_twoSiteRdm (ρ : Matrix (V → S) (V → S) ℂ) (i j : V) (hij : i ≠ j) :
    (twoSiteRdm ρ i j hij).partialTraceRight = Matrix.marginal i ρ := by
  ext a b; rw [Matrix.partialTraceRight_apply, Matrix.marginal_apply]; simp_rw [twoSiteRdm_apply]
  let f : S × ({v : V // v ∉ ({i, j} : Finset V)} → S) → ℂ := fun ⟨s, ζ⟩ ↦
    ρ (fun v ↦ if h₁ : v = i then a else if h₂ : v = j then s else ζ ⟨v, by simp [h₁, h₂]⟩)
      (fun v ↦ if h₁ : v = i then b else if h₂ : v = j then s else ζ ⟨v, by simp [h₁, h₂]⟩)
  rw [show (∑ s : S, ∑ ζ : {v : V // v ∉ ({i, j} : Finset V)} → S, f (s, ζ)) = ∑ p, f p from
    (Fintype.sum_prod_type f).symm]
  let e : (S × ({v : V // v ∉ ({i, j} : Finset V)} → S)) ≃ ({v : V // v ≠ i} → S) :=
    { toFun := fun ⟨s, ζ⟩ v ↦ if hv : v.1 = j then s else ζ ⟨v.1, by simp [v.2, hv]⟩
      invFun := fun τ ↦ (τ ⟨j, hij.symm⟩, fun v ↦ τ ⟨v.1,
        (by simpa [not_or] using v.2 : v.1 ≠ i ∧ v.1 ≠ j).1⟩)
      left_inv := fun ⟨s, ζ⟩ ↦ Prod.ext (by simp)
        (funext fun ⟨v, hv⟩ ↦ by simp [(by simpa [not_or] using hv : v ≠ i ∧ v ≠ j).2])
      right_inv := fun τ ↦ funext fun ⟨v, _⟩ ↦ by by_cases hvj : v = j <;> simp [hvj] }
  refine Fintype.sum_equiv e _ _ fun ⟨s, ζ⟩ ↦ ?_
  have hcfg (c : S) :
      (fun v ↦ if h₁ : v = i then c else if h₂ : v = j then s else ζ ⟨v, by simp [h₁, h₂]⟩) =
      (Matrix.piSplitRight i (fun _ ↦ S)).symm (e (s, ζ), c) := by
    funext v; by_cases h₁ : v = i
    · subst h₁; simp
    · by_cases h₂ : v = j
      · subst h₂; simp [h₁, Matrix.piSplitRight_symm_apply_ne h₁, e]
      · simp [h₁, h₂, Matrix.piSplitRight_symm_apply_ne h₁, e]
  simp only [f, hcfg]
/-- Tracing out the first site of `twoSiteRdm ρ i j hij` yields the single-site marginal at `j`. -/
theorem partialTraceLeft_twoSiteRdm (ρ : Matrix (V → S) (V → S) ℂ) (i j : V) (hij : i ≠ j) :
    (twoSiteRdm ρ i j hij).partialTraceLeft = Matrix.marginal j ρ := by
  rw [show (twoSiteRdm ρ i j hij).partialTraceLeft = (twoSiteRdm ρ j i hij.symm).partialTraceRight
      by ext a b; rw [twoSiteRdm_swap_eq ρ i j hij]
         simp [Matrix.partialTraceLeft_apply, Matrix.partialTraceRight_apply],
    partialTraceRight_twoSiteRdm]
/-- Lift a two-site operator `A` on `S × S` to `V → S` on distinct sites `i ≠ j`, acting as
identity on all other sites. -/
def twoSiteLift [DecidableEq S] (A : Matrix (S × S) (S × S) ℂ) (i j : V) (hij : i ≠ j) :
    Matrix (V → S) (V → S) ℂ :=
  (TauCeti.QuantumSpin.inclusion (Finset.subset_univ ({i, j} : Finset V))
    (A.reindex (pairSiteEquiv hij).symm (pairSiteEquiv hij).symm)).submatrix
      (univFunEquiv V S).symm (univFunEquiv V S).symm
/-- Lifting a Hermitian two-site operator preserves Hermiticity. -/
theorem twoSiteLift_isHermitian [DecidableEq S] {A : Matrix (S × S) (S × S) ℂ}
    (hA : A.IsHermitian) (i j : V) (hij : i ≠ j) : (twoSiteLift A i j hij).IsHermitian := by
  let A' := A.reindex (pairSiteEquiv hij).symm (pairSiteEquiv hij).symm
  rw [Matrix.IsHermitian, twoSiteLift, Matrix.conjTranspose_submatrix]; congr 1
  change star (TauCeti.QuantumSpin.inclusion _ A') = _
  rw [← map_star]; congr 1
  change A'ᴴ = A'; dsimp only [A']; rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, hA.eq]
/-- Duality between `twoSiteLift` and `twoSiteRdm`:
`Tr(twoSiteLift A i j hij * ρ) = Tr(A * twoSiteRdm ρ i j hij)`. -/
theorem twoSiteRdm_trace_mul_lift [DecidableEq S] (A : Matrix (S × S) (S × S) ℂ)
    (ρ : Matrix (V → S) (V → S) ℂ) (i j : V) (hij : i ≠ j) :
    (twoSiteLift A i j hij * ρ).trace = (A * twoSiteRdm ρ i j hij).trace := by
  let eU := univFunEquiv V S; let eP := pairSiteEquiv (S := S) hij
  rw [← trace_mul_submatrix_equiv _ _ eU,
    show (twoSiteLift A i j hij).submatrix eU eU =
      TauCeti.QuantumSpin.inclusion (Finset.subset_univ ({i, j} : Finset V)) (A.submatrix eP eP) by
      ext σ τ; simp [twoSiteLift, Matrix.reindex_apply, eU, eP],
    ← TauCeti.QuantumSpin.trace_partialTrace (Finset.subset_univ ({i, j} : Finset V)),
    TauCeti.QuantumSpin.partialTrace_inclusion_mul]
  change (A.submatrix eP eP * subsetRdm {i, j} ρ).trace = _
  rw [← show (twoSiteRdm ρ i j hij).submatrix eP eP = subsetRdm {i, j} ρ by
      ext σ τ; simp [twoSiteRdm, Matrix.reindex_apply, eP],
    trace_mul_submatrix_equiv]
/-- Lifting a two-site operator does not increase its `ℓ²` operator norm. -/
theorem l2_opNorm_twoSiteLift_le [DecidableEq S] (A : Matrix (S × S) (S × S) ℂ)
    (i j : V) (hij : i ≠ j) : ‖twoSiteLift A i j hij‖ ≤ ‖A‖ := by
  let hsub := Finset.subset_univ ({i, j} : Finset V)
  rw [twoSiteLift, l2_opNorm_submatrix_equiv,
    ← l2_opNorm_submatrix_equiv _ (TauCeti.QuantumSpin.configurationEquiv hsub).symm
      (TauCeti.QuantumSpin.configurationEquiv hsub).symm,
    TauCeti.QuantumSpin.submatrix_inclusion]
  exact (l2_opNorm_kronecker_one_le _).trans_eq
    (l2_opNorm_submatrix_equiv A (pairSiteEquiv hij) (pairSiteEquiv hij))
end SubsetRdm
end ReducedDensityMatrices

/-! ### 3. Product and Separable Quantum States -/
section SeparableStates
section MultipartiteSep
variable {V S : Type*} [Fintype V] [Fintype S]

/-- A multipartite state is a product state if it is a Kronecker product of single-site density
matrices. -/
def IsProductState (ρ : Matrix (V → S) (V → S) ℂ) : Prop :=
  ∃ σ : V → Matrix S S ℂ, (∀ i, (σ i).IsDensityMatrix) ∧ ρ = Matrix.piKronecker σ
/-- A multipartite state is globally separable if it lies in the real convex hull of product
states. -/
def IsSeparableState (ρ : Matrix (V → S) (V → S) ℂ) : Prop :=
  ρ ∈ convexHull ℝ {τ : Matrix (V → S) (V → S) ℂ | IsProductState τ}
/-- Every product state is a density matrix. -/
theorem IsProductState.isDensityMatrix [DecidableEq V] {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : IsProductState ρ) : ρ.IsDensityMatrix := by
  obtain ⟨σ, hσ, rfl⟩ := hρ; rw [Matrix.isDensityMatrix_iff]
  exact ⟨Matrix.PosSemidef.piKronecker fun i ↦ (hσ i).posSemidef,
    by rw [Matrix.trace_piKronecker]; exact Finset.prod_eq_one fun i _ ↦ (hσ i).trace⟩
/-- Every product state is separable. -/
theorem IsProductState.isSeparableState {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : IsProductState ρ) : IsSeparableState ρ := subset_convexHull ℝ _ hρ
/-- Every separable state is a density matrix. -/
theorem IsSeparableState.isDensityMatrix [DecidableEq V] {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : IsSeparableState ρ) : ρ.IsDensityMatrix :=
  convexHull_min (fun _ hτ ↦ IsProductState.isDensityMatrix hτ)
    Matrix.convex_setOf_isDensityMatrix hρ
/-- Convex combinations of separable states are separable. -/
theorem isSeparableState_sum_smul {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (τ : ι → Matrix (V → S) (V → S) ℂ) (hw₀ : ∀ r ∈ s, 0 ≤ w r) (hw₁ : ∑ r ∈ s, w r = 1)
    (hτ : ∀ r ∈ s, IsSeparableState (τ r)) : IsSeparableState (∑ r ∈ s, w r • τ r) :=
  (convex_convexHull ℝ _).sum_mem hw₀ hw₁ hτ
/-- Every separable state is a finite convex combination of Kronecker-product density matrices. -/
theorem IsSeparableState.exists_finset_convex_combo {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : IsSeparableState ρ) :
    ∃ (s : Finset (Matrix (V → S) (V → S) ℂ)) (w : Matrix (V → S) (V → S) ℂ → ℝ)
      (σ : Matrix (V → S) (V → S) ℂ → V → Matrix S S ℂ),
      (∀ r ∈ s, 0 ≤ w r) ∧ (∑ r ∈ s, w r = 1) ∧ (∀ r ∈ s, ∀ i, (σ r i).IsDensityMatrix) ∧
      ρ = ∑ r ∈ s, w r • Matrix.piKronecker (σ r) := by
  classical
  rw [IsSeparableState, convexHull_eq] at hρ; rcases hρ with ⟨ι, s, w, z, hw₀, hw₁, hz, hsum⟩
  let t := s.image z
  have ht : ∀ x ∈ t, IsProductState x := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩; exact hz r hr
  let σ := fun x ↦ if hx : x ∈ t then (ht x hx).choose else fun _ ↦ 0
  refine ⟨t, fun x ↦ ∑ r ∈ s with z r = x, w r, σ,
    fun x _ ↦ Finset.sum_nonneg fun r hr ↦ hw₀ r (Finset.mem_filter.mp hr).1,
    by rw [← hw₁, Finset.sum_fiberwise_of_maps_to (fun r hr ↦ Finset.mem_image_of_mem z hr)],
    fun x hx i ↦ by simpa [σ, hx] using (ht x hx).choose_spec.1 i, ?_⟩
  rw [← hsum, s.centerMass_eq_of_sum_1 z hw₁,
    ← Finset.sum_fiberwise_of_maps_to (fun r hr ↦ Finset.mem_image_of_mem z hr) fun r ↦ w r • z r]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [← (by simpa [σ, hx] using (ht x hx).choose_spec.2 : x = Matrix.piKronecker (σ x)),
    Finset.sum_smul]
  exact Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
end MultipartiteSep

/-- A bipartite quantum state on `S₁ × S₂` is separable if it lies in the real convex hull of
bipartite product density matrices `α ⊗ₖ β`. -/
def IsBipartiteSeparable {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (ω : Matrix (S₁ × S₂) (S₁ × S₂) ℂ) : Prop :=
  ω ∈ convexHull ℝ {τ : Matrix (S₁ × S₂) (S₁ × S₂) ℂ |
    ∃ (α : Matrix S₁ S₁ ℂ) (β : Matrix S₂ S₂ ℂ),
      α.IsDensityMatrix ∧ β.IsDensityMatrix ∧ τ = α ⊗ₖ β}
/-- Convex combinations of bipartite separable states are bipartite separable. -/
theorem isBipartiteSeparable_sum_smul {ι S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (s : Finset ι) (w : ι → ℝ) (τ : ι → Matrix (S₁ × S₂) (S₁ × S₂) ℂ)
    (hw₀ : ∀ r ∈ s, 0 ≤ w r) (hw₁ : ∑ r ∈ s, w r = 1)
    (hτ : ∀ r ∈ s, IsBipartiteSeparable (τ r)) : IsBipartiteSeparable (∑ r ∈ s, w r • τ r) :=
  (convex_convexHull ℝ _).sum_mem hw₀ hw₁ hτ
/-- Every bipartite separable state is a density matrix. -/
theorem IsBipartiteSeparable.isDensityMatrix {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    {ω : Matrix (S₁ × S₂) (S₁ × S₂) ℂ} (hω : IsBipartiteSeparable ω) : ω.IsDensityMatrix := by
  refine convexHull_min ?_ Matrix.convex_setOf_isDensityMatrix hω
  rintro _ ⟨α, β, hα, hβ, rfl⟩
  exact Matrix.isDensityMatrix_iff.mpr ⟨hα.posSemidef.kronecker hβ.posSemidef,
    by rw [Matrix.trace_kronecker, hα.trace, hβ.trace, mul_one]⟩
/-- Any two-site reduced density matrix of a globally separable state is bipartite separable. -/
theorem IsSeparableState.twoSiteRdm_isBipartiteSeparable {V S : Type*} [Fintype V]
    [DecidableEq V] [Fintype S] {ρ : Matrix (V → S) (V → S) ℂ} (hρ : IsSeparableState ρ)
    (i j : V) (hij : i ≠ j) : IsBipartiteSeparable (twoSiteRdm ρ i j hij) := by
  classical
  obtain ⟨s, w, σ, hw₀, hw₁, hσ, rfl⟩ := hρ.exists_finset_convex_combo
  have hsum : twoSiteRdm (∑ r ∈ s, w r • Matrix.piKronecker (σ r)) i j hij =
      ∑ r ∈ s, w r • (σ r i ⊗ₖ σ r j) := by
    clear hw₀ hw₁ hρ
    induction s using Finset.induction_on with
    | empty => simp [twoSiteRdm, subsetRdm]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, twoSiteRdm_add, twoSiteRdm_smul,
        twoSiteRdm_piKronecker (σ a) i j hij (fun k _ _ ↦ (hσ a (by simp) k).trace),
        ih fun r hr ↦ hσ r (by simp [hr])]
  rw [hsum]
  exact isBipartiteSeparable_sum_smul s w (fun r ↦ σ r i ⊗ₖ σ r j) hw₀ hw₁ fun r hr ↦
    subset_convexHull ℝ _ ⟨σ r i, σ r j, hσ r hr i, hσ r hr j, rfl⟩
end SeparableStates

/-! ### 4. Graph Helpers (`SimpleGraph V`) -/
section GraphHelpers

/-- A finite vertex subset `V'` is a vertex cover of `G` if every edge has an endpoint in `V'`. -/
def IsVertexCover {V : Type*} (G : SimpleGraph V) (V' : Finset V) : Prop :=
  ∀ u v, G.Adj u v → u ∈ V' ∨ v ∈ V'
/-- The star graph on `Fin N` with center `0` connected to all `j ≠ 0`. -/
def starGraph (N : ℕ) : SimpleGraph (Fin N) where
  Adj i j := (i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩
instance instDecidableRelStarGraphAdj (N : ℕ) : DecidableRel (starGraph N).Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0)))
/-- Adjacency characterization for `starGraph N`. -/
theorem starGraph_adj_iff (N : ℕ) (i j : Fin N) :
    (starGraph N).Adj i j ↔ (i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0) := Iff.rfl
/-- The complete bipartite graph on vertex subsets `V₁` and `V₂`. -/
def completeBipartiteGraph {V : Type*} (V₁ V₂ : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ∈ V₁ ∧ v ∈ V₂) ∨ (u ∈ V₂ ∧ v ∈ V₁))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (h.2.imp And.symm And.symm).symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
instance instDecidableRelCompleteBipartiteGraphAdj {V : Type*} [DecidableEq V]
    (V₁ V₂ : Finset V) : DecidableRel (completeBipartiteGraph V₁ V₂).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u ∈ V₁ ∧ v ∈ V₂) ∨ (u ∈ V₂ ∧ v ∈ V₁))))
/-- When `V₁` and `V₂` are disjoint, adjacency in `completeBipartiteGraph V₁ V₂` holds iff one
endpoint lies in `V₁` and the other lies in `V₂`. -/
theorem completeBipartiteGraph_adj_iff_of_disjoint {V : Type*} {V₁ V₂ : Finset V}
    (hd : Disjoint V₁ V₂) (u v : V) :
    (completeBipartiteGraph V₁ V₂).Adj u v ↔ (u ∈ V₁ ∧ v ∈ V₂) ∨ (u ∈ V₂ ∧ v ∈ V₁) := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun huv ↦ ?_, h⟩⟩
  subst huv; rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> exact Finset.disjoint_left.mp hd h1 h2
/-- The complete bipartite graph on disjoint `V₁, V₂` has `|V₁| * |V₂|` edges. -/
theorem completeBipartiteGraph_edgeFinset_card {V : Type*} [Fintype V] [DecidableEq V]
    {V₁ V₂ : Finset V} (hd : Disjoint V₁ V₂) :
    (completeBipartiteGraph V₁ V₂).edgeFinset.card = V₁.card * V₂.card := by
  have himg : (V₁ ×ˢ V₂).image (fun p : V × V ↦ s(p.1, p.2)) =
      (completeBipartiteGraph V₁ V₂).edgeFinset := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_image, Finset.mem_product, Prod.exists, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, completeBipartiteGraph_adj_iff_of_disjoint hd, Sym2.eq_iff]
      exact ⟨by rintro ⟨a, b, ⟨ha, hb⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> [exact Or.inl ⟨ha, hb⟩;
          exact Or.inr ⟨hb, ha⟩],
        by rintro (⟨hu, hv⟩ | ⟨hu, hv⟩) <;> [exact ⟨u, v, ⟨hu, hv⟩, Or.inl ⟨rfl, rfl⟩⟩;
          exact ⟨v, u, ⟨hv, hu⟩, Or.inr ⟨rfl, rfl⟩⟩]⟩
  have hinj : Set.InjOn (fun p : V × V ↦ s(p.1, p.2)) ↑(V₁ ×ˢ V₂) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq; simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h₂.2 (Finset.disjoint_left.mp hd h₁.1)
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product]
/-- In `starGraph N` (`N ≠ 0`), the center `0` has degree `N - 1`. -/
theorem starGraph_degree_zero {N : ℕ} [NeZero N] : (starGraph N).degree 0 = N - 1 := by
  have hnb : (starGraph N).neighborFinset 0 = Finset.univ.erase (0 : Fin N) := by
    ext j; simp [SimpleGraph.mem_neighborFinset, starGraph_adj_iff, Fin.val_eq_zero_iff]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
/-- `starGraph N` has `N - 1` edges. -/
theorem starGraph_edgeFinset_card (N : ℕ) : (starGraph N).edgeFinset.card = N - 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Finset.eq_empty_of_isEmpty (starGraph 0).edgeFinset]; rfl
  · have : NeZero N := ⟨hN⟩
    have hdisj : Disjoint ({0} : Finset (Fin N)) (Finset.univ.erase 0) := by simp
    have hedges : (starGraph N).edgeFinset =
        (completeBipartiteGraph ({0} : Finset (Fin N)) (Finset.univ.erase 0)).edgeFinset := by
      ext e; induction e using Sym2.ind with
      | _ u v => simp [SimpleGraph.mem_edgeFinset, starGraph_adj_iff,
          completeBipartiteGraph_adj_iff_of_disjoint hdisj, Fin.val_eq_zero_iff]; tauto
    rw [hedges, completeBipartiteGraph_edgeFinset_card hdisj, Finset.card_singleton, one_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
/-- The singleton `{0}` is a vertex cover of `starGraph N`. -/
theorem starGraph_isVertexCover_singleton_zero {N : ℕ} [NeZero N] :
    IsVertexCover (starGraph N) {0} := fun _ _ h ↦ by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [Fin.val_eq_zero_iff.mp h]
end GraphHelpers

end Papers.arxiv_2410_08322

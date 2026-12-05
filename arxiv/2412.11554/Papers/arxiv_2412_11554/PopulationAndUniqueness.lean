module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungdong Lee, Joshua Bang, Youngrae Kim,
   Hyungwon Choi, Sang-Yun Oh, Joong-Ho Won, "Learning Massive-scale Partial Correlation
   Networks in Clinical Multi-omics Studies with HP-ACCORD", arXiv:2412.11554 (v1),
   https://arxiv.org/abs/2412.11554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11554.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Instances.Matrix

/-!
# Population Risk, CONCORD Comparison, Existence, KKT Optimality, and Uniqueness

This module formalizes the CONCORD objective and population estimating equation inconsistency,
positive definiteness of the ACCORD population Hessian, strict convexity and unique minimization
of the population and low-dimensional empirical ACCORD risks, continuity and topological
consistency of the ACCORD reparameterization and partial correlation estimator, sublevel-set
compactness, existence of global and support-constrained ACCORD minimizers, Karush-Kuhn-Tucker
optimality equivalence, solution-set invariance properties, and uniqueness under general
position (together with sharp boundary counterexamples), using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_11554

open scoped BigOperators NNReal Matrix

section Helpers
variable {p : ℕ}

private def rowAt (M : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) : Fin p → ℝ := fun j ↦ M i j

@[simp] private theorem rowAt_apply (M : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    rowAt M i j = M i j := rfl
@[simp] private theorem rowAt_zero (i : Fin p) : rowAt (0 : Matrix (Fin p) (Fin p) ℝ) i = 0 := rfl
@[simp] private theorem rowAt_add (A B : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    rowAt (A + B) i = rowAt A i + rowAt B i := rfl
@[simp] private theorem rowAt_sub (A B : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    rowAt (A - B) i = rowAt A i - rowAt B i := rfl
@[simp] private theorem rowAt_smul (c : ℝ) (M : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    rowAt (c • M) i = c • rowAt M i := rfl

private theorem accordDom_pos {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ω ∈ accordDom p) (i : Fin p) :
    0 < Ω i i := mem_accordDom_iff.mp hΩ i

private theorem isSymm_of_posSemidef {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    S.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.isHermitian.eq

private theorem isSymm_of_posDef {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) : S.IsSymm :=
  isSymm_of_posSemidef hS.posSemidef

private theorem psd_quad_nonneg {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (v : Fin p → ℝ) : 0 ≤ dotProduct v (S *ᵥ v) := by simpa using hS.dotProduct_mulVec_nonneg v

private theorem pd_quad_pos {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {v : Fin p → ℝ}
    (hv : v ≠ 0) : 0 < dotProduct v (S *ᵥ v) := by simpa using hS.dotProduct_mulVec_pos hv

private theorem symm_dotProduct_mulVec {S : Matrix (Fin p) (Fin p) ℝ} (hSymm : S.IsSymm)
    (u v : Fin p → ℝ) : dotProduct u (S *ᵥ v) = dotProduct v (S *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [hSymm.apply i j]; ring

private theorem continuous_matrix_entry {m n : Type*} (i : m) (j : n) :
    Continuous (fun M : Matrix m n ℝ ↦ M i j) := (continuous_apply j).comp (continuous_apply i)

private theorem continuousOn_matrix_of_entries {α m n : Type*} [TopologicalSpace α] {s : Set α}
    {f : α → Matrix m n ℝ} (h : ∀ i j, ContinuousOn (fun a ↦ f a i j) s) : ContinuousOn f s := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_matrix fun i j ↦ continuousOn_iff_continuous_domRestrict.mp (h i j)

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  rw [show (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, f i from funext fun a ↦ (s.sum_apply a f).symm]
  exact s.sum_induction f (fun g : α → ℝ ↦ Continuous g) (fun _ _ ha hb ↦ ha.add hb)
    continuous_const hf

private theorem continuousOn_finset_sum_real {α ι : Type*} [TopologicalSpace α] {U : Set α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) U := by
  rw [show (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, f i from funext fun a ↦ (s.sum_apply a f).symm]
  exact s.sum_induction f (fun g : α → ℝ ↦ ContinuousOn g U) (fun _ _ ha hb ↦ ha.add hb)
    continuousOn_const hf

end Helpers

/-! ## CONCORD Objective and Population Inconsistency -/

section ConcordComparison
variable {n p : ℕ}

/-- Per-sample CONCORD pseudolikelihood loss function. -/
noncomputable def concordLoss (Θ : Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) : ℝ :=
  -(∑ i : Fin p, Real.log (Θ i i)) + (1 / 2 : ℝ) * ((Θ ^ 2) * Matrix.vecMulVec x x).trace

theorem concordLoss_def (Θ : Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) :
    concordLoss Θ x = -(∑ i : Fin p, Real.log (Θ i i)) +
      (1 / 2 : ℝ) * ((Θ ^ 2) * Matrix.vecMulVec x x).trace := by rfl

theorem concordLoss_eq_dotProduct (Θ : Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) :
    concordLoss Θ x =
      -(∑ i : Fin p, Real.log (Θ i i)) + (1 / 2 : ℝ) * dotProduct x ((Θ ^ 2) *ᵥ x) := by
  rw [concordLoss_def]; congr 2
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Population or empirical CONCORD risk functional. -/
noncomputable def concordRisk (SigmaMat Θ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  -(∑ i : Fin p, Real.log (Θ i i)) + (1 / 2 : ℝ) * ((Θ ^ 2) * SigmaMat).trace

theorem concordRisk_def (SigmaMat Θ : Matrix (Fin p) (Fin p) ℝ) :
    concordRisk SigmaMat Θ =
      -(∑ i : Fin p, Real.log (Θ i i)) + (1 / 2 : ℝ) * ((Θ ^ 2) * SigmaMat).trace := by rfl

theorem concordRisk_eq_neg_log_det_add (SigmaMat : Matrix (Fin p) (Fin p) ℝ)
    {Θ : Matrix (Fin p) (Fin p) ℝ} (hΘ : Θ ∈ accordDom p) :
    concordRisk SigmaMat Θ =
      -Real.log Θ.diagPart.det + (1 / 2 : ℝ) * ((Θ ^ 2) * SigmaMat).trace := by
  rw [concordRisk_def, log_det_diagPart_eq_sum_log hΘ]

theorem concordRisk_sampleSecondMoment_eq_mean_concordLoss (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (Θ : Matrix (Fin p) (Fin p) ℝ) :
    concordRisk (TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)) Θ =
      (1 / (n : ℝ)) * ∑ k : Fin n, concordLoss Θ (X k) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmat : TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k) =
      (1 / (n : ℝ)) • ∑ k : Fin n, Matrix.vecMulVec (X k) (X k) := by
    ext i j; rw [sampleSecondMoment_apply_real]
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [concordRisk_def, hmat, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum,
    Matrix.trace_sum]
  simp_rw [concordLoss_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]; field_simp

/-- Off-diagonally `ℓ₁`-penalized CONCORD objective functional. -/
noncomputable def concordObj (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    (Θ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  concordRisk S Θ + lam * Θ.offDiagPart.entryL1Norm

theorem concordObj_def (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (Θ : Matrix (Fin p) (Fin p) ℝ) :
    concordObj S lam Θ = concordRisk S Θ + lam * Θ.offDiagPart.entryL1Norm := by rfl

theorem concordObj_eq_neg_log_det_add (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    {Θ : Matrix (Fin p) (Fin p) ℝ} (hΘ : Θ ∈ accordDom p) :
    concordObj S lam Θ = -Real.log Θ.diagPart.det +
      (1 / 2 : ℝ) * ((Θ ^ 2) * S).trace + lam * Θ.offDiagPart.entryL1Norm := by
  rw [concordObj_def, concordRisk_eq_neg_log_det_add S hΘ]

/-- The true precision matrix satisfies the population CONCORD estimating equation if and only if
its diagonal part equals the identity matrix. -/
theorem concordPopResidual_eq_zero_iff_diagPart_eq_one
    {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar.PosDef) (hInv1 : ΘStar * SigmaStar = 1) (hInv2 : SigmaStar * ΘStar = 1) :
    concordPopResidual SigmaStar ΘStar = 0 ↔ ΘStar.diagPart = 1 := by
  have hDom : ΘStar ∈ accordDom p := PosDef.mem_accordDom hΘ
  have hRes : concordPopResidual SigmaStar ΘStar = ΘStar.diagPart⁻¹ - 1 := by
    rw [concordPopResidual_def, hInv1, hInv2]
    ext i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  rw [hRes, sub_eq_zero]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by rw [h]; simp⟩
  have hij := congr_fun (congr_fun h i) j; rw [inv_diagPart_apply hDom] at hij
  by_cases heq : i = j
  · subst heq; simp only [↓reduceIte, Matrix.one_apply_eq] at hij
    simp [inv_eq_one.mp hij]
  · simp [heq, Matrix.one_apply_ne heq]

/-- Specialization of the CONCORD population inconsistency characterization to `Σ* = (Θ*)⁻¹`. -/
theorem concordPopResidual_inv_eq_zero_iff_diagPart_eq_one
    {ΘStar : Matrix (Fin p) (Fin p) ℝ} (hΘ : ΘStar.PosDef) :
    concordPopResidual ΘStar⁻¹ ΘStar = 0 ↔ ΘStar.diagPart = 1 := by
  have hUnit : IsUnit ΘStar.det := isUnit_iff_ne_zero.mpr hΘ.det_pos.ne'
  exact concordPopResidual_eq_zero_iff_diagPart_eq_one hΘ
    (Matrix.mul_nonsing_inv ΘStar hUnit) (Matrix.nonsing_inv_mul ΘStar hUnit)

/-- Concrete `2 × 2` symmetric positive definite precision matrix with non-unit diagonal. -/
def concordInconsistencyWitness : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]

theorem concordInconsistencyWitness_def :
    concordInconsistencyWitness = Matrix.of ![![2, 1], ![1, 2]] := by rfl

theorem concordInconsistencyWitness_posDef : concordInconsistencyWitness.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [concordInconsistencyWitness_def]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      concordInconsistencyWitness_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

/-- Concrete `2 × 2` witness showing that CONCORD has nonzero population residual at `Θ*` while
the ACCORD population gradient vanishes at `T(Θ*)`. -/
theorem concordInconsistencyWitness_properties :
    concordInconsistencyWitness.PosDef ∧
      concordInconsistencyWitness.diagPart ≠ 1 ∧
      concordPopResidual concordInconsistencyWitness⁻¹ concordInconsistencyWitness ≠ 0 ∧
      accordEmpGrad concordInconsistencyWitness⁻¹
        (trueAccordParam concordInconsistencyWitness) = 0 := by
  have hPD := concordInconsistencyWitness_posDef
  have hDiag : concordInconsistencyWitness.diagPart ≠ 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [Matrix.diagPart_apply_eq, concordInconsistencyWitness_def] at h00
  have hUnit : IsUnit concordInconsistencyWitness.det := isUnit_iff_ne_zero.mpr hPD.det_pos.ne'
  exact ⟨hPD, hDiag, mt (concordPopResidual_inv_eq_zero_iff_diagPart_eq_one hPD).mp hDiag,
    accordEmpGrad_trueAccordParam (PosDef.mem_accordDom hPD) (Matrix.mul_nonsing_inv _ hUnit)⟩

end ConcordComparison

/-! ## Population Risk, Hessian, Reparameterization, and Consistency -/

section PopulationRiskAndHessian
variable {p : ℕ}

private theorem kronecker_inv_diagPart_mul_upsilon {Ω : Matrix (Fin p) (Fin p) ℝ}
    (hΩ : Ω ∈ accordDom p) :
    Matrix.kroneckerMap (· * ·) Ω.diagPart⁻¹ Ω.diagPart⁻¹ * upsilonMatrix p =
      Matrix.diagonal (fun ji : Fin p × Fin p ↦
        if ji.1 = ji.2 then ((Ω ji.1 ji.1)⁻¹) ^ 2 else 0) := by
  ext ji kl; rw [Matrix.mul_apply, Finset.sum_eq_single kl]
  · by_cases h1 : ji = kl
    · subst h1; by_cases h2 : ji.1 = ji.2
      · simp [Matrix.kroneckerMap_apply, inv_diagPart_apply hΩ, h2, sq]
      · simp [h2]
    · rw [Matrix.diagonal_apply_ne _ h1]
      rcases not_and_or.mp (mt Prod.ext_iff.mpr h1) with h11 | h12 <;>
        simp [Matrix.kroneckerMap_apply, inv_diagPart_apply hΩ, *]
  · intro m _ hm; simp [upsilonMatrix_apply, hm]
  · simp

/-- The population ACCORD Hessian `Γ*` is symmetric positive definite whenever `Σ*` is positive
definite and `Ω` lies in `accordDom p`. -/
theorem accordPopHessian_posDef {SigmaStar Ω : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΩ : Ω ∈ accordDom p) :
    (accordPopHessian SigmaStar Ω).PosDef := by
  rw [accordPopHessian_def, kronecker_inv_diagPart_mul_upsilon hΩ]
  refine (hSigma.kronecker Matrix.PosDef.one).add_posSemidef ?_
  rw [Matrix.posSemidef_diagonal_iff]; intro ji; split_ifs <;> positivity

/-- Every principal submatrix `Γ*_{SS}` of the population ACCORD Hessian is symmetric positive
definite. -/
theorem submatrixSS_accordPopHessian_posDef {SigmaStar Ω : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΩ : Ω ∈ accordDom p) (S : Finset (Fin p × Fin p)) :
    (submatrixSS (accordPopHessian SigmaStar Ω) S).PosDef := by
  rw [submatrixSS_def]; exact (accordPopHessian_posDef hSigma hΩ).submatrix Subtype.val_injective

/-- Every principal submatrix `Γ*_{SS}` of the population ACCORD Hessian is invertible. -/
theorem isUnit_submatrixSS_accordPopHessian {SigmaStar Ω : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΩ : Ω ∈ accordDom p) (S : Finset (Fin p × Fin p)) :
    IsUnit (submatrixSS (accordPopHessian SigmaStar Ω) S) :=
  (submatrixSS_accordPopHessian_posDef hSigma hΩ S).isUnit

/-- The Hessian inverse complexity parameter `κ_{Γ*}` is strictly positive for `p ≥ 1` and
positive definite `Σ*, Θ*`. -/
theorem kappaGamma_pos (hp : 1 ≤ p) {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef) :
    0 < kappaGamma SigmaStar ΘStar := by
  refine lt_of_le_of_ne (kappaGamma_nonneg SigmaStar ΘStar) fun hzero ↦ ?_
  let i₀ : Fin p := ⟨0, by omega⟩
  let u₀ : matrixSupport ΘStar :=
    ⟨(i₀, i₀), mem_matrixSupport_iff.mpr (accordDom_pos (PosDef.mem_accordDom hΘ) i₀).ne'⟩
  set A := submatrixSS (accordPopHessian SigmaStar (trueAccordParam ΘStar)) (matrixSupport ΘStar)
  have hAPD : A.PosDef := submatrixSS_accordPopHessian_posDef hSigma
    (trueAccordParam_mem_accordDom (PosDef.mem_accordDom hΘ)) (matrixSupport ΘStar)
  have hInvZero : A⁻¹ = 0 := Matrix.ext fun u v ↦ abs_nonpos_iff.mp <|
    (Matrix.abs_entry_le_entryMaxNorm A⁻¹ u v).trans <|
      (entryMaxNorm_le_linftyOpNorm A⁻¹).trans <| by rw [← kappaGamma_def]; linarith
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAPD.det_pos.ne')
  rw [hInvZero, Matrix.mul_zero] at hmul
  have h01 := congr_fun (congr_fun hmul u₀) u₀; simp at h01

private theorem trace_quad_eq_sum_dotProduct {S : Matrix (Fin p) (Fin p) ℝ}
    (hSymm : S.IsSymm) (Ω : Matrix (Fin p) (Fin p) ℝ) :
    (Ωᵀ * Ω * S).trace = ∑ i : Fin p, dotProduct (rowAt Ω i) (S *ᵥ rowAt Ω i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, rowAt_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [hSymm.apply k j]; ring

private theorem dotProduct_quad_convex_comb {S : Matrix (Fin p) (Fin p) ℝ}
    (hSymm : S.IsSymm) (u v : Fin p → ℝ) {a b : ℝ} (hab : a + b = 1) :
    dotProduct (a • u + b • v) (S *ᵥ (a • u + b • v)) =
      a * dotProduct u (S *ᵥ u) + b * dotProduct v (S *ᵥ v) -
        a * b * dotProduct (u - v) (S *ᵥ (u - v)) := by
  have hvu := symm_dotProduct_mulVec hSymm v u
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
    dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hvu]
  have hb : b = 1 - a := by linarith
  subst hb; ring

private theorem trace_quad_convex_comb {S : Matrix (Fin p) (Fin p) ℝ} (hSymm : S.IsSymm)
    (A B : Matrix (Fin p) (Fin p) ℝ) {a b : ℝ} (hab : a + b = 1) :
    ((a • A + b • B)ᵀ * (a • A + b • B) * S).trace =
      a * (Aᵀ * A * S).trace + b * (Bᵀ * B * S).trace -
        a * b * ∑ i : Fin p, dotProduct (rowAt (A - B) i) (S *ᵥ rowAt (A - B) i) := by
  rw [trace_quad_eq_sum_dotProduct hSymm, trace_quad_eq_sum_dotProduct hSymm,
    trace_quad_eq_sum_dotProduct hSymm]
  have hrow : ∀ i : Fin p,
      dotProduct (rowAt (a • A + b • B) i) (S *ᵥ rowAt (a • A + b • B) i) =
        a * dotProduct (rowAt A i) (S *ᵥ rowAt A i) +
          b * dotProduct (rowAt B i) (S *ᵥ rowAt B i) -
          a * b * dotProduct (rowAt (A - B) i) (S *ᵥ rowAt (A - B) i) := fun i ↦ by
    rw [rowAt_add, rowAt_smul, rowAt_smul, rowAt_sub]
    exact dotProduct_quad_convex_comb hSymm (rowAt A i) (rowAt B i) hab
  simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem trace_quad_nonneg {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (Δ : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ (Δᵀ * Δ * S).trace := by
  rw [trace_quad_eq_sum_dotProduct (isSymm_of_posSemidef hS)]
  exact Finset.sum_nonneg fun i _ ↦ psd_quad_nonneg hS (rowAt Δ i)

private theorem posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) {v : Fin p → ℝ} (hv : dotProduct v (S *ᵥ v) = 0) : S *ᵥ v = 0 := by
  have hSymm := isSymm_of_posSemidef hS
  by_contra hne
  set u := S *ᵥ v; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  set d := dotProduct u u; set c := dotProduct u (S *ᵥ u)
  have hd_pos : 0 < d := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (u i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hc_nonneg : 0 ≤ c := psd_quad_nonneg hS u
  let t : ℝ := d / (c + 1)
  have ht_pos : 0 < t := div_pos hd_pos (by linarith)
  have hquad : 0 ≤ dotProduct (v - t • u) (S *ᵥ (v - t • u)) := psd_quad_nonneg hS (v - t • u)
  have hvu_d : dotProduct v (S *ᵥ u) = d := symm_dotProduct_mulVec hSymm v u
  have huv_d : dotProduct u (S *ᵥ v) = d := rfl
  have htc : dotProduct u (S *ᵥ u) = c := rfl
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul] at hquad
  rw [hv, hvu_d, huv_d, htc] at hquad
  have h1 : t * c < d := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  nlinarith

private theorem neg_sum_log_convex_le {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A ∈ accordDom p) (hB : B ∈ accordDom p) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    -(∑ i : Fin p, Real.log ((a • A + b • B) i i)) ≤
      a * (-(∑ i : Fin p, Real.log (A i i))) + b * (-(∑ i : Fin p, Real.log (B i i))) := by
  have hterm : ∀ i : Fin p, -Real.log ((a • A + b • B) i i) ≤
      a * (-Real.log (A i i)) + b * (-Real.log (B i i)) := fun i ↦ by
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 (accordDom_pos hA i) (accordDom_pos hB i)
      ha hb hab
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hc ⊢; linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum; linarith

/-- Convexity of the ACCORD risk on `accordDom p` for any positive semidefinite matrix `S`. -/
theorem convexOn_accordRisk {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    ConvexOn ℝ (accordDom p) (accordRisk S) := by
  refine ⟨convex_accordDom p, fun A hA B hB a b ha hb hab ↦ ?_⟩
  simp only [accordRisk_def, smul_eq_mul,
    trace_quad_convex_comb (isSymm_of_posSemidef hS) A B hab]
  have hnn : 0 ≤ ∑ i : Fin p, dotProduct (rowAt (A - B) i) (S *ᵥ rowAt (A - B) i) :=
    Finset.sum_nonneg fun i _ ↦ psd_quad_nonneg hS (rowAt (A - B) i)
  linarith [neg_sum_log_convex_le hA hB ha hb hab, mul_nonneg (mul_nonneg ha hb) hnn]

/-- Strict convexity of the population ACCORD risk on `accordDom p` when `Σ*` is positive
definite. -/
theorem strictConvexOn_accordRisk {SigmaStar : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) : StrictConvexOn ℝ (accordDom p) (accordRisk SigmaStar) := by
  refine ⟨convex_accordDom p, fun A hA B hB hAB a b ha hb hab ↦ ?_⟩
  simp only [accordRisk_def, smul_eq_mul,
    trace_quad_convex_comb (isSymm_of_posDef hSigma) A B hab]
  have hex : ∃ i₀ : Fin p, rowAt (A - B) i₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hAB (Matrix.ext fun i j ↦ sub_eq_zero.mp (congr_fun (h i) j))
  rcases hex with ⟨i₀, hi₀⟩
  have hpos : 0 < ∑ i : Fin p, dotProduct (rowAt (A - B) i) (SigmaStar *ᵥ rowAt (A - B) i) :=
    Finset.sum_pos' (fun i _ ↦ psd_quad_nonneg hSigma.posSemidef (rowAt (A - B) i))
      ⟨i₀, Finset.mem_univ i₀, pd_quad_pos hSigma hi₀⟩
  linarith [neg_sum_log_convex_le hA hB ha.le hb.le hab, mul_pos (mul_pos ha hb) hpos]

private theorem accordRisk_bregman_lower_bound {S Ω₀ Ω : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hΩ₀ : Ω₀ ∈ accordDom p) (hΩ : Ω ∈ accordDom p) :
    Matrix.frobInner (accordEmpGrad S Ω₀) (Ω - Ω₀) +
        (1 / 2 : ℝ) * ((Ω - Ω₀)ᵀ * (Ω - Ω₀) * S).trace ≤
      accordRisk S Ω - accordRisk S Ω₀ := by
  have hSymm := isSymm_of_posSemidef hS; set Δ := Ω - Ω₀
  have hΩ_eq : Ω = Ω₀ + Δ := (add_sub_cancel Ω₀ Ω).symm
  have hlog : Matrix.frobInner (-Ω₀.diagPart⁻¹) Δ ≤
      -(∑ i : Fin p, Real.log (Ω i i)) - (-(∑ i : Fin p, Real.log (Ω₀ i i))) := by
    rw [Matrix.frobInner_eq_sum,
      show (∑ i : Fin p, ∑ j : Fin p, (-Ω₀.diagPart⁻¹) i j * Δ i j) =
        ∑ i : Fin p, -(Ω₀ i i)⁻¹ * Δ i i from Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i]
      · simp [inv_diagPart_apply hΩ₀]
      · intro j _ hj; simp [inv_diagPart_apply hΩ₀, hj.symm]
      · simp, sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := accordDom_pos hΩ i; have hi0 := accordDom_pos hΩ₀ i
    have hle := Real.log_le_sub_one_of_pos (div_pos hi hi0)
    rw [Real.log_div hi.ne' hi0.ne'] at hle
    linarith [show Ω i i / Ω₀ i i - 1 = (Ω₀ i i)⁻¹ * Δ i i by
      simp only [Δ, Matrix.sub_apply]; field_simp [hi0.ne']]
  have hquad : (1 / 2 : ℝ) * (Ωᵀ * Ω * S).trace - (1 / 2 : ℝ) * (Ω₀ᵀ * Ω₀ * S).trace =
      Matrix.frobInner (Ω₀ * S) Δ + (1 / 2 : ℝ) * (Δᵀ * Δ * S).trace := by
    rw [trace_quad_eq_sum_dotProduct hSymm Ω, trace_quad_eq_sum_dotProduct hSymm Ω₀,
      trace_quad_eq_sum_dotProduct hSymm Δ, Matrix.frobInner_eq_sum]
    have hrow : ∀ i : Fin p,
        dotProduct (rowAt Ω i) (S *ᵥ rowAt Ω i) - dotProduct (rowAt Ω₀ i) (S *ᵥ rowAt Ω₀ i) =
          2 * (∑ j : Fin p, (Ω₀ * S) i j * Δ i j) +
            dotProduct (rowAt Δ i) (S *ᵥ rowAt Δ i) := fun i ↦ by
      have hi : rowAt Ω i = rowAt Ω₀ i + rowAt Δ i := by rw [hΩ_eq, rowAt_add]
      have hmul_row : dotProduct (rowAt Ω₀ i) (S *ᵥ rowAt Δ i) =
          ∑ j : Fin p, (Ω₀ * S) i j * Δ i j := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, rowAt_apply,
          Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hi, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        symm_dotProduct_mulVec hSymm (rowAt Δ i) (rowAt Ω₀ i), hmul_row]; ring
    rw [show (1 / 2 : ℝ) * (∑ i, dotProduct (rowAt Ω i) (S *ᵥ rowAt Ω i)) -
          (1 / 2 : ℝ) * ∑ i, dotProduct (rowAt Ω₀ i) (S *ᵥ rowAt Ω₀ i) =
        (1 / 2 : ℝ) * ∑ i, (dotProduct (rowAt Ω i) (S *ᵥ rowAt Ω i) -
          dotProduct (rowAt Ω₀ i) (S *ᵥ rowAt Ω₀ i)) by rw [Finset.sum_sub_distrib]; ring]
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [accordEmpGrad_def, Matrix.frobInner_add_left, accordRisk_def, accordRisk_def]; linarith

/-- The population ACCORD risk `accordRisk (Θ*)⁻¹` on `accordDom p` is uniquely minimized by
`Ω* = T(Θ*)`. -/
theorem accordRisk_unique_min_trueAccordParam {ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar.PosDef) :
    trueAccordParam ΘStar ∈ accordDom p ∧
      (∀ Ω ∈ accordDom p, accordRisk ΘStar⁻¹ (trueAccordParam ΘStar) ≤ accordRisk ΘStar⁻¹ Ω) ∧
      (∀ Ω ∈ accordDom p,
        accordRisk ΘStar⁻¹ Ω = accordRisk ΘStar⁻¹ (trueAccordParam ΘStar) ↔
          Ω = trueAccordParam ΘStar) := by
  have hDom : trueAccordParam ΘStar ∈ accordDom p :=
    trueAccordParam_mem_accordDom (PosDef.mem_accordDom hΘ)
  have hSigmaPD : ΘStar⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hΘ
  have hGrad : accordEmpGrad ΘStar⁻¹ (trueAccordParam ΘStar) = 0 :=
    accordEmpGrad_trueAccordParam (PosDef.mem_accordDom hΘ)
      (Matrix.mul_nonsing_inv ΘStar (isUnit_iff_ne_zero.mpr hΘ.det_pos.ne'))
  have hMin : ∀ Ω ∈ accordDom p,
      accordRisk ΘStar⁻¹ (trueAccordParam ΘStar) ≤ accordRisk ΘStar⁻¹ Ω := fun Ω hΩ ↦ by
    have hb := accordRisk_bregman_lower_bound hSigmaPD.posSemidef hDom hΩ
    rw [hGrad, Matrix.frobInner_zero_left, zero_add] at hb
    linarith [trace_quad_nonneg hSigmaPD.posSemidef (Ω - trueAccordParam ΘStar)]
  refine ⟨hDom, hMin, fun Ω hΩ ↦ ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩; by_contra hne
  have hhalf : (0 : ℝ) < 1 / 2 := by positivity
  have hmid := (strictConvexOn_accordRisk hSigmaPD).2 hΩ hDom hne hhalf hhalf (by norm_num)
  simp only [smul_eq_mul] at hmid
  linarith [hMin _ (convex_accordDom p hΩ hDom hhalf.le hhalf.le (by norm_num))]

/-- In the low-dimensional regime where the sample covariance `S` is positive definite,
`accordTransform S⁻¹` uniquely minimizes the empirical ACCORD risk `accordRisk S` on
`accordDom p`. -/
theorem accordRisk_empirical_unique_min {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    accordTransform S⁻¹ ∈ accordDom p ∧
      (∀ Ω ∈ accordDom p, accordRisk S (accordTransform S⁻¹) ≤ accordRisk S Ω) ∧
      (∀ Ω ∈ accordDom p,
        accordRisk S Ω = accordRisk S (accordTransform S⁻¹) ↔ Ω = accordTransform S⁻¹) := by
  have h := accordRisk_unique_min_trueAccordParam (Matrix.posDef_inv_iff.mpr hS)
  rwa [Matrix.nonsing_inv_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
    trueAccordParam_def] at h

/-- Continuity of the ACCORD reparameterization `T` on `accordDom p`. -/
theorem continuousOn_accordTransform : ContinuousOn (accordTransform (p := p)) (accordDom p) := by
  refine continuousOn_matrix_of_entries fun i j ↦ ContinuousOn.congr ?_
    (fun Θ _ ↦ accordTransform_apply Θ i j)
  exact (ContinuousOn.inv₀ (Real.continuous_sqrt.comp (continuous_matrix_entry i i)).continuousOn
    fun Θ hΘ ↦ (Real.sqrt_pos.mpr (accordDom_pos hΘ i)).ne').mul
    (continuous_matrix_entry i j).continuousOn

/-- Continuity of the inverse ACCORD reparameterization `T⁻¹` on `Matrix (Fin p) (Fin p) ℝ`. -/
theorem continuous_accordInvTransform : Continuous (accordInvTransform (p := p)) := by
  refine continuous_matrix fun i j ↦ ?_
  rw [show (fun Ω : Matrix (Fin p) (Fin p) ℝ ↦ accordInvTransform Ω i j) = fun Ω ↦ Ω i i * Ω i j
    from funext fun Ω ↦ accordInvTransform_apply Ω i j]
  exact (continuous_matrix_entry i i).mul (continuous_matrix_entry i j)

/-- Continuity of `accordInvTransform` on `accordDom p`. -/
theorem continuousOn_accordInvTransform :
    ContinuousOn (accordInvTransform (p := p)) (accordDom p) :=
  continuous_accordInvTransform.continuousOn

/-- The reparameterization `T` is a bijection from `accordDom p` onto itself. -/
theorem bijOn_accordTransform :
    Set.BijOn (accordTransform (p := p)) (accordDom p) (accordDom p) := by
  refine ⟨fun _ hΘ ↦ accordTransform_mem_accordDom hΘ, fun A hA B hB hAB ↦ ?_,
    fun Ω hΩ ↦ ⟨accordInvTransform Ω, accordInvTransform_mem_accordDom hΩ,
      accordTransform_accordInvTransform hΩ⟩⟩
  rw [← accordInvTransform_accordTransform hA, hAB, accordInvTransform_accordTransform hB]

/-- Continuity of the symmetrized ACCORD partial correlation estimator on `accordDom p`. -/
theorem continuousOn_accordPartialCorrEst :
    ContinuousOn (accordPartialCorrEst (p := p)) (accordDom p) := by
  refine continuousOn_matrix_of_entries fun i j ↦ ContinuousOn.congr ?_
    (fun Ω _ ↦ accordPartialCorrEst_apply Ω i j)
  exact continuousOn_const.mul <|
    ((continuous_matrix_entry i j).continuousOn.div (continuous_matrix_entry j j).continuousOn
      fun Ω hΩ ↦ (accordDom_pos hΩ j).ne').add
    ((continuous_matrix_entry j i).continuousOn.div (continuous_matrix_entry i i).continuousOn
      fun Ω hΩ ↦ (accordDom_pos hΩ i).ne')

private theorem isOpen_accordDom (p : ℕ) : IsOpen (accordDom p) := by
  rw [show accordDom p = ⋂ i : Fin p, {Ω : Matrix (Fin p) (Fin p) ℝ | 0 < Ω i i}
    from Set.ext fun Ω ↦ by simp [mem_accordDom_iff]]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_matrix_entry i i)

/-- Continuous-mapping consistency of the low-dimensional ACCORD estimator `T(S⁻¹) → Ω*` as
`S → (Θ*)⁻¹`. -/
theorem tendsto_accordTransform_inv {ΘStar : Matrix (Fin p) (Fin p) ℝ} (hΘ : ΘStar.PosDef) :
    Filter.Tendsto (fun S : Matrix (Fin p) (Fin p) ℝ ↦ accordTransform S⁻¹)
      (nhds ΘStar⁻¹) (nhds (trueAccordParam ΘStar)) := by
  have hInvPD : ΘStar⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hΘ
  have hInvInv : (ΘStar⁻¹)⁻¹ = ΘStar :=
    Matrix.nonsing_inv_nonsing_inv ΘStar (isUnit_iff_ne_zero.mpr hΘ.det_pos.ne')
  have hContInv : ContinuousAt (fun S : Matrix (Fin p) (Fin p) ℝ ↦ S⁻¹) ΘStar⁻¹ :=
    ContinuousAt.matrix_inv continuousAt_id hInvPD.det_pos.ne'
  have hContT : ContinuousAt (accordTransform (p := p)) (ΘStar⁻¹)⁻¹ := by
    rw [hInvInv]; exact continuousOn_accordTransform.continuousAt
      ((isOpen_accordDom p).mem_nhds (PosDef.mem_accordDom hΘ))
  simpa [Function.comp_def, trueAccordParam_def, hInvInv] using (hContT.comp hContInv).tendsto

/-- Continuous-mapping consistency of the reconstructed precision estimator `T⁻¹(T(S⁻¹)) → Θ*`
as `S → (Θ*)⁻¹`. -/
theorem tendsto_accordInvTransform_accordTransform_inv {ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar.PosDef) :
    Filter.Tendsto (fun S ↦ accordInvTransform (accordTransform S⁻¹))
      (nhds ΘStar⁻¹) (nhds ΘStar) := by
  simpa [Function.comp_def, trueAccordParam_def,
    accordInvTransform_accordTransform (PosDef.mem_accordDom hΘ)] using
    (continuous_accordInvTransform.tendsto (trueAccordParam ΘStar)).comp
      (tendsto_accordTransform_inv hΘ)

/-- Continuous-mapping consistency of the symmetrized ACCORD partial correlation estimator
`accordPartialCorrEst (accordTransform S⁻¹) → partialCorrMatrix Θ*` as `S → (Θ*)⁻¹`. -/
theorem tendsto_accordPartialCorrEst_accordTransform_inv {ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar.PosDef) :
    Filter.Tendsto (fun S ↦ accordPartialCorrEst (accordTransform S⁻¹))
      (nhds ΘStar⁻¹) (nhds (partialCorrMatrix ΘStar)) := by
  have hContP : ContinuousAt (accordPartialCorrEst (p := p)) (trueAccordParam ΘStar) :=
    continuousOn_accordPartialCorrEst.continuousAt
      ((isOpen_accordDom p).mem_nhds (trueAccordParam_mem_accordDom (PosDef.mem_accordDom hΘ)))
  simpa [Function.comp_def,
    accordPartialCorrEst_trueAccordParam (PosDef.mem_accordDom hΘ) (isSymm_of_posDef hΘ)] using
    hContP.tendsto.comp (tendsto_accordTransform_inv hΘ)

end PopulationRiskAndHessian

/-! ## Penalized ACCORD KKT Optimality, Coercivity, and Existence -/

section KKTAndExistence
variable {p : ℕ}

private theorem neg_log_add_sub_le {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ a / 2) :
    -Real.log (a + t) + Real.log a ≤ -(a⁻¹ * t) + 2 * a⁻¹ ^ 2 * t ^ 2 := by
  have hpos : 0 < a + t := by linarith [(abs_le.mp ht).1]
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hpos)
  rw [Real.log_div ha.ne' hpos.ne'] at hlog
  have hquad : t ^ 2 / (a * (a + t)) ≤ 2 * a⁻¹ ^ 2 * t ^ 2 :=
    (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
      (by nlinarith [(abs_le.mp ht).1] : a ^ 2 / 2 ≤ a * (a + t))).trans_eq
      (by field_simp [ha.ne'])
  linarith [show a / (a + t) - 1 = -(a⁻¹ * t) + t ^ 2 / (a * (a + t)) by
    field_simp [ha.ne', hpos.ne']; ring]

private theorem linear_quad_nonneg_eq_zero {g C r : ℝ} (hr : 0 < r)
    (h : ∀ t : ℝ, |t| ≤ r → 0 ≤ t * g + C * t ^ 2) : g = 0 := by
  by_contra hne
  let δ := min r (|g| / (2 * (|C| + 1)))
  have hδ_pos : 0 < δ := lt_min hr (div_pos (abs_pos.mpr hne) (by positivity))
  have hδ_le_r : δ ≤ r := min_le_left _ _
  have h2 : δ * (2 * (|C| + 1)) ≤ |g| := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hδ_le_g : δ * |C| ≤ |g| / 2 := by nlinarith [abs_nonneg C]
  rcases lt_or_gt_of_ne hne with hg_lt | hg_gt
  · nlinarith [h δ (by rw [abs_of_pos hδ_pos]; exact hδ_le_r),
      mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg δ), abs_of_neg hg_lt]
  · have hC : C * (-δ) ^ 2 ≤ |C| * δ ^ 2 := by
      rw [neg_sq]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg δ)
    nlinarith [h (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]; exact hδ_le_r), abs_of_pos hg_gt]

private theorem linear_abs_quad_nonneg_bounds {g lam C r : ℝ} (hr : 0 < r)
    (h : ∀ t : ℝ, |t| ≤ r → 0 ≤ t * g + lam * |t| + C * t ^ 2) : |g| ≤ lam := by
  rw [abs_le]; constructor
  · by_contra hlt; push Not at hlt
    let δ := min r (-(g + lam) / (2 * (|C| + 1)))
    have hδ_pos : 0 < δ := lt_min hr (div_pos (by linarith) (by positivity))
    have ht := h δ (by rw [abs_of_pos hδ_pos]; exact min_le_left _ _)
    rw [abs_of_pos hδ_pos] at ht
    have h1 : δ * (2 * (|C| + 1)) ≤ -(g + lam) :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [abs_nonneg C, mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg δ)]
  · by_contra hgt; push Not at hgt
    let δ := min r ((g - lam) / (2 * (|C| + 1)))
    have hδ_pos : 0 < δ := lt_min hr (div_pos (by linarith) (by positivity))
    have ht := h (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]; exact min_le_left _ _)
    rw [abs_neg, abs_of_pos hδ_pos] at ht
    have h1 : δ * (2 * (|C| + 1)) ≤ g - lam :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hC : C * (-δ) ^ 2 ≤ |C| * δ ^ 2 := by
      rw [neg_sq]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg δ)
    nlinarith [abs_nonneg C]

/-- Equivalence between support-constrained ACCORD optimality and the support-constrained KKT
system when `S` is positive semidefinite, `λ ≥ 0`, and `supp` contains all diagonal indices. -/
theorem isSupportConstrainedAccordEstimator_iff_exists_kkt
    {S : Matrix (Fin p) (Fin p) ℝ} {supp : Finset (Fin p × Fin p)} {lam : ℝ}
    {ΩTilde : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hlam : 0 ≤ lam) (_hdiag : ∀ i : Fin p, (i, i) ∈ supp) :
    IsSupportConstrainedAccordEstimator S supp lam ΩTilde ↔
      ∃ Z, IsSupportConstrainedAccordKKT S supp lam ΩTilde Z := by
  have hSymm := isSymm_of_posSemidef hS; constructor
  · intro hEst
    rcases isSupportConstrainedAccordEstimator_iff.mp hEst with ⟨hDom, hZero, hMin⟩
    let G := accordEmpGrad S ΩTilde
    have hCoord : ∀ i j : Fin p, (i, j) ∈ supp →
        (ΩTilde i j ≠ 0 → G i j + lam * Real.sign (ΩTilde i j) = 0) ∧
          (ΩTilde i j = 0 → |G i j| ≤ lam) := fun i j hij ↦ by
      let E : Matrix (Fin p) (Fin p) ℝ := Matrix.single i j 1
      let C : ℝ := (1 / 2 : ℝ) * S j j + 2 * (ΩTilde i i)⁻¹ ^ 2
      have hii_pos : 0 < ΩTilde i i := accordDom_pos hDom i
      have hPerturb : ∀ t : ℝ, |t| ≤ ΩTilde i i / 2 →
          0 ≤ t * G i j + lam * (|ΩTilde i j + t| - |ΩTilde i j|) + C * t ^ 2 := fun t ht ↦ by
        have hDom_t : ΩTilde + t • E ∈ accordDom p := mem_accordDom_iff.mpr fun k ↦ by
          simp only [Matrix.add_apply, Matrix.smul_apply, E, Matrix.single_apply, smul_eq_mul]
          by_cases hk : i = k ∧ j = k
          · rcases hk with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte, mul_one]; linarith [(abs_le.mp ht).1, hii_pos]
          · rw [ite_eq_right_iff.mpr (by tauto), mul_zero, add_zero]; exact accordDom_pos hDom k
        have hSupp_t : ∀ ab, ab ∉ supp → (ΩTilde + t • E) ab.1 ab.2 = 0 := fun ab hab ↦ by
          have hne : ¬ (i = ab.1 ∧ j = ab.2) := by rintro ⟨rfl, rfl⟩; exact hab hij
          simp [E, hne, hZero ab hab]
        have hOpt := sub_nonneg.mpr (hMin _ hDom_t hSupp_t)
        have hL1 : (ΩTilde + t • E).entryL1Norm - ΩTilde.entryL1Norm =
            |ΩTilde i j + t| - |ΩTilde i j| := by
          rw [Matrix.entryL1Norm_def, Matrix.entryL1Norm_def, ← Finset.sum_sub_distrib,
            Finset.sum_eq_single i]
          · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
            · simp [E]
            · intro l _ hl; simp [E, hl.symm]
            · simp
          · intro k _ hk; rw [← Finset.sum_sub_distrib]
            exact Finset.sum_eq_zero fun l _ ↦ by simp [E, hk.symm]
          · simp
        have hQuad : (1 / 2 : ℝ) * ((ΩTilde + t • E)ᵀ * (ΩTilde + t • E) * S).trace -
            (1 / 2 : ℝ) * (ΩTildeᵀ * ΩTilde * S).trace =
            t * (ΩTilde * S) i j + (1 / 2 : ℝ) * S j j * t ^ 2 := by
          rw [trace_quad_eq_sum_dotProduct hSymm (ΩTilde + t • E),
            trace_quad_eq_sum_dotProduct hSymm ΩTilde]
          have hrow : ∀ k : Fin p,
              dotProduct (rowAt (ΩTilde + t • E) k) (S *ᵥ rowAt (ΩTilde + t • E) k) -
                dotProduct (rowAt ΩTilde k) (S *ᵥ rowAt ΩTilde k) =
                if k = i then 2 * t * (ΩTilde * S) i j + S j j * t ^ 2 else 0 := fun k ↦ by
            rw [rowAt_add, rowAt_smul]
            by_cases hki : k = i
            · subst hki
              have he_mul : S *ᵥ rowAt E k = fun l ↦ S l j :=
                funext fun l ↦ by simp [Matrix.mulVec, dotProduct, E, Matrix.single_apply]
              have he_dot : dotProduct (rowAt E k) (S *ᵥ rowAt E k) = S j j := by
                rw [he_mul]; simp [dotProduct, E, Matrix.single_apply]
              have hcross1 : dotProduct (rowAt ΩTilde k) (S *ᵥ rowAt E k) = (ΩTilde * S) k j := by
                rw [he_mul]; simp [dotProduct, Matrix.mul_apply]
              have hcross2 : dotProduct (rowAt E k) (S *ᵥ rowAt ΩTilde k) = (ΩTilde * S) k j := by
                rw [symm_dotProduct_mulVec hSymm, hcross1]
              simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
                dotProduct_smul, smul_dotProduct, smul_eq_mul, he_dot, hcross1, hcross2,
                ↓reduceIte]; ring
            · simp [show rowAt E k = 0 from funext fun l ↦ by simp [E, Ne.symm hki], hki]
          rw [show (1 / 2 : ℝ) * (∑ k,
                dotProduct (rowAt (ΩTilde + t • E) k) (S *ᵥ rowAt (ΩTilde + t • E) k)) -
              (1 / 2 : ℝ) * ∑ k, dotProduct (rowAt ΩTilde k) (S *ᵥ rowAt ΩTilde k) =
              (1 / 2 : ℝ) * ∑ k,
                (dotProduct (rowAt (ΩTilde + t • E) k) (S *ᵥ rowAt (ΩTilde + t • E) k) -
                  dotProduct (rowAt ΩTilde k) (S *ᵥ rowAt ΩTilde k)) by
              rw [Finset.sum_sub_distrib]; ring]
          simp_rw [hrow]; rw [Finset.sum_ite_eq' Finset.univ i]
          simp only [Finset.mem_univ, ↓reduceIte]; ring
        have hLog : -(∑ k : Fin p, Real.log ((ΩTilde + t • E) k k)) -
            (-(∑ k : Fin p, Real.log (ΩTilde k k))) ≤
            t * ((-ΩTilde.diagPart⁻¹) i j) + 2 * (ΩTilde i i)⁻¹ ^ 2 * t ^ 2 := by
          rw [sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
          by_cases hij_eq : i = j
          · subst hij_eq; rw [Finset.sum_eq_single i]
            · rw [show (ΩTilde + t • E) i i = ΩTilde i i + t by simp [E],
                Matrix.neg_apply, inv_diagPart_apply hDom,
                ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
              linarith [neg_log_add_sub_le hii_pos ht]
            · intro k _ hk; simp [E, hk.symm]
            · simp
          · rw [Finset.sum_eq_zero fun k _ ↦ by
                have hne : ¬ (i = k ∧ j = k) := by rintro ⟨rfl, rfl⟩; exact hij_eq rfl
                simp [E, hne], Matrix.neg_apply, inv_diagPart_apply hDom,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hij_eq), neg_zero, mul_zero, zero_add]
            positivity
        rw [accordObj_def, accordObj_def, accordRisk_def, accordRisk_def] at hOpt
        have hGt : t * G i j = t * ((-ΩTilde.diagPart⁻¹) i j) + t * (ΩTilde * S) i j := by
          simp only [G, accordEmpGrad_def, Matrix.add_apply]; ring
        have hCt : C * t ^ 2 = (1 / 2 : ℝ) * S j j * t ^ 2 + 2 * (ΩTilde i i)⁻¹ ^ 2 * t ^ 2 := by
          dsimp [C]; ring
        linarith [show lam * (ΩTilde + t • E).entryL1Norm - lam * ΩTilde.entryL1Norm =
          lam * (|ΩTilde i j + t| - |ΩTilde i j|) by rw [← mul_sub, hL1]]
      refine ⟨fun hne ↦ ?_, fun hzero ↦
        linear_abs_quad_nonneg_bounds (C := C) (half_pos hii_pos) fun t ht ↦ by
          simpa [hzero] using hPerturb t ht⟩
      refine linear_quad_nonneg_eq_zero (C := C)
        (lt_min (half_pos hii_pos) (half_pos (abs_pos.mpr hne))) fun t ht ↦ ?_
      have hp := hPerturb t (ht.trans (min_le_left _ _))
      have ht2 : |t| ≤ |ΩTilde i j| / 2 := ht.trans (min_le_right _ _)
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hsum_neg : ΩTilde i j + t < 0 := by linarith [(abs_le.mp ht2).2, abs_of_neg hneg]
        rw [show |ΩTilde i j + t| - |ΩTilde i j| = -t by
          rw [abs_of_neg hsum_neg, abs_of_neg hneg]; ring] at hp
        rw [Real.sign_of_neg hneg]; linarith
      · have hsum_pos : 0 < ΩTilde i j + t := by linarith [(abs_le.mp ht2).1, abs_of_pos hpos]
        rw [show |ΩTilde i j + t| - |ΩTilde i j| = t by
          rw [abs_of_pos hsum_pos, abs_of_pos hpos]; ring] at hp
        rw [Real.sign_of_pos hpos]; linarith
    classical
    let Z : Matrix (Fin p) (Fin p) ℝ := fun i j ↦
      if (i, j) ∈ supp then
        if lam = 0 then (if ΩTilde i j ≠ 0 then Real.sign (ΩTilde i j) else 0) else -G i j / lam
      else 0
    refine ⟨Z, isSupportConstrainedAccordKKT_iff.mpr ⟨hDom, hZero, ?_, ?_⟩⟩
    · rw [memEntryL1Subdiff_iff]; intro i j
      by_cases hij : (i, j) ∈ supp
      · rcases eq_or_lt_of_le hlam with rfl | hlam_pos
        · exact ⟨fun hne ↦ by simp [Z, hij, hne], fun h0 ↦ by simp [Z, hij, h0]⟩
        · refine ⟨fun hne ↦ ?_, fun h0 ↦ ?_⟩
          · have heq := (hCoord i j hij).1 hne
            simp only [Z, hij, hlam_pos.ne', ↓reduceIte]; field_simp [hlam_pos.ne']; linarith
          · have hle := abs_le.mp ((hCoord i j hij).2 h0)
            simp only [Z, hij, hlam_pos.ne', ↓reduceIte, Set.mem_Icc]
            constructor <;> [rw [le_div_iff₀ hlam_pos]; rw [div_le_iff₀ hlam_pos]] <;> linarith
      · simp [Z, hij, hZero (i, j) hij]
    · ext i j; rw [restrictSupport_apply, Matrix.zero_apply]
      by_cases hij : (i, j) ∈ supp
      · simp only [hij, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rw [show (-ΩTilde.diagPart⁻¹) i j + (ΩTilde * S) i j = G i j by
          simp [G, accordEmpGrad_def]]
        rcases eq_or_lt_of_le hlam with rfl | hlam_pos
        · rw [zero_mul, add_zero]
          rcases eq_or_ne (ΩTilde i j) 0 with h0 | hne
          · exact abs_nonpos_iff.mp ((hCoord i j hij).2 h0)
          · simpa using (hCoord i j hij).1 hne
        · simp only [Z, hij, hlam_pos.ne', ↓reduceIte]; field_simp [hlam_pos.ne']; ring
      · simp [hij]
  · rintro ⟨Z, hKKT⟩
    rcases isSupportConstrainedAccordKKT_iff.mp hKKT with ⟨hDom, hZero, hSub, hEq⟩
    refine isSupportConstrainedAccordEstimator_iff.mpr ⟨hDom, hZero, fun Ω hΩ hΩ_zero ↦ ?_⟩
    have hfrob : Matrix.frobInner (accordEmpGrad S ΩTilde + lam • Z) (Ω - ΩTilde) = 0 := by
      rw [Matrix.frobInner_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : (i, j) ∈ supp
      · have h0 := congr_fun (congr_fun hEq i) j
        rw [restrictSupport_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hij h),
          Matrix.zero_apply] at h0
        rw [show (accordEmpGrad S ΩTilde + lam • Z) i j = 0 by rwa [accordEmpGrad_def], zero_mul]
      · simp [Matrix.sub_apply, hΩ_zero (i, j) hij, hZero (i, j) hij]
    rw [Matrix.frobInner_add_left, Matrix.frobInner_smul_left] at hfrob
    rw [accordObj_def, accordObj_def]
    linarith [accordRisk_bregman_lower_bound hS hDom hΩ, trace_quad_nonneg hS (Ω - ΩTilde),
      mul_le_mul_of_nonneg_left (hSub.subgrad_ineq Ω) hlam]

/-- Equivalence between global ACCORD optimality and the KKT system whenever `S` is positive
semidefinite and `λ ≥ 0`. -/
theorem isAccordEstimator_iff_exists_kkt
    {S : Matrix (Fin p) (Fin p) ℝ} {lam : ℝ} {ΩHat : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hlam : 0 ≤ lam) :
    IsAccordEstimator S lam ΩHat ↔ ∃ Z, IsAccordKKT S lam ΩHat Z := by
  have h1 : IsAccordEstimator S lam ΩHat ↔
      IsSupportConstrainedAccordEstimator S Finset.univ lam ΩHat := by
    simp [isAccordEstimator_iff, isSupportConstrainedAccordEstimator_iff]
  have h2 : ∀ Z, IsAccordKKT S lam ΩHat Z ↔
      IsSupportConstrainedAccordKKT S Finset.univ lam ΩHat Z := fun Z ↦ by
    simp [isAccordKKT_iff, isSupportConstrainedAccordKKT_iff,
      show ∀ M : Matrix (Fin p) (Fin p) ℝ, restrictSupport Finset.univ M = M from
        fun M ↦ by ext i j; simp]
  rw [h1, isSupportConstrainedAccordEstimator_iff_exists_kkt hS hlam (fun _ ↦ Finset.mem_univ _)]
  exact exists_congr fun Z ↦ (h2 Z).symm

private theorem neg_log_add_linear_lower_bound {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    1 + Real.log c ≤ -Real.log u + c * u := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hc hu)
  rw [Real.log_mul hc.ne' hu.ne'] at h; linarith

private theorem continuousOn_accordObj {S : Matrix (Fin p) (Fin p) ℝ} (lam : ℝ) :
    ContinuousOn (accordObj S lam) (accordDom p) := by
  refine ContinuousOn.congr ?_ (s := accordDom p)
    (f := fun Ω ↦ -(∑ i : Fin p, Real.log (Ω i i)) +
      (1 / 2 : ℝ) * (Ωᵀ * Ω * S).trace + lam * (∑ i : Fin p, ∑ j : Fin p, |Ω i j|))
    (fun Ω _ ↦ by rw [accordObj_def, accordRisk_def, Matrix.entryL1Norm_def])
  refine (((continuousOn_finset_sum_real _ fun i _ ↦ ContinuousOn.log
    (continuous_matrix_entry i i).continuousOn
    fun Ω hΩ ↦ (accordDom_pos hΩ i).ne').neg).add ?_).add
    (continuous_const.mul (continuous_finset_sum_real _ fun i _ ↦
      continuous_finset_sum_real _ fun j _ ↦ (continuous_matrix_entry i j).abs)).continuousOn
  refine Continuous.continuousOn ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact continuous_const.mul (continuous_finset_sum_real _ fun i _ ↦
    continuous_finset_sum_real _ fun k _ ↦
      (continuous_finset_sum_real _ fun l _ ↦
        (continuous_matrix_entry l i).mul (continuous_matrix_entry l k)).mul continuous_const)

/-- Every sublevel set `{Ω ∈ accordDom p | accordObj S lam Ω ≤ C}` of the penalized ACCORD
objective is compact when `S` is positive semidefinite and `λ > 0`. -/
theorem isCompact_accordSublevel {S : Matrix (Fin p) (Fin p) ℝ} {lam : ℝ}
    (hS : S.PosSemidef) (hlam : 0 < lam) (C : ℝ) :
    IsCompact {Ω ∈ accordDom p | accordObj S lam Ω ≤ C} := by
  let m : ℝ := 1 + Real.log (lam / 2)
  let B : ℝ := max 0 ((C - (p : ℝ) * m) / (lam / 2))
  let δ : ℝ := Real.exp (-(C - (p : ℝ) * m + m))
  let K_box : Set (Matrix (Fin p) (Fin p) ℝ) :=
    {Ω | (∀ i : Fin p, δ ≤ Ω i i) ∧ (∀ i j : Fin p, |Ω i j| ≤ B)}
  have hBox_sub_dom : K_box ⊆ accordDom p :=
    fun Ω hΩ ↦ mem_accordDom_iff.mpr fun i ↦ lt_of_lt_of_le (Real.exp_pos _) (hΩ.1 i)
  have hSub_box : {Ω ∈ accordDom p | accordObj S lam Ω ≤ C} ⊆ K_box := by
    rintro Ω ⟨hDom, hObj⟩; rw [accordObj_def, accordRisk_def] at hObj
    have hdiag_le_l1 : (∑ i : Fin p, Ω i i) ≤ Ω.entryL1Norm := by
      rw [Matrix.entryL1Norm_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← abs_of_pos (accordDom_pos hDom i)]
      exact Finset.single_le_sum (f := fun j : Fin p ↦ |Ω i j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hsum_bound : (∑ i : Fin p, (-Real.log (Ω i i) + (lam / 2) * Ω i i)) +
        (lam / 2) * Ω.entryL1Norm ≤ C := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib]
      nlinarith [trace_quad_nonneg hS Ω]
    have hterm_ge : ∀ i : Fin p, m ≤ -Real.log (Ω i i) + (lam / 2) * Ω i i :=
      fun i ↦ neg_log_add_linear_lower_bound (half_pos hlam) (accordDom_pos hDom i)
    refine ⟨fun k ↦ ?_, fun i j ↦ ?_⟩
    · have hk_pos := accordDom_pos hDom k
      have hsingle : (-Real.log (Ω k k) + (lam / 2) * Ω k k) - m ≤
          ∑ i : Fin p, ((-Real.log (Ω i i) + (lam / 2) * Ω i i) - m) :=
        Finset.single_le_sum (fun i _ ↦ sub_nonneg.mpr (hterm_ge i)) (Finset.mem_univ k)
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul] at hsingle
      have hlog_ge : -(C - (p : ℝ) * m + m) ≤ Real.log (Ω k k) := by
        linarith [mul_nonneg (half_pos hlam).le (Matrix.entryL1Norm_nonneg Ω),
          mul_pos (half_pos hlam) hk_pos]
      exact (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log hk_pos)
    · have hsum_ge_pm : (p : ℝ) * m ≤ ∑ l : Fin p, (-Real.log (Ω l l) + (lam / 2) * Ω l l) := by
        simpa using Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hterm_ge l
      have hl1_le : Ω.entryL1Norm ≤ (C - (p : ℝ) * m) / (lam / 2) := by
        rw [le_div_iff₀ (half_pos hlam)]; linarith
      have hij_le : |Ω i j| ≤ Ω.entryL1Norm := by
        rw [Matrix.entryL1Norm_def]
        exact (Finset.single_le_sum (f := fun b : Fin p ↦ |Ω i b|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun a : Fin p ↦ ∑ b : Fin p, |Ω a b|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      exact (hij_le.trans hl1_le).trans (le_max_right _ _)
  let cubeFn : Set (Fin p → Fin p → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-B) B
  have hCompact_cube : IsCompact (Matrix.of '' cubeFn) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i))
  have hClosed_diag : IsClosed {Ω : Matrix (Fin p) (Fin p) ℝ | ∀ i : Fin p, δ ≤ Ω i i} := by
    rw [show {Ω : Matrix (Fin p) (Fin p) ℝ | ∀ i : Fin p, δ ≤ Ω i i} =
      ⋂ i : Fin p, {Ω | δ ≤ Ω i i} from Set.ext fun _ ↦ by simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_matrix_entry i i)
  have hClosed_abs : IsClosed {Ω : Matrix (Fin p) (Fin p) ℝ | ∀ i j : Fin p, |Ω i j| ≤ B} := by
    rw [show {Ω : Matrix (Fin p) (Fin p) ℝ | ∀ i j : Fin p, |Ω i j| ≤ B} =
      ⋂ i : Fin p, ⋂ j : Fin p, {Ω | |Ω i j| ≤ B} from Set.ext fun _ ↦ by simp]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le (continuous_matrix_entry i j).abs continuous_const
  have hClosed_box : IsClosed K_box := hClosed_diag.inter hClosed_abs
  have hCompact_box : IsCompact K_box :=
    hCompact_cube.of_isClosed_subset hClosed_box fun Ω hΩ ↦
      ⟨fun i j ↦ Ω i j, fun i _ j _ ↦ abs_le.mp (hΩ.2 i j), rfl⟩
  rw [show {Ω ∈ accordDom p | accordObj S lam Ω ≤ C} = K_box ∩ {Ω | accordObj S lam Ω ≤ C}
    from Set.ext fun Ω ↦ ⟨fun h ↦ ⟨hSub_box h, h.2⟩, fun ⟨hB, hC⟩ ↦ ⟨hBox_sub_dom hB, hC⟩⟩]
  exact hCompact_box.of_isClosed_subset
    (((continuousOn_accordObj lam).mono hBox_sub_dom).preimage_isClosed_of_isClosed
      hClosed_box isClosed_Iic) Set.inter_subset_left

/-- Existence of a support-constrained ACCORD minimizer when `S` is positive semidefinite,
`λ > 0`, and `supp` contains all diagonal indices. -/
theorem exists_isSupportConstrainedAccordEstimator
    {S : Matrix (Fin p) (Fin p) ℝ} {supp : Finset (Fin p × Fin p)} {lam : ℝ}
    (hS : S.PosSemidef) (hlam : 0 < lam) (hdiag : ∀ i : Fin p, (i, i) ∈ supp) :
    ∃ ΩTilde, IsSupportConstrainedAccordEstimator S supp lam ΩTilde := by
  let C := accordObj S lam 1
  let K := {Ω ∈ accordDom p | accordObj S lam Ω ≤ C} ∩
    {Ω : Matrix (Fin p) (Fin p) ℝ | ∀ ij, ij ∉ supp → Ω ij.1 ij.2 = 0}
  have h1_mem : (1 : Matrix (Fin p) (Fin p) ℝ) ∈ K :=
    ⟨⟨one_mem_accordDom p, le_rfl⟩, fun ⟨i, j⟩ hij ↦
      Matrix.one_apply_ne fun (h : i = j) ↦ hij (by simpa [h] using hdiag j)⟩
  have hClosed_supp :
      IsClosed {Ω : Matrix (Fin p) (Fin p) ℝ | ∀ ij, ij ∉ supp → Ω ij.1 ij.2 = 0} := by
    rw [show {Ω : Matrix (Fin p) (Fin p) ℝ | ∀ ij, ij ∉ supp → Ω ij.1 ij.2 = 0} =
      ⋂ ij : Fin p × Fin p, ⋂ (_ : ij ∉ supp), {Ω | Ω ij.1 ij.2 = 0} from Set.ext fun _ ↦ by simp]
    exact isClosed_iInter fun ij ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_matrix_entry ij.1 ij.2) continuous_const
  obtain ⟨ΩTilde, hΩ_mem, hMinOn⟩ :=
    ((isCompact_accordSublevel hS hlam C).inter_right hClosed_supp).exists_isMinOn ⟨1, h1_mem⟩
      ((continuousOn_accordObj lam).mono fun _ h ↦ h.1.1)
  refine ⟨ΩTilde, isSupportConstrainedAccordEstimator_iff.mpr
    ⟨hΩ_mem.1.1, hΩ_mem.2, fun Ω hΩ hΩ_supp ↦ ?_⟩⟩
  by_cases hle : accordObj S lam Ω ≤ C
  · exact hMinOn ⟨⟨hΩ, hle⟩, hΩ_supp⟩
  · push Not at hle; exact hΩ_mem.1.2.trans hle.le

/-- Existence of a global ACCORD minimizer when `S` is positive semidefinite and `λ > 0`. -/
theorem exists_isAccordEstimator {S : Matrix (Fin p) (Fin p) ℝ} {lam : ℝ}
    (hS : S.PosSemidef) (hlam : 0 < lam) :
    ∃ ΩHat, IsAccordEstimator S lam ΩHat := by
  obtain ⟨ΩHat, h⟩ := exists_isSupportConstrainedAccordEstimator (supp := Finset.univ)
    hS hlam (fun _ ↦ Finset.mem_univ _)
  rw [isSupportConstrainedAccordEstimator_iff] at h
  exact ⟨ΩHat, isAccordEstimator_iff.mpr ⟨h.1, fun Ω hΩ ↦ h.2.2 Ω hΩ (by simp)⟩⟩

end KKTAndExistence

/-! ## Solution-Set Properties, Uniqueness under General Position, and Sharp Counterexamples -/

section UniquenessAndCounterexamples
variable {n p : ℕ}

/-- Any two support-constrained ACCORD minimizers share the same diagonal part, satisfy
`(Ω₁ - Ω₂) S = 0`, and (when `λ > 0`) have equal `ℓ₁` norm. -/
theorem supportConstrainedAccord_solution_invariance
    {S : Matrix (Fin p) (Fin p) ℝ} {supp : Finset (Fin p × Fin p)} {lam : ℝ}
    {Ω₁ Ω₂ : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hlam : 0 ≤ lam)
    (h1 : IsSupportConstrainedAccordEstimator S supp lam Ω₁)
    (h2 : IsSupportConstrainedAccordEstimator S supp lam Ω₂) :
    Ω₁.diagPart = Ω₂.diagPart ∧ (Ω₁ - Ω₂) * S = 0 ∧
      (0 < lam → Ω₁.entryL1Norm = Ω₂.entryL1Norm) := by
  have hSymm := isSymm_of_posSemidef hS
  rcases isSupportConstrainedAccordEstimator_iff.mp h1 with ⟨hDom1, hSupp1, hMin1⟩
  rcases isSupportConstrainedAccordEstimator_iff.mp h2 with ⟨hDom2, hSupp2, hMin2⟩
  have hObj_eq : accordObj S lam Ω₁ = accordObj S lam Ω₂ :=
    le_antisymm (hMin1 Ω₂ hDom2 hSupp2) (hMin2 Ω₁ hDom1 hSupp1)
  let M : Matrix (Fin p) (Fin p) ℝ := (1 / 2 : ℝ) • Ω₁ + (1 / 2 : ℝ) • Ω₂
  have hhalf : (0 : ℝ) < 1 / 2 := by positivity
  have hOptM : accordObj S lam Ω₁ ≤ accordObj S lam M :=
    hMin1 M (convex_accordDom p hDom1 hDom2 hhalf.le hhalf.le (by norm_num))
      (fun ij hij ↦ by simp [M, hSupp1 ij hij, hSupp2 ij hij])
  have hL1_mid : lam * M.entryL1Norm ≤
      (1 / 2 : ℝ) * (lam * Ω₁.entryL1Norm) + (1 / 2 : ℝ) * (lam * Ω₂.entryL1Norm) := by
    have htri : M.entryL1Norm ≤ (1 / 2 : ℝ) * Ω₁.entryL1Norm + (1 / 2 : ℝ) * Ω₂.entryL1Norm :=
      (Matrix.entryL1Norm_add_le _ _).trans_eq
        (by rw [Matrix.entryL1Norm_smul, Matrix.entryL1Norm_smul, abs_of_pos hhalf])
    linarith [mul_le_mul_of_nonneg_left htri hlam]
  have hLog_term : ∀ i : Fin p, -Real.log (M i i) ≤
      (1 / 2 : ℝ) * (-Real.log (Ω₁ i i)) + (1 / 2 : ℝ) * (-Real.log (Ω₂ i i)) := fun i ↦ by
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 (accordDom_pos hDom1 i)
      (accordDom_pos hDom2 i) hhalf.le hhalf.le (by norm_num)
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hc ⊢; linarith
  have hLog_sum := neg_sum_log_convex_le hDom1 hDom2 hhalf.le hhalf.le (by norm_num)
  have hQuad_mid : (1 / 2 : ℝ) * (Mᵀ * M * S).trace =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (Ω₁ᵀ * Ω₁ * S).trace) +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (Ω₂ᵀ * Ω₂ * S).trace) -
        (1 / 8 : ℝ) * ∑ i : Fin p, dotProduct (rowAt (Ω₁ - Ω₂) i) (S *ᵥ rowAt (Ω₁ - Ω₂) i) := by
    change (1 / 2 : ℝ) * (((1 / 2 : ℝ) • Ω₁ + (1 / 2 : ℝ) • Ω₂)ᵀ *
      ((1 / 2 : ℝ) • Ω₁ + (1 / 2 : ℝ) • Ω₂) * S).trace = _
    rw [trace_quad_convex_comb hSymm Ω₁ Ω₂ (by norm_num)]; ring
  have hQuad_gap_nn : ∀ i : Fin p, 0 ≤ dotProduct (rowAt (Ω₁ - Ω₂) i) (S *ᵥ rowAt (Ω₁ - Ω₂) i) :=
    fun i ↦ psd_quad_nonneg hS (rowAt (Ω₁ - Ω₂) i)
  have hQuad_sum_nn : 0 ≤ ∑ i : Fin p, dotProduct (rowAt (Ω₁ - Ω₂) i) (S *ᵥ rowAt (Ω₁ - Ω₂) i) :=
    Finset.sum_nonneg fun i _ ↦ hQuad_gap_nn i
  rw [accordObj_def, accordObj_def, accordRisk_def, accordRisk_def] at hOptM hObj_eq
  have hDiag_eq : Ω₁.diagPart = Ω₂.diagPart := Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [diagPart_apply, ↓reduceIte]
      by_contra hne
      have hstrict := strictConcaveOn_log_Ioi.2 (accordDom_pos hDom1 i) (accordDom_pos hDom2 i)
        hne hhalf hhalf (by norm_num)
      have hlt_i : -Real.log (M i i) <
          (1 / 2 : ℝ) * (-Real.log (Ω₁ i i)) + (1 / 2 : ℝ) * (-Real.log (Ω₂ i i)) := by
        simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hstrict ⊢; linarith
      have hlt_sum := Finset.sum_lt_sum (fun k _ ↦ hLog_term k) ⟨i, Finset.mem_univ i, hlt_i⟩
      simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hlt_sum
      linarith
    · simp [hij]
  have hMulS_zero : (Ω₁ - Ω₂) * S = 0 := by
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hQuad_gap_nn i)).mp
      (by linarith : (∑ i : Fin p, dotProduct (rowAt (Ω₁ - Ω₂) i) (S *ᵥ rowAt (Ω₁ - Ω₂) i)) = 0)
    ext i j
    have hvec_zero :=
      posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hS (hall_zero i (Finset.mem_univ i))
    have hrow_eq : ((Ω₁ - Ω₂) * S) i j = (S *ᵥ rowAt (Ω₁ - Ω₂) i) j := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, rowAt_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hSymm.apply j k, mul_comm]
    rw [Matrix.zero_apply, hrow_eq, hvec_zero, Pi.zero_apply]
  refine ⟨hDiag_eq, hMulS_zero, fun hlam_pos ↦ ?_⟩
  have hLog_eq : (∑ i : Fin p, Real.log (Ω₁ i i)) = ∑ i : Fin p, Real.log (Ω₂ i i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hi := congr_fun (congr_fun hDiag_eq i) i
      simp only [diagPart_apply, ↓reduceIte] at hi; rw [hi]
  have hTrace_eq : (Ω₁ᵀ * Ω₁ * S).trace = (Ω₂ᵀ * Ω₂ * S).trace := by
    rw [trace_quad_eq_sum_dotProduct hSymm Ω₁, trace_quad_eq_sum_dotProduct hSymm Ω₂]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiff : S *ᵥ (rowAt Ω₁ i - rowAt Ω₂ i) = 0 := funext fun j ↦ by
      have h0 := congr_fun (congr_fun hMulS_zero i) j
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.zero_apply] at h0
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, rowAt_apply, Pi.zero_apply, ← h0]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hSymm.apply k j, mul_comm]
    have hmul_eq : S *ᵥ rowAt Ω₁ i = S *ᵥ rowAt Ω₂ i :=
      sub_eq_zero.mp (by rwa [← Matrix.mulVec_sub])
    rw [hmul_eq, symm_dotProduct_mulVec hSymm (rowAt Ω₁ i) (rowAt Ω₂ i), hmul_eq]
  rw [hLog_eq, hTrace_eq] at hObj_eq
  exact mul_left_cancel₀ hlam_pos.ne' (by linarith)

/-- Any two global ACCORD minimizers for a positive semidefinite `S` share the same diagonal
part, satisfy `(Ω₁ - Ω₂) S = 0`, and (when `λ > 0`) have equal `ℓ₁` norm. -/
theorem accord_solution_invariance_posSemidef
    {S : Matrix (Fin p) (Fin p) ℝ} {lam : ℝ} {Ω₁ Ω₂ : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hlam : 0 ≤ lam)
    (h1 : IsAccordEstimator S lam Ω₁) (h2 : IsAccordEstimator S lam Ω₂) :
    Ω₁.diagPart = Ω₂.diagPart ∧ (Ω₁ - Ω₂) * S = 0 ∧
      (0 < lam → Ω₁.entryL1Norm = Ω₂.entryL1Norm) := by
  rw [isAccordEstimator_iff] at h1 h2
  exact supportConstrainedAccord_solution_invariance (supp := Finset.univ) hS hlam
    (isSupportConstrainedAccordEstimator_iff.mpr ⟨h1.1, by simp, fun Ω hΩ _ ↦ h1.2 Ω hΩ⟩)
    (isSupportConstrainedAccordEstimator_iff.mpr ⟨h2.1, by simp, fun Ω hΩ _ ↦ h2.2 Ω hΩ⟩)

/-- Solution invariance for the empirical ACCORD objective with `S = (1 / n) Xᵀ X`: any two
solutions have equal diagonal parts, equal projections `Ω Xᵀ`, equal products with `S`, and
(when `λ > 0`) equal `ℓ₁` norms. -/
theorem accord_solution_invariance_sampleSecondMoment
    (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {Ω₁ Ω₂ : Matrix (Fin p) (Fin p) ℝ}
    (h1 : IsAccordEstimator (TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)) lam Ω₁)
    (h2 : IsAccordEstimator (TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)) lam Ω₂) :
    Ω₁.diagPart = Ω₂.diagPart ∧ Ω₁ * Xᵀ = Ω₂ * Xᵀ ∧
      (Ω₁ - Ω₂) * TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k) = 0 ∧
      (0 < lam → Ω₁.entryL1Norm = Ω₂.entryL1Norm) := by
  obtain ⟨hDiag, hMulS, hL1⟩ :=
    accord_solution_invariance_posSemidef (sampleSecondMoment_posSemidef _) hlam h1 h2
  refine ⟨hDiag, ?_, hMulS, hL1⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfrob_zero : ((Ω₁ - Ω₂) * Xᵀ).frobNorm ^ 2 = 0 := by
    have htr : (((Ω₁ - Ω₂) * TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)) *
        (Ω₁ - Ω₂)ᵀ).trace = 0 := by
      rw [hMulS, Matrix.zero_mul, Matrix.trace_zero]
    rw [sampleSecondMoment_eq_inv_smul_transpose_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul] at htr
    have hmul_tr : ((Ω₁ - Ω₂) * (Xᵀ * X) * (Ω₁ - Ω₂)ᵀ).trace =
        ((Ω₁ - Ω₂) * Xᵀ).frobNorm ^ 2 := by
      rw [frobNorm_sq_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose]
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm ((Ω₁ - Ω₂) * Xᵀ) (X * (Ω₁ - Ω₂)ᵀ)
    rw [hmul_tr] at htr; nlinarith [div_pos zero_lt_one hn_pos]
  have hzero : (Ω₁ - Ω₂) * Xᵀ = 0 :=
    (sq_eq_zero_iff.trans (Matrix.frobNorm_eq_zero_iff _)).mp hfrob_zero
  rwa [Matrix.sub_mul, sub_eq_zero] at hzero

private theorem convex_accordSolutionSet {S : Matrix (Fin p) (Fin p) ℝ} {lam : ℝ}
    (hS : S.PosSemidef) (hlam : 0 ≤ lam) :
    Convex ℝ {Ω : Matrix (Fin p) (Fin p) ℝ | IsAccordEstimator S lam Ω} := by
  intro Ω₁ h1 Ω₂ h2 a b ha hb hab
  rcases isAccordEstimator_iff.mp h1 with ⟨hDom1, hMin1⟩
  rcases isAccordEstimator_iff.mp h2 with ⟨hDom2, hMin2⟩
  refine isAccordEstimator_iff.mpr ⟨convex_accordDom p hDom1 hDom2 ha hb hab, fun Ω hΩ ↦ ?_⟩
  have hRisk := (convexOn_accordRisk hS).2 hDom1 hDom2 ha hb hab
  simp only [smul_eq_mul] at hRisk
  have htri : (a • Ω₁ + b • Ω₂).entryL1Norm ≤ a * Ω₁.entryL1Norm + b * Ω₂.entryL1Norm :=
    (Matrix.entryL1Norm_add_le _ _).trans_eq
      (by rw [Matrix.entryL1Norm_smul, Matrix.entryL1Norm_smul, abs_of_nonneg ha,
        abs_of_nonneg hb])
  have hle1 := mul_le_mul_of_nonneg_left (hMin1 Ω hΩ) ha
  have hle2 := mul_le_mul_of_nonneg_left (hMin2 Ω hΩ) hb
  have hab_obj : a * accordObj S lam Ω + b * accordObj S lam Ω = accordObj S lam Ω := by
    rw [← add_mul, hab, one_mul]
  rw [accordObj_def] at hle1 hle2 ⊢
  linarith [mul_le_mul_of_nonneg_left htri hlam]

/-- Whenever `S` is positive semidefinite, `λ ≥ 0`, and the ACCORD solution set is nonempty,
there is either a unique global minimizer or uncountably many global minimizers. -/
theorem accord_unique_or_uncountable_of_nonempty {S : Matrix (Fin p) (Fin p) ℝ} {lam : ℝ}
    (hS : S.PosSemidef) (hlam : 0 ≤ lam) (hne : ∃ Ω, IsAccordEstimator S lam Ω) :
    (∃! Ω, IsAccordEstimator S lam Ω) ∨
      ¬ {Ω : Matrix (Fin p) (Fin p) ℝ | IsAccordEstimator S lam Ω}.Countable := by
  by_cases hunique : ∃! Ω, IsAccordEstimator S lam Ω
  · exact Or.inl hunique
  · refine Or.inr fun hCount ↦ ?_
    obtain ⟨Ω₁, hΩ₁⟩ := hne
    have hex2 : ∃ Ω₂, IsAccordEstimator S lam Ω₂ ∧ Ω₂ ≠ Ω₁ := by
      by_contra hall; push Not at hall; exact hunique ⟨Ω₁, hΩ₁, hall⟩
    obtain ⟨Ω₂, hΩ₂, hne21⟩ := hex2
    let t : ℝ → ℝ := fun x ↦ Real.exp x / (1 + Real.exp x)
    let φ : ℝ → Matrix (Fin p) (Fin p) ℝ := fun x ↦ (1 - t x) • Ω₁ + t x • Ω₂
    have ht_Ioo : ∀ x : ℝ, t x ∈ Set.Ioo (0 : ℝ) 1 := fun x ↦
      ⟨div_pos (Real.exp_pos x) (by linarith [Real.exp_pos x]),
        (div_lt_one (by linarith [Real.exp_pos x])).mpr (by linarith)⟩
    have hφ_mem : ∀ x : ℝ, φ x ∈ {Ω | IsAccordEstimator S lam Ω} := fun x ↦
      convex_accordSolutionSet hS hlam hΩ₁ hΩ₂
        (sub_nonneg.mpr (ht_Ioo x).2.le) (ht_Ioo x).1.le (sub_add_cancel 1 (t x))
    have ht_inj : Function.Injective t := fun x y hxy ↦ Real.exp_injective <| by
      linarith [(div_eq_div_iff (by linarith [Real.exp_pos x] : 1 + Real.exp x ≠ 0)
        (by linarith [Real.exp_pos y] : 1 + Real.exp y ≠ 0)).mp hxy]
    have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
      have hex_ij : ∃ i j : Fin p, Ω₂ i j ≠ Ω₁ i j := by
        by_contra hall; push Not at hall; exact hne21 (Matrix.ext hall)
      rcases hex_ij with ⟨i, j, hij⟩
      have heij := congr_fun (congr_fun hxy i) j
      simp only [φ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at heij
      exact ht_inj (sub_eq_zero.mp ((mul_eq_zero.mp
        (by linarith : (t x - t y) * (Ω₂ i j - Ω₁ i j) = 0)).resolve_right (sub_ne_zero.mpr hij)))
    have hpre := (hCount.mono (Set.range_subset_iff.mpr hφ_mem)).preimage hφ_inj
    rw [Set.preimage_range] at hpre
    exact Cardinal.not_countable_real hpre

/-- For `λ > 0` and any positive semidefinite `S`, the ACCORD estimator is either unique or
the set of ACCORD minimizers is uncountable. -/
theorem accord_unique_or_uncountable {S : Matrix (Fin p) (Fin p) ℝ} {lam : ℝ}
    (hS : S.PosSemidef) (hlam : 0 < lam) :
    (∃! Ω, IsAccordEstimator S lam Ω) ∨
      ¬ {Ω : Matrix (Fin p) (Fin p) ℝ | IsAccordEstimator S lam Ω}.Countable :=
  accord_unique_or_uncountable_of_nonempty hS hlam.le (exists_isAccordEstimator hS hlam)

/-- Counterexample at `n = 1, p = 2, λ = 0` showing that the unpenalized ACCORD objective can
have an empty solution set when `n < p`. -/
theorem not_lemma_a1_part1_at_lam_zero :
    let X : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
    ¬ ∃ Ω, IsAccordEstimator (TauCeti.sampleSecondMoment (fun k : Fin 1 ↦ X k)) 0 Ω := by
  intro X ⟨ΩHat, hEst⟩; rw [isAccordEstimator_iff] at hEst
  let t : ℝ := Real.exp
    (1 - accordObj (TauCeti.sampleSecondMoment (fun k : Fin 1 ↦ X k)) 0 ΩHat)
  let Ωt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-2 * t, t]]
  have hDom : Ωt ∈ accordDom 2 :=
    mem_accordDom_iff.mpr fun i ↦ by fin_cases i <;> simp [Ωt, t, Real.exp_pos]
  have hVal : accordObj (TauCeti.sampleSecondMoment (fun k : Fin 1 ↦ X k)) 0 Ωt =
      -Real.log t + 1 / 2 := by
    rw [accordObj_def, zero_mul, add_zero,
      accordRisk_sampleSecondMoment_eq_mean_accordLoss Nat.one_pos X Ωt]
    simp only [Nat.cast_one, div_one, one_mul, Fin.sum_univ_one, accordLoss_eq_sum_mulVec_sq,
      Fin.sum_univ_two, Matrix.mulVec, dotProduct, Ωt, X, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.log_one, zero_add]; ring
  have hle := hEst.2 Ωt hDom; rw [hVal, Real.log_exp] at hle; linarith

/-- Uniqueness of the ACCORD estimator when `1 ≤ n`, `λ > 0`, and the data matrix `X` has
columns in signed-subset general position across sizes `1 ≤ k ≤ n`. -/
theorem accord_unique_of_columnsInGeneralPosition
    (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam) {X : Matrix (Fin n) (Fin p) ℝ}
    (hGP : ColumnsInGeneralPosition X) :
    ∃! ΩHat, IsAccordEstimator (TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)) lam ΩHat := by
  rw [columnsInGeneralPosition_def] at hGP
  obtain ⟨Ω₁, h1⟩ := exists_isAccordEstimator (sampleSecondMoment_posSemidef _) hlam
  refine ⟨Ω₁, h1, fun Ω₂ h2 ↦ ?_⟩; by_contra hne21
  obtain ⟨hDiag, hXT, hMulS, -⟩ :=
    accord_solution_invariance_sampleSecondMoment hn X hlam.le h1 h2
  obtain ⟨Z₁, hKKT1⟩ :=
    (isAccordEstimator_iff_exists_kkt (sampleSecondMoment_posSemidef _) hlam.le).mp h1
  obtain ⟨Z₂, hKKT2⟩ :=
    (isAccordEstimator_iff_exists_kkt (sampleSecondMoment_posSemidef _) hlam.le).mp h2
  rcases isAccordKKT_iff.mp hKKT1 with ⟨hDom1, hSub1, hEq1⟩
  rcases isAccordKKT_iff.mp hKKT2 with ⟨_, hSub2, hEq2⟩
  have hMulCov_eq : Ω₁ * TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k) =
      Ω₂ * TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k) :=
    sub_eq_zero.mp (by rwa [← Matrix.sub_mul])
  have hZ_eq : Z₁ = Z₂ := Matrix.ext fun a b ↦ by
    have h1ab := congr_fun (congr_fun hEq1 a) b; have h2ab := congr_fun (congr_fun hEq2 a) b
    rw [hDiag, hMulCov_eq] at h1ab
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply] at h1ab h2ab
    exact mul_left_cancel₀ hlam.ne' (by linarith)
  have hex_diff : ∃ i j : Fin p, Ω₁ i j ≠ Ω₂ i j := by
    by_contra hall; push Not at hall; exact (Ne.symm hne21) (Matrix.ext hall)
  rcases hex_diff with ⟨i, j_wit, hj_wit⟩
  let colX : Fin p → (Fin n → ℝ) := fun j a ↦ X a j
  let rVec : Fin n → ℝ := fun a ↦ (1 / (n : ℝ)) * (Ω₁ * Xᵀ) i a
  have hDot_kkt : ∀ j : Fin p, j ≠ i → dotProduct (colX j) rVec = -lam * Z₁ i j := fun j hji ↦ by
    have hij_eq := congr_fun (congr_fun hEq1 i) j
    have hd0 : (-Ω₁.diagPart⁻¹) i j = 0 := by
      rw [Matrix.neg_apply, inv_diagPart_apply hDom1,
        ite_eq_right_iff.mpr (fun (h : i = j) ↦ absurd h.symm hji), neg_zero]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij_eq
    rw [hd0, zero_add] at hij_eq
    have hmul_dot : (Ω₁ * TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)) i j =
        dotProduct (colX j) rVec := by
      rw [sampleSecondMoment_eq_inv_smul_transpose_mul, Matrix.mul_smul]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, dotProduct, colX, rVec,
        Matrix.transpose_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  classical
  let δ : Fin p → ℝ := fun j ↦ Ω₁ i j - Ω₂ i j
  let S₀ : Finset (Fin p) := Finset.univ.filter fun j ↦ δ j ≠ 0
  have hδi : δ i = 0 := by
    have hii := congr_fun (congr_fun hDiag i) i
    simp only [diagPart_apply, ↓reduceIte] at hii; simp [δ, hii]
  have hS₀_nonempty : S₀.Nonempty :=
    ⟨j_wit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_ne_zero.mpr hj_wit⟩⟩
  have hS₀_sign : ∀ j ∈ S₀, j ≠ i ∧ (Z₁ i j = 1 ∨ Z₁ i j = -1) := fun j hj ↦ by
    have hδj : δ j ≠ 0 := (Finset.mem_filter.mp hj).2
    refine ⟨fun h ↦ hδj (h ▸ hδi), ?_⟩
    have hnz : Ω₁ i j ≠ 0 ∨ Ω₂ i j ≠ 0 := by
      by_contra hboth; push Not at hboth; exact hδj (by simp [δ, hboth.1, hboth.2])
    rcases hnz with h1nz | h2nz
    · rw [(memEntryL1Subdiff_iff.mp hSub1 i j).1 h1nz]
      rcases lt_or_gt_of_ne h1nz with hlt | hgt
      · exact Or.inr (Real.sign_of_neg hlt)
      · exact Or.inl (Real.sign_of_pos hgt)
    · rw [hZ_eq, (memEntryL1Subdiff_iff.mp hSub2 i j).1 h2nz]
      rcases lt_or_gt_of_ne h2nz with hlt | hgt
      · exact Or.inr (Real.sign_of_neg hlt)
      · exact Or.inl (Real.sign_of_pos hgt)
  have hS₀_dep : ∑ j ∈ S₀, δ j • colX j = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      have h0 : δ j = 0 := by
        by_contra hnz; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      simp [h0]]
    ext a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, δ, colX,
      sub_mul, Finset.sum_sub_distrib]
    have h12 := congr_fun (congr_fun hXT i) a
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h12; linarith
  let DepPred : ℕ → Prop := fun m ↦ ∃ D ⊆ S₀, D.card = m ∧ D.Nonempty ∧
    ∃ c : Fin p → ℝ, (∀ k ∈ D, c k ≠ 0) ∧ ∑ k ∈ D, c k • colX k = 0
  have hex_dep : ∃ m, DepPred m :=
    ⟨S₀.card, S₀, Finset.Subset.refl _, rfl, hS₀_nonempty, δ,
      fun k hk ↦ (Finset.mem_filter.mp hk).2, hS₀_dep⟩
  obtain ⟨D, hD_sub, hD_card, ⟨j, hjD⟩, c, hc_nz, hc_sum⟩ := Nat.find_spec hex_dep
  let D' := D.erase j
  have hLinInd : LinearIndependent ℝ (fun k : D' ↦ colX k.1) := by
    rw [Fintype.linearIndependent_iff]; intro d hd_sum k; by_contra hdk
    let E : Finset (Fin p) := D'.attach.filter (fun u ↦ d u ≠ 0) |>.map
      ⟨Subtype.val, Subtype.val_injective⟩
    have hE_sub_D' : E ⊆ D' := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩; exact u.2
    have hE_ne : E.Nonempty :=
      ⟨k.1, Finset.mem_map.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_attach _ k, hdk⟩, rfl⟩⟩
    let c' : Fin p → ℝ := fun x ↦ if hx : x ∈ D' then d ⟨x, hx⟩ else 0
    have hc'_nz : ∀ x ∈ E, c' x ≠ 0 := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
      simpa [c', u.2] using (Finset.mem_filter.mp hu).2
    have hc'_sum : ∑ x ∈ E, c' x • colX x = 0 := by
      rw [Finset.sum_subset hE_sub_D' fun x hxD' hxE ↦ by
          have hd0 : d ⟨x, hxD'⟩ = 0 := by
            by_contra hnz; exact hxE (Finset.mem_map.mpr
              ⟨⟨x, hxD'⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hnz⟩, rfl⟩)
          simp [c', hxD', hd0], ← Finset.sum_attach D']
      simpa [c'] using hd_sum
    have hlt : E.card < Nat.find hex_dep :=
      (Finset.card_le_card hE_sub_D').trans_lt
        ((Finset.card_erase_lt_of_mem hjD).trans_eq hD_card)
    exact Nat.find_min hex_dep hlt
      ⟨E, hE_sub_D'.trans ((Finset.erase_subset j D).trans hD_sub), rfl, hE_ne, c', hc'_nz,
        hc'_sum⟩
  have hD'_le_n : D'.card ≤ n := by
    have h := hLinInd.fintype_card_le_finrank; rwa [Fintype.card_coe, Module.finrank_fin_fun] at h
  have hcj_nz : c j ≠ 0 := hc_nz j hjD
  have hcol_j_eq : colX j = ∑ k ∈ D', (-(c k / c j)) • colX k := by
    have hsplit := Finset.add_sum_erase D (fun k ↦ c k • colX k) hjD
    rw [hc_sum] at hsplit; ext a; have ha := congr_fun hsplit a
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha ⊢
    rw [show (∑ k ∈ D', -(c k / c j) * colX k a) = -(c j)⁻¹ * ∑ k ∈ D', c k * colX k a by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    field_simp [hcj_nz]; linarith
  let σ : Fin p → ℝ := fun k ↦ -Z₁ i k
  have hσ_pm : ∀ k ∈ D, σ k = 1 ∨ σ k = -1 := fun k hk ↦ by
    rcases (hS₀_sign k (hD_sub hk)).2 with h1 | hm1
    · exact Or.inr (by simp [σ, h1])
    · exact Or.inl (by simp [σ, hm1])
  have hσ_sq : ∀ k ∈ D, σ k * σ k = 1 := fun k hk ↦ by rcases hσ_pm k hk with h | h <;> simp [h]
  have hσ_dot : ∀ k ∈ D, dotProduct (colX k) rVec = σ k * lam := fun k hk ↦ by
    rw [hDot_kkt k (hS₀_sign k (hD_sub hk)).1]; simp only [σ]; ring
  have hD'_pos : 1 ≤ D'.card := by
    by_contra h0
    have hcz : colX j = 0 := by
      simpa [Finset.card_eq_zero.mp (by omega : D'.card = 0)] using hcol_j_eq
    have hdot0 : dotProduct (colX j) rVec = 0 := by simp [hcz]
    rw [hσ_dot j hjD] at hdot0; rcases hσ_pm j hjD with hs | hs <;> simp [hs, hlam.ne'] at hdot0
  let k_len := D'.card
  let e : Fin k_len ≃ D' := Fintype.equivOfCardEq (by simp [k_len])
  let idx : Fin k_len ↪ Fin p := ⟨fun m ↦ (e m).1, fun a b hab ↦ e.injective (Subtype.ext hab)⟩
  let s : Fin k_len → ℝ := fun m ↦ σ (idx m)
  let w : Fin k_len → ℝ := fun m ↦ σ j * (-(c (idx m) / c j)) * σ (idx m)
  have hs_pm : ∀ m : Fin k_len, s m = 1 ∨ s m = -1 :=
    fun m ↦ hσ_pm (idx m) (Finset.mem_of_mem_erase (e m).2)
  have hj_not_range : j ∉ Set.range idx := fun ⟨m, hm⟩ ↦ (Finset.mem_erase.mp (e m).2).1 hm
  have hw_sum : ∑ m : Fin k_len, w m = 1 := by
    have hdot_eq : dotProduct (colX j) rVec =
        ∑ k ∈ D', (-(c k / c j)) * dotProduct (colX k) rVec := by
      rw [hcol_j_eq, sum_dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_dotProduct, smul_eq_mul]
    rw [hσ_dot j hjD, show (∑ k ∈ D', (-(c k / c j)) * dotProduct (colX k) rVec) =
        lam * ∑ k ∈ D', (-(c k / c j)) * σ k by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hσ_dot k (Finset.mem_of_mem_erase hk)]; ring] at hdot_eq
    have h1 : σ j = ∑ k ∈ D', (-(c k / c j)) * σ k := mul_left_cancel₀ hlam.ne' (by linarith)
    rw [← show (∑ k ∈ D', σ j * (-(c k / c j)) * σ k) = 1 by
      rw [show (∑ k ∈ D', σ j * (-(c k / c j)) * σ k) = σ j * ∑ k ∈ D', (-(c k / c j)) * σ k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, ← h1, hσ_sq j hjD],
      ← Finset.sum_attach D']
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hAff_eq : Finset.univ.affineCombination ℝ (fun m : Fin k_len ↦ s m • colX (idx m)) w =
      σ j • colX j := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
    have hsum_eq : (∑ m : Fin k_len, w m • (s m • colX (idx m))) =
        ∑ k ∈ D', (σ j * (-(c k / c j))) • colX k := by
      rw [← Finset.sum_attach D']; refine Fintype.sum_equiv e _ _ fun m ↦ ?_
      simp only [w, s, idx, smul_smul]; congr 1
      calc (σ j * -(c (e m).1 / c j) * σ (e m).1) * σ (e m).1
          = σ j * -(c (e m).1 / c j) * (σ (e m).1 * σ (e m).1) := by ring
        _ = σ j * -(c (e m).1 / c j) := by
          rw [hσ_sq (e m).1 (Finset.mem_of_mem_erase (e m).2), mul_one]
    rw [hsum_eq, hcol_j_eq, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]
  exact hGP k_len hD'_pos hD'_le_n idx s hs_pm j hj_not_range (σ j) (hσ_pm j hjD)
    (hAff_eq ▸ affineCombination_mem_affineSpan hw_sum _)

/-- Uniqueness of the ACCORD estimator under the `n`-subset general position phrasing when
`1 ≤ n < p` and `λ > 0`. -/
theorem accord_unique_of_columnsInGeneralPositionPaper
    (hn : 1 ≤ n) (hnp : n < p) {lam : ℝ} (hlam : 0 < lam) {X : Matrix (Fin n) (Fin p) ℝ}
    (hGP : ColumnsInGeneralPositionPaper X) :
    ∃! ΩHat, IsAccordEstimator (TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)) lam ΩHat :=
  accord_unique_of_columnsInGeneralPosition hn hlam
    ((columnsInGeneralPositionPaper_iff hn hnp).mp hGP)

/-- Concrete `4 × 4` data matrix at the `p = n = 4` boundary with nonzero, pairwise
non-collinear columns that satisfies `ColumnsInGeneralPositionPaper` yet admits distinct global
ACCORD minimizers at `λ = 1`. -/
def generalPositionBoundaryMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![12, -8, -8, -8], ![0, 4, 4, 4], ![0, 4, -4, 0], ![0, 1, -1, 0]]

theorem generalPositionBoundaryMatrix_def :
    generalPositionBoundaryMatrix =
      Matrix.of ![![12, -8, -8, -8], ![0, 4, 4, 4], ![0, 4, -4, 0], ![0, 1, -1, 0]] := by rfl

/-- At the `n = p = 4` boundary, `generalPositionBoundaryMatrix` satisfies
`ColumnsInGeneralPositionPaper`, has all columns nonzero and pairwise non-collinear, and admits
two distinct global ACCORD minimizers at `λ = 1`. -/
theorem not_accord_unique_of_columnsInGeneralPositionPaper_eq :
    let X := generalPositionBoundaryMatrix
    ColumnsInGeneralPositionPaper X ∧
      (∀ j : Fin 4, (fun r : Fin 4 ↦ X r j) ≠ 0) ∧
      (∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → ∀ c : ℝ,
        (fun r : Fin 4 ↦ X r j₁) ≠ c • (fun r : Fin 4 ↦ X r j₂)) ∧
      ∃ Ω₁ Ω₂ : Matrix (Fin 4) (Fin 4) ℝ, Ω₁ ≠ Ω₂ ∧
        IsAccordEstimator (TauCeti.sampleSecondMoment (fun k : Fin 4 ↦ X k)) 1 Ω₁ ∧
        IsAccordEstimator (TauCeti.sampleSecondMoment (fun k : Fin 4 ↦ X k)) 1 Ω₂ := by
  intro X
  have hGP : ColumnsInGeneralPositionPaper X := by
    rw [columnsInGeneralPositionPaper_def]; intro idx _ _ j hj
    exact False.elim (hj (Finite.surjective_of_injective idx.injective j))
  have hNz : ∀ j : Fin 4, (fun r : Fin 4 ↦ X r j) ≠ 0 := fun j hj ↦ by
    fin_cases j
    · have h0 := congr_fun hj 0; simp [X, generalPositionBoundaryMatrix_def] at h0
    all_goals have h1 := congr_fun hj 1; simp [X, generalPositionBoundaryMatrix_def] at h1
  have hNonCol : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → ∀ c : ℝ,
      (fun r : Fin 4 ↦ X r j₁) ≠ c • (fun r : Fin 4 ↦ X r j₂) := fun j₁ j₂ hne c hcol ↦ by
    have hr0 := congr_fun hcol 0; have hr1 := congr_fun hcol 1; have hr2 := congr_fun hcol 2
    simp only [Pi.smul_apply, smul_eq_mul] at hr0 hr1 hr2
    fin_cases j₁ <;> fin_cases j₂ <;> simp at hne <;>
      simp [X, generalPositionBoundaryMatrix_def] at hr0 hr1 hr2 <;> linarith
  obtain ⟨Ω₀, hEst₀⟩ := exists_isAccordEstimator (sampleSecondMoment_posSemidef _) zero_lt_one
  obtain ⟨Z₀, hKKT₀⟩ :=
    (isAccordEstimator_iff_exists_kkt (sampleSecondMoment_posSemidef _) zero_le_one).mp hEst₀
  rcases isAccordKKT_iff.mp hKKT₀ with ⟨hDom₀, hSub₀, hEq₀⟩; rw [one_smul] at hEq₀
  let Z' : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = 0 then 1 else Z₀ i j
  have hBuild : ∀ w : Fin 4 → ℝ, 0 < w 0 → (∀ j : Fin 4, 0 ≤ w j) →
      (∀ j : Fin 4, -(if (0 : Fin 4) = j then (w 0)⁻¹ else 0) +
        (∑ k : Fin 4, w k * TauCeti.sampleSecondMoment (fun k : Fin 4 ↦ X k) k j) +
          1 = 0) →
      IsAccordEstimator (TauCeti.sampleSecondMoment (fun k : Fin 4 ↦ X k)) 1
        (Matrix.of fun i j ↦ if i = 0 then w j else Ω₀ i j) := fun w hw0 hwnn hw_eq ↦ by
    set Ωw : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = 0 then w j else Ω₀ i j
    have hDomw : Ωw ∈ accordDom 4 := mem_accordDom_iff.mpr fun i ↦ by
      by_cases hi : i = 0
      · subst hi; simpa [Ωw] using hw0
      · simpa [Ωw, hi] using accordDom_pos hDom₀ i
    refine (isAccordEstimator_iff_exists_kkt (sampleSecondMoment_posSemidef _) zero_le_one).mpr
      ⟨Z', isAccordKKT_iff.mpr ⟨hDomw, ?_, ?_⟩⟩
    · rw [memEntryL1Subdiff_iff]; intro i j
      by_cases hi : i = 0
      · subst hi; refine ⟨fun hne ↦ ?_, fun _ ↦ by simp [Z']⟩
        simp [Ωw, Z',
          Real.sign_of_pos (lt_of_le_of_ne (hwnn j) (Ne.symm (by simpa [Ωw] using hne)))]
      · simpa [Ωw, Z', hi] using memEntryL1Subdiff_iff.mp hSub₀ i j
    · rw [one_smul]; ext i j
      by_cases hi : i = 0
      · subst hi; simp only [Matrix.add_apply, Matrix.zero_apply]
        rw [show (-Ωw.diagPart⁻¹) 0 j = -(if (0 : Fin 4) = j then (w 0)⁻¹ else 0) by
            rw [Matrix.neg_apply, inv_diagPart_apply hDomw]; simp [Ωw],
          show (Ωw * TauCeti.sampleSecondMoment (fun k : Fin 4 ↦ X k)) 0 j =
              ∑ k : Fin 4, w k * TauCeti.sampleSecondMoment (fun k : Fin 4 ↦ X k) k j by
            simp [Matrix.mul_apply, Ωw], show Z' 0 j = 1 by simp [Z']]
        exact hw_eq j
      · have hij := congr_fun (congr_fun hEq₀ i) j
        have hdiag_eq : (-Ωw.diagPart⁻¹) i j = (-Ω₀.diagPart⁻¹) i j := by
          rw [Matrix.neg_apply, Matrix.neg_apply, inv_diagPart_apply hDomw,
            inv_diagPart_apply hDom₀]
          by_cases heq : i = j
          · subst heq; simp [Ωw, hi]
          · simp [heq]
        have hmul_eq : (Ωw * TauCeti.sampleSecondMoment (fun k : Fin 4 ↦ X k)) i j =
            (Ω₀ * TauCeti.sampleSecondMoment (fun k : Fin 4 ↦ X k)) i j := by
          simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [Ωw, hi]
        simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢
        rw [hdiag_eq, hmul_eq, show Z' i j = Z₀ i j by simp [Z', hi]]; exact hij
  let w₁ : Fin 4 → ℝ := ![1 / 4, 0, 0, 1 / 4]; let w₂ : Fin 4 → ℝ := ![1 / 4, 1 / 8, 1 / 8, 0]
  let Ω₁ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = 0 then w₁ j else Ω₀ i j
  let Ω₂ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = 0 then w₂ j else Ω₀ i j
  have hNe : Ω₁ ≠ Ω₂ := fun h ↦ by
    have h03 := congr_fun (congr_fun h 0) 3; simp [Ω₁, Ω₂, w₁, w₂] at h03
  refine ⟨hGP, hNz, hNonCol, Ω₁, Ω₂, hNe, ?_, ?_⟩
  · exact hBuild w₁ (by simp [w₁]) (fun j ↦ by fin_cases j <;> simp [w₁]) fun j ↦ by
      fin_cases j <;> simp_rw [sampleSecondMoment_apply_real] <;>
        simp [w₁, Fin.sum_univ_four, X, generalPositionBoundaryMatrix_def] <;> norm_num
  · exact hBuild w₂ (by simp [w₂]) (fun j ↦ by fin_cases j <;> simp [w₂]) fun j ↦ by
      fin_cases j <;> simp_rw [sampleSecondMoment_apply_real] <;>
        simp [w₂, Fin.sum_univ_four, X, generalPositionBoundaryMatrix_def] <;> norm_num

end UniquenessAndCounterexamples

end Papers.arxiv_2412_11554

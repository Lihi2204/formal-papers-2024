module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungdong Lee, Joshua Bang, Youngrae Kim,
   Hyungwon Choi, Sang-Yun Oh, Joong-Ho Won, "Learning Massive-scale Partial Correlation
   Networks in Clinical Multi-omics Studies with HP-ACCORD", arXiv:2412.11554 (v4),
   https://arxiv.org/abs/2412.11554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2412_11554.Defs

import Mathlib.Analysis.MeanInequalities

/-!
# Quadratic Truncation, Bregman Error Lower Bounds, and Sub-Gaussian Moment Helpers

This module formalizes the quadratic truncation operator `quadTrunc`, explicit restricted strong
convexity constants (`rscTruncLevel`, `rscKappa`, `rscC0`, `rscC1`, `rscC2`), deterministic
Bregman remainder lower bounds on the restricted cone and from unit-sphere truncated forms, and
sub-Gaussian coordinate/moment/covariance positive-definiteness helpers from Section 4.1 and
Supplement A.4 of arXiv:2412.11554v4, using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_11554

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Matrix

section TruncationAndBregman

/-- Quadratic truncation `φ_K(x) = min(x^2, K^2)` at level `K`. -/
def quadTrunc (K x : ℝ) : ℝ := min (x ^ 2) (K ^ 2)

theorem quadTrunc_def : quadTrunc = fun K x ↦ min (x ^ 2) (K ^ 2) := by rfl

@[simp] theorem quadTrunc_apply (K x : ℝ) : quadTrunc K x = min (x ^ 2) (K ^ 2) := by rfl

theorem quadTrunc_nonneg (K x : ℝ) : 0 ≤ quadTrunc K x :=
  le_min (sq_nonneg x) (sq_nonneg K)

theorem quadTrunc_le_sq_right (K x : ℝ) : quadTrunc K x ≤ K ^ 2 :=
  min_le_right _ _

theorem quadTrunc_le_sq_left (K x : ℝ) : quadTrunc K x ≤ x ^ 2 :=
  min_le_left _ _

theorem quadTrunc_mul (t K x : ℝ) : quadTrunc (t * K) (t * x) = t ^ 2 * quadTrunc K x := by
  simp only [quadTrunc_apply, mul_pow, mul_min_of_nonneg _ _ (sq_nonneg t)]

/-- For `0 ≤ K`, the quadratic truncation `quadTrunc K` is `(2 * K)`-Lipschitz on `ℝ`. -/
theorem abs_quadTrunc_sub_le {K : ℝ} (hK : 0 ≤ K) (x y : ℝ) :
    |quadTrunc K x - quadTrunc K y| ≤ 2 * K * |x - y| := by
  have hmin_sq : ∀ z : ℝ, quadTrunc K z = (min |z| K) ^ 2 := fun z ↦ by
    rw [quadTrunc_apply]
    by_cases hz : |z| ≤ K
    · have hsq : z ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs z]
        exact pow_le_pow_left₀ (abs_nonneg z) hz 2
      rw [min_eq_left hsq, min_eq_left hz, sq_abs]
    · push Not at hz
      have hsq : K ^ 2 ≤ z ^ 2 := by
        rw [← sq_abs z]
        exact pow_le_pow_left₀ hK hz.le 2
      rw [min_eq_right hsq, min_eq_right hz.le]
  rw [hmin_sq x, hmin_sq y]
  set u := min |x| K
  set v := min |y| K
  have hu_nn : 0 ≤ u := le_min (abs_nonneg x) hK
  have hv_nn : 0 ≤ v := le_min (abs_nonneg y) hK
  have hu_le : u ≤ K := min_le_right _ _
  have hv_le : v ≤ K := min_le_right _ _
  have huv_diff : |u - v| ≤ |x - y| := by
    have h1 : ∀ a b : ℝ, min a K - min b K ≤ |a - b| := fun a b ↦ by
      by_cases hb : b ≤ K
      · rw [min_eq_left hb]
        exact (sub_le_sub_right (min_le_left a K) b).trans (le_abs_self _)
      · push Not at hb
        rw [min_eq_right hb.le]
        exact (sub_nonpos.mpr (min_le_right a K)).trans (abs_nonneg _)
    exact (abs_sub_le_iff.mpr ⟨h1 |x| |y|, by rw [abs_sub_comm]; exact h1 |y| |x|⟩).trans
      (abs_abs_sub_abs_le x y)
  calc |u ^ 2 - v ^ 2| = |(u + v) * (u - v)| := by ring_nf
    _ = (u + v) * |u - v| := by rw [abs_mul, abs_of_nonneg (by linarith)]
    _ ≤ (2 * K) * |x - y| :=
        mul_le_mul (by linarith) huv_diff (abs_nonneg _) (by positivity)

private lemma neg_log_add_log_add_div_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ -Real.log v + Real.log u + (v - u) / u := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at h1
  have h2 : v / u - 1 = (v - u) / u := by field_simp
  linarith

private lemma accordBregmanError_eq_sum_log_add_quad {p : ℕ}
    {SMat ΩStar Δ : Matrix (Fin p) (Fin p) ℝ} (hSymm : SMat.IsSymm)
    (hΩ : ΩStar ∈ accordDom p) :
    accordBregmanError SMat ΩStar Δ =
      (∑ i : Fin p, (-Real.log (ΩStar i i + Δ i i) + Real.log (ΩStar i i) + Δ i i / ΩStar i i)) +
        (1 / 2 : ℝ) * (Δᵀ * Δ * SMat).trace := by
  rw [accordBregmanError_def, accordRisk_def, accordRisk_def, accordEmpGrad_def,
    Matrix.frobInner_eq_sum]
  have hgrad : (∑ i : Fin p, ∑ j : Fin p, (-(ΩStar.diagPart)⁻¹ + ΩStar * SMat) i j * Δ i j) =
      -(∑ i : Fin p, Δ i i / ΩStar i i) +
        ∑ i : Fin p, ∑ j : Fin p, (ΩStar * SMat) i j * Δ i j := by
    simp only [Matrix.add_apply, Matrix.neg_apply, add_mul, neg_mul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [inv_diagPart_apply hΩ i i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      ring
    · intro j _ hji
      rw [inv_diagPart_apply hΩ i j, ite_eq_right_iff.mpr fun h ↦ absurd h hji.symm, zero_mul]
    · simp
  have hcross1 : (ΩStarᵀ * Δ * SMat).trace =
      ∑ i : Fin p, ∑ j : Fin p, (ΩStar * SMat) i j * Δ i j := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hST : SMat = SMatᵀ := hSymm.eq.symm
    conv_lhs => rw [hST, ← Matrix.transpose_mul]
    rw [← frobInner_eq_trace_transpose_mul, Matrix.frobInner_eq_sum]
  have hcross2 : (Δᵀ * ΩStar * SMat).trace = (ΩStarᵀ * Δ * SMat).trace := by
    rw [← Matrix.trace_transpose (Δᵀ * ΩStar * SMat)]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hSymm.eq]
    rw [Matrix.trace_mul_comm SMat, Matrix.mul_assoc]
  have hexpand : ((ΩStar + Δ)ᵀ * (ΩStar + Δ) * SMat).trace =
      (ΩStarᵀ * ΩStar * SMat).trace + (ΩStarᵀ * Δ * SMat).trace +
        (Δᵀ * ΩStar * SMat).trace + (Δᵀ * Δ * SMat).trace := by
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    ring
  rw [hgrad, hexpand, hcross2, hcross1]
  simp only [Matrix.add_apply]
  have hlog :
      -(∑ x : Fin p, Real.log (ΩStar x x + Δ x x)) - -(∑ x : Fin p, Real.log (ΩStar x x)) +
      (∑ i : Fin p, Δ i i / ΩStar i i) =
      ∑ i : Fin p,
        (-Real.log (ΩStar i i + Δ i i) + Real.log (ΩStar i i) + Δ i i / ΩStar i i) := by
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  linarith

/-- Nonnegativity of the ACCORD Bregman remainder for positive semidefinite `SMat`. -/
theorem accordBregmanError_nonneg_of_posSemidef {p : ℕ}
    {SMat ΩStar Δ : Matrix (Fin p) (Fin p) ℝ} (hS : SMat.PosSemidef)
    (hΩ : ΩStar ∈ accordDom p) (hΩΔ : ΩStar + Δ ∈ accordDom p) :
    0 ≤ accordBregmanError SMat ΩStar Δ := by
  have hSymm : SMat.IsSymm := Matrix.IsSymm.ext_iff.mpr fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hS.isHermitian i) j
  rw [accordBregmanError_eq_sum_log_add_quad hSymm hΩ]
  have hlog_nn : 0 ≤ ∑ i : Fin p,
      (-Real.log (ΩStar i i + Δ i i) + Real.log (ΩStar i i) + Δ i i / ΩStar i i) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hu := mem_accordDom_iff.mp hΩ i
    have hv : 0 < ΩStar i i + Δ i i := by simpa using mem_accordDom_iff.mp hΩΔ i
    have h := neg_log_add_log_add_div_nonneg hu hv
    simpa [add_sub_cancel_left] using h
  have htr_eq : (Δᵀ * Δ * SMat).trace =
      ∑ i : Fin p, dotProduct (fun j ↦ Δ i j) (SMat *ᵥ fun j ↦ Δ i j) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Δᵀ (Δ * SMat)]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have htr_nn : 0 ≤ (Δᵀ * Δ * SMat).trace := by
    rw [htr_eq]
    exact Finset.sum_nonneg fun i _ ↦ by
      simpa using hS.dotProduct_mulVec_nonneg (fun j ↦ Δ i j)
  linarith

/-- Lower bound on the empirical ACCORD Bregman remainder by the sample average of squared
row inner products. -/
theorem accordBregmanError_sampleSecondMoment_ge {n p : ℕ} (_hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin p) ℝ) {ΩStar Δ : Matrix (Fin p) (Fin p) ℝ}
    (hΩ : ΩStar ∈ accordDom p) (hΩΔ : ΩStar + Δ ∈ accordDom p) :
    (1 / (2 * (n : ℝ))) * ∑ k : Fin n, ∑ i : Fin p, (∑ j : Fin p, X k j * Δ i j) ^ 2 ≤
      accordBregmanError (TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)) ΩStar Δ := by
  rw [accordBregmanError_eq_sum_log_add_quad (sampleSecondMoment_isSymm _) hΩ]
  have hlog_nn : 0 ≤ ∑ i : Fin p,
      (-Real.log (ΩStar i i + Δ i i) + Real.log (ΩStar i i) + Δ i i / ΩStar i i) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hu := mem_accordDom_iff.mp hΩ i
    have hv : 0 < ΩStar i i + Δ i i := by simpa using mem_accordDom_iff.mp hΩΔ i
    simpa [add_sub_cancel_left] using neg_log_add_log_add_div_nonneg hu hv
  have htr : (Δᵀ * Δ * TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)).trace =
      (1 / (n : ℝ)) * ∑ k : Fin n, ∑ i : Fin p, (∑ j : Fin p, X k j * Δ i j) ^ 2 := by
    rw [sampleSecondMoment_eq_inv_smul_transpose_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
    congr 1
    have h1 : (Δᵀ * Δ * (Xᵀ * X)).trace = ((X * Δᵀ) * (X * Δᵀ)ᵀ).trace := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [← Matrix.mul_assoc (Δᵀ * Δ) Xᵀ X, Matrix.trace_mul_comm (Δᵀ * Δ * Xᵀ) X]
      simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [htr]
  have hmul : (1 / 2 : ℝ) * ((1 / (n : ℝ)) *
      ∑ k : Fin n, ∑ i : Fin p, (∑ j : Fin p, X k j * Δ i j) ^ 2) =
      (1 / (2 * (n : ℝ))) * ∑ k : Fin n, ∑ i : Fin p, (∑ j : Fin p, X k j * Δ i j) ^ 2 := by ring
  linarith

/-- Lower bound `(3 / 4) * α` on the expected quadratically truncated inner product under a
`(2 + η)`-th moment upper bound. -/
theorem integral_quadTrunc_ge_three_fourths_mul
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} {X : Ω → Fin p → ℝ} (hX : ∀ j, AEMeasurable (fun ω ↦ X ω j) μ)
    {y : Fin p → ℝ} {α β η : ℝ} (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    (hmom2 : α ≤ ∫ ω, (∑ j : Fin p, X ω j * y j) ^ 2 ∂μ)
    (hint_eta : Integrable (fun ω ↦ |∑ j : Fin p, X ω j * y j| ^ (2 + η)) μ)
    (hmom_eta : ∫ ω, |∑ j : Fin p, X ω j * y j| ^ (2 + η) ∂μ ≤ β ^ (2 + η)) :
    (3 / 4 : ℝ) * α ≤
      ∫ ω, quadTrunc ((4 * β ^ (2 + η) / α) ^ (1 / η)) (∑ j : Fin p, X ω j * y j) ∂μ := by
  let U : Ω → ℝ := fun ω ↦ ∑ j : Fin p, X ω j * y j
  set K : ℝ := (4 * β ^ (2 + η) / α) ^ (1 / η)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (by positivity) (1 / η)
  have hK_eta : K ^ η = 4 * β ^ (2 + η) / α := by
    dsimp only [K]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη.ne', Real.rpow_one]
  have hU_aem : AEMeasurable U μ :=
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ (hX j).mul_const (y j)
  have hint_U2 : Integrable (fun ω ↦ U ω ^ 2) μ := by
    by_contra hnot
    have hz : ∫ ω, U ω ^ 2 ∂μ = 0 := integral_undef hnot
    linarith [show α ≤ ∫ ω, U ω ^ 2 ∂μ from hmom2]
  have hint_trunc : Integrable (fun ω ↦ quadTrunc K (U ω)) μ := by
    have hcont : Continuous (quadTrunc K) := by
      rw [quadTrunc_def]
      exact (continuous_pow 2).min continuous_const
    refine Integrable.of_bound (hcont.measurable.comp_aemeasurable hU_aem).aestronglyMeasurable
      (K ^ 2) ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (quadTrunc_nonneg K (U ω))]
      exact quadTrunc_le_sq_right K (U ω)
  have hpt : ∀ ω, U ω ^ 2 - quadTrunc K (U ω) ≤ |U ω| ^ (2 + η) / K ^ η := fun ω ↦ by
    by_cases hle : |U ω| ≤ K
    · have hsq : U ω ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs (U ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [quadTrunc_apply, min_eq_left hsq, sub_self]
      positivity
    · push Not at hle
      have hsq : K ^ 2 ≤ U ω ^ 2 := by
        rw [← sq_abs (U ω)]
        exact pow_le_pow_left₀ hK_pos.le hle.le 2
      rw [quadTrunc_apply, min_eq_right hsq]
      have h1 : 1 ≤ (|U ω| / K) ^ η :=
        Real.one_le_rpow ((one_le_div hK_pos).mpr hle.le) hη.le
      have h2 : U ω ^ 2 ≤ U ω ^ 2 * (|U ω| / K) ^ η :=
        le_mul_of_one_le_right (sq_nonneg _) h1
      have h3 : U ω ^ 2 * (|U ω| / K) ^ η = |U ω| ^ (2 + η) / K ^ η := by
        rw [Real.div_rpow (abs_nonneg _) hK_pos.le, mul_div_assoc', ← sq_abs,
          ← Real.rpow_natCast |U ω| 2, ← Real.rpow_add (hK_pos.trans hle)]
        norm_num
      linarith [sq_nonneg K]
  have hdiff_le : ∫ ω, (U ω ^ 2 - quadTrunc K (U ω)) ∂μ ≤ α / 4 := by
    calc ∫ ω, (U ω ^ 2 - quadTrunc K (U ω)) ∂μ
        ≤ ∫ ω, (|U ω| ^ (2 + η) / K ^ η) ∂μ :=
          integral_mono (hint_U2.sub hint_trunc) (hint_eta.div_const _) hpt
      _ = (∫ ω, |U ω| ^ (2 + η) ∂μ) / K ^ η := integral_div _ _
      _ ≤ β ^ (2 + η) / K ^ η := div_le_div_of_nonneg_right hmom_eta (by positivity)
      _ = α / 4 := by rw [hK_eta]; field_simp
  rw [integral_sub hint_U2 hint_trunc] at hdiff_le
  linarith [show α ≤ ∫ ω, U ω ^ 2 ∂μ from hmom2]

/-- Explicit truncation threshold `K = (4 β^{2 + η} / α)^{1 / η}` for the ACCORD RSC proof. -/
noncomputable def rscTruncLevel (α β η : ℝ) : ℝ :=
  (4 * β ^ (2 + η) / α) ^ (1 / η)

theorem rscTruncLevel_def : rscTruncLevel = fun α β η ↦ (4 * β ^ (2 + η) / α) ^ (1 / η) := by rfl

@[simp] theorem rscTruncLevel_apply (α β η : ℝ) :
    rscTruncLevel α β η = (4 * β ^ (2 + η) / α) ^ (1 / η) := by rfl

theorem rscTruncLevel_pos {α β η : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < rscTruncLevel α β η :=
  Real.rpow_pos_of_pos (by positivity) (1 / η)

/-- Explicit restricted strong convexity curvature constant `κ = α / 8`. -/
noncomputable def rscKappa (α : ℝ) : ℝ := α / 8

theorem rscKappa_def : rscKappa = fun α ↦ α / 8 := by rfl

@[simp] theorem rscKappa_apply (α : ℝ) : rscKappa α = α / 8 := by rfl

theorem rscKappa_pos {α : ℝ} (hα : 0 < α) : 0 < rscKappa α := by
  rw [rscKappa_apply]; positivity

/-- Explicit restricted strong convexity tolerance constant `c₀`. -/
noncomputable def rscC0 (α β η σ M : ℝ) : ℝ :=
  2 * (1 + 4 * Real.sqrt 2 * rscTruncLevel α β η * |σ| * Real.sqrt M)

theorem rscC0_def : rscC0 = fun α β η σ M ↦
    2 * (1 + 4 * Real.sqrt 2 * rscTruncLevel α β η * |σ| * Real.sqrt M) := by rfl

@[simp] theorem rscC0_apply (α β η σ M : ℝ) : rscC0 α β η σ M =
    2 * (1 + 4 * Real.sqrt 2 * rscTruncLevel α β η * |σ| * Real.sqrt M) := by rfl

theorem rscC0_pos {α β η : ℝ} (hα : 0 < α) (hβ : 0 < β) (σ M : ℝ) :
    0 < rscC0 α β η σ M := by
  rw [rscC0_apply]
  have hK := (rscTruncLevel_pos (η := η) hα hβ).le
  positivity

/-- Explicit peeling prefactor constant `c₁` in the ACCORD restricted strong convexity tail
bound. -/
noncomputable def rscC1 (α β η : ℝ) : ℝ :=
  1 + ∑' m : ℕ, Real.exp (-(4 : ℝ) ^ m / (16 * rscTruncLevel α β η ^ 4))

theorem rscC1_def : rscC1 = fun α β η ↦
    1 + ∑' m : ℕ, Real.exp (-(4 : ℝ) ^ m / (16 * rscTruncLevel α β η ^ 4)) := by rfl

@[simp] theorem rscC1_apply (α β η : ℝ) :
    rscC1 α β η = 1 + ∑' m : ℕ, Real.exp (-(4 : ℝ) ^ m / (16 * rscTruncLevel α β η ^ 4)) := by rfl

theorem summable_rscC1_term {K : ℝ} (hK : 0 < K) :
    Summable (fun m : ℕ ↦ Real.exp (-(4 : ℝ) ^ m / (16 * K ^ 4))) := by
  let c : ℝ := 1 / (16 * K ^ 4)
  have hc : 0 < c := by positivity
  have hgeom : Summable (fun m : ℕ ↦ (Real.exp (-c)) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun m ↦ ?_) hgeom
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hm_pow : (m : ℝ) ≤ (4 : ℝ) ^ m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      push_cast; rw [pow_succ]
      nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := m)]
  have h1 : -(4 : ℝ) ^ m / (16 * K ^ 4) = -((4 : ℝ) ^ m * c) := by dsimp [c]; ring
  have h2 : (m : ℝ) * -c = -((m : ℝ) * c) := by ring
  rw [h1, h2]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hm_pow hc.le)

theorem one_le_rscC1 (α β η : ℝ) : 1 ≤ rscC1 α β η := by
  rw [rscC1_apply]
  have hnn : 0 ≤ ∑' m : ℕ, Real.exp (-(4 : ℝ) ^ m / (16 * rscTruncLevel α β η ^ 4)) :=
    tsum_nonneg fun _ ↦ Real.exp_nonneg _
  linarith

theorem rscC1_pos (α β η : ℝ) : 0 < rscC1 α β η :=
  zero_lt_one.trans_le (one_le_rscC1 α β η)

/-- Explicit exponential rate constant `c₂ = α² / (64 K⁴)` in the ACCORD restricted strong
convexity tail bound. -/
noncomputable def rscC2 (α β η : ℝ) : ℝ :=
  α ^ 2 / (64 * rscTruncLevel α β η ^ 4)

theorem rscC2_def : rscC2 = fun α β η ↦ α ^ 2 / (64 * rscTruncLevel α β η ^ 4) := by rfl

@[simp] theorem rscC2_apply (α β η : ℝ) :
    rscC2 α β η = α ^ 2 / (64 * rscTruncLevel α β η ^ 4) := by rfl

theorem rscC2_pos {α β η : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < rscC2 α β η := by
  rw [rscC2_apply]
  have hK := rscTruncLevel_pos (η := η) hα hβ
  positivity

/-- Deterministic restricted strong convexity on the cone `accordRestrictedCone S`: whenever the
uniform Bregman lower bound holds and `√(|S| log p / n) ≤ κ / (8 c₀)`, the Bregman remainder is
at least `(κ / 2) ‖Δ‖_F²` on `accordRestrictedCone S`. -/
theorem accordBregmanError_ge_half_kappa_on_cone
    {n p : ℕ} {SMat ΩStar Δ : Matrix (Fin p) (Fin p) ℝ}
    {S : Finset (Fin p × Fin p)} {κ c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hrsc : κ * Δ.frobNorm ^ 2 -
        c₀ * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * Δ.frobNorm * Δ.entryL1Norm ≤
      accordBregmanError SMat ΩStar Δ)
    (hcone : Δ ∈ accordRestrictedCone S)
    (hsample : Real.sqrt ((S.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) ≤ κ / (8 * c₀)) :
    (κ - 4 * c₀ * Real.sqrt ((S.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))) * Δ.frobNorm ^ 2 ≤
        accordBregmanError SMat ΩStar Δ ∧
      (κ / 2) * Δ.frobNorm ^ 2 ≤ accordBregmanError SMat ΩStar Δ := by
  have hl1 := entryL1Norm_le_sqrt_of_mem_accordRestrictedCone hcone
  have hsqrt_mul : Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * Real.sqrt (S.card : ℝ) =
      Real.sqrt ((S.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
    by_cases hp0 : p = 0
    · subst hp0; simp
    · have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hp0)
      have hnn : 0 ≤ Real.log (p : ℝ) / (n : ℝ) :=
        div_nonneg (Real.log_nonneg hp1) (Nat.cast_nonneg n)
      rw [← Real.sqrt_mul hnn (S.card : ℝ)]
      congr 1; ring
  have hpen : c₀ * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * Δ.frobNorm * Δ.entryL1Norm ≤
      4 * c₀ * Real.sqrt ((S.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) * Δ.frobNorm ^ 2 := by
    have hfac_nn : 0 ≤ c₀ * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * Δ.frobNorm :=
      mul_nonneg (mul_nonneg hc₀.le (Real.sqrt_nonneg _)) (Matrix.frobNorm_nonneg Δ)
    calc c₀ * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * Δ.frobNorm * Δ.entryL1Norm
        ≤ c₀ * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * Δ.frobNorm *
            (4 * Real.sqrt (S.card : ℝ) * Δ.frobNorm) :=
          mul_le_mul_of_nonneg_left hl1 hfac_nn
      _ = 4 * c₀ * (Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * Real.sqrt (S.card : ℝ)) *
            Δ.frobNorm ^ 2 := by ring
      _ = 4 * c₀ * Real.sqrt ((S.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) * Δ.frobNorm ^ 2 := by
          rw [hsqrt_mul]
  have h1 : (κ - 4 * c₀ * Real.sqrt ((S.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))) * Δ.frobNorm ^ 2 ≤
      accordBregmanError SMat ΩStar Δ := by linarith
  refine ⟨h1, ?_⟩
  have h4c : 4 * c₀ * Real.sqrt ((S.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) ≤ κ / 2 := by
    have := mul_le_mul_of_nonneg_left hsample (show 0 ≤ 4 * c₀ by positivity)
    have hrw : 4 * c₀ * (κ / (8 * c₀)) = κ / 2 := by field_simp; ring
    linarith
  have h2 : (κ / 2) * Δ.frobNorm ^ 2 ≤
      (κ - 4 * c₀ * Real.sqrt ((S.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))) * Δ.frobNorm ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Δ.frobNorm)
  exact h2.trans h1

end TruncationAndBregman

section SubgaussianMomentHelpers

/-- Scaling a sub-Gaussian random variable by `c` bounds its variance proxy by `w^2` whenever
`c^2 * v^2 ≤ w^2`. -/
theorem hasSubgaussianMGF_const_mul_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} {v c w : ℝ} (hY : HasSubgaussianMGF Y (v ^ 2).toNNReal μ)
    (hle : c ^ 2 * v ^ 2 ≤ w ^ 2) :
    HasSubgaussianMGF (fun ω ↦ c * Y ω) (w ^ 2).toNNReal μ := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa [mul_assoc] using hY.integrable_exp_mul (t * c)
  · rw [mgf_const_mul c]
    refine (hY.mgf_le (c * t)).trans (Real.exp_le_exp.mpr ?_)
    rw [Real.coe_toNNReal _ (sq_nonneg v), Real.coe_toNNReal _ (sq_nonneg w)]
    have hbd : v ^ 2 * (c * t) ^ 2 ≤ w ^ 2 * t ^ 2 := by
      calc v ^ 2 * (c * t) ^ 2 = (c ^ 2 * v ^ 2) * t ^ 2 := by ring
        _ ≤ w ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg t)
    linarith

/-- Sub-Gaussianity of unstandardized coordinates with variance proxy bounded via the maximum
diagonal variance `M`. -/
theorem hasSubgaussianMGF_coord_of_std
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p : ℕ} {X : Fin n → Ω → Fin p → ℝ} {SigmaStar : Matrix (Fin p) (Fin p) ℝ}
    {σ M : ℝ} (hdiag_pos : ∀ j : Fin p, 0 < SigmaStar j j)
    (hdiag_le : ∀ j : Fin p, SigmaStar j j ≤ M)
    (hsubG : ∀ k : Fin n, ∀ j : Fin p,
      HasSubgaussianMGF (fun ω ↦ X k ω j / Real.sqrt (SigmaStar j j)) (σ ^ 2).toNNReal μ)
    (k : Fin n) (j : Fin p) :
    HasSubgaussianMGF (fun ω ↦ X k ω j) ((|σ| * Real.sqrt M) ^ 2).toNNReal μ := by
  set s := Real.sqrt (SigmaStar j j)
  have hs : 0 < s := Real.sqrt_pos.mpr (hdiag_pos j)
  have hM : 0 ≤ M := (hdiag_pos j).le.trans (hdiag_le j)
  have hbd : s ^ 2 * σ ^ 2 ≤ (|σ| * Real.sqrt M) ^ 2 := by
    rw [Real.sq_sqrt (hdiag_pos j).le, mul_pow, sq_abs, Real.sq_sqrt hM, mul_comm]
    exact mul_le_mul_of_nonneg_left (hdiag_le j) (sq_nonneg σ)
  have h1 := hasSubgaussianMGF_const_mul_sq (hsubG k j) hbd
  rwa [show (fun ω ↦ s * (X k ω j / s)) = fun ω ↦ X k ω j from
    funext fun ω ↦ mul_div_cancel₀ _ hs.ne'] at h1

/-- Integrability of `|⟨x, y⟩|^(2 + η)` under the common law of sub-Gaussian random vectors. -/
theorem integrable_rpow_two_add_of_subgaussian
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p : ℕ} (hn : 1 ≤ n) {ν : Measure (Fin p → ℝ)}
    {X : Fin n → Ω → Fin p → ℝ} (hlaw : ∀ k : Fin n, HasLaw (X k) ν μ)
    {c : ℝ≥0} (hsubG : ∀ j : Fin p, HasSubgaussianMGF (fun ω ↦ X ⟨0, hn⟩ ω j) c μ)
    {η : ℝ} (hη : 0 < η) (y : Fin p → ℝ) :
    Integrable (fun x : Fin p → ℝ ↦ |∑ j : Fin p, x j * y j| ^ (2 + η)) ν := by
  let N : ℕ := Nat.ceil (2 + η) + 1
  have hN_ne : N ≠ 0 := by positivity
  have hN_ge : 2 + η ≤ (N : ℝ) := by
    dsimp only [N]; push_cast; linarith [Nat.le_ceil (2 + η)]
  let U : Ω → ℝ := fun ω ↦ ∑ j : Fin p, X ⟨0, hn⟩ ω j * y j
  have hU_memLp : MemLp U (N : ℝ≥0) μ :=
    memLp_finsetSum Finset.univ fun j _ ↦ ((hsubG j).memLp (N : ℝ≥0)).mul_const (y j)
  have hU_pow : Integrable (fun ω ↦ ‖U ω‖ ^ N) μ := hU_memLp.integrable_norm_pow hN_ne
  have hU_eta : Integrable (fun ω ↦ |U ω| ^ (2 + η)) μ := by
    have hrpow : Continuous fun x : ℝ ↦ |x| ^ (2 + η) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity)
    have haesm : AEStronglyMeasurable (fun ω ↦ |U ω| ^ (2 + η)) μ :=
      (hrpow.measurable.comp_aemeasurable
        hU_memLp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine ((integrable_const (1 : ℝ)).add hU_pow).mono' haesm
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.norm_eq_abs]
    by_cases h1 : |U ω| ≤ 1
    · have hle1 : |U ω| ^ (2 + η) ≤ 1 := Real.rpow_le_one (abs_nonneg _) h1 (by positivity)
      have hpow_nn : 0 ≤ |U ω| ^ N := pow_nonneg (abs_nonneg (U ω)) N
      linarith
    · push Not at h1
      have hleN : |U ω| ^ (2 + η) ≤ |U ω| ^ N := by
        rw [← Real.rpow_natCast |U ω| N]
        exact Real.rpow_le_rpow_of_exponent_le h1.le hN_ge
      linarith
  let g : (Fin p → ℝ) → ℝ := fun x ↦ |∑ j : Fin p, x j * y j| ^ (2 + η)
  have hg_cont : Continuous g :=
    (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_apply j).mul continuous_const).abs.rpow_const fun _ ↦ Or.inr (by positivity)
  rw [← (hlaw ⟨0, hn⟩).map_eq,
    integrable_map_measure hg_cont.measurable.aestronglyMeasurable (hlaw ⟨0, hn⟩).aemeasurable]
  exact hU_eta

/-- Positive definiteness of both `SigmaStar` and `ΘStar` together with `ΘStar * SigmaStar = 1`
and `α ≤ dotProduct y (SigmaStar *ᵥ y)` on the unit sphere, derived from the covariance identity,
`SigmaStar = ΘStar⁻¹`, sub-Gaussian coordinates, and uniform lower bound `α > 0` on second
moments. -/
theorem posDef_cov_and_prec_of_second_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) {ν : Measure (Fin p → ℝ)}
    {X : Fin n → Ω → Fin p → ℝ} (hlaw : ∀ k : Fin n, HasLaw (X k) ν μ)
    {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hcov : ∀ k : Fin n, ∀ i j : Fin p, ∫ ω, X k ω i * X k ω j ∂μ = SigmaStar i j)
    (hSigma : SigmaStar = ΘStar⁻¹)
    {σ α : ℝ} (hα : 0 < α)
    (hsubG : ∀ k : Fin n, ∀ j : Fin p,
      HasSubgaussianMGF (fun ω ↦ X k ω j / Real.sqrt (SigmaStar j j)) (σ ^ 2).toNNReal μ)
    (hmom2 : ∀ y : Fin p → ℝ, (∑ j : Fin p, y j ^ 2 = 1) →
      α ≤ ∫ x, (∑ j : Fin p, x j * y j) ^ 2 ∂ν) :
    (∀ j : Fin p, α ≤ SigmaStar j j) ∧
      (∀ y : Fin p → ℝ, (∑ j : Fin p, y j ^ 2 = 1) → α ≤ dotProduct y (SigmaStar *ᵥ y)) ∧
      SigmaStar.PosDef ∧ ΘStar.PosDef ∧ ΘStar * SigmaStar = 1 := by
  have hdiag_ge : ∀ j : Fin p, α ≤ SigmaStar j j := fun j ↦ by
    let y : Fin p → ℝ := Pi.single j 1
    have hy : ∑ l : Fin p, y l ^ 2 = 1 := by
      rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [y, Pi.single_eq_of_ne hlj]) (by simp)]
      simp [y]
    have h1 := hmom2 y hy
    have hf_cont : Continuous (fun x : Fin p → ℝ ↦ (∑ l : Fin p, x l * y l) ^ 2) := by fun_prop
    rw [← (hlaw ⟨0, hn⟩).integral_comp hf_cont.measurable.aestronglyMeasurable] at h1
    have heq : (fun ω ↦ (∑ l : Fin p, X ⟨0, hn⟩ ω l * y l) ^ 2) =
        fun ω ↦ X ⟨0, hn⟩ ω j * X ⟨0, hn⟩ ω j := by
      funext ω
      rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [y, Pi.single_eq_of_ne hlj]) (by simp)]
      simp [y, sq]
    change α ≤ ∫ ω, (∑ l : Fin p, X ⟨0, hn⟩ ω l * y l) ^ 2 ∂μ at h1
    rwa [heq, hcov ⟨0, hn⟩ j j] at h1
  have hdiag_pos : ∀ j : Fin p, 0 < SigmaStar j j := fun j ↦ hα.trans_le (hdiag_ge j)
  let M : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
  have hdiag_le : ∀ j : Fin p, SigmaStar j j ≤ M := fun j ↦
    Finset.le_sup' (fun i ↦ SigmaStar i i) (Finset.mem_univ j)
  have hX_subG : ∀ j : Fin p,
      HasSubgaussianMGF (fun ω ↦ X ⟨0, hn⟩ ω j) ((|σ| * Real.sqrt M) ^ 2).toNNReal μ :=
    fun j ↦ hasSubgaussianMGF_coord_of_std hdiag_pos hdiag_le hsubG ⟨0, hn⟩ j
  have hint_prod : ∀ i j : Fin p, Integrable (fun ω ↦ X ⟨0, hn⟩ ω i * X ⟨0, hn⟩ ω j) μ := by
    intro i j
    have hi : MemLp (fun ω ↦ X ⟨0, hn⟩ ω i) 2 μ := by simpa using (hX_subG i).memLp 2
    have hj : MemLp (fun ω ↦ X ⟨0, hn⟩ ω j) 2 μ := by simpa using (hX_subG j).memLp 2
    exact hi.integrable_mul hj
  have hquad_eq : ∀ y : Fin p → ℝ,
      ∫ x, (∑ j : Fin p, x j * y j) ^ 2 ∂ν = dotProduct y (SigmaStar *ᵥ y) := fun y ↦ by
    have hf_cont : Continuous (fun x : Fin p → ℝ ↦ (∑ j : Fin p, x j * y j) ^ 2) := by fun_prop
    rw [← (hlaw ⟨0, hn⟩).integral_comp hf_cont.measurable.aestronglyMeasurable]
    change ∫ ω, (∑ j : Fin p, X ⟨0, hn⟩ ω j * y j) ^ 2 ∂μ = _
    have hexp : (fun ω ↦ (∑ j : Fin p, X ⟨0, hn⟩ ω j * y j) ^ 2) =
        fun ω ↦ ∑ i : Fin p, ∑ j : Fin p, (y i * y j) * (X ⟨0, hn⟩ ω i * X ⟨0, hn⟩ ω j) := by
      funext ω; simp only [sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hint_prod i j).const_mul _]
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hint_prod i j).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, hcov ⟨0, hn⟩ i j]; ring
  have hunit_eig : ∀ y : Fin p → ℝ, (∑ j : Fin p, y j ^ 2 = 1) →
      α ≤ dotProduct y (SigmaStar *ᵥ y) := fun y hy ↦ (hmom2 y hy).trans_eq (hquad_eq y)
  have hSig_herm : SigmaStar.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial]
    rw [← hcov ⟨0, hn⟩ j i, ← hcov ⟨0, hn⟩ i j]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
  have hSig_pd : SigmaStar.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hSig_herm, fun v hv ↦ ?_⟩
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
    have hSv : 0 < ∑ j : Fin p, v j ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
    set r := Real.sqrt (∑ j : Fin p, v j ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hSv
    let y : Fin p → ℝ := r⁻¹ • v
    have hy : ∑ j : Fin p, y j ^ 2 = 1 := by
      simp only [y, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow]
      rw [Real.sq_sqrt hSv.le, inv_mul_cancel₀ hSv.ne']
    have h1 := hunit_eig y hy
    have h2 : dotProduct y (SigmaStar *ᵥ y) = r⁻¹ ^ 2 * dotProduct v (SigmaStar *ᵥ v) := by
      simp only [y, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    rw [h2] at h1
    have hr2 : 0 < r⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hr)
    change 0 < v ⬝ᵥ SigmaStar *ᵥ v
    by_contra hnp
    have : r⁻¹ ^ 2 * (v ⬝ᵥ SigmaStar *ᵥ v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr2.le (not_lt.mp hnp)
    linarith
  rcases Matrix.nonsing_inv_cancel_or_zero ΘStar with ⟨hL, hR⟩ | hzero
  · let _ : Invertible ΘStar := ⟨ΘStar⁻¹, hL, hR⟩
    have hΘ_eq : ΘStar = SigmaStar⁻¹ := by rw [hSigma, Matrix.inv_inv_of_invertible ΘStar]
    exact ⟨hdiag_ge, hunit_eig, hSig_pd, hΘ_eq ▸ hSig_pd.inv, hSigma ▸ hR⟩
  · exfalso
    have h0 : SigmaStar ⟨0, hp⟩ ⟨0, hp⟩ = 0 := by rw [hSigma, hzero, Matrix.zero_apply]
    linarith [hdiag_pos ⟨0, hp⟩]

/-- Pulls a nonnegative scalar factor out of `sSup` over a nonempty bounded-above image. -/
theorem csSup_const_mul_image {ι : Type*} {S : Set ι} (hne : S.Nonempty)
    {u : ι → ℝ} (hu : BddAbove (u '' S)) {c : ℝ} (hc : 0 ≤ c) :
    sSup ((fun x ↦ c * u x) '' S) = c * sSup (u '' S) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · obtain ⟨x₀, hx₀⟩ := hne
    have himg : ((fun x ↦ (0 : ℝ) * u x) '' S) = {0} := by
      ext v; simp only [zero_mul, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨_, _, h⟩; exact h.symm, fun hv ↦ ⟨x₀, hx₀, hv.symm⟩⟩
    rw [himg, csSup_singleton, zero_mul]
  · obtain ⟨B, hB⟩ := hu
    have hup : BddAbove ((fun x ↦ c * u x) '' S) :=
      ⟨c * B, by
        rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hB ⟨x, hx, rfl⟩) hc_pos.le⟩
    apply le_antisymm
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup ⟨B, hB⟩ ⟨x, hx, rfl⟩) hc_pos.le
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (le_div_iff₀' hc_pos).mpr (le_csSup hup ⟨x, hx, rfl⟩)

/-- Lifts a uniform lower bound on truncated unit-vector empirical quadratic forms to the
empirical ACCORD Bregman remainder. -/
theorem bregman_ge_of_unit_quadTrunc_ge
    {n p : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin p) ℝ)
    {ΩStar Δ : Matrix (Fin p) (Fin p) ℝ} (hΩ : ΩStar ∈ accordDom p)
    (hΩΔ : ΩStar + Δ ∈ accordDom p) {α K coeff c₀ : ℝ}
    (_hK : 0 < K) (hcoeff_nn : 0 ≤ coeff)
    (hcoeff_le : coeff ≤ 2 * c₀ * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)))
    (hunit : ∀ y : Fin p → ℝ, (∑ j : Fin p, y j ^ 2 = 1) →
      α / 4 - coeff * (∑ j : Fin p, |y j|) ≤
        (1 / (n : ℝ)) * ∑ k : Fin n, quadTrunc K (∑ j : Fin p, X k j * y j)) :
    rscKappa α * Δ.frobNorm ^ 2 -
        c₀ * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * Δ.frobNorm * Δ.entryL1Norm ≤
      accordBregmanError (TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)) ΩStar Δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let t : Fin p → ℝ := fun i ↦ Real.sqrt (∑ j : Fin p, Δ i j ^ 2)
  let l : Fin p → ℝ := fun i ↦ ∑ j : Fin p, |Δ i j|
  have ht_nn : ∀ i : Fin p, 0 ≤ t i := fun _ ↦ Real.sqrt_nonneg _
  have hl_nn : ∀ i : Fin p, 0 ≤ l i := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have ht_sq : ∀ i : Fin p, t i ^ 2 = ∑ j : Fin p, Δ i j ^ 2 := fun i ↦
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hrow : ∀ i : Fin p,
      (α / 4) * t i ^ 2 - coeff * (t i * l i) ≤
        (1 / (n : ℝ)) * ∑ k : Fin n, (∑ j : Fin p, X k j * Δ i j) ^ 2 := fun i ↦ by
    rcases eq_or_lt_of_le (ht_nn i) with ht0 | ht_pos
    · rw [← ht0]; norm_num
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · let yi : Fin p → ℝ := fun j ↦ Δ i j / t i
      have hyi2 : ∑ j : Fin p, yi j ^ 2 = 1 := by
        simp only [yi, div_pow, ← Finset.sum_div, ← ht_sq i]
        exact div_self (pow_ne_zero 2 ht_pos.ne')
      have hyi1 : ∑ j : Fin p, |yi j| = l i / t i := by
        simp only [yi, abs_div, abs_of_pos ht_pos, ← Finset.sum_div, l]
      have hu := mul_le_mul_of_nonneg_left (hunit yi hyi2) (sq_nonneg (t i))
      have hlhs : t i ^ 2 * (α / 4 - coeff * ∑ j : Fin p, |yi j|) =
          (α / 4) * t i ^ 2 - coeff * (t i * l i) := by
        rw [hyi1]; field_simp [ht_pos.ne']
      have hrhs :
          t i ^ 2 * ((1 / (n : ℝ)) * ∑ k : Fin n, quadTrunc K (∑ j : Fin p, X k j * yi j)) ≤
          (1 / (n : ℝ)) * ∑ k : Fin n, (∑ j : Fin p, X k j * Δ i j) ^ 2 := by
        rw [mul_left_comm (t i ^ 2) (1 / (n : ℝ)), Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
        rw [← quadTrunc_mul (t i) K]
        have hlin : t i * ∑ j : Fin p, X k j * yi j = ∑ j : Fin p, X k j * Δ i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [yi]; field_simp [ht_pos.ne']
        rw [hlin]
        exact quadTrunc_le_sq_left (t i * K) _
      linarith
  have hsum_rows := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin p))) ↦ hrow i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_rows
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)] at hsum_rows
  have hbreg := accordBregmanError_sampleSecondMoment_ge hn X hΩ hΩΔ
  have hsum_t2 : ∑ i : Fin p, t i ^ 2 = Δ.frobNorm ^ 2 := by
    simp_rw [ht_sq, Matrix.frobNorm_sq_eq_sum_sq]
  have hcs : ∑ i : Fin p, t i * l i ≤ Δ.frobNorm * Δ.entryL1Norm := by
    calc ∑ i : Fin p, t i * l i
        ≤ Real.sqrt (∑ i : Fin p, t i ^ 2) * Real.sqrt (∑ i : Fin p, l i ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ t l
      _ = Δ.frobNorm * Real.sqrt (∑ i : Fin p, l i ^ 2) := by
          rw [hsum_t2, Real.sqrt_sq (Matrix.frobNorm_nonneg Δ)]
      _ ≤ Δ.frobNorm * Δ.entryL1Norm := by
          refine mul_le_mul_of_nonneg_left ?_ (Matrix.frobNorm_nonneg Δ)
          have hl1 : Δ.entryL1Norm = ∑ i : Fin p, l i := by rw [Matrix.entryL1Norm_def]
          rw [hl1]
          exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ hl_nn i,
            Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hl_nn i⟩
  have hpen : (coeff / 2) * (∑ i : Fin p, t i * l i) ≤
      c₀ * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * Δ.frobNorm * Δ.entryL1Norm := by
    calc (coeff / 2) * (∑ i : Fin p, t i * l i)
        ≤ (coeff / 2) * (Δ.frobNorm * Δ.entryL1Norm) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ (c₀ * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) * (Δ.frobNorm * Δ.entryL1Norm) :=
          mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg (Matrix.frobNorm_nonneg Δ) (Matrix.entryL1Norm_nonneg Δ))
      _ = c₀ * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * Δ.frobNorm * Δ.entryL1Norm := by ring
  have hhalf : (1 / 2 : ℝ) * ((1 / (n : ℝ)) *
      ∑ k : Fin n, ∑ i : Fin p, (∑ j : Fin p, X k j * Δ i j) ^ 2) =
      (1 / (2 * (n : ℝ))) *
        ∑ k : Fin n, ∑ i : Fin p, (∑ j : Fin p, X k j * Δ i j) ^ 2 := by ring
  rw [rscKappa_apply, ← hsum_t2]
  linarith [mul_le_mul_of_nonneg_left hsum_rows (show (0 : ℝ) ≤ 1 / 2 by norm_num)]

end SubgaussianMomentHelpers

end Papers.arxiv_2412_11554

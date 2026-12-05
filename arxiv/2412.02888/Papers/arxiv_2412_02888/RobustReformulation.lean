module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Fogg, Jaime Ortiz, Ivan Pocrnić, J. A.
   Julian Hall, Gregor Gorjanc, "Robust Optimal Contribution Selection", arXiv:2412.02888,
   https://arxiv.org/abs/2412.02888. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.DomeMinimization
public import PaperLib.Optimization.Conic.SProcedure
public import PaperLib.Optimization.Conic.SecondOrderCone
public import Papers.arxiv_2412_02888.StandardOCS

/-!
# Robust Optimal Contribution Selection: Inner KKT, Outer Square-Root, and SOCP Forms

This module formalizes Sections 2, 2.2, and 3 of *Robust Optimal Contribution Selection*
(`arXiv:2412.02888`):

1. **Quadratic uncertainty ellipsoid**: `uncertaintySet`, bridged directly to
   `Matrix.quadraticEllipsoid` (`mem_uncertaintySet_iff_mem_quadraticEllipsoid`), together with
   convexity, closedness, and compactness (`isCompact_uncertaintySet`).
2. **Inner worst-case breeding-value problem (`eq:rocs-inner-problem`) and KKT analysis
   (`eq:RobKKT1`–`eq:RobKKT5`)**: `InnerKKT`, closed-form minimizer `innerMinimizer`, KKT
   existence and uniqueness (`innerKKT_innerMinimizer`, `eq_innerMinimizer_of_innerKKT`), KKT
   sufficiency (`isLeast_inner_of_innerKKT`), global inner optimality
   (`isLeast_inner_uncertaintySet`), and reduction to `Optimization.ballLinearMinVal`.
3. **Outer square-root reformulation (`eq:robust-ocs-sqrt`)**: `robustOcsSqrtObj`, exact
   bilevel equivalence (`bilevelObj_eq_robustOcsSqrtObj`), `κ = 0` reduction to standard OCS,
   concavity (`concaveOn_robustOcsSqrtObj`), strict concavity (`strictConcaveOn_robustOcsSqrtObj`),
   and existence and uniqueness of the robust OCS optimum (`existsUnique_isRobustOCSOptimal`).
4. **Direct second-order conic optimization (`eq:robust-ocs-conic`)**: `conicObj`,
   `IsConicFeasible`, exact Lorentz cone membership via `ProperCone.secondOrderCone`, and exact
   epigraphic equivalence (`isRobustOCSOptimal_iff_isConicOptimal`,
   `sSup_conicObj_eq_sSup_robustOcsSqrtObj`).

## Main declarations

- `Papers.arxiv_2412_02888.uncertaintySet`, `Papers.arxiv_2412_02888.InnerKKT`,
  `Papers.arxiv_2412_02888.innerMinimizer`.
- `Papers.arxiv_2412_02888.isLeast_inner_uncertaintySet`,
  `Papers.arxiv_2412_02888.innerKKT_innerMinimizer`,
  `Papers.arxiv_2412_02888.eq_innerMinimizer_of_innerKKT`,
  `Papers.arxiv_2412_02888.isLeast_inner_of_innerKKT`.
- `Papers.arxiv_2412_02888.robustOcsSqrtObj`, `Papers.arxiv_2412_02888.IsRobustOCSOptimal`,
  `Papers.arxiv_2412_02888.bilevelObj_eq_robustOcsSqrtObj`,
  `Papers.arxiv_2412_02888.concaveOn_robustOcsSqrtObj`,
  `Papers.arxiv_2412_02888.strictConcaveOn_robustOcsSqrtObj`,
  `Papers.arxiv_2412_02888.existsUnique_isRobustOCSOptimal`.
- `Papers.arxiv_2412_02888.conicObj`, `Papers.arxiv_2412_02888.IsConicFeasible`,
  `Papers.arxiv_2412_02888.IsConicOptimal`,
  `Papers.arxiv_2412_02888.isConicFeasible_iff_mem_secondOrderCone`,
  `Papers.arxiv_2412_02888.isRobustOCSOptimal_iff_isConicOptimal`,
  `Papers.arxiv_2412_02888.sSup_conicObj_eq_sSup_robustOcsSqrtObj`.

## Source correspondence

- `\label{eq:rocs-inner-problem}`: `uncertaintySet`, `isLeast_inner_uncertaintySet`.
- `\label{eq:RobKKT1}`, `\label{eq:RobKKT4}`, `\label{eq:RobKKT5}`: `InnerKKT`,
  `innerMinimizer`, `innerKKT_innerMinimizer`, `eq_innerMinimizer_of_innerKKT`,
  `isLeast_inner_of_innerKKT`.
- `\label{eq:robust-ocs-sqrt}`: `robustOcsSqrtObj`, `bilevelObj_eq_robustOcsSqrtObj`,
  `IsRobustOCSOptimal`, `existsUnique_isRobustOCSOptimal`.
- `\label{eq:robust-ocs-conic}`: `conicObj`, `IsConicFeasible`, `IsConicOptimal`,
  `isConicFeasible_iff_mem_secondOrderCone`, `isRobustOCSOptimal_iff_isConicOptimal`,
  `sSup_conicObj_eq_sSup_robustOcsSqrtObj`.
-/

@[expose] public section

namespace Papers.arxiv_2412_02888

open Matrix
open scoped InnerProductSpace

section FactorizationHelpers

private lemma isSymm_of_posSemidef {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    A.IsSymm := by
  ext i j
  simpa [Matrix.conjTranspose] using congr_fun (congr_fun hA.isHermitian.eq i) j

private lemma exists_factor_mul_transpose_self {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) : ∃ E : Matrix ι ι ℝ, A = E * Eᵀ := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hAf : (A.submatrix e.symm e.symm).PosSemidef := hA.submatrix e.symm
  obtain ⟨L, -, -, hL⟩ := hAf.exists_isLowerTriangular_mul_transpose_self
  refine ⟨L.submatrix e e, ?_⟩
  have hmul : L.submatrix e e * (L.submatrix e e)ᵀ = (L * Lᵀ).submatrix e e := by
    rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul_equiv L Lᵀ e e e]
  rw [hmul, ← hL]
  ext i j
  simp

private lemma isUnit_of_posDef_eq_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : A = E * Eᵀ) : IsUnit E.det := by
  have hdet : E.det ≠ 0 := by
    intro h0
    have hAdet : A.det = 0 := by rw [hE, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul]
    exact hA.det_pos.ne' hAdet
  exact isUnit_iff_ne_zero.mpr hdet

private lemma dotProduct_mulVec_eq_norm_sq_transpose {ι : Type*} [Fintype ι]
    {A E : Matrix ι ι ℝ} (hE : A = E * Eᵀ) (w : ι → ℝ) :
    w ⬝ᵥ (A *ᵥ w) = ‖WithLp.toLp 2 (Eᵀ *ᵥ w)‖ ^ 2 := by
  have hquad : w ⬝ᵥ (A *ᵥ w) = (Eᵀ *ᵥ w) ⬝ᵥ (Eᵀ *ᵥ w) := by
    rw [hE, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hquad, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

private lemma inv_dotProduct_mulVec_eq_norm_sq_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : A = E * Eᵀ) (d : ι → ℝ) :
    d ⬝ᵥ (A⁻¹ *ᵥ d) = ‖WithLp.toLp 2 (E⁻¹ *ᵥ d)‖ ^ 2 := by
  have hEu : IsUnit E.det := isUnit_of_posDef_eq_mul_transpose hA hE
  have hETu : IsUnit Eᵀ.det := by rwa [Matrix.det_transpose]
  have hAinv : A⁻¹ = (E⁻¹)ᵀ * E⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc A * ((E⁻¹)ᵀ * E⁻¹)
        = E * (Eᵀ * (Eᵀ)⁻¹) * E⁻¹ := by
          rw [hE, Matrix.transpose_nonsing_inv]; simp only [Matrix.mul_assoc]
      _ = E * 1 * E⁻¹ := by rw [Matrix.mul_nonsing_inv Eᵀ hETu]
      _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv E hEu]
  have hquad : d ⬝ᵥ (A⁻¹ *ᵥ d) = (E⁻¹ *ᵥ d) ⬝ᵥ (E⁻¹ *ᵥ d) := by
    rw [hAinv, ← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hquad, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

private lemma dotProduct_eq_inner_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : A = E * Eᵀ) (w d : ι → ℝ) :
    w ⬝ᵥ d = ⟪WithLp.toLp 2 (Eᵀ *ᵥ w), WithLp.toLp 2 (E⁻¹ *ᵥ d)⟫_ℝ := by
  have hEu : IsUnit E.det := isUnit_of_posDef_eq_mul_transpose hA hE
  have hinner : ⟪WithLp.toLp 2 (Eᵀ *ᵥ w), WithLp.toLp 2 (E⁻¹ *ᵥ d)⟫_ℝ =
      (Eᵀ *ᵥ w) ⬝ᵥ (E⁻¹ *ᵥ d) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner, Matrix.mulVec_transpose, ← dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv E hEu, one_mulVec]

end FactorizationHelpers

section UncertaintySet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic uncertainty ellipsoid
`{mu | (mu - muBar) ⬝ᵥ (Omega⁻¹ *ᵥ (mu - muBar)) ≤ kappa ^ 2}`. -/
def uncertaintySet (muBar : ι → ℝ) (Omega : Matrix ι ι ℝ) (kappa : ℝ) : Set (ι → ℝ) :=
  {mu | (mu - muBar) ⬝ᵥ (Omega⁻¹ *ᵥ (mu - muBar)) ≤ kappa ^ 2}

/-- Definitional equality for `uncertaintySet`. -/
theorem uncertaintySet_def (muBar : ι → ℝ) (Omega : Matrix ι ι ℝ) (kappa : ℝ) :
    uncertaintySet muBar Omega kappa =
      {mu | (mu - muBar) ⬝ᵥ (Omega⁻¹ *ᵥ (mu - muBar)) ≤ kappa ^ 2} := rfl

/-- Membership characterization for `uncertaintySet`. -/
@[simp, grind =]
theorem mem_uncertaintySet_iff {muBar mu : ι → ℝ} {Omega : Matrix ι ι ℝ} {kappa : ℝ} :
    mu ∈ uncertaintySet muBar Omega kappa ↔
      (mu - muBar) ⬝ᵥ (Omega⁻¹ *ᵥ (mu - muBar)) ≤ kappa ^ 2 := Iff.rfl

/-- The nominal EBV vector `muBar` always belongs to `uncertaintySet muBar Omega kappa`. -/
theorem center_mem_uncertaintySet (muBar : ι → ℝ) (Omega : Matrix ι ι ℝ) (kappa : ℝ) :
    muBar ∈ uncertaintySet muBar Omega kappa := by
  simp only [mem_uncertaintySet_iff, sub_self, mulVec_zero, dotProduct_zero]
  exact sq_nonneg kappa

private lemma smul_inv_eq_inv_smul_inv {c : ℝ} (hc : c ≠ 0) {Omega : Matrix ι ι ℝ}
    (hOmega : Omega.PosDef) : (c • Omega)⁻¹ = c⁻¹ • Omega⁻¹ := by
  have hdet : IsUnit Omega.det := (Matrix.isUnit_iff_isUnit_det Omega).mp hOmega.isUnit
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv Omega hdet]

/-- Bridge identifying `uncertaintySet muBar Omega kappa` with `Matrix.quadraticEllipsoid` for
`0 < kappa` and positive definite `Omega`. -/
theorem mem_uncertaintySet_iff_mem_quadraticEllipsoid {muBar mu : ι → ℝ} {Omega : Matrix ι ι ℝ}
    (hOmega : Omega.PosDef) {kappa : ℝ} (hkappa : 0 < kappa) :
    mu ∈ uncertaintySet muBar Omega kappa ↔
      WithLp.toLp 2 mu ∈
        Matrix.quadraticEllipsoid (WithLp.toLp 2 muBar) (kappa ^ 2 • Omega) := by
  have hk2 : kappa ^ 2 ≠ 0 := pow_ne_zero 2 hkappa.ne'
  rw [mem_uncertaintySet_iff, Matrix.mem_quadraticEllipsoid_iff_dotProduct,
    smul_inv_eq_inv_smul_inv hk2 hOmega]
  have hsub : (WithLp.toLp 2 mu - WithLp.toLp 2 muBar).ofLp = mu - muBar := rfl
  rw [hsub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    inv_mul_le_iff₀ (sq_pos_of_pos hkappa), mul_one]

/-- When `kappa = 0` and `Omega.PosDef`, `uncertaintySet muBar Omega 0 = {muBar}`. -/
theorem uncertaintySet_zero_eq_singleton (muBar : ι → ℝ) {Omega : Matrix ι ι ℝ}
    (hOmega : Omega.PosDef) : uncertaintySet muBar Omega 0 = {muBar} := by
  ext mu
  rw [mem_uncertaintySet_iff, Set.mem_singleton_iff, sq, mul_zero]
  constructor
  · intro hle
    by_contra hne
    have hinv : Omega⁻¹.PosDef := hOmega.inv
    have hpos : 0 < (mu - muBar) ⬝ᵥ (Omega⁻¹ *ᵥ (mu - muBar)) := by
      simpa using hinv.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith
  · rintro rfl
    simp

/-- For `Omega.PosDef` and any `kappa : ℝ`, `uncertaintySet muBar Omega kappa` is convex. -/
theorem convex_uncertaintySet (muBar : ι → ℝ) {Omega : Matrix ι ι ℝ} (hOmega : Omega.PosDef)
    (kappa : ℝ) : Convex ℝ (uncertaintySet muBar Omega kappa) := by
  rcases lt_trichotomy kappa 0 with hk | rfl | hk
  · have heq : uncertaintySet muBar Omega kappa = uncertaintySet muBar Omega (-kappa) := by
      ext mu; simp [uncertaintySet]
    rw [heq]
    have hpos : 0 < -kappa := neg_pos.mpr hk
    have hpre : uncertaintySet muBar Omega (-kappa) =
        (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ⁻¹'
          Matrix.quadraticEllipsoid (WithLp.toLp 2 muBar) ((-kappa) ^ 2 • Omega) := by
      ext mu; exact mem_uncertaintySet_iff_mem_quadraticEllipsoid hOmega hpos
    rw [hpre]
    exact (Matrix.convex_quadraticEllipsoid (WithLp.toLp 2 muBar)
      (hOmega.smul (sq_pos_of_pos hpos))).linear_preimage
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap
  · rw [uncertaintySet_zero_eq_singleton muBar hOmega]
    exact convex_singleton muBar
  · have hpre : uncertaintySet muBar Omega kappa =
        (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ⁻¹'
          Matrix.quadraticEllipsoid (WithLp.toLp 2 muBar) (kappa ^ 2 • Omega) := by
      ext mu; exact mem_uncertaintySet_iff_mem_quadraticEllipsoid hOmega hk
    rw [hpre]
    exact (Matrix.convex_quadraticEllipsoid (WithLp.toLp 2 muBar)
      (hOmega.smul (sq_pos_of_pos hk))).linear_preimage
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap

/-- For `Omega.PosDef` and any `kappa : ℝ`, `uncertaintySet muBar Omega kappa` is compact. -/
theorem isCompact_uncertaintySet (muBar : ι → ℝ) {Omega : Matrix ι ι ℝ} (hOmega : Omega.PosDef)
    (kappa : ℝ) : IsCompact (uncertaintySet muBar Omega kappa) := by
  rcases lt_trichotomy kappa 0 with hk | rfl | hk
  · have heq : uncertaintySet muBar Omega kappa = uncertaintySet muBar Omega (-kappa) := by
      ext mu; simp [uncertaintySet]
    rw [heq]
    have hpos : 0 < -kappa := neg_pos.mpr hk
    have himg : uncertaintySet muBar Omega (-kappa) =
        WithLp.ofLp '' Matrix.quadraticEllipsoid (WithLp.toLp 2 muBar) ((-kappa) ^ 2 • Omega) := by
      ext mu
      constructor
      · intro hmu
        exact ⟨WithLp.toLp 2 mu, (mem_uncertaintySet_iff_mem_quadraticEllipsoid hOmega hpos).mp hmu,
          rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact (mem_uncertaintySet_iff_mem_quadraticEllipsoid hOmega hpos).mpr hx
    rw [himg]
    exact (Matrix.isCompact_quadraticEllipsoid (WithLp.toLp 2 muBar)
      (hOmega.smul (sq_pos_of_pos hpos))).image (EuclideanSpace.equiv ι ℝ).continuous
  · rw [uncertaintySet_zero_eq_singleton muBar hOmega]
    exact isCompact_singleton
  · have himg : uncertaintySet muBar Omega kappa =
        WithLp.ofLp '' Matrix.quadraticEllipsoid (WithLp.toLp 2 muBar) (kappa ^ 2 • Omega) := by
      ext mu
      constructor
      · intro hmu
        exact ⟨WithLp.toLp 2 mu, (mem_uncertaintySet_iff_mem_quadraticEllipsoid hOmega hk).mp hmu,
          rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact (mem_uncertaintySet_iff_mem_quadraticEllipsoid hOmega hk).mpr hx
    rw [himg]
    exact (Matrix.isCompact_quadraticEllipsoid (WithLp.toLp 2 muBar)
      (hOmega.smul (sq_pos_of_pos hk))).image (EuclideanSpace.equiv ι ℝ).continuous

end UncertaintySet

section InnerProblem

variable {ι : Type*} [Fintype ι]

/-- Karush–Kuhn–Tucker optimality conditions for the inner worst-case breeding-value problem
over `uncertaintySet muBar Omega kappa`. -/
def InnerKKT [DecidableEq ι] (muBar : ι → ℝ) (Omega : Matrix ι ι ℝ) (kappa : ℝ)
    (w mu : ι → ℝ) (rho : ℝ) : Prop :=
  w + (2 * rho) • (Omega⁻¹ *ᵥ (mu - muBar)) = 0 ∧
    (mu - muBar) ⬝ᵥ (Omega⁻¹ *ᵥ (mu - muBar)) ≤ kappa ^ 2 ∧
    0 ≤ rho ∧
    rho * (kappa ^ 2 - (mu - muBar) ⬝ᵥ (Omega⁻¹ *ᵥ (mu - muBar))) = 0

/-- Definitional equality for `InnerKKT`. -/
theorem innerKKT_def [DecidableEq ι] (muBar : ι → ℝ) (Omega : Matrix ι ι ℝ) (kappa : ℝ)
    (w mu : ι → ℝ) (rho : ℝ) :
    InnerKKT muBar Omega kappa w mu rho =
      (w + (2 * rho) • (Omega⁻¹ *ᵥ (mu - muBar)) = 0 ∧
        (mu - muBar) ⬝ᵥ (Omega⁻¹ *ᵥ (mu - muBar)) ≤ kappa ^ 2 ∧
        0 ≤ rho ∧
        rho * (kappa ^ 2 - (mu - muBar) ⬝ᵥ (Omega⁻¹ *ᵥ (mu - muBar))) = 0) := rfl

/-- Logical characterization of `InnerKKT`. -/
@[simp, grind =]
theorem innerKKT_iff [DecidableEq ι] {muBar : ι → ℝ} {Omega : Matrix ι ι ℝ} {kappa : ℝ}
    {w mu : ι → ℝ} {rho : ℝ} :
    InnerKKT muBar Omega kappa w mu rho ↔
      w + (2 * rho) • (Omega⁻¹ *ᵥ (mu - muBar)) = 0 ∧
        (mu - muBar) ⬝ᵥ (Omega⁻¹ *ᵥ (mu - muBar)) ≤ kappa ^ 2 ∧
        0 ≤ rho ∧
        rho * (kappa ^ 2 - (mu - muBar) ⬝ᵥ (Omega⁻¹ *ᵥ (mu - muBar))) = 0 := Iff.rfl

/-- Closed-form inner worst-case breeding-value vector
`muBar - (kappa / √(w ⬝ᵥ (Omega *ᵥ w))) • (Omega *ᵥ w)`. -/
noncomputable def innerMinimizer (muBar : ι → ℝ) (Omega : Matrix ι ι ℝ) (kappa : ℝ)
    (w : ι → ℝ) : ι → ℝ :=
  muBar - (kappa / Real.sqrt (w ⬝ᵥ (Omega *ᵥ w))) • (Omega *ᵥ w)

/-- Definitional equality for `innerMinimizer`. -/
theorem innerMinimizer_def (muBar : ι → ℝ) (Omega : Matrix ι ι ℝ) (kappa : ℝ) (w : ι → ℝ) :
    innerMinimizer muBar Omega kappa w =
      muBar - (kappa / Real.sqrt (w ⬝ᵥ (Omega *ᵥ w))) • (Omega *ᵥ w) := rfl

/-- At `w = 0`, `innerMinimizer` reduces to `muBar`. -/
@[simp, grind =]
theorem innerMinimizer_zero_w (muBar : ι → ℝ) (Omega : Matrix ι ι ℝ) (kappa : ℝ) :
    innerMinimizer muBar Omega kappa 0 = muBar := by
  simp [innerMinimizer_def]

/-- At `kappa = 0`, `innerMinimizer` reduces to `muBar`. -/
@[simp, grind =]
theorem innerMinimizer_zero_kappa (muBar : ι → ℝ) (Omega : Matrix ι ι ℝ) (w : ι → ℝ) :
    innerMinimizer muBar Omega 0 w = muBar := by
  simp [innerMinimizer_def]

/-- Whenever `Omega.PosDef`, `innerMinimizer muBar Omega kappa w` lies in
`uncertaintySet muBar Omega kappa`. -/
theorem innerMinimizer_mem_uncertaintySet [DecidableEq ι] (muBar : ι → ℝ) {Omega : Matrix ι ι ℝ}
    (hOmega : Omega.PosDef) (kappa : ℝ) (w : ι → ℝ) :
    innerMinimizer muBar Omega kappa w ∈ uncertaintySet muBar Omega kappa := by
  rw [mem_uncertaintySet_iff, innerMinimizer_def, sub_sub_cancel_left]
  by_cases hw : w = 0
  · simp [hw, sq_nonneg kappa]
  · have hq_pos : 0 < w ⬝ᵥ (Omega *ᵥ w) := by simpa using hOmega.dotProduct_mulVec_pos hw
    have hdet : IsUnit Omega.det := (Matrix.isUnit_iff_isUnit_det Omega).mp hOmega.isUnit
    have hinv : Omega⁻¹ *ᵥ (Omega *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Omega hdet, one_mulVec]
    have hquad : (-( (kappa / Real.sqrt (w ⬝ᵥ (Omega *ᵥ w))) • (Omega *ᵥ w))) ⬝ᵥ
        (Omega⁻¹ *ᵥ (-((kappa / Real.sqrt (w ⬝ᵥ (Omega *ᵥ w))) • (Omega *ᵥ w)))) =
        (kappa / Real.sqrt (w ⬝ᵥ (Omega *ᵥ w))) ^ 2 * (w ⬝ᵥ (Omega *ᵥ w)) := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_smul, hinv, neg_dotProduct, dotProduct_neg, neg_neg,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm (Omega *ᵥ w) w]
      ring
    rw [hquad, div_pow, Real.sq_sqrt hq_pos.le, div_mul_cancel₀ _ hq_pos.ne']

/-- Exact objective evaluation `w ⬝ᵥ innerMinimizer muBar Omega kappa w =
w ⬝ᵥ muBar - kappa * √(w ⬝ᵥ (Omega *ᵥ w))` whenever `Omega.PosSemidef`. -/
theorem dotProduct_innerMinimizer (muBar : ι → ℝ) {Omega : Matrix ι ι ℝ}
    (hOmega : Omega.PosSemidef) (kappa : ℝ) (w : ι → ℝ) :
    w ⬝ᵥ innerMinimizer muBar Omega kappa w =
      w ⬝ᵥ muBar - kappa * Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) := by
  rw [innerMinimizer_def, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hnn : 0 ≤ w ⬝ᵥ (Omega *ᵥ w) := by simpa using hOmega.dotProduct_mulVec_nonneg w
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · have hrt0 : Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) = 0 := by rw [← h0, Real.sqrt_zero]
    rw [hrt0, div_zero, zero_mul, mul_zero, sub_zero]
  · have hrt : Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hdiv : kappa / Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) * (w ⬝ᵥ (Omega *ᵥ w)) =
        kappa * Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) := by
      rw [div_mul_eq_mul_div, div_eq_iff hrt, mul_assoc, Real.mul_self_sqrt hnn]
    rw [hdiv]

/-- Cauchy–Schwarz lower bound: for `Omega.PosDef`, `0 ≤ kappa`, and any
`mu ∈ uncertaintySet muBar Omega kappa`, `w ⬝ᵥ muBar - kappa * √(w ⬝ᵥ (Omega *ᵥ w)) ≤ w ⬝ᵥ mu`. -/
theorem inner_min_val_le_dotProduct [DecidableEq ι] (muBar : ι → ℝ) {Omega : Matrix ι ι ℝ}
    (hOmega : Omega.PosDef) {kappa : ℝ} (hkappa : 0 ≤ kappa) (w : ι → ℝ) {mu : ι → ℝ}
    (hmu : mu ∈ uncertaintySet muBar Omega kappa) :
    w ⬝ᵥ muBar - kappa * Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) ≤ w ⬝ᵥ mu := by
  obtain ⟨E, hE⟩ := exists_factor_mul_transpose_self hOmega.posSemidef
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (Eᵀ *ᵥ w)
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (E⁻¹ *ᵥ (mu - muBar))
  have hu : ‖u‖ = Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) := by
    rw [dotProduct_mulVec_eq_norm_sq_transpose hE w, Real.sqrt_sq (norm_nonneg u)]
  have hv_sq : ‖v‖ ^ 2 ≤ kappa ^ 2 := by
    rw [← inv_dotProduct_mulVec_eq_norm_sq_inv hOmega hE (mu - muBar)]
    exact mem_uncertaintySet_iff.mp hmu
  have hv : ‖v‖ ≤ kappa := (sq_le_sq₀ (norm_nonneg v) hkappa).mp hv_sq
  have hcs : -(‖u‖ * ‖v‖) ≤ w ⬝ᵥ (mu - muBar) := by
    rw [dotProduct_eq_inner_factor hOmega hE w (mu - muBar)]
    exact (abs_le.mp (abs_real_inner_le_norm u v)).1
  have hmul : ‖u‖ * ‖v‖ ≤ kappa * Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) := by
    rw [hu, mul_comm kappa]
    exact mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)
  rw [dotProduct_sub] at hcs
  linarith

/-- For `Omega.PosDef` and `0 ≤ kappa`, `w ⬝ᵥ muBar - kappa * √(w ⬝ᵥ (Omega *ᵥ w))` is the exact
minimum of `mu ↦ w ⬝ᵥ mu` over `uncertaintySet muBar Omega kappa`, attained at
`innerMinimizer muBar Omega kappa w`. -/
theorem isLeast_inner_uncertaintySet [DecidableEq ι] (muBar : ι → ℝ) {Omega : Matrix ι ι ℝ}
    (hOmega : Omega.PosDef) {kappa : ℝ} (hkappa : 0 ≤ kappa) (w : ι → ℝ) :
    IsLeast ((fun mu ↦ w ⬝ᵥ mu) '' uncertaintySet muBar Omega kappa)
      (w ⬝ᵥ muBar - kappa * Real.sqrt (w ⬝ᵥ (Omega *ᵥ w))) := by
  refine ⟨⟨innerMinimizer muBar Omega kappa w,
    innerMinimizer_mem_uncertaintySet muBar hOmega kappa w,
    dotProduct_innerMinimizer muBar hOmega.posSemidef kappa w⟩, ?_⟩
  rintro _ ⟨mu, hmu, rfl⟩
  exact inner_min_val_le_dotProduct muBar hOmega hkappa w hmu

/-- Closed-form infimum identity for the inner problem over `uncertaintySet`. -/
theorem sInf_inner_uncertaintySet_eq [DecidableEq ι] (muBar : ι → ℝ) {Omega : Matrix ι ι ℝ}
    (hOmega : Omega.PosDef) {kappa : ℝ} (hkappa : 0 ≤ kappa) (w : ι → ℝ) :
    sInf ((fun mu ↦ w ⬝ᵥ mu) '' uncertaintySet muBar Omega kappa) =
      w ⬝ᵥ muBar - kappa * Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) :=
  (isLeast_inner_uncertaintySet muBar hOmega hkappa w).csInf_eq

/-- For `Omega.PosDef`, `0 < kappa`, and `w ≠ 0`, `innerMinimizer muBar Omega kappa w` with
multiplier `rho = √(w ⬝ᵥ (Omega *ᵥ w)) / (2 * kappa)` satisfies the inner KKT system
`InnerKKT`. -/
theorem innerKKT_innerMinimizer [DecidableEq ι] (muBar : ι → ℝ) {Omega : Matrix ι ι ℝ}
    (hOmega : Omega.PosDef) {kappa : ℝ} (hkappa : 0 < kappa) {w : ι → ℝ} (hw : w ≠ 0) :
    InnerKKT muBar Omega kappa w (innerMinimizer muBar Omega kappa w)
      (Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) / (2 * kappa)) := by
  have hq_pos : 0 < w ⬝ᵥ (Omega *ᵥ w) := by simpa using hOmega.dotProduct_mulVec_pos hw
  have hs_pos : 0 < Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) := Real.sqrt_pos.mpr hq_pos
  have hdet : IsUnit Omega.det := (Matrix.isUnit_iff_isUnit_det Omega).mp hOmega.isUnit
  have hinv : Omega⁻¹ *ᵥ (Omega *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Omega hdet, one_mulVec]
  have hquad_eq :
      (innerMinimizer muBar Omega kappa w - muBar) ⬝ᵥ
        (Omega⁻¹ *ᵥ (innerMinimizer muBar Omega kappa w - muBar)) = kappa ^ 2 := by
    rw [innerMinimizer_def, sub_sub_cancel_left, neg_dotProduct, Matrix.mulVec_neg,
      Matrix.mulVec_smul, hinv, dotProduct_neg, neg_neg, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, dotProduct_comm (Omega *ᵥ w) w, ← mul_assoc, div_mul_div_comm,
      ← sq, Real.mul_self_sqrt hq_pos.le, div_mul_cancel₀ (kappa ^ 2) hq_pos.ne']
  refine ⟨?_, hquad_eq.le, div_nonneg hs_pos.le (by positivity), ?_⟩
  · rw [innerMinimizer_def, sub_sub_cancel_left, Matrix.mulVec_neg, Matrix.mulVec_smul,
      hinv, smul_neg, smul_smul]
    have hcoeff : 2 * (Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) / (2 * kappa)) *
        (kappa / Real.sqrt (w ⬝ᵥ (Omega *ᵥ w))) = 1 := by
      field_simp [hkappa.ne', hs_pos.ne']
    rw [hcoeff, one_smul, add_neg_cancel]
  · rw [hquad_eq, sub_self, mul_zero]

/-- KKT uniqueness: if `Omega.PosDef`, `0 ≤ kappa`, `w ≠ 0`, and `(mu, rho)` satisfies
`InnerKKT`, then `mu = innerMinimizer muBar Omega kappa w`. -/
theorem eq_innerMinimizer_of_innerKKT [DecidableEq ι] (muBar : ι → ℝ) {Omega : Matrix ι ι ℝ}
    (hOmega : Omega.PosDef) {kappa : ℝ} (hkappa : 0 ≤ kappa) {w mu : ι → ℝ} (hw : w ≠ 0)
    {rho : ℝ} (hkkt : InnerKKT muBar Omega kappa w mu rho) :
    mu = innerMinimizer muBar Omega kappa w := by
  have hdet : IsUnit Omega.det := (Matrix.isUnit_iff_isUnit_det Omega).mp hOmega.isUnit
  have hrho_pos : 0 < rho := by
    refine lt_of_le_of_ne hkkt.2.2.1 fun h0 ↦ hw ?_
    have hstat := hkkt.1
    rw [← h0, mul_zero, zero_smul, add_zero] at hstat
    exact hstat
  have hstat_eq : (2 * rho) • (Omega⁻¹ *ᵥ (mu - muBar)) = -w :=
    eq_neg_of_add_eq_zero_right hkkt.1
  have hmu_diff : mu - muBar = -((1 / (2 * rho)) • (Omega *ᵥ w)) := by
    have h1 : Omega⁻¹ *ᵥ (mu - muBar) = -((1 / (2 * rho)) • w) := by
      have h2 := congrArg ((1 / (2 * rho)) • ·) hstat_eq
      rw [smul_smul, one_div_mul_cancel (by positivity), one_smul, smul_neg] at h2
      exact h2
    have h2 := congrArg (Omega *ᵥ ·) h1
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Omega hdet, one_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_smul] at h2
    exact h2
  have hcomp_eq : (mu - muBar) ⬝ᵥ (Omega⁻¹ *ᵥ (mu - muBar)) = kappa ^ 2 := by
    have hzero := (mul_eq_zero.mp hkkt.2.2.2).resolve_left hrho_pos.ne'
    linarith
  have hq_pos : 0 < w ⬝ᵥ (Omega *ᵥ w) := by simpa using hOmega.dotProduct_mulVec_pos hw
  have hinv : Omega⁻¹ *ᵥ (Omega *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Omega hdet, one_mulVec]
  have hsq_eq : (1 / (2 * rho)) ^ 2 * (w ⬝ᵥ (Omega *ᵥ w)) = kappa ^ 2 := by
    rw [hmu_diff] at hcomp_eq
    rw [neg_dotProduct, Matrix.mulVec_neg, Matrix.mulVec_smul, hinv, dotProduct_neg, neg_neg,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (Omega *ᵥ w) w] at hcomp_eq
    linarith [show (1 / (2 * rho)) * ((1 / (2 * rho)) * (w ⬝ᵥ (Omega *ᵥ w))) =
      (1 / (2 * rho)) ^ 2 * (w ⬝ᵥ (Omega *ᵥ w)) by ring]
  have hcoeff : 1 / (2 * rho) = kappa / Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) := by
    have hsqrt_pos : 0 < Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) := Real.sqrt_pos.mpr hq_pos
    have hprod_sq : ((1 / (2 * rho)) * Real.sqrt (w ⬝ᵥ (Omega *ᵥ w))) ^ 2 = kappa ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq_pos.le, hsq_eq]
    have hprod_eq : (1 / (2 * rho)) * Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) = kappa :=
      (sq_eq_sq₀ (by positivity) hkappa).mp hprod_sq
    exact (eq_div_iff hsqrt_pos.ne').mpr hprod_eq
  rw [innerMinimizer_def]
  have hsub : mu = muBar + (mu - muBar) := by abel
  rw [hsub, hmu_diff, hcoeff, sub_eq_add_neg]

/-- KKT sufficiency for the inner problem: any point `mu` satisfying `InnerKKT` minimizes
`mu' ↦ w ⬝ᵥ mu'` over `uncertaintySet muBar Omega kappa`. -/
theorem isLeast_inner_of_innerKKT [DecidableEq ι] (muBar : ι → ℝ) {Omega : Matrix ι ι ℝ}
    (hOmega : Omega.PosDef) {kappa : ℝ} (hkappa : 0 ≤ kappa) {w mu : ι → ℝ} {rho : ℝ}
    (hkkt : InnerKKT muBar Omega kappa w mu rho) :
    IsLeast ((fun mu' ↦ w ⬝ᵥ mu') '' uncertaintySet muBar Omega kappa) (w ⬝ᵥ mu) := by
  by_cases hw : w = 0
  · subst hw
    have hmem : mu ∈ uncertaintySet muBar Omega kappa := hkkt.2.1
    refine ⟨⟨mu, hmem, rfl⟩, ?_⟩
    rintro _ ⟨mu', _, rfl⟩
    simp
  · obtain rfl := eq_innerMinimizer_of_innerKKT muBar hOmega hkappa hw hkkt
    rw [dotProduct_innerMinimizer muBar hOmega.posSemidef kappa w]
    exact isLeast_inner_uncertaintySet muBar hOmega hkappa w

/-- Unique minimizer characterization of `innerMinimizer` when `0 < kappa` and `w ≠ 0`. -/
theorem eq_innerMinimizer_of_isMinOn_uncertaintySet [DecidableEq ι] (muBar : ι → ℝ)
    {Omega : Matrix ι ι ℝ} (hOmega : Omega.PosDef) {kappa : ℝ} (hkappa : 0 < kappa) {w mu : ι → ℝ}
    (hw : w ≠ 0) (hmem : mu ∈ uncertaintySet muBar Omega kappa)
    (hmin : w ⬝ᵥ mu ≤ w ⬝ᵥ innerMinimizer muBar Omega kappa w) :
    mu = innerMinimizer muBar Omega kappa w := by
  obtain ⟨E, hE⟩ := exists_factor_mul_transpose_self hOmega.posSemidef
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (Eᵀ *ᵥ w)
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (E⁻¹ *ᵥ (mu - muBar))
  have hu_pos : 0 < ‖u‖ := by
    have hq : 0 < w ⬝ᵥ (Omega *ᵥ w) := by simpa using hOmega.dotProduct_mulVec_pos hw
    rw [dotProduct_mulVec_eq_norm_sq_transpose hE w] at hq
    exact lt_of_le_of_ne (norm_nonneg u) (Ne.symm (sq_pos_iff.mp hq))
  have hu_norm : ‖u‖ = Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) := by
    rw [dotProduct_mulVec_eq_norm_sq_transpose hE w, Real.sqrt_sq (norm_nonneg u)]
  have hv_norm : ‖v‖ ≤ kappa := by
    have hv_sq : ‖v‖ ^ 2 ≤ kappa ^ 2 := by
      rw [← inv_dotProduct_mulVec_eq_norm_sq_inv hOmega hE (mu - muBar)]
      exact mem_uncertaintySet_iff.mp hmem
    exact (sq_le_sq₀ (norm_nonneg v) hkappa.le).mp hv_sq
  have hinner_eq : ⟪u, v⟫_ℝ = -(‖u‖ * kappa) := by
    have h1 : w ⬝ᵥ (mu - muBar) ≤ -(kappa * ‖u‖) := by
      have hdot := dotProduct_innerMinimizer muBar hOmega.posSemidef kappa w
      rw [dotProduct_sub, hu_norm]
      linarith
    have h2 : -(‖u‖ * ‖v‖) ≤ w ⬝ᵥ (mu - muBar) := by
      rw [dotProduct_eq_inner_factor hOmega hE w (mu - muBar)]
      exact (abs_le.mp (abs_real_inner_le_norm u v)).1
    have h3 : -(kappa * ‖u‖) ≤ -(‖u‖ * ‖v‖) := by
      nlinarith [mul_le_mul_of_nonneg_left hv_norm (norm_nonneg u)]
    rw [← dotProduct_eq_inner_factor hOmega hE w (mu - muBar)]
    linarith
  have hdiff_sq : ‖‖u‖ • v + kappa • u‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg u),
      Real.norm_of_nonneg hkappa.le, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_comm u v, hinner_eq]
    have hveq : ‖v‖ = kappa := by
      have hcs : -(‖u‖ * ‖v‖) ≤ ⟪u, v⟫_ℝ := (abs_le.mp (abs_real_inner_le_norm u v)).1
      rw [hinner_eq] at hcs
      have hle : kappa ≤ ‖v‖ := by nlinarith
      exact le_antisymm hv_norm hle
    rw [hveq]; ring
  have hvec0 : ‖u‖ • v + kappa • u = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
  have hmul : (E⁻¹ *ᵥ (mu - muBar)) = -((kappa / ‖u‖) • (Eᵀ *ᵥ w)) := by
    ext i
    have hi : (‖u‖ • v + kappa • u).ofLp i = (0 : EuclideanSpace ℝ ι).ofLp i :=
      congrArg (fun z : EuclideanSpace ℝ ι ↦ z.ofLp i) hvec0
    change ‖u‖ * (E⁻¹ *ᵥ (mu - muBar)) i + kappa * (Eᵀ *ᵥ w) i = 0 at hi
    change (E⁻¹ *ᵥ (mu - muBar)) i = -(kappa / ‖u‖ * (Eᵀ *ᵥ w) i)
    field_simp [hu_pos.ne']
    linarith
  have hEu : IsUnit E.det := isUnit_of_posDef_eq_mul_transpose hOmega hE
  have hmulE := congrArg (E *ᵥ ·) hmul
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv E hEu, one_mulVec, Matrix.mulVec_neg,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hE, hu_norm] at hmulE
  rw [innerMinimizer_def]
  have hsub : mu = muBar + (mu - muBar) := by abel
  rw [hsub, hmulE, sub_eq_add_neg]

/-- Bridge to `Optimization.ballLinearMinVal`: the inner minimum over `uncertaintySet` equals
`Optimization.ballLinearMinVal (WithLp.toLp 2 (Eᵀ *ᵥ w)) (WithLp.toLp 2 (E⁻¹ *ᵥ muBar)) kappa`
for any Cholesky/Gram factor `Omega = E * Eᵀ`. -/
theorem sInf_inner_uncertaintySet_eq_ballLinearMinVal [DecidableEq ι] (muBar : ι → ℝ)
    {Omega E : Matrix ι ι ℝ} (hOmega : Omega.PosDef) (hE : Omega = E * Eᵀ) {kappa : ℝ}
    (hkappa : 0 ≤ kappa) (w : ι → ℝ) :
    sInf ((fun mu ↦ w ⬝ᵥ mu) '' uncertaintySet muBar Omega kappa) =
      Optimization.ballLinearMinVal (WithLp.toLp 2 (Eᵀ *ᵥ w))
        (WithLp.toLp 2 (E⁻¹ *ᵥ muBar)) kappa := by
  rw [sInf_inner_uncertaintySet_eq muBar hOmega hkappa w, Optimization.ballLinearMinVal_def,
    ← dotProduct_eq_inner_factor hOmega hE w muBar]
  congr 2
  rw [dotProduct_mulVec_eq_norm_sq_transpose hE w, Real.sqrt_sq (norm_nonneg _)]

end InnerProblem

section OuterSqrtAndConic

variable {ι κ_con : Type*} [Fintype ι]

/-- Outer square-root robust OCS objective
`w ⬝ᵥ muBar - kappa * √(w ⬝ᵥ (Omega *ᵥ w)) - (lam / 2) * (w ⬝ᵥ (Sigma *ᵥ w))`. -/
noncomputable def robustOcsSqrtObj (muBar : ι → ℝ) (Omega Sigma : Matrix ι ι ℝ)
    (kappa lam : ℝ) (w : ι → ℝ) : ℝ :=
  w ⬝ᵥ muBar - kappa * Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) - (lam / 2) * (w ⬝ᵥ (Sigma *ᵥ w))

/-- Definitional equality for `robustOcsSqrtObj`. -/
theorem robustOcsSqrtObj_def (muBar : ι → ℝ) (Omega Sigma : Matrix ι ι ℝ) (kappa lam : ℝ)
    (w : ι → ℝ) :
    robustOcsSqrtObj muBar Omega Sigma kappa lam w =
      w ⬝ᵥ muBar - kappa * Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) -
        (lam / 2) * (w ⬝ᵥ (Sigma *ᵥ w)) := rfl

/-- When `kappa = 0`, `robustOcsSqrtObj` reduces to the standard non-robust objective `ocsObj`. -/
@[simp, grind =]
theorem robustOcsSqrtObj_zero_kappa (muBar : ι → ℝ) (Omega Sigma : Matrix ι ι ℝ) (lam : ℝ)
    (w : ι → ℝ) : robustOcsSqrtObj muBar Omega Sigma 0 lam w = ocsObj muBar Sigma lam w := by
  simp [robustOcsSqrtObj_def, ocsObj_def]

/-- Exact bilevel reduction: substituting the inner worst-case infimum over `uncertaintySet`
gives `robustOcsSqrtObj`. -/
theorem bilevelObj_eq_robustOcsSqrtObj [DecidableEq ι] (muBar : ι → ℝ) {Omega : Matrix ι ι ℝ}
    (hOmega : Omega.PosDef) (Sigma : Matrix ι ι ℝ) {kappa : ℝ} (hkappa : 0 ≤ kappa) (lam : ℝ)
    (w : ι → ℝ) :
    sInf ((fun mu ↦ w ⬝ᵥ mu) '' uncertaintySet muBar Omega kappa) -
        (lam / 2) * (w ⬝ᵥ (Sigma *ᵥ w)) =
      robustOcsSqrtObj muBar Omega Sigma kappa lam w := by
  rw [sInf_inner_uncertaintySet_eq muBar hOmega hkappa w, robustOcsSqrtObj_def]

/-- Continuity of `robustOcsSqrtObj` on `ι → ℝ`. -/
theorem continuous_robustOcsSqrtObj (muBar : ι → ℝ) (Omega Sigma : Matrix ι ι ℝ) (kappa lam : ℝ) :
    Continuous (robustOcsSqrtObj muBar Omega Sigma kappa lam) := by
  have hlin : Continuous fun w : ι → ℝ ↦ w ⬝ᵥ muBar :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const
  have hq : ∀ A : Matrix ι ι ℝ, Continuous fun w : ι → ℝ ↦ w ⬝ᵥ (A *ᵥ w) := fun A ↦
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))
  exact (hlin.sub (continuous_const.mul ((hq Omega).sqrt))).sub (continuous_const.mul (hq Sigma))

private lemma convexOn_sqrt_quadForm {Omega : Matrix ι ι ℝ} (hOmega : Omega.PosSemidef) :
    ConvexOn ℝ Set.univ (fun w : ι → ℝ ↦ Real.sqrt (w ⬝ᵥ (Omega *ᵥ w))) := by
  obtain ⟨E, hE⟩ := exists_factor_mul_transpose_self hOmega
  have heq : (fun w : ι → ℝ ↦ Real.sqrt (w ⬝ᵥ (Omega *ᵥ w))) =
      fun w : ι → ℝ ↦ ‖WithLp.toLp 2 (Eᵀ *ᵥ w)‖ := by
    ext w
    rw [dotProduct_mulVec_eq_norm_sq_transpose hE w, Real.sqrt_sq (norm_nonneg _)]
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  have hlin : WithLp.toLp 2 (Eᵀ *ᵥ (a • x + b • y)) =
      a • WithLp.toLp 2 (Eᵀ *ᵥ x) + b • WithLp.toLp 2 (Eᵀ *ᵥ y) := by
    ext i
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  change ‖WithLp.toLp 2 (Eᵀ *ᵥ (a • x + b • y))‖ ≤
    a * ‖WithLp.toLp 2 (Eᵀ *ᵥ x)‖ + b * ‖WithLp.toLp 2 (Eᵀ *ᵥ y)‖
  rw [hlin]
  calc ‖a • WithLp.toLp 2 (Eᵀ *ᵥ x) + b • WithLp.toLp 2 (Eᵀ *ᵥ y)‖
      ≤ ‖a • WithLp.toLp 2 (Eᵀ *ᵥ x)‖ + ‖b • WithLp.toLp 2 (Eᵀ *ᵥ y)‖ := norm_add_le _ _
    _ = a * ‖WithLp.toLp 2 (Eᵀ *ᵥ x)‖ + b * ‖WithLp.toLp 2 (Eᵀ *ᵥ y)‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- For `Omega.PosSemidef`, `Sigma.PosSemidef`, `0 ≤ kappa`, and `0 ≤ lam`,
`robustOcsSqrtObj muBar Omega Sigma kappa lam` is concave on `Set.univ`. -/
theorem concaveOn_robustOcsSqrtObj (muBar : ι → ℝ) {Omega Sigma : Matrix ι ι ℝ}
    (hOmega : Omega.PosSemidef) (hSigma : Sigma.PosSemidef) {kappa lam : ℝ} (hkappa : 0 ≤ kappa)
    (hlam : 0 ≤ lam) : ConcaveOn ℝ Set.univ (robustOcsSqrtObj muBar Omega Sigma kappa lam) := by
  have hsqrt := convexOn_sqrt_quadForm hOmega
  have hqp : ConvexOn ℝ Set.univ (Optimization.qpObj (lam • Sigma) (-muBar)) :=
    Optimization.convexOn_qpObj_of_posSemidef (hSigma.smul hlam) (-muBar)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := hsqrt.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have h2 := hqp.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hrel : ∀ w : ι → ℝ, robustOcsSqrtObj muBar Omega Sigma kappa lam w =
      -(Optimization.qpObj (lam • Sigma) (-muBar) w) - kappa * Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) :=
    fun w ↦ by
      rw [robustOcsSqrtObj_def, Optimization.qpObj_def, Matrix.smul_mulVec, dotProduct_smul,
        neg_dotProduct, dotProduct_comm muBar w]
      simp only [smul_eq_mul]
      ring
  rw [hrel x, hrel y, hrel (a • x + b • y)]
  simp only [smul_eq_mul] at h1 h2 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 hkappa]

/-- For `Omega.PosSemidef`, `Sigma.PosDef`, `0 ≤ kappa`, and `0 < lam`,
`robustOcsSqrtObj muBar Omega Sigma kappa lam` is strictly concave on `Set.univ`. -/
theorem strictConcaveOn_robustOcsSqrtObj (muBar : ι → ℝ) {Omega Sigma : Matrix ι ι ℝ}
    (hOmega : Omega.PosSemidef) (hSigma : Sigma.PosDef) {kappa lam : ℝ} (hkappa : 0 ≤ kappa)
    (hlam : 0 < lam) :
    StrictConcaveOn ℝ Set.univ (robustOcsSqrtObj muBar Omega Sigma kappa lam) := by
  have hsqrt := convexOn_sqrt_quadForm hOmega
  have hqp : StrictConvexOn ℝ Set.univ (Optimization.qpObj (lam • Sigma) (-muBar)) :=
    Optimization.strictConvexOn_qpObj_of_posDef (hSigma.smul hlam) (-muBar)
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have h1 := hsqrt.2 (Set.mem_univ x) (Set.mem_univ y) ha.le hb.le hab
  have h2 := hqp.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab
  have hrel : ∀ w : ι → ℝ, robustOcsSqrtObj muBar Omega Sigma kappa lam w =
      -(Optimization.qpObj (lam • Sigma) (-muBar) w) - kappa * Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) :=
    fun w ↦ by
      rw [robustOcsSqrtObj_def, Optimization.qpObj_def, Matrix.smul_mulVec, dotProduct_smul,
        neg_dotProduct, dotProduct_comm muBar w]
      simp only [smul_eq_mul]
      ring
  rw [hrel x, hrel y, hrel (a • x + b • y)]
  simp only [smul_eq_mul] at h1 h2 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 hkappa]

/-- Global optimality predicate for the square-root robust OCS problem. -/
def IsRobustOCSOptimal (muBar : ι → ℝ) (Omega Sigma : Matrix ι ι ℝ) (kappa lam : ℝ)
    (l u : ι → ℝ) (M : Matrix κ_con ι ℝ) (m : κ_con → ℝ) (w : ι → ℝ) : Prop :=
  IsOCSFeasible l u M m w ∧
    ∀ v, IsOCSFeasible l u M m v →
      robustOcsSqrtObj muBar Omega Sigma kappa lam v ≤
        robustOcsSqrtObj muBar Omega Sigma kappa lam w

/-- Definitional equality for `IsRobustOCSOptimal`. -/
theorem isRobustOCSOptimal_def (muBar : ι → ℝ) (Omega Sigma : Matrix ι ι ℝ) (kappa lam : ℝ)
    (l u : ι → ℝ) (M : Matrix κ_con ι ℝ) (m : κ_con → ℝ) (w : ι → ℝ) :
    IsRobustOCSOptimal muBar Omega Sigma kappa lam l u M m w =
      (IsOCSFeasible l u M m w ∧
        ∀ v, IsOCSFeasible l u M m v →
          robustOcsSqrtObj muBar Omega Sigma kappa lam v ≤
            robustOcsSqrtObj muBar Omega Sigma kappa lam w) := rfl

/-- Logical characterization of `IsRobustOCSOptimal`. -/
@[simp, grind =]
theorem isRobustOCSOptimal_iff {muBar : ι → ℝ} {Omega Sigma : Matrix ι ι ℝ} {kappa lam : ℝ}
    {l u : ι → ℝ} {M : Matrix κ_con ι ℝ} {m : κ_con → ℝ} {w : ι → ℝ} :
    IsRobustOCSOptimal muBar Omega Sigma kappa lam l u M m w ↔
      IsOCSFeasible l u M m w ∧
        ∀ v, IsOCSFeasible l u M m v →
          robustOcsSqrtObj muBar Omega Sigma kappa lam v ≤
            robustOcsSqrtObj muBar Omega Sigma kappa lam w := Iff.rfl

/-- Existence and uniqueness of a global maximizer for the square-root robust OCS problem when
`Omega.PosSemidef`, `Sigma.PosDef`, `0 ≤ kappa`, `0 < lam`, and the feasible set is nonempty. -/
theorem existsUnique_isRobustOCSOptimal (muBar : ι → ℝ) {Omega Sigma : Matrix ι ι ℝ}
    (hOmega : Omega.PosSemidef) (hSigma : Sigma.PosDef) {kappa lam : ℝ} (hkappa : 0 ≤ kappa)
    (hlam : 0 < lam) (l u : ι → ℝ) (M : Matrix κ_con ι ℝ) (m : κ_con → ℝ)
    (hfeas : ∃ w₀, IsOCSFeasible l u M m w₀) :
    ∃! w, IsRobustOCSOptimal muBar Omega Sigma kappa lam l u M m w := by
  obtain ⟨w₀, hw₀⟩ := hfeas
  obtain ⟨wStar, hwStar, hmax⟩ := (isCompact_ocsFeasibleSet l u M m).exists_isMaxOn
    ⟨w₀, hw₀⟩ (continuous_robustOcsSqrtObj muBar Omega Sigma kappa lam).continuousOn
  refine ⟨wStar, ⟨hwStar, fun v hv ↦ hmax hv⟩, fun v hv ↦ ?_⟩
  by_contra hne
  have hm_feas : IsOCSFeasible l u M m ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • wStar) :=
    convex_ocsFeasibleSet l u M m hv.1 hwStar (by norm_num) (by norm_num) (by norm_num)
  have hlt := (strictConcaveOn_robustOcsSqrtObj muBar hOmega hSigma hkappa hlam).2
    (Set.mem_univ v) (Set.mem_univ wStar) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : robustOcsSqrtObj muBar Omega Sigma kappa lam v =
      robustOcsSqrtObj muBar Omega Sigma kappa lam wStar :=
    le_antisymm (hmax hv.1) (hv.2 wStar hwStar)
  simp only [smul_eq_mul] at hlt
  linarith [hv.2 _ hm_feas]

/-- Linearized conic objective
`w ⬝ᵥ muBar - kappa * z - (lam / 2) * (w ⬝ᵥ (Sigma *ᵥ w))`. -/
noncomputable def conicObj (muBar : ι → ℝ) (Sigma : Matrix ι ι ℝ) (kappa lam : ℝ) (w : ι → ℝ)
    (z : ℝ) : ℝ :=
  w ⬝ᵥ muBar - kappa * z - (lam / 2) * (w ⬝ᵥ (Sigma *ᵥ w))

/-- Definitional equality for `conicObj`. -/
theorem conicObj_def (muBar : ι → ℝ) (Sigma : Matrix ι ι ℝ) (kappa lam : ℝ) (w : ι → ℝ)
    (z : ℝ) :
    conicObj muBar Sigma kappa lam w z =
      w ⬝ᵥ muBar - kappa * z - (lam / 2) * (w ⬝ᵥ (Sigma *ᵥ w)) := rfl

/-- At `z = √(w ⬝ᵥ (Omega *ᵥ w))`, `conicObj` equals `robustOcsSqrtObj`. -/
@[simp, grind =]
theorem conicObj_sqrt (muBar : ι → ℝ) (Omega Sigma : Matrix ι ι ℝ) (kappa lam : ℝ)
    (w : ι → ℝ) :
    conicObj muBar Sigma kappa lam w (Real.sqrt (w ⬝ᵥ (Omega *ᵥ w))) =
      robustOcsSqrtObj muBar Omega Sigma kappa lam w := rfl

/-- Feasibility for the SOCP reformulation: `IsOCSFeasible l u M m w`, `0 ≤ z`, and
`w ⬝ᵥ (Omega *ᵥ w) ≤ z ^ 2`. -/
def IsConicFeasible (l u : ι → ℝ) (M : Matrix κ_con ι ℝ) (m : κ_con → ℝ)
    (Omega : Matrix ι ι ℝ) (w : ι → ℝ) (z : ℝ) : Prop :=
  IsOCSFeasible l u M m w ∧ 0 ≤ z ∧ w ⬝ᵥ (Omega *ᵥ w) ≤ z ^ 2

/-- Definitional equality for `IsConicFeasible`. -/
theorem isConicFeasible_def (l u : ι → ℝ) (M : Matrix κ_con ι ℝ) (m : κ_con → ℝ)
    (Omega : Matrix ι ι ℝ) (w : ι → ℝ) (z : ℝ) :
    IsConicFeasible l u M m Omega w z =
      (IsOCSFeasible l u M m w ∧ 0 ≤ z ∧ w ⬝ᵥ (Omega *ᵥ w) ≤ z ^ 2) := rfl

/-- Logical characterization of `IsConicFeasible`. -/
@[simp, grind =]
theorem isConicFeasible_iff {l u : ι → ℝ} {M : Matrix κ_con ι ℝ} {m : κ_con → ℝ}
    {Omega : Matrix ι ι ℝ} {w : ι → ℝ} {z : ℝ} :
    IsConicFeasible l u M m Omega w z ↔
      IsOCSFeasible l u M m w ∧ 0 ≤ z ∧ w ⬝ᵥ (Omega *ᵥ w) ≤ z ^ 2 := Iff.rfl

/-- Bridge to `ProperCone.secondOrderCone`: for any Gram factorization `Omega = E * Eᵀ`,
the SOCP cone constraint `0 ≤ z ∧ w ⬝ᵥ (Omega *ᵥ w) ≤ z ^ 2` is equivalent to membership of
`(z, Eᵀ.toEuclideanLin (WithLp.toLp 2 w))` in `ProperCone.secondOrderCone (EuclideanSpace ℝ ι)`.
-/
theorem socp_constraint_iff_mem_secondOrderCone [DecidableEq ι] {Omega E : Matrix ι ι ℝ}
    (hE : Omega = E * Eᵀ) (w : ι → ℝ) (z : ℝ) :
    (0 ≤ z ∧ w ⬝ᵥ (Omega *ᵥ w) ≤ z ^ 2) ↔
      WithLp.toLp 2 (z, Eᵀ.toEuclideanLin (WithLp.toLp 2 w)) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ ι) := by
  rw [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_fst, WithLp.toLp_snd]
  have hnorm : ‖Eᵀ.toEuclideanLin (WithLp.toLp 2 w)‖ ^ 2 = w ⬝ᵥ (Omega *ᵥ w) := by
    rw [dotProduct_mulVec_eq_norm_sq_transpose hE w]
    rfl
  constructor
  · rintro ⟨hz, hsq⟩
    rw [← hnorm] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) hz).mp hsq
  · intro hle
    have hz : 0 ≤ z := (norm_nonneg _).trans hle
    refine ⟨hz, ?_⟩
    rw [← hnorm]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Equivalent form of `IsConicFeasible` via `ProperCone.secondOrderCone`. -/
theorem isConicFeasible_iff_mem_secondOrderCone [DecidableEq ι] {l u : ι → ℝ}
    {M : Matrix κ_con ι ℝ} {m : κ_con → ℝ} {Omega E : Matrix ι ι ℝ} (hE : Omega = E * Eᵀ)
    {w : ι → ℝ} {z : ℝ} :
    IsConicFeasible l u M m Omega w z ↔
      IsOCSFeasible l u M m w ∧
        WithLp.toLp 2 (z, Eᵀ.toEuclideanLin (WithLp.toLp 2 w)) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ ι) := by
  rw [isConicFeasible_iff, socp_constraint_iff_mem_secondOrderCone hE]

/-- Global optimality predicate for the conic SOCP problem. -/
def IsConicOptimal (muBar : ι → ℝ) (Omega Sigma : Matrix ι ι ℝ) (kappa lam : ℝ)
    (l u : ι → ℝ) (M : Matrix κ_con ι ℝ) (m : κ_con → ℝ) (w : ι → ℝ) (z : ℝ) : Prop :=
  IsConicFeasible l u M m Omega w z ∧
    ∀ v t, IsConicFeasible l u M m Omega v t →
      conicObj muBar Sigma kappa lam v t ≤ conicObj muBar Sigma kappa lam w z

/-- Definitional equality for `IsConicOptimal`. -/
theorem isConicOptimal_def (muBar : ι → ℝ) (Omega Sigma : Matrix ι ι ℝ) (kappa lam : ℝ)
    (l u : ι → ℝ) (M : Matrix κ_con ι ℝ) (m : κ_con → ℝ) (w : ι → ℝ) (z : ℝ) :
    IsConicOptimal muBar Omega Sigma kappa lam l u M m w z =
      (IsConicFeasible l u M m Omega w z ∧
        ∀ v t, IsConicFeasible l u M m Omega v t →
          conicObj muBar Sigma kappa lam v t ≤ conicObj muBar Sigma kappa lam w z) := rfl

/-- Logical characterization of `IsConicOptimal`. -/
@[simp, grind =]
theorem isConicOptimal_iff {muBar : ι → ℝ} {Omega Sigma : Matrix ι ι ℝ} {kappa lam : ℝ}
    {l u : ι → ℝ} {M : Matrix κ_con ι ℝ} {m : κ_con → ℝ} {w : ι → ℝ} {z : ℝ} :
    IsConicOptimal muBar Omega Sigma kappa lam l u M m w z ↔
      IsConicFeasible l u M m Omega w z ∧
        ∀ v t, IsConicFeasible l u M m Omega v t →
          conicObj muBar Sigma kappa lam v t ≤ conicObj muBar Sigma kappa lam w z := Iff.rfl

/-- Epigraphic relaxation bound: for `0 ≤ kappa`, `0 ≤ z`, and `w ⬝ᵥ (Omega *ᵥ w) ≤ z ^ 2`,
`conicObj muBar Sigma kappa lam w z ≤ robustOcsSqrtObj muBar Omega Sigma kappa lam w`. -/
theorem conicObj_le_robustOcsSqrtObj (muBar : ι → ℝ) (Omega Sigma : Matrix ι ι ℝ)
    {kappa : ℝ} (hkappa : 0 ≤ kappa) (lam : ℝ) {w : ι → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (hsq : w ⬝ᵥ (Omega *ᵥ w) ≤ z ^ 2) :
    conicObj muBar Sigma kappa lam w z ≤ robustOcsSqrtObj muBar Omega Sigma kappa lam w := by
  have hrt : Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) ≤ z := by
    refine Real.sqrt_le_iff.mpr ⟨hz, hsq⟩
  rw [conicObj_def, robustOcsSqrtObj_def]
  linarith [mul_le_mul_of_nonneg_left hrt hkappa]

/-- Every OCS-feasible `w` lifts to a conic-feasible pair `(w, √(w ⬝ᵥ (Omega *ᵥ w)))` when
`Omega.PosSemidef`. -/
theorem isConicFeasible_sqrt {l u : ι → ℝ} {M : Matrix κ_con ι ℝ} {m : κ_con → ℝ}
    {Omega : Matrix ι ι ℝ} (hOmega : Omega.PosSemidef) {w : ι → ℝ}
    (hw : IsOCSFeasible l u M m w) :
    IsConicFeasible l u M m Omega w (Real.sqrt (w ⬝ᵥ (Omega *ᵥ w))) := by
  have hnn : 0 ≤ w ⬝ᵥ (Omega *ᵥ w) := by simpa using hOmega.dotProduct_mulVec_nonneg w
  exact ⟨hw, Real.sqrt_nonneg _, (Real.sq_sqrt hnn).ge⟩

/-- Exact equivalence between `IsRobustOCSOptimal` at `w` and `IsConicOptimal` at
`(w, √(w ⬝ᵥ (Omega *ᵥ w)))` for `Omega.PosSemidef` and `0 ≤ kappa`. -/
theorem isRobustOCSOptimal_iff_isConicOptimal (muBar : ι → ℝ) {Omega : Matrix ι ι ℝ}
    (hOmega : Omega.PosSemidef) (Sigma : Matrix ι ι ℝ) {kappa : ℝ} (hkappa : 0 ≤ kappa)
    (lam : ℝ) (l u : ι → ℝ) (M : Matrix κ_con ι ℝ) (m : κ_con → ℝ) (w : ι → ℝ) :
    IsRobustOCSOptimal muBar Omega Sigma kappa lam l u M m w ↔
      IsConicOptimal muBar Omega Sigma kappa lam l u M m w
        (Real.sqrt (w ⬝ᵥ (Omega *ᵥ w))) := by
  constructor
  · rintro ⟨hw, hmax⟩
    refine ⟨isConicFeasible_sqrt hOmega hw, fun v t hvt ↦ ?_⟩
    rw [conicObj_sqrt]
    exact (conicObj_le_robustOcsSqrtObj muBar Omega Sigma hkappa lam hvt.2.1 hvt.2.2).trans
      (hmax v hvt.1)
  · rintro ⟨hwc, hmax⟩
    refine ⟨hwc.1, fun v hv ↦ ?_⟩
    rw [← conicObj_sqrt muBar Omega Sigma kappa lam v,
      ← conicObj_sqrt muBar Omega Sigma kappa lam w]
    exact hmax v _ (isConicFeasible_sqrt hOmega hv)

/-- For `0 < kappa`, any conic-optimal pair `(w, z)` forces `z = √(w ⬝ᵥ (Omega *ᵥ w))` and
`IsRobustOCSOptimal` at `w`. -/
theorem isRobustOCSOptimal_and_eq_sqrt_of_isConicOptimal (muBar : ι → ℝ) {Omega : Matrix ι ι ℝ}
    (hOmega : Omega.PosSemidef) (Sigma : Matrix ι ι ℝ) {kappa : ℝ} (hkappa : 0 < kappa)
    (lam : ℝ) (l u : ι → ℝ) (M : Matrix κ_con ι ℝ) (m : κ_con → ℝ) {w : ι → ℝ} {z : ℝ}
    (hopt : IsConicOptimal muBar Omega Sigma kappa lam l u M m w z) :
    IsRobustOCSOptimal muBar Omega Sigma kappa lam l u M m w ∧
      z = Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) := by
  have hle : Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) ≤ z :=
    Real.sqrt_le_iff.mpr ⟨hopt.1.2.1, hopt.1.2.2⟩
  have hge := hopt.2 w (Real.sqrt (w ⬝ᵥ (Omega *ᵥ w))) (isConicFeasible_sqrt hOmega hopt.1.1)
  rw [conicObj_def, conicObj_def] at hge
  have hk_le : kappa * z ≤ kappa * Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) := by linarith
  have hz_eq : z = Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) :=
    le_antisymm ((mul_le_mul_iff_right₀ hkappa).mp hk_le) hle
  subst hz_eq
  exact ⟨(isRobustOCSOptimal_iff_isConicOptimal muBar hOmega Sigma hkappa.le lam l u M m w).mpr
    hopt, rfl⟩

/-- Equal optimal values (`sSup`) of the square-root and conic robust OCS problems whenever the
OCS feasible set is nonempty. -/
theorem sSup_conicObj_eq_sSup_robustOcsSqrtObj (muBar : ι → ℝ) {Omega : Matrix ι ι ℝ}
    (hOmega : Omega.PosSemidef) (Sigma : Matrix ι ι ℝ) {kappa : ℝ} (hkappa : 0 ≤ kappa)
    (lam : ℝ) (l u : ι → ℝ) (M : Matrix κ_con ι ℝ) (m : κ_con → ℝ)
    (hfeas : ∃ w₀, IsOCSFeasible l u M m w₀) :
    sSup {y : ℝ | ∃ w z, IsConicFeasible l u M m Omega w z ∧
        y = conicObj muBar Sigma kappa lam w z} =
      sSup ((robustOcsSqrtObj muBar Omega Sigma kappa lam) '' ocsFeasibleSet l u M m) := by
  obtain ⟨w₀, hw₀⟩ := hfeas
  obtain ⟨wStar, hwStar, hmax⟩ := (isCompact_ocsFeasibleSet l u M m).exists_isMaxOn
    ⟨w₀, hw₀⟩ (continuous_robustOcsSqrtObj muBar Omega Sigma kappa lam).continuousOn
  have hconic_ne : {y : ℝ | ∃ w z, IsConicFeasible l u M m Omega w z ∧
      y = conicObj muBar Sigma kappa lam w z}.Nonempty :=
    ⟨conicObj muBar Sigma kappa lam w₀ (Real.sqrt (w₀ ⬝ᵥ (Omega *ᵥ w₀))),
      w₀, Real.sqrt (w₀ ⬝ᵥ (Omega *ᵥ w₀)), isConicFeasible_sqrt hOmega hw₀, rfl⟩
  have hsqrt_ne : ((robustOcsSqrtObj muBar Omega Sigma kappa lam) ''
      ocsFeasibleSet l u M m).Nonempty := ⟨_, w₀, hw₀, rfl⟩
  have hconic_bdd : BddAbove {y : ℝ | ∃ w z, IsConicFeasible l u M m Omega w z ∧
      y = conicObj muBar Sigma kappa lam w z} := by
    refine ⟨robustOcsSqrtObj muBar Omega Sigma kappa lam wStar, ?_⟩
    rintro _ ⟨w, z, hwz, rfl⟩
    exact (conicObj_le_robustOcsSqrtObj muBar Omega Sigma hkappa lam hwz.2.1 hwz.2.2).trans
      (hmax hwz.1)
  have hsqrt_bdd : BddAbove ((robustOcsSqrtObj muBar Omega Sigma kappa lam) ''
      ocsFeasibleSet l u M m) := by
    refine ⟨robustOcsSqrtObj muBar Omega Sigma kappa lam wStar, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hmax hw
  refine le_antisymm ?_ ?_
  · refine csSup_le hconic_ne ?_
    rintro _ ⟨w, z, hwz, rfl⟩
    exact (conicObj_le_robustOcsSqrtObj muBar Omega Sigma hkappa lam hwz.2.1 hwz.2.2).trans
      (le_csSup hsqrt_bdd ⟨w, hwz.1, rfl⟩)
  · refine csSup_le hsqrt_ne ?_
    rintro _ ⟨w, hw, rfl⟩
    exact le_csSup hconic_bdd ⟨w, Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)),
      isConicFeasible_sqrt hOmega hw, rfl⟩

end OuterSqrtAndConic

end Papers.arxiv_2412_02888

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Eda Oktay, "Mixed Precision
   FGMRES-Based Iterative Refinement for Weighted Least Squares", arXiv:2401.03755v1,
   https://arxiv.org/abs/2401.03755v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03755.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Weighted Least Squares, Normal Equations, Augmented System, and Exact IR

Formalizes the mathematical equivalences in Section 1 of Carson and Oktay (2024):
the weighted least squares (WLS) objective `‖D^{1/2}(Ax - b)‖₂` (eq. (1)), its equivalence with
the normal equations `Aᵀ D A x = Aᵀ D b` and with the `(m + n) × (m + n)` augmented system
`Ã [α⁻¹ y; x] = [b; 0]` (eq. (2)), invertibility of `Aᵀ D A` and `Ã` and uniqueness of the WLS
solution under full column rank, the exact iterative refinement step (Algorithm 1), and a
concrete `3 × 2` non-vacuity witness. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_03755.wlsObjective`: WLS objective `‖D^{1/2}(Ax - b)‖₂` (eq. (1)).
- `Papers.arxiv_2401_03755.wlsObjective_diagonal`: diagonal weight simplification.
- `Papers.arxiv_2401_03755.IsWLSSolution`: global minimizer predicate for the WLS problem.
- `Papers.arxiv_2401_03755.isWLSSolution_iff_normalEquations`: equivalence of WLS optimality
  with the normal equations `Aᵀ D A x = Aᵀ D b`.
- `Papers.arxiv_2401_03755.augmentedMatrix_mulVec_iff`: algebraic equivalence of the augmented
  system (eq. (2)) with `y = D(b - Ax)` and the normal equations.
- `Papers.arxiv_2401_03755.isWLSSolution_iff_augmentedMatrix`: equivalence of WLS optimality
  with the augmented system (eq. (2)).
- `Papers.arxiv_2401_03755.posDef_transpose_mul_posDef_mul`,
  `Papers.arxiv_2401_03755.isUnit_transpose_mul_posDef_mul`,
  `Papers.arxiv_2401_03755.isUnit_augmentedMatrix`,
  `Papers.arxiv_2401_03755.existsUnique_isWLSSolution`: positive definiteness, nonsingularity,
  and uniqueness under full column rank.
- `Papers.arxiv_2401_03755.irResidual`,
  `Papers.arxiv_2401_03755.mulVec_add_of_mulVec_eq_irResidual`,
  `Papers.arxiv_2401_03755.augmentedMatrix_exactIRStep_isWLSSolution`: exact iterative
  refinement (Algorithm 1) recovery.
- `Papers.arxiv_2401_03755.wls_nonvacuity_example`: concrete `3 × 2` non-vacuity witness.
-/

namespace Papers.arxiv_2401_03755

open Matrix
open scoped BigOperators MatrixOrder

public section

variable {m n : Type*}

/-! ### Weighted Least Squares Objective and Diagonal Simplification -/

/-- The weighted least squares objective `‖D^{1/2}(Ax - b)‖₂` (Section 1, eq. (1)). -/
@[nolint defsWithUnderscore]
noncomputable def wlsObjective [Fintype m] [DecidableEq m] [Fintype n]
    (D : Matrix m m ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (CFC.sqrt D *ᵥ (A *ᵥ x - b))‖

theorem wlsObjective_def [Fintype m] [DecidableEq m] [Fintype n]
    (D : Matrix m m ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    wlsObjective D A b x = ‖WithLp.toLp 2 (CFC.sqrt D *ᵥ (A *ᵥ x - b))‖ := by rfl

@[simp]
theorem wlsObjective_nonneg [Fintype m] [DecidableEq m] [Fintype n]
    (D : Matrix m m ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    0 ≤ wlsObjective D A b x := by
  rw [wlsObjective_def]
  exact norm_nonneg _

/-- Equivalent sign convention `‖D^{1/2}(b - Ax)‖₂` (as stated in the abstract). -/
theorem wlsObjective_eq_sub [Fintype m] [DecidableEq m] [Fintype n]
    (D : Matrix m m ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    wlsObjective D A b x = ‖WithLp.toLp 2 (CFC.sqrt D *ᵥ (b - A *ᵥ x))‖ := by
  rw [wlsObjective_def]
  have hneg : WithLp.toLp 2 (CFC.sqrt D *ᵥ (A *ᵥ x - b)) =
      -(WithLp.toLp 2 (CFC.sqrt D *ᵥ (b - A *ᵥ x))) := by
    ext i
    simp [Matrix.mulVec_sub]
  rw [hneg, norm_neg]

private theorem dotProduct_mulVec_left [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (x : n → ℝ) (v : m → ℝ) :
    dotProduct (M *ᵥ x) v = dotProduct x (Mᵀ *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private theorem norm_toLp_sq [Fintype m] (v : m → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = dotProduct v v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

private theorem dotProduct_posSemidef_mulVec_nonneg [Fintype m]
    {D : Matrix m m ℝ} (hD : D.PosSemidef) (v : m → ℝ) :
    0 ≤ dotProduct v (D *ᵥ v) := by
  classical
  have hsqrt_psd : (CFC.sqrt D).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)
  have hsymm : (CFC.sqrt D)ᵀ = CFC.sqrt D := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hsqrt_psd.isHermitian.eq
  have hmul : (CFC.sqrt D)ᵀ * CFC.sqrt D = D := by
    rw [hsymm]
    simpa [hsymm] using hD.sqrt_mul_transpose_sqrt
  have h : dotProduct v (D *ᵥ v) = ‖WithLp.toLp 2 (CFC.sqrt D *ᵥ v)‖ ^ 2 := by
    rw [norm_toLp_sq, dotProduct_mulVec_left, Matrix.mulVec_mulVec, hmul]
  rw [h]
  exact sq_nonneg _

/-- Quadratic form identity: for positive semidefinite `D`,
`‖D^{1/2}(Ax - b)‖₂² = (Ax - b)ᵀ D (Ax - b)`. -/
theorem wlsObjective_sq [Fintype m] [DecidableEq m] [Fintype n]
    {D : Matrix m m ℝ} (hD : D.PosSemidef) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    wlsObjective D A b x ^ 2 = dotProduct (A *ᵥ x - b) (D *ᵥ (A *ᵥ x - b)) := by
  have hsqrt_psd : (CFC.sqrt D).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)
  have hsymm : (CFC.sqrt D)ᵀ = CFC.sqrt D := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hsqrt_psd.isHermitian.eq
  have hmul : (CFC.sqrt D)ᵀ * CFC.sqrt D = D := by
    rw [hsymm]
    simpa [hsymm] using hD.sqrt_mul_transpose_sqrt
  rw [wlsObjective_def, norm_toLp_sq, dotProduct_mulVec_left, Matrix.mulVec_mulVec, hmul]

/-- For a diagonal weight matrix `D = diag(d)` with nonnegative entries `d i ≥ 0`,
`wlsObjective (diagonal d) A b x = ‖(√(d i) · ((Ax)_i - b_i))_i‖₂`. -/
theorem wlsObjective_diagonal [Fintype m] [DecidableEq m] [Fintype n]
    {d : m → ℝ} (hd : ∀ i, 0 ≤ d i) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    wlsObjective (Matrix.diagonal d) A b x =
      ‖WithLp.toLp 2 (fun i => Real.sqrt (d i) * ((A *ᵥ x) i - b i))‖ := by
  have hD : (Matrix.diagonal d).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hd
  have hsq : wlsObjective (Matrix.diagonal d) A b x ^ 2 =
      ‖WithLp.toLp 2 (fun i => Real.sqrt (d i) * ((A *ᵥ x) i - b i))‖ ^ 2 := by
    rw [wlsObjective_sq hD, norm_toLp_sq]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsqrt : Real.sqrt (d i) * Real.sqrt (d i) = d i := Real.mul_self_sqrt (hd i)
    calc
      ((A *ᵥ x) i - b i) * (d i * ((A *ᵥ x) i - b i))
          = ((A *ᵥ x) i - b i) * ((Real.sqrt (d i) * Real.sqrt (d i)) * ((A *ᵥ x) i - b i)) := by
            rw [hsqrt]
      _ = Real.sqrt (d i) * ((A *ᵥ x) i - b i) * (Real.sqrt (d i) * ((A *ᵥ x) i - b i)) := by
            ring
  nlinarith [wlsObjective_nonneg (Matrix.diagonal d) A b x,
    norm_nonneg (WithLp.toLp 2 (fun i => Real.sqrt (d i) * ((A *ᵥ x) i - b i)))]

/-! ### WLS Optimality and Equivalence with the Normal Equations -/

/-- A vector `x` is a solution to the weighted least squares problem (eq. (1)) if it globally
minimizes `wlsObjective D A b`. -/
@[nolint defsWithUnderscore]
def IsWLSSolution [Fintype m] [DecidableEq m] [Fintype n]
    (D : Matrix m m ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : Prop :=
  ∀ z : n → ℝ, wlsObjective D A b x ≤ wlsObjective D A b z

@[simp]
theorem isWLSSolution_iff [Fintype m] [DecidableEq m] [Fintype n]
    (D : Matrix m m ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    IsWLSSolution D A b x ↔ ∀ z : n → ℝ, wlsObjective D A b x ≤ wlsObjective D A b z := Iff.rfl

/-- Quadratic expansion of `wlsObjective D A b (x + t • h) ^ 2` along a direction `h`. -/
theorem wlsObjective_add_smul_sq [Fintype m] [DecidableEq m] [Fintype n]
    {D : Matrix m m ℝ} (hD : D.PosSemidef) (A : Matrix m n ℝ) (b : m → ℝ)
    (x h : n → ℝ) (t : ℝ) :
    wlsObjective D A b (x + t • h) ^ 2 =
      wlsObjective D A b x ^ 2 +
        2 * t * dotProduct h ((Aᵀ * D * A) *ᵥ x - (Aᵀ * D) *ᵥ b) +
        t ^ 2 * dotProduct (A *ᵥ h) (D *ᵥ (A *ᵥ h)) := by
  rw [wlsObjective_sq hD, wlsObjective_sq hD]
  have hsymm : Dᵀ = D := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.isHermitian.eq
  set r := A *ᵥ x - b
  have hr : A *ᵥ (x + t • h) - b = r + t • (A *ᵥ h) := by
    simp only [r, Matrix.mulVec_add, Matrix.mulVec_smul]
    ext i
    simp [sub_add_eq_add_sub, add_sub_assoc]
  rw [hr, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct]
  have hcross2 : dotProduct (A *ᵥ h) (D *ᵥ r) =
      dotProduct h ((Aᵀ * D * A) *ᵥ x - (Aᵀ * D) *ᵥ b) := by
    calc
      dotProduct (A *ᵥ h) (D *ᵥ r)
          = dotProduct h (Aᵀ *ᵥ (D *ᵥ r)) := dotProduct_mulVec_left A h (D *ᵥ r)
      _ = dotProduct h ((Aᵀ * D) *ᵥ (A *ᵥ x - b)) := by
            rw [Matrix.mulVec_mulVec]
      _ = dotProduct h ((Aᵀ * D * A) *ᵥ x - (Aᵀ * D) *ᵥ b) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  have hcross1 : dotProduct r (D *ᵥ (A *ᵥ h)) =
      dotProduct h ((Aᵀ * D * A) *ᵥ x - (Aᵀ * D) *ᵥ b) := by
    calc
      dotProduct r (D *ᵥ (A *ᵥ h))
          = dotProduct (D *ᵥ (A *ᵥ h)) r := dotProduct_comm _ _
      _ = dotProduct (A *ᵥ h) (Dᵀ *ᵥ r) := dotProduct_mulVec_left D (A *ᵥ h) r
      _ = dotProduct (A *ᵥ h) (D *ᵥ r) := by rw [hsymm]
      _ = dotProduct h ((Aᵀ * D * A) *ᵥ x - (Aᵀ * D) *ᵥ b) := hcross2
  simp only [smul_eq_mul, hcross1, hcross2]
  ring

/-- Section 1: for any positive semidefinite weight matrix `D`, a vector `x` solves the WLS
problem (eq. (1)) if and only if it satisfies the normal equations `Aᵀ D A x = Aᵀ D b`. -/
theorem isWLSSolution_iff_normalEquations [Fintype m] [DecidableEq m] [Fintype n]
    {D : Matrix m m ℝ} (hD : D.PosSemidef) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    IsWLSSolution D A b x ↔ (Aᵀ * D * A) *ᵥ x = (Aᵀ * D) *ᵥ b := by
  constructor
  · intro hx
    set g : n → ℝ := (Aᵀ * D * A) *ᵥ x - (Aᵀ * D) *ᵥ b
    have hg_zero : dotProduct g g = 0 := by
      set c := dotProduct g g
      set q := dotProduct (A *ᵥ g) (D *ᵥ (A *ᵥ g))
      have hq : 0 ≤ q := dotProduct_posSemidef_mulVec_nonneg hD (A *ᵥ g)
      have hmin : ∀ t : ℝ, 0 ≤ 2 * t * c + t ^ 2 * q := by
        intro t
        have hle := hx (x + t • g)
        have hsq : wlsObjective D A b x ^ 2 ≤ wlsObjective D A b (x + t • g) ^ 2 :=
          pow_le_pow_left₀ (wlsObjective_nonneg D A b x) hle 2
        rw [wlsObjective_add_smul_sq hD A b x g t] at hsq
        linarith
      have hstep := hmin (-c / (q + 1))
      have hden_pos : 0 < q + 1 := by linarith
      have hid : 2 * (-c / (q + 1)) * c + (-c / (q + 1)) ^ 2 * q =
          -(c ^ 2 * (q + 2)) / (q + 1) ^ 2 := by
        field_simp [hden_pos.ne']
        ring
      rw [hid] at hstep
      have hnum : 0 ≤ -(c ^ 2 * (q + 2)) := by
        have hmul := mul_nonneg hstep (sq_nonneg (q + 1))
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hden_pos.ne')] at hmul
        exact hmul
      have hq2 : 0 < q + 2 := by linarith
      have hc2 : c ^ 2 = 0 := by nlinarith [sq_nonneg c]
      exact sq_eq_zero_iff.mp hc2
    have hg : g = 0 := by
      ext j
      have hsum : ∑ i : n, (g i) ^ 2 = 0 := by
        simpa [dotProduct, sq] using hg_zero
      have hterm : (g j) ^ 2 = 0 := by
        have hle : (g j) ^ 2 ≤ ∑ i : n, (g i) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (g i)) (Finset.mem_univ j)
        nlinarith [sq_nonneg (g j)]
      exact sq_eq_zero_iff.mp hterm
    exact sub_eq_zero.mp hg
  · intro hne z
    have hq : 0 ≤ dotProduct (A *ᵥ (z - x)) (D *ᵥ (A *ᵥ (z - x))) :=
      dotProduct_posSemidef_mulVec_nonneg hD (A *ᵥ (z - x))
    have hzx : x + (1 : ℝ) • (z - x) = z := by
      ext j
      simp
    have hsq := wlsObjective_add_smul_sq hD A b x (z - x) 1
    rw [hzx, hne, sub_self, dotProduct_zero] at hsq
    have hsq_le : wlsObjective D A b x ^ 2 ≤ wlsObjective D A b z ^ 2 := by
      nlinarith
    nlinarith [wlsObjective_nonneg D A b x, wlsObjective_nonneg D A b z]

/-! ### Equivalence with the Augmented System (eq. (2)) -/

/-- Section 1, eq. (2): algebraic equivalence between the augmented system
`[[α D⁻¹, A], [Aᵀ, 0]] [α⁻¹ y; x] = [b; 0]` and the pair `y = D(b - Ax)`,
`Aᵀ D A x = Aᵀ D b`. -/
theorem augmentedMatrix_mulVec_iff [Fintype m] [DecidableEq m] [Fintype n]
    {D : Matrix m m ℝ} (hD : D.PosDef) {α : ℝ} (hα : α ≠ 0)
    (A : Matrix m n ℝ) (b : m → ℝ) (y : m → ℝ) (x : n → ℝ) :
    augmentedMatrix α D A *ᵥ Sum.elim (α⁻¹ • y) x = Sum.elim b 0 ↔
      y = D *ᵥ (b - A *ᵥ x) ∧ (Aᵀ * D * A) *ᵥ x = (Aᵀ * D) *ᵥ b := by
  have hDu : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hDDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hDu
  have hDinvD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hDu
  rw [augmentedMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have htop : (α • D⁻¹) *ᵥ (α⁻¹ • y) + A *ᵥ x = D⁻¹ *ᵥ y + A *ᵥ x := by
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hα, one_smul]
  have hbot : Aᵀ *ᵥ (α⁻¹ • y) + (0 : Matrix n n ℝ) *ᵥ x = α⁻¹ • (Aᵀ *ᵥ y) := by
    rw [Matrix.mulVec_smul, Matrix.zero_mulVec, add_zero]
  rw [htop, hbot]
  constructor
  · intro h
    have h1 : D⁻¹ *ᵥ y + A *ᵥ x = b := by
      ext i
      simpa using congr_fun h (Sum.inl i)
    have h2 : α⁻¹ • (Aᵀ *ᵥ y) = 0 := by
      ext j
      simpa using congr_fun h (Sum.inr j)
    have hy : y = D *ᵥ (b - A *ᵥ x) := by
      have h1' : D⁻¹ *ᵥ y = b - A *ᵥ x := eq_sub_of_add_eq h1
      calc
        y = (1 : Matrix m m ℝ) *ᵥ y := (Matrix.one_mulVec y).symm
        _ = (D * D⁻¹) *ᵥ y := by rw [hDDinv]
        _ = D *ᵥ (D⁻¹ *ᵥ y) := by rw [Matrix.mulVec_mulVec]
        _ = D *ᵥ (b - A *ᵥ x) := by rw [h1']
    have hAy : Aᵀ *ᵥ y = 0 := by
      have h' := congr_arg (fun v => α • v) h2
      simpa [smul_smul, mul_inv_cancel₀ hα] using h'
    have hne : (Aᵀ * D * A) *ᵥ x = (Aᵀ * D) *ᵥ b := by
      rw [hy, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hAy
      exact (sub_eq_zero.mp hAy).symm
    exact ⟨hy, hne⟩
  · rintro ⟨hy, hne⟩
    ext k
    cases k with
    | inl i =>
      have h1 : D⁻¹ *ᵥ y + A *ᵥ x = b := by
        rw [hy, Matrix.mulVec_mulVec, hDinvD, Matrix.one_mulVec, sub_add_cancel]
      simpa using congr_fun h1 i
    | inr j =>
      have hAy : Aᵀ *ᵥ y = 0 := by
        rw [hy, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hne, sub_self]
      simp [hAy]

/-- Section 1, eq. (2): for `D` positive definite and `α ≠ 0`, `x` is a WLS solution if and only
if `[α⁻¹ D(b - Ax); x]` solves the augmented linear system. -/
theorem isWLSSolution_iff_augmentedMatrix [Fintype m] [DecidableEq m] [Fintype n]
    {D : Matrix m m ℝ} (hD : D.PosDef) {α : ℝ} (hα : α ≠ 0)
    (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    IsWLSSolution D A b x ↔
      augmentedMatrix α D A *ᵥ Sum.elim (α⁻¹ • (D *ᵥ (b - A *ᵥ x))) x = Sum.elim b 0 := by
  rw [augmentedMatrix_mulVec_iff hD hα, isWLSSolution_iff_normalEquations hD.posSemidef]
  simp

/-! ### Invertibility and Uniqueness under Full Column Rank -/

/-- If `D` is positive definite and `A` has full column rank (`A.mulVec` injective), then
`Aᵀ D A` is positive definite. -/
theorem posDef_transpose_mul_posDef_mul [Fintype m] [Fintype n]
    {D : Matrix m m ℝ} (hD : D.PosDef) {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    (Aᵀ * D * A).PosDef := by
  have hA_vec : Function.Injective Aᵀ.vecMul := by
    intro x y hxy
    apply hA
    simpa [Matrix.vecMul_transpose] using hxy
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same hA_vec

/-- Under `D.PosDef` and full column rank of `A`, the normal-equations matrix `Aᵀ D A` is
invertible. -/
theorem isUnit_transpose_mul_posDef_mul [Fintype m] [Fintype n] [DecidableEq n]
    {D : Matrix m m ℝ} (hD : D.PosDef) {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    IsUnit (Aᵀ * D * A) :=
  (posDef_transpose_mul_posDef_mul hD hA).isUnit

/-- Under `D.PosDef`, `α ≠ 0`, and full column rank of `A`, the augmented WLS matrix
`Ã = [[α D⁻¹, A], [Aᵀ, 0]]` is invertible. -/
theorem isUnit_augmentedMatrix [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {D : Matrix m m ℝ} (hD : D.PosDef) {α : ℝ} (hα : α ≠ 0)
    {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    IsUnit (augmentedMatrix α D A) := by
  set S : Matrix n n ℝ := Aᵀ * D * A
  have hDu : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hSu : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (isUnit_transpose_mul_posDef_mul hD hA)
  have hDinvD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hDu
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSu
  set B : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
    Matrix.fromBlocks
      (α⁻¹ • (D - D * A * S⁻¹ * Aᵀ * D))
      (D * A * S⁻¹)
      (S⁻¹ * Aᵀ * D)
      ((-α) • S⁻¹)
  have hmul : augmentedMatrix α D A * B = 1 := by
    rw [augmentedMatrix_def]
    simp only [B, Matrix.fromBlocks_multiply, Matrix.zero_mul, add_zero,
      ← Matrix.fromBlocks_one]
    congr 1
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα, one_smul,
        Matrix.mul_sub, hDinvD]
      have hcancel : D⁻¹ * (D * A * S⁻¹ * Aᵀ * D) = A * S⁻¹ * Aᵀ * D := by
        simp only [← Matrix.mul_assoc, hDinvD, Matrix.one_mul]
      rw [hcancel]
      simp [Matrix.mul_assoc]
    · rw [Matrix.smul_mul, Matrix.mul_smul, neg_smul]
      have hcancel : D⁻¹ * (D * A * S⁻¹) = A * S⁻¹ := by
        simp only [← Matrix.mul_assoc, hDinvD, Matrix.one_mul]
      rw [hcancel, add_neg_cancel]
    · rw [Matrix.mul_smul, Matrix.mul_sub]
      have hS : Aᵀ * (D * A * S⁻¹ * Aᵀ * D) = Aᵀ * D := by
        calc
          Aᵀ * (D * A * S⁻¹ * Aᵀ * D)
              = (Aᵀ * D * A) * S⁻¹ * (Aᵀ * D) := by simp [Matrix.mul_assoc]
          _ = (S * S⁻¹) * (Aᵀ * D) := rfl
          _ = Aᵀ * D := by rw [hSSinv, Matrix.one_mul]
      rw [hS, sub_self, smul_zero]
    · calc
        Aᵀ * (D * A * S⁻¹) = (Aᵀ * D * A) * S⁻¹ := by simp [Matrix.mul_assoc]
        _ = S * S⁻¹ := rfl
        _ = 1 := hSSinv
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩

/-- Under `D.PosDef` and full column rank of `A`, the WLS problem has a unique solution
`x = (Aᵀ D A)⁻¹ Aᵀ D b`. -/
theorem existsUnique_isWLSSolution [Fintype m] [DecidableEq m] [Fintype n]
    {D : Matrix m m ℝ} (hD : D.PosDef) {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec)
    (b : m → ℝ) :
    ∃! x : n → ℝ, IsWLSSolution D A b x := by
  classical
  have hSu : IsUnit (Aᵀ * D * A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_posDef_mul hD hA)
  refine ⟨(Aᵀ * D * A)⁻¹ *ᵥ ((Aᵀ * D) *ᵥ b), ?_, ?_⟩
  · dsimp only
    rw [isWLSSolution_iff_normalEquations hD.posSemidef, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hSu, Matrix.one_mulVec]
  · intro x hx
    rw [isWLSSolution_iff_normalEquations hD.posSemidef] at hx
    calc
      x = (1 : Matrix n n ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = ((Aᵀ * D * A)⁻¹ * (Aᵀ * D * A)) *ᵥ x := by rw [Matrix.nonsing_inv_mul _ hSu]
      _ = (Aᵀ * D * A)⁻¹ *ᵥ ((Aᵀ * D * A) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = (Aᵀ * D * A)⁻¹ *ᵥ ((Aᵀ * D) *ᵥ b) := by rw [hx]

/-! ### Exact Iterative Refinement Step (Algorithm 1) -/

/-- Exact residual `r = b - A x` in iterative refinement (Algorithm 1, line 3). -/
@[nolint defsWithUnderscore]
def irResidual [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : m → ℝ :=
  b - A *ᵥ x

theorem irResidual_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    irResidual A b x = b - A *ᵥ x := by rfl

@[simp]
theorem irResidual_apply [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (i : m) :
    irResidual A b x i = b i - (A *ᵥ x) i := by rfl

/-- Exact correction step of Algorithm 1: if `A d = b - A x`, then `A (x + d) = b`. -/
theorem mulVec_add_of_mulVec_eq_irResidual [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (x d : n → ℝ)
    (hd : A *ᵥ d = irResidual A b x) :
    A *ᵥ (x + d) = b := by
  rw [Matrix.mulVec_add, hd, irResidual_def, add_sub_cancel]

/-- Exact one-step iterative refinement applied to the augmented WLS system recovers the WLS
solution and scaled residual. -/
theorem augmentedMatrix_exactIRStep_isWLSSolution [Fintype m] [DecidableEq m] [Fintype n]
    {D : Matrix m m ℝ} (hD : D.PosDef) {α : ℝ} (hα : α ≠ 0)
    (A : Matrix m n ℝ) (b : m → ℝ) (z₀ d : m ⊕ n → ℝ)
    (hd : augmentedMatrix α D A *ᵥ d =
      irResidual (augmentedMatrix α D A) (Sum.elim b 0) z₀) :
    IsWLSSolution D A b ((z₀ + d) ∘ Sum.inr) ∧
      (z₀ + d) ∘ Sum.inl = α⁻¹ • (D *ᵥ (b - A *ᵥ ((z₀ + d) ∘ Sum.inr))) := by
  have hsol : augmentedMatrix α D A *ᵥ (z₀ + d) = Sum.elim b 0 :=
    mulVec_add_of_mulVec_eq_irResidual (augmentedMatrix α D A) (Sum.elim b 0) z₀ d hd
  set u : m → ℝ := (z₀ + d) ∘ Sum.inl
  set x : n → ℝ := (z₀ + d) ∘ Sum.inr
  have hdecomp : z₀ + d = Sum.elim (α⁻¹ • (α • u)) x := by
    ext k
    cases k with
    | inl i => simp [u, smul_smul, inv_mul_cancel₀ hα]
    | inr j => simp [x]
  rw [hdecomp, augmentedMatrix_mulVec_iff hD hα] at hsol
  rcases hsol with ⟨hy, hne⟩
  refine ⟨(isWLSSolution_iff_normalEquations hD.posSemidef A b x).mpr hne, ?_⟩
  have hu : u = α⁻¹ • (α • u) := by
    simp [smul_smul, inv_mul_cancel₀ hα]
  rw [hu, hy]

/-! ### Non-Vacuity Witness -/

/-- Concrete `3 × 2` full-column-rank WLS witness with `D = diag(1, 4, 9)`, `α = 1`,
`A = [[1, 0], [0, 1], [1, 1]]`, and `b = [-35, -7, 7]`. All standing hypotheses hold jointly,
the unique WLS solution is `x* = [1, 2]` with objective value `42`, and the augmented system
is invertible and solved by `[[-36, -36, 36]; [1, 2]]`. -/
theorem wls_nonvacuity_example :
    let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), 4, 9]
    let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]
    let b : Fin 3 → ℝ := ![-35, -7, 7]
    let xstar : Fin 2 → ℝ := ![1, 2]
    let ystar : Fin 3 → ℝ := ![-36, -36, 36]
    D.PosDef ∧
      Function.Injective A.mulVec ∧
      IsUnit (augmentedMatrix (1 : ℝ) D A) ∧
      IsWLSSolution D A b xstar ∧
      (∀ z : Fin 2 → ℝ, IsWLSSolution D A b z → z = xstar) ∧
      wlsObjective D A b xstar = 42 ∧
      augmentedMatrix (1 : ℝ) D A *ᵥ Sum.elim ((1 : ℝ)⁻¹ • ystar) xstar = Sum.elim b 0 := by
  dsimp only
  set D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), 4, 9]
  set A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]
  set b : Fin 3 → ℝ := ![-35, -7, 7]
  set xstar : Fin 2 → ℝ := ![1, 2]
  set ystar : Fin 3 → ℝ := ![-36, -36, 36]
  have hD : D.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hA : Function.Injective A.mulVec := by
    intro u v huv
    have h0 : u 0 = v 0 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun huv 0
    have h1 : u 1 = v 1 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun huv 1
    ext j
    fin_cases j
    · exact h0
    · exact h1
  have hAugUnit : IsUnit (augmentedMatrix (1 : ℝ) D A) :=
    isUnit_augmentedMatrix hD one_ne_zero hA
  have hne : (Aᵀ * D * A) *ᵥ xstar = (Aᵀ * D) *ᵥ b := by
    ext j
    fin_cases j <;>
      simp [A, D, b, xstar, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_three] <;>
      norm_num
  have hsol : IsWLSSolution D A b xstar :=
    (isWLSSolution_iff_normalEquations hD.posSemidef A b xstar).mpr hne
  have huniq : ∀ z : Fin 2 → ℝ, IsWLSSolution D A b z → z = xstar := by
    rcases existsUnique_isWLSSolution hD hA b with ⟨x₀, _, hx₀_uniq⟩
    intro z hz
    rw [hx₀_uniq z hz, hx₀_uniq xstar hsol]
  have hobj : wlsObjective D A b xstar = 42 := by
    have hd : ∀ i : Fin 3, 0 ≤ (![(1 : ℝ), 4, 9] : Fin 3 → ℝ) i := by
      intro i; fin_cases i <;> norm_num
    rw [wlsObjective_diagonal hd]
    have hsq : ‖WithLp.toLp 2 (fun i : Fin 3 =>
        Real.sqrt (![(1 : ℝ), 4, 9] i) * ((A *ᵥ xstar) i - b i))‖ ^ 2 = (42 : ℝ) ^ 2 := by
      rw [norm_toLp_sq]
      simp only [dotProduct, Fin.sum_univ_three, A, b, xstar, Matrix.mulVec,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.of_apply, Matrix.cons_val']
      norm_num
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4, h9]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin 3 =>
      Real.sqrt (![(1 : ℝ), 4, 9] i) * ((A *ᵥ xstar) i - b i)))]
  have hy : ystar = D *ᵥ (b - A *ᵥ xstar) := by
    ext i
    fin_cases i <;>
      simp [D, A, b, xstar, ystar, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have haug : augmentedMatrix (1 : ℝ) D A *ᵥ Sum.elim ((1 : ℝ)⁻¹ • ystar) xstar = Sum.elim b 0 :=
    (augmentedMatrix_mulVec_iff hD one_ne_zero A b ystar xstar).mpr ⟨hy, hne⟩
  exact ⟨hD, hA, hAugUnit, hsol, huniq, hobj, haug⟩

end

end Papers.arxiv_2401_03755

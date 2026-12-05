module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Xin Mao, Can Chen,
   "Controllability and Observability of Temporal Hypergraphs", arXiv:2408.12085 (v1),
   https://arxiv.org/abs/2408.12085. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2408_12085.Controllability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Time-Linear Closed-Form Controllability Column Evaluation API

Closed-form column evaluation formulas for time-linear multi-order temporal hypergraph families
`A 2 t = t • A₂`, `A 3 t = t • A₃` with either time-linear inputs `B(t) = t • B₀` or constant
driver-node inputs `B(t) = B₀`, supporting Section V of *Controllability and Observability of
Temporal Hypergraphs* (`arXiv:2408.12085v1`) under standard Lean axioms.
-/

@[expose] public section

open scoped Finset Matrix Topology

namespace Papers.arxiv_2408_12085

/-! ### Time-Linear Closed-Form Column Evaluation API -/

/-- Multi-order temporal tensor family with `A 2 t = t • A₂` and `A 3 t = t • A₃`. -/
def timeLinearFamily {n : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ) : (j : ℕ) → ℝ →
    CubicTensor j n ℝ
  | 2, t => t • A₂
  | 3, t => t • A₃
  | _, _ => 0

/-- If `A₂` and `A₃` are symmetric, `timeLinearFamily A₂ A₃` is symmetric up to order `3`. -/
theorem isSymmetricTemporalFamily_timeLinearFamily {n : ℕ} {A₂ : CubicTensor 2 n ℝ} {A₃ :
    CubicTensor 3 n ℝ} (hA₂ : A₂.IsSymmetric) (hA₃ : A₃.IsSymmetric) : IsSymmetricTemporalFamily
    (timeLinearFamily A₂ A₃) 3 := by
  intro j hj t; rcases Finset.mem_Icc.mp hj with ⟨_, _⟩; have hj23 : j = 2 ∨ j = 3 := by omega
  rcases hj23 with rfl | rfl
  · exact fun π idx ↦ by simp [timeLinearFamily, hA₂ π idx]
  · exact fun π idx ↦ by simp [timeLinearFamily, hA₃ π idx]

/-- Time-independent base drift `A₂ x + A₃ x^2` of `timeLinearFamily A₂ A₃`. -/
def baseDrift {n : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ) (x : Fin n → ℝ) : Fin n → ℝ
    := A₂.toMatrix *ᵥ x + A₃.vecContract x

/-- Time-independent base Jacobian `A₂ + 2 A₃ x` of `timeLinearFamily A₂ A₃`. -/
def baseJac {n : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ) (x : Fin n → ℝ) : Matrix
    (Fin n) (Fin n) ℝ := A₂.toMatrix + (2 : ℝ) • A₃.matContract x

@[simp, grind =] theorem baseDrift_zero_left {n : ℕ} (A₃ : CubicTensor 3 n ℝ) (x : Fin n → ℝ) :
    baseDrift 0 A₃ x = A₃.vecContract x := by
  have h0 : (0 : CubicTensor 2 n ℝ).toMatrix = 0 := by ext i j; rfl
  simp [baseDrift, h0]

@[simp, grind =] theorem baseJac_zero_left {n : ℕ} (A₃ : CubicTensor 3 n ℝ) (x : Fin n → ℝ) :
    baseJac 0 A₃ x = (2 : ℝ) • A₃.matContract x := by
  have h0 : (0 : CubicTensor 2 n ℝ).toMatrix = 0 := by ext i j; rfl
  simp [baseJac, h0]

/-- Drift factorization `temporalHypergraphDrift (timeLinearFamily A₂ A₃) 3 x t = t • baseDrift`. -/
theorem temporalHypergraphDrift_timeLinearFamily {n : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor
    3 n ℝ) (x : Fin n → ℝ) (t : ℝ) : temporalHypergraphDrift (timeLinearFamily A₂ A₃) 3 x t = t •
    baseDrift A₂ A₃ x := by
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  rw [temporalHypergraphDrift_def, hIcc, Finset.sum_pair (by decide)]
  change (t • A₂).vecContract x + (t • A₃).vecContract x = _
  rw [CubicTensor.vecContract_smul_left, CubicTensor.vecContract_smul_left,
    CubicTensor.vecContract_two_eq_mulVec, ← smul_add, baseDrift]

/-- Factorization `temporalDriftJacobian (timeLinearFamily A₂ A₃) 3 x t = t • baseJac A₂ A₃ x`. -/
theorem temporalDriftJacobian_timeLinearFamily {n : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3
    n ℝ) (x : Fin n → ℝ) (t : ℝ) : temporalDriftJacobian (timeLinearFamily A₂ A₃) 3 x t = t •
    baseJac A₂ A₃ x := by
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  rw [temporalDriftJacobian_def, hIcc, Finset.sum_pair (by decide)]
  change ((2 : ℝ) - 1) • (t • A₂).matContract x + ((3 : ℝ) - 1) • (t • A₃).matContract x = _
  rw [CubicTensor.matContract_smul_left, CubicTensor.matContract_smul_left,
    CubicTensor.matContract_two_eq_toMatrix, baseJac, smul_add]
  ext i j; simp; ring

/-- For symmetric `(A₂, A₃)`, `baseDrift A₂ A₃` has Fréchet derivative `baseJac A₂ A₃ x`. -/
theorem hasFDerivAt_baseDrift {n : ℕ} {A₂ : CubicTensor 2 n ℝ} {A₃ : CubicTensor 3 n ℝ} (hA₂ :
    A₂.IsSymmetric) (hA₃ : A₃.IsSymmetric) (x : Fin n → ℝ) : HasFDerivAt (baseDrift A₂ A₃) (baseJac
    A₂ A₃ x).mulVecLin.toContinuousLinearMap x := by
  have hsym := isSymmetricTemporalFamily_timeLinearFamily hA₂ hA₃
  have h1 := hsym.hasFDerivAt_temporalHypergraphDrift x 1
  have hfun : (fun y ↦ temporalHypergraphDrift (timeLinearFamily A₂ A₃) 3 y 1) = baseDrift A₂ A₃ :=
    by funext y; rw [temporalHypergraphDrift_timeLinearFamily, one_smul]
  rw [hfun] at h1; convert h1 using 1; ext v i
  have happ := hsym.fderiv_temporalHypergraphDrift_apply x v 1
  rw [hfun, h1.fderiv, temporalDriftJacobian_timeLinearFamily, one_smul] at happ
  simpa using (congrFun happ i).symm

/-- Bilinear Fréchet derivative rule for `y ↦ (baseJac A₂ A₃ y) *ᵥ g y` when `A₃` is symmetric. -/
theorem hasFDerivAt_baseJac_mulVec {n : ℕ} (A₂ : CubicTensor 2 n ℝ) {A₃ : CubicTensor 3 n ℝ} (hA₃ :
    A₃.IsSymmetric) {g : (Fin n → ℝ) → (Fin n → ℝ)} {Dg : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {x : Fin n
    → ℝ} (hg : HasFDerivAt g Dg x) : HasFDerivAt (fun y ↦ (baseJac A₂ A₃ y) *ᵥ g y) ((baseJac A₂ A₃
    x).mulVecLin.toContinuousLinearMap.comp Dg + ((2 : ℝ) • A₃.matContract (g
    x)).mulVecLin.toContinuousLinearMap) x := by
  have hdecomp : (fun y ↦ (baseJac A₂ A₃ y) *ᵥ g y) = (fun y ↦ A₂.toMatrix *ᵥ g y) + fun y ↦ ∑ j :
      Fin n, ∑ l : Fin n, (y l * g y j) • fun i ↦ (2 : ℝ) * A₃ ![i, j, l] := by
    funext y i
    simp only [baseJac, Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, matContract_three_apply, Finset.sum_mul,
      Finset.mul_sum, add_mul]
    rw [Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hdecomp]
  have hlin : HasFDerivAt (fun y ↦ A₂.toMatrix *ᵥ g y)
      (A₂.toMatrix.mulVecLin.toContinuousLinearMap.comp Dg) x :=
    A₂.toMatrix.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp x hg
  have hbilin : HasFDerivAt
      (fun y ↦ ∑ j : Fin n, ∑ l : Fin n, (y l * g y j) • fun i ↦ (2 : ℝ) * A₃ ![i, j, l])
      (∑ j : Fin n, ∑ l : Fin n,
        ((x l • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp Dg +
          g x j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) l).smulRight
          (fun i ↦ (2 : ℝ) * A₃ ![i, j, l]))) x := by
    refine HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun l _ ↦ ?_
    have hyl := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) l).hasFDerivAt (x := x)
    have hgj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt.comp x hg
    exact (hyl.mul hgj).smul_const (fun i ↦ (2 : ℝ) * A₃ ![i, j, l])
  convert hlin.add hbilin using 1; ext v i
  change ((baseJac A₂ A₃ x) *ᵥ (Dg v) + ((2 : ℝ) • A₃.matContract (g x)) *ᵥ v) i = _
  rw [Matrix.smul_mulVec, matContract_three_mulVec_comm hA₃ (g x) v]
  simp only [baseJac, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.proj_apply, Matrix.mulVec, dotProduct, matContract_three_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [add_assoc]; congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Pointwise evaluation of `fderiv ℝ (fun y ↦ (baseJac A₂ A₃ y) *ᵥ g y) x v`. -/
theorem fderiv_baseJac_mulVec_apply {n : ℕ} (A₂ : CubicTensor 2 n ℝ) {A₃ : CubicTensor 3 n ℝ}
    (hA₃ : A₃.IsSymmetric) {g : (Fin n → ℝ) → (Fin n → ℝ)} {Dg : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {x : Fin n → ℝ} (hg : HasFDerivAt g Dg x) (v : Fin n → ℝ) : fderiv ℝ (fun y ↦ (baseJac A₂ A₃ y)
    *ᵥ g y) x v = (baseJac A₂ A₃ x) *ᵥ (Dg v) + (2 : ℝ) • ((A₃.matContract (g x)) *ᵥ v) := by
  rw [(hasFDerivAt_baseJac_mulVec A₂ hA₃ hg).fderiv]; simp

/-! #### Part (a): Closed-form columns for `timeLinearFamily 0 A₃` and `B(t) = t • B₀` -/

/-- Step 0 column (`q`) for `(0, A₃, t • B₀)` under `paperCtrlCol`. -/
theorem paperCtrlCol_timeLinear_step0 {n m : ℕ} (A₃ : CubicTensor 3 n ℝ) (B₀ : Matrix (Fin n)
    (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) (t : ℝ) : paperCtrlCol (timeLinearFamily 0 A₃) (fun s ↦ s
    • B₀) 3 0 q x t = t • fun i ↦ B₀ i q := rfl

/-- Step 0 column (`q`) for `(0, A₃, t • B₀)` under `lieCtrlCol`. -/
theorem lieCtrlCol_timeLinear_step0 {n m : ℕ} (A₃ : CubicTensor 3 n ℝ) (B₀ : Matrix (Fin n) (Fin m)
    ℝ) (q : Fin m) (x : Fin n → ℝ) (t : ℝ) : lieCtrlCol (timeLinearFamily 0 A₃) (fun s ↦ s • B₀) 3 0
    q x t = t • fun i ↦ B₀ i q := rfl

/-- Step 1 drift column (`Sum.inl q`) for `(0, A₃, t • B₀)` under `paperCtrlCol`. -/
theorem paperCtrlCol_timeLinear_step1_inl {n m : ℕ} (A₃ : CubicTensor 3 n ℝ) (B₀ : Matrix (Fin n)
    (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) (t : ℝ) : paperCtrlCol (timeLinearFamily 0 A₃) (fun s ↦ s
    • B₀) 3 1 (Sum.inl q) x t = (2 * t ^ 2) • ((A₃.matContract x) *ᵥ fun i ↦ B₀ i q) - fun i ↦ B₀ i
    q := by
  rw [paperCtrlCol_succ_inl, paperDriftStep_def, temporalDriftJacobian_timeLinearFamily,
    baseJac_zero_left]
  have hd : HasDerivAt (fun s : ℝ ↦ s • fun i ↦ B₀ i q) ((1 : ℝ) • fun i ↦ B₀ i q) t :=
    (hasDerivAt_id t).smul_const (fun i ↦ B₀ i q)
  change (t • (2 : ℝ) • A₃.matContract x) *ᵥ (t • fun i ↦ B₀ i q) -
    deriv (fun s : ℝ ↦ s • fun i ↦ B₀ i q) t = _
  rw [hd.deriv, one_smul]; ext i; simp [Matrix.smul_mulVec, Matrix.mulVec_smul]; ring

/-- Step 1 drift column (`Sum.inl q`) for `(0, A₃, t • B₀)` under `lieCtrlCol`. -/
theorem lieCtrlCol_timeLinear_step1_inl {n m : ℕ} (A₃ : CubicTensor 3 n ℝ) (B₀ : Matrix (Fin n)
    (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) (t : ℝ) : lieCtrlCol (timeLinearFamily 0 A₃) (fun s ↦ s •
    B₀) 3 1 (Sum.inl q) x t = (2 * t ^ 2) • ((A₃.matContract x) *ᵥ fun i ↦ B₀ i q) - fun i ↦ B₀ i q
    := by rw [lieCtrlCol_one_eq_paperCtrlCol_one, paperCtrlCol_timeLinear_step1_inl]

/-- Step 2 input-bracket column for symmetric `(0, A₃, t • B₀)` under `paperCtrlCol`. -/
theorem paperCtrlCol_timeLinear_step2_inr_inl {n m : ℕ} {A₃ : CubicTensor 3 n ℝ} (hA₃ :
    A₃.IsSymmetric) (B₀ : Matrix (Fin n) (Fin m) ℝ) (q r : Fin m) (x : Fin n → ℝ) (t : ℝ) :
    paperCtrlCol (timeLinearFamily 0 A₃) (fun s ↦ s • B₀) 3 2 (Sum.inr (Sum.inl q, r)) x t = (-2 * t
    ^ 3) • ((A₃.matContract fun i ↦ B₀ i q) *ᵥ fun i ↦ B₀ i r) := by
  rw [paperCtrlCol_succ_inr, inputBracketStep_def]
  have hcol1 : (fun y ↦ paperCtrlCol (timeLinearFamily 0 A₃) (fun s ↦ s • B₀) 3 1 (Sum.inl q) y t) =
      fun y ↦ (t ^ 2 • fun z ↦ (baseJac 0 A₃ z) *ᵥ fun i ↦ B₀ i q) y - fun i ↦ B₀ i q := by
    funext y i; rw [paperCtrlCol_timeLinear_step1_inl]; dsimp; rw [baseJac_zero_left]
    simp [Matrix.smul_mulVec]; ring
  have hfd :=
    ((hasFDerivAt_baseJac_mulVec 0 hA₃ (hasFDerivAt_const (fun i ↦ B₀ i q) x)).const_smul (t ^
      2)).sub_const (fun i ↦ B₀ i q)
  have hB : (fun r_1 ↦ (t • B₀) r_1 r) = t • fun i ↦ B₀ i r := rfl
  rw [hcol1, hfd.fderiv, hB]; ext i; simp; ring

/-- Step 2 input-bracket column for symmetric `(0, A₃, t • B₀)` under `lieCtrlCol`. -/
theorem lieCtrlCol_timeLinear_step2_inr_inl {n m : ℕ} {A₃ : CubicTensor 3 n ℝ} (hA₃ :
    A₃.IsSymmetric) (B₀ : Matrix (Fin n) (Fin m) ℝ) (q r : Fin m) (x : Fin n → ℝ) (t : ℝ) :
    lieCtrlCol (timeLinearFamily 0 A₃) (fun s ↦ s • B₀) 3 2 (Sum.inr (Sum.inl q, r)) x t = (-2 * t ^
    3) • ((A₃.matContract fun i ↦ B₀ i q) *ᵥ fun i ↦ B₀ i r) := by
  rw [lieCtrlCol_succ_inr, lieCtrlCol_one_eq_paperCtrlCol_one, ← paperCtrlCol_succ_inr,
    paperCtrlCol_timeLinear_step2_inr_inl hA₃]

/-- Step 3 drift-of-bracket column for symmetric `(0, A₃, t • B₀)` under `paperCtrlCol`. -/
theorem paperCtrlCol_timeLinear_step3_inl_inr_inl {n m : ℕ} {A₃ : CubicTensor 3 n ℝ} (hA₃ :
    A₃.IsSymmetric) (B₀ : Matrix (Fin n) (Fin m) ℝ) (q r : Fin m) (x : Fin n → ℝ) (t : ℝ) :
    paperCtrlCol (timeLinearFamily 0 A₃) (fun s ↦ s • B₀) 3 3 (Sum.inl (Sum.inr (Sum.inl q, r))) x t
    = (-4 * t ^ 4) • ((A₃.matContract x) *ᵥ ((A₃.matContract fun i ↦ B₀ i q) *ᵥ fun i ↦ B₀ i r)) +
    (6 * t ^ 2) • ((A₃.matContract fun i ↦ B₀ i q) *ᵥ fun i ↦ B₀ i r) := by
  let v := (A₃.matContract fun i ↦ B₀ i q) *ᵥ fun i ↦ B₀ i r
  have hcol2 : paperCtrlCol (timeLinearFamily 0 A₃) (fun s ↦ s • B₀) 3 2 (Sum.inr (Sum.inl q, r)) =
      fun _ s ↦ (-2 * s ^ 3) • v :=
    funext fun y ↦ funext fun s ↦ paperCtrlCol_timeLinear_step2_inr_inl hA₃ B₀ q r y s
  rw [paperCtrlCol_succ_inl, hcol2, paperDriftStep_def, temporalDriftJacobian_timeLinearFamily,
    baseJac_zero_left]
  have hd : HasDerivAt (fun s : ℝ ↦ (-2 * s ^ 3) • v) ((-2 * (3 * t ^ 2)) • v) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ -2 * s ^ 3) (-2 * (3 * t ^ 2)) t := by
      simpa using (hasDerivAt_pow 3 t).const_mul (-2 : ℝ)
    exact hp.smul_const v
  rw [hd.deriv, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul]; ext i; simp [v]; ring

/-- Step 3 drift-of-bracket column for symmetric `(0, A₃, t • B₀)` under `lieCtrlCol`. -/
theorem lieCtrlCol_timeLinear_step3_inl_inr_inl {n m : ℕ} {A₃ : CubicTensor 3 n ℝ} (hA₃ :
    A₃.IsSymmetric) (B₀ : Matrix (Fin n) (Fin m) ℝ) (q r : Fin m) (x : Fin n → ℝ) (t : ℝ) :
    lieCtrlCol (timeLinearFamily 0 A₃) (fun s ↦ s • B₀) 3 3 (Sum.inl (Sum.inr (Sum.inl q, r))) x t =
    (-4 * t ^ 4) • ((A₃.matContract x) *ᵥ ((A₃.matContract fun i ↦ B₀ i q) *ᵥ fun i ↦ B₀ i r)) + (6
    * t ^ 2) • ((A₃.matContract fun i ↦ B₀ i q) *ᵥ fun i ↦ B₀ i r) := by
  have hcol2 : lieCtrlCol (timeLinearFamily 0 A₃) (fun s ↦ s • B₀) 3 2 (Sum.inr (Sum.inl q, r)) =
      paperCtrlCol (timeLinearFamily 0 A₃) (fun s ↦ s • B₀) 3 2 (Sum.inr (Sum.inl q, r)) := by
    funext y s
    rw [lieCtrlCol_timeLinear_step2_inr_inl hA₃, paperCtrlCol_timeLinear_step2_inr_inl hA₃]
  rw [lieCtrlCol_succ_inl, hcol2, ← paperCtrlCol_timeLinear_step3_inl_inr_inl hA₃,
    paperCtrlCol_succ_inl]
  have hconst : paperCtrlCol (timeLinearFamily 0 A₃) (fun s ↦ s • B₀) 3 2 (Sum.inr (Sum.inl q, r)) =
      fun _ s ↦ (-2 * s ^ 3) • ((A₃.matContract fun i ↦ B₀ i q) *ᵥ fun i ↦ B₀ i r) :=
    funext fun y ↦ funext fun s ↦ paperCtrlCol_timeLinear_step2_inr_inl hA₃ B₀ q r y s
  rw [hconst, lieDriftStep_const_state_eq_paperDriftStep]

/-! #### Part (b): Closed-form columns for `timeLinearFamily A₂ A₃` and constant `B₀` -/

/-- First-order base drift-column vector field `g₁(x) = (baseJac A₂ A₃ x) *ᵥ b_q`. -/
def constCtrlG1 {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ) (B₀ : Matrix (Fin n)
    (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) : Fin n → ℝ := (baseJac A₂ A₃ x) *ᵥ fun i ↦ B₀ i q

/-- State derivative `Dg₁[v] = 2 (A₃ b_q) *ᵥ v` of `constCtrlG1 A₂ A₃ B₀ q`. -/
def constCtrlDG1 {n m : ℕ} (A₃ : CubicTensor 3 n ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) (q : Fin m) (v :
    Fin n → ℝ) : Fin n → ℝ := (2 : ℝ) • ((A₃.matContract fun i ↦ B₀ i q) *ᵥ v)

/-- Second-order base drift-column vector field `g₂_paper(x) = (baseJac A₂ A₃ x) *ᵥ g₁(x)`. -/
def constCtrlG2Paper {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ) (B₀ : Matrix
    (Fin n) (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) : Fin n → ℝ := (baseJac A₂ A₃ x) *ᵥ constCtrlG1
    A₂ A₃ B₀ q x

/-- State derivative `Dg₂_paper(x)[v] = (baseJac A₂ A₃ x) *ᵥ Dg₁[v] + 2 (A₃ g₁(x)) *ᵥ v`. -/
def constCtrlDG2Paper {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ) (B₀ : Matrix
    (Fin n) (Fin m) ℝ) (q : Fin m) (x v : Fin n → ℝ) : Fin n → ℝ := (baseJac A₂ A₃ x) *ᵥ
    constCtrlDG1 A₃ B₀ q v + (2 : ℝ) • ((A₃.matContract (constCtrlG1 A₂ A₃ B₀ q x)) *ᵥ v)

/-- Second-order base drift-column vector field `g₂_lie(x)` under the full Lie-bracket recursion. -/
def constCtrlG2Lie {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ) (B₀ : Matrix (Fin n)
    (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) : Fin n → ℝ := constCtrlG2Paper A₂ A₃ B₀ q x -
    constCtrlDG1 A₃ B₀ q (baseDrift A₂ A₃ x)

/-- State derivative `Dg₂_lie(x)[v] = Dg₂_paper(x)[v] - Dg₁[(baseJac A₂ A₃ x) *ᵥ v]`. -/
def constCtrlDG2Lie {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ) (B₀ : Matrix (Fin n)
    (Fin m) ℝ) (q : Fin m) (x v : Fin n → ℝ) : Fin n → ℝ := constCtrlDG2Paper A₂ A₃ B₀ q x v -
    constCtrlDG1 A₃ B₀ q ((baseJac A₂ A₃ x) *ᵥ v)

/-- Fréchet derivative of `constCtrlG1 A₂ A₃ B₀ q` at `x` for symmetric `A₃`. -/
theorem hasFDerivAt_constCtrlG1 {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) {A₃ : CubicTensor 3 n ℝ} (hA₃ :
    A₃.IsSymmetric) (B₀ : Matrix (Fin n) (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) : HasFDerivAt
    (constCtrlG1 A₂ A₃ B₀ q) ((2 : ℝ) • A₃.matContract fun i ↦ B₀ i
    q).mulVecLin.toContinuousLinearMap x := by
  have h := hasFDerivAt_baseJac_mulVec A₂ hA₃ (hasFDerivAt_const (fun i ↦ B₀ i q) x)
  simpa [constCtrlG1] using h

/-- Fréchet derivative of `constCtrlG2Paper A₂ A₃ B₀ q` at `x` for symmetric `A₃`. -/
theorem hasFDerivAt_constCtrlG2Paper {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) {A₃ : CubicTensor 3 n ℝ}
    (hA₃ : A₃.IsSymmetric) (B₀ : Matrix (Fin n) (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) : HasFDerivAt
    (constCtrlG2Paper A₂ A₃ B₀ q) ((baseJac A₂ A₃ x).mulVecLin.toContinuousLinearMap.comp ((2 : ℝ) •
    A₃.matContract fun i ↦ B₀ i q).mulVecLin.toContinuousLinearMap + ((2 : ℝ) • A₃.matContract
    (constCtrlG1 A₂ A₃ B₀ q x)).mulVecLin.toContinuousLinearMap) x := hasFDerivAt_baseJac_mulVec A₂
    hA₃ (hasFDerivAt_constCtrlG1 A₂ hA₃ B₀ q x)

/-- Fréchet derivative of `constCtrlG2Lie A₂ A₃ B₀ q` at `x` for symmetric `(A₂, A₃)`. -/
theorem hasFDerivAt_constCtrlG2Lie {n m : ℕ} {A₂ : CubicTensor 2 n ℝ} {A₃ : CubicTensor 3 n ℝ}
    (hA₂ : A₂.IsSymmetric) (hA₃ : A₃.IsSymmetric) (B₀ : Matrix (Fin n) (Fin m) ℝ) (q : Fin m)
    (x : Fin n → ℝ) : HasFDerivAt (constCtrlG2Lie A₂ A₃ B₀ q) (((baseJac A₂ A₃
    x).mulVecLin.toContinuousLinearMap.comp ((2 : ℝ) • A₃.matContract fun i ↦ B₀ i
    q).mulVecLin.toContinuousLinearMap + ((2 : ℝ) • A₃.matContract (constCtrlG1 A₂ A₃ B₀ q
    x)).mulVecLin.toContinuousLinearMap) - ((2 : ℝ) • A₃.matContract fun i ↦ B₀ i
    q).mulVecLin.toContinuousLinearMap.comp (baseJac A₂ A₃ x).mulVecLin.toContinuousLinearMap) x :=
    by
  have h1 := hasFDerivAt_constCtrlG2Paper A₂ hA₃ B₀ q x
  have h2 : HasFDerivAt (fun y ↦ constCtrlDG1 A₃ B₀ q (baseDrift A₂ A₃ y)) (((2 : ℝ) •
      A₃.matContract fun i ↦ B₀ i q).mulVecLin.toContinuousLinearMap.comp (baseJac A₂ A₃
      x).mulVecLin.toContinuousLinearMap) x := by
    have hcomp :=
      ((2 : ℝ) • A₃.matContract fun i ↦ B₀ i q).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp x
        (hasFDerivAt_baseDrift hA₂ hA₃ x)
    convert hcomp using 1; funext y; simp [constCtrlDG1]
  exact h1.sub h2

/-- Step 0 column (`q`) for `(A₂, A₃, B₀)` under `paperCtrlCol`. -/
theorem paperCtrlCol_constCtrl_step0 {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ) (B₀
    : Matrix (Fin n) (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) (t : ℝ) : paperCtrlCol (timeLinearFamily
    A₂ A₃) (fun _ ↦ B₀) 3 0 q x t = fun i ↦ B₀ i q := rfl

/-- Step 0 column (`q`) for `(A₂, A₃, B₀)` under `lieCtrlCol`. -/
theorem lieCtrlCol_constCtrl_step0 {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ) (B₀ :
    Matrix (Fin n) (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) (t : ℝ) : lieCtrlCol (timeLinearFamily A₂
    A₃) (fun _ ↦ B₀) 3 0 q x t = fun i ↦ B₀ i q := rfl

/-- Step 1 drift column (`Sum.inl q`) for `(A₂, A₃, B₀)` under `paperCtrlCol`. -/
theorem paperCtrlCol_constCtrl_step1_inl {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) (t : ℝ) : paperCtrlCol
    (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 1 (Sum.inl q) x t = t • constCtrlG1 A₂ A₃ B₀ q x := by
  rw [paperCtrlCol_succ_inl, paperDriftStep_def, temporalDriftJacobian_timeLinearFamily]
  change (t • baseJac A₂ A₃ x) *ᵥ (fun i ↦ B₀ i q) - deriv (fun _ ↦ fun i ↦ B₀ i q) t = _
  rw [deriv_const, sub_zero, Matrix.smul_mulVec, constCtrlG1]

/-- Step 1 drift column (`Sum.inl q`) for `(A₂, A₃, B₀)` under `lieCtrlCol`. -/
theorem lieCtrlCol_constCtrl_step1_inl {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3 n ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) (t : ℝ) : lieCtrlCol
    (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 1 (Sum.inl q) x t = t • constCtrlG1 A₂ A₃ B₀ q x := by
  rw [lieCtrlCol_one_eq_paperCtrlCol_one, paperCtrlCol_constCtrl_step1_inl]

/-- Step 2 input-bracket column for `(A₂, A₃, B₀)` under `paperCtrlCol`. -/
theorem paperCtrlCol_constCtrl_step2_inr_inl {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) {A₃ : CubicTensor 3
    n ℝ} (hA₃ : A₃.IsSymmetric) (B₀ : Matrix (Fin n) (Fin m) ℝ) (q r : Fin m) (x : Fin n → ℝ) (t :
    ℝ) : paperCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 2 (Sum.inr (Sum.inl q, r)) x t = - (t
    • constCtrlDG1 A₃ B₀ q (fun i ↦ B₀ i r)) := by
  rw [paperCtrlCol_succ_inr, inputBracketStep_def]
  have hcol1 : (fun y ↦ paperCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 1 (Sum.inl q) y t) = t
      • constCtrlG1 A₂ A₃ B₀ q :=
    funext fun y ↦ paperCtrlCol_constCtrl_step1_inl A₂ A₃ B₀ q y t
  rw [hcol1, ((hasFDerivAt_constCtrlG1 A₂ hA₃ B₀ q x).const_smul t).fderiv]
  ext i; simp [constCtrlDG1]

/-- Step 2 input-bracket column (`Sum.inr (Sum.inl q, r)`) for `(A₂, A₃, B₀)` under `lieCtrlCol`. -/
theorem lieCtrlCol_constCtrl_step2_inr_inl {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) {A₃ : CubicTensor 3 n
    ℝ} (hA₃ : A₃.IsSymmetric) (B₀ : Matrix (Fin n) (Fin m) ℝ) (q r : Fin m) (x : Fin n → ℝ) (t : ℝ)
    : lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 2 (Sum.inr (Sum.inl q, r)) x t = - (t •
    constCtrlDG1 A₃ B₀ q (fun i ↦ B₀ i r)) := by
  rw [lieCtrlCol_succ_inr, lieCtrlCol_one_eq_paperCtrlCol_one, ← paperCtrlCol_succ_inr,
    paperCtrlCol_constCtrl_step2_inr_inl A₂ hA₃]

/-- Step 2 pure-drift column (`Sum.inl (Sum.inl q)`) for `(A₂, A₃, B₀)` under `paperCtrlCol`. -/
theorem paperCtrlCol_constCtrl_step2_inl_inl {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ : CubicTensor 3
    n ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) (t : ℝ) : paperCtrlCol
    (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 2 (Sum.inl (Sum.inl q)) x t = t ^ 2 • constCtrlG2Paper
    A₂ A₃ B₀ q x - constCtrlG1 A₂ A₃ B₀ q x := by
  have hcol1 : paperCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 1 (Sum.inl q) = fun y s ↦ s •
      constCtrlG1 A₂ A₃ B₀ q y :=
    funext fun y ↦ funext fun s ↦ paperCtrlCol_constCtrl_step1_inl A₂ A₃ B₀ q y s
  rw [paperCtrlCol_succ_inl, hcol1, paperDriftStep_def, temporalDriftJacobian_timeLinearFamily]
  have hd : HasDerivAt (fun s : ℝ ↦ s • constCtrlG1 A₂ A₃ B₀ q x) ((1 : ℝ) • constCtrlG1 A₂ A₃ B₀ q
      x) t :=
    (hasDerivAt_id t).smul_const (constCtrlG1 A₂ A₃ B₀ q x)
  rw [hd.deriv, one_smul]
  ext i; simp [constCtrlG2Paper, Matrix.smul_mulVec, Matrix.mulVec_smul]; ring

/-- Step 2 pure-drift column (`Sum.inl (Sum.inl q)`) for `(A₂, A₃, B₀)` under `lieCtrlCol`. -/
theorem lieCtrlCol_constCtrl_step2_inl_inl {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) {A₃ : CubicTensor 3 n
    ℝ} (hA₃ : A₃.IsSymmetric) (B₀ : Matrix (Fin n) (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) (t : ℝ) :
    lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 2 (Sum.inl (Sum.inl q)) x t = t ^ 2 •
    constCtrlG2Lie A₂ A₃ B₀ q x - constCtrlG1 A₂ A₃ B₀ q x := by
  have hcol1 : (fun y ↦ lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 1 (Sum.inl q) y t) = t •
      constCtrlG1 A₂ A₃ B₀ q :=
    funext fun y ↦ lieCtrlCol_constCtrl_step1_inl A₂ A₃ B₀ q y t
  have hcol1s : (fun s ↦ lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 1 (Sum.inl q) x s) = fun
      s ↦ s • constCtrlG1 A₂ A₃ B₀ q x :=
    funext fun s ↦ lieCtrlCol_constCtrl_step1_inl A₂ A₃ B₀ q x s
  have hcol1x : lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 1 (Sum.inl q) x t = t •
      constCtrlG1 A₂ A₃ B₀ q x :=
    lieCtrlCol_constCtrl_step1_inl A₂ A₃ B₀ q x t
  rw [lieCtrlCol_succ_inl, lieDriftStep_def, hcol1, hcol1s, hcol1x,
    temporalDriftJacobian_timeLinearFamily, temporalHypergraphDrift_timeLinearFamily,
    ((hasFDerivAt_constCtrlG1 A₂ hA₃ B₀ q x).const_smul t).fderiv]
  have hd : HasDerivAt (fun s : ℝ ↦ s • constCtrlG1 A₂ A₃ B₀ q x) ((1 : ℝ) • constCtrlG1 A₂ A₃ B₀ q
      x) t :=
    (hasDerivAt_id t).smul_const (constCtrlG1 A₂ A₃ B₀ q x)
  rw [hd.deriv, one_smul]; ext i
  simp [constCtrlG2Lie, constCtrlG2Paper, constCtrlDG1, Matrix.smul_mulVec, Matrix.mulVec_smul]
  ring

/-- Step 3 bracket-of-pure-drift column for `(A₂, A₃, B₀)` under `paperCtrlCol`. -/
theorem paperCtrlCol_constCtrl_step3_inr_inl_inl {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) {A₃ :
    CubicTensor 3 n ℝ} (hA₃ : A₃.IsSymmetric) (B₀ : Matrix (Fin n) (Fin m) ℝ) (q r : Fin m) (x :
    Fin n → ℝ) (t : ℝ) : paperCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 3 (Sum.inr (Sum.inl
    (Sum.inl q), r)) x t = - (t ^ 2 • constCtrlDG2Paper A₂ A₃ B₀ q x (fun i ↦ B₀ i r) - constCtrlDG1
    A₃ B₀ q (fun i ↦ B₀ i r)) := by
  have hcol2 : (fun y ↦ paperCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 2 (Sum.inl (Sum.inl q))
      y t) = t ^ 2 • constCtrlG2Paper A₂ A₃ B₀ q - constCtrlG1 A₂ A₃ B₀ q :=
    funext fun y ↦ paperCtrlCol_constCtrl_step2_inl_inl A₂ A₃ B₀ q y t
  rw [paperCtrlCol_succ_inr, inputBracketStep_def, hcol2]
  have hfd :=
    ((hasFDerivAt_constCtrlG2Paper A₂ hA₃ B₀ q x).const_smul (t ^ 2)).sub (hasFDerivAt_constCtrlG1
      A₂ hA₃ B₀ q x)
  rw [hfd.fderiv]; ext i
  simp [constCtrlDG2Paper, constCtrlDG1, Matrix.mulVec_smul, Matrix.mulVec_mulVec]

/-- Step 3 bracket-of-pure-drift column for `(A₂, A₃, B₀)` under `lieCtrlCol`. -/
theorem lieCtrlCol_constCtrl_step3_inr_inl_inl {n m : ℕ} {A₂ : CubicTensor 2 n ℝ} {A₃ : CubicTensor
    3 n ℝ} (hA₂ : A₂.IsSymmetric) (hA₃ : A₃.IsSymmetric) (B₀ : Matrix (Fin n) (Fin m) ℝ) (q r :
    Fin m) (x : Fin n → ℝ) (t : ℝ) : lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 3 (Sum.inr
    (Sum.inl (Sum.inl q), r)) x t = - (t ^ 2 • constCtrlDG2Lie A₂ A₃ B₀ q x (fun i ↦ B₀ i r) -
    constCtrlDG1 A₃ B₀ q (fun i ↦ B₀ i r)) := by
  have hcol2 : (fun y ↦ lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 2 (Sum.inl (Sum.inl q)) y
      t) = t ^ 2 • constCtrlG2Lie A₂ A₃ B₀ q - constCtrlG1 A₂ A₃ B₀ q :=
    funext fun y ↦ lieCtrlCol_constCtrl_step2_inl_inl A₂ hA₃ B₀ q y t
  rw [lieCtrlCol_succ_inr, inputBracketStep_def, hcol2]
  have hfd :=
    ((hasFDerivAt_constCtrlG2Lie hA₂ hA₃ B₀ q x).const_smul (t ^ 2)).sub (hasFDerivAt_constCtrlG1 A₂
      hA₃ B₀ q x)
  rw [hfd.fderiv]; ext i
  simp [constCtrlDG2Lie, constCtrlDG2Paper, constCtrlDG1, Matrix.mulVec_smul, Matrix.mulVec_mulVec]

/-- Step 3 pure-drift column for `(A₂, A₃, B₀)` under `paperCtrlCol`. -/
theorem paperCtrlCol_constCtrl_step3_inl_inl_inl {n m : ℕ} (A₂ : CubicTensor 2 n ℝ) (A₃ :
    CubicTensor 3 n ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) (q : Fin m) (x : Fin n → ℝ) (t : ℝ) :
    paperCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 3 (Sum.inl (Sum.inl (Sum.inl q))) x t = t •
    ((baseJac A₂ A₃ x) *ᵥ (t ^ 2 • constCtrlG2Paper A₂ A₃ B₀ q x - constCtrlG1 A₂ A₃ B₀ q x)) - (2 *
    t) • constCtrlG2Paper A₂ A₃ B₀ q x := by
  have hcol2 : paperCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 2 (Sum.inl (Sum.inl q)) = fun y
      s ↦ s ^ 2 • constCtrlG2Paper A₂ A₃ B₀ q y - constCtrlG1 A₂ A₃ B₀ q y :=
    funext fun y ↦ funext fun s ↦ paperCtrlCol_constCtrl_step2_inl_inl A₂ A₃ B₀ q y s
  rw [paperCtrlCol_succ_inl, hcol2, paperDriftStep_def, temporalDriftJacobian_timeLinearFamily,
    Matrix.smul_mulVec]
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 • constCtrlG2Paper A₂ A₃ B₀ q x - constCtrlG1 A₂ A₃ B₀ q
      x) ((2 * t ^ (2 - 1)) • constCtrlG2Paper A₂ A₃ B₀ q x - 0) t :=
    ((hasDerivAt_pow 2 t).smul_const (constCtrlG2Paper A₂ A₃ B₀ q x)).sub (hasDerivAt_const t
      (constCtrlG1 A₂ A₃ B₀ q x))
  rw [hd.deriv]; ext i; simp

/-- Step 3 pure-drift column for `(A₂, A₃, B₀)` under `lieCtrlCol`. -/
theorem lieCtrlCol_constCtrl_step3_inl_inl_inl {n m : ℕ} {A₂ : CubicTensor 2 n ℝ} {A₃ : CubicTensor
    3 n ℝ} (hA₂ : A₂.IsSymmetric) (hA₃ : A₃.IsSymmetric) (B₀ : Matrix (Fin n) (Fin m) ℝ) (q : Fin m)
    (x : Fin n → ℝ) (t : ℝ) : lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 3 (Sum.inl (Sum.inl
    (Sum.inl q))) x t = t • ((baseJac A₂ A₃ x) *ᵥ (t ^ 2 • constCtrlG2Lie A₂ A₃ B₀ q x - constCtrlG1
    A₂ A₃ B₀ q x)) - t • (t ^ 2 • constCtrlDG2Lie A₂ A₃ B₀ q x (baseDrift A₂ A₃ x) - constCtrlDG1 A₃
    B₀ q (baseDrift A₂ A₃ x)) - (2 * t) • constCtrlG2Lie A₂ A₃ B₀ q x := by
  have hcol2 : (fun y ↦ lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 2 (Sum.inl (Sum.inl q)) y
      t) = t ^ 2 • constCtrlG2Lie A₂ A₃ B₀ q - constCtrlG1 A₂ A₃ B₀ q :=
    funext fun y ↦ lieCtrlCol_constCtrl_step2_inl_inl A₂ hA₃ B₀ q y t
  have hcol2s : (fun s ↦ lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 2 (Sum.inl (Sum.inl q))
      x s) = fun s ↦ s ^ 2 • constCtrlG2Lie A₂ A₃ B₀ q x - constCtrlG1 A₂ A₃ B₀ q x :=
    funext fun s ↦ lieCtrlCol_constCtrl_step2_inl_inl A₂ hA₃ B₀ q x s
  have hcol2x : lieCtrlCol (timeLinearFamily A₂ A₃) (fun _ ↦ B₀) 3 2 (Sum.inl (Sum.inl q)) x t = t ^
      2 • constCtrlG2Lie A₂ A₃ B₀ q x - constCtrlG1 A₂ A₃ B₀ q x :=
    lieCtrlCol_constCtrl_step2_inl_inl A₂ hA₃ B₀ q x t
  rw [lieCtrlCol_succ_inl, lieDriftStep_def, hcol2, hcol2s, hcol2x,
    temporalDriftJacobian_timeLinearFamily, temporalHypergraphDrift_timeLinearFamily,
    Matrix.smul_mulVec]
  have hfd :=
    ((hasFDerivAt_constCtrlG2Lie hA₂ hA₃ B₀ q x).const_smul (t ^ 2)).sub (hasFDerivAt_constCtrlG1 A₂
      hA₃ B₀ q x)
  rw [hfd.fderiv]
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 • constCtrlG2Lie A₂ A₃ B₀ q x - constCtrlG1 A₂ A₃ B₀ q x)
      ((2 * t ^ (2 - 1)) • constCtrlG2Lie A₂ A₃ B₀ q x - 0) t :=
    ((hasDerivAt_pow 2 t).smul_const (constCtrlG2Lie A₂ A₃ B₀ q x)).sub (hasDerivAt_const t
      (constCtrlG1 A₂ A₃ B₀ q x))
  rw [hd.deriv]; ext i
  simp [constCtrlDG2Lie, constCtrlDG2Paper, constCtrlDG1, Matrix.mulVec_smul, Matrix.mulVec_mulVec]

end Papers.arxiv_2408_12085

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harbir Antil, Sergey Dolgov, Akwum Onwunta,
   "Tensor train solution to uncertain optimization problems with shared sparsity penalty",
   arXiv:2411.03989, https://arxiv.org/abs/2411.03989. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.VariationalDiscretization
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2411_03989.DiscretePenalty

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Positivity

/-!
# Topology Optimization under Uncertain Young's Modulus with Shared-Sparsity Penalty

Formalization of the discrete elastic compliance model, self-adjoint compliance sensitivity,
SIMP–Karhunen–Loève Young's modulus, SPD Helmholtz PDE filter, variance/standard-deviation and
shared-sparsity penalized compliance objective, sequential volume-conservation and `[0, 1]` box
clamping operator, mean interior TT rank, and thresholded material indicator standard deviation in
Section 4.2 of Harbir Antil, Sergey Dolgov, and Akwum Onwunta, *Tensor train solution to uncertain
optimization problems with shared sparsity penalty* (`arXiv:2411.03989`, `2025-09-17` staged
revision), proved under standard Lean axioms.

## Main declarations

- **Discrete elastic compliance and self-adjoint sensitivity**: `discreteCompliance`,
  `discreteCompliance_eq_of_isUnit_mulVec`, `discreteCompliance_eq_of_mulVec`,
  `discreteCompliance_nonneg`, `discreteCompliance_pos`, and `hasDerivAt_discreteCompliance`.
- **SIMP–KLE Young's modulus and Helmholtz PDE filter**: `simpKleYoungModulus`,
  `le_simpKleYoungModulus`, `simpKleYoungModulus_pos`, `helmholtzFilterMatrix`,
  `posDef_helmholtzFilterMatrix`, `isUnit_helmholtzFilterMatrix`, and
  `helmholtzFilterMatrix_mulVec_eq_iff`.
- **Penalized compliance objective and sequential volume/box projection**:
  `penalizedComplianceObjective`, `penalizedComplianceObjective_nonneg`, `affineVolumeShift`,
  `mean_affineVolumeShift`, `sequentialVolBoxProj`, `sequentialVolBoxProj_mem_unitInterval`,
  `sequentialVolBoxProj_eq_self`, `stochasticSequentialVolBoxProj`, and `filteredProjectedGradStep`.
- **Mean TT rank and thresholded material indicator standard deviation**: `meanInteriorTTRank`,
  `meanInteriorTTRank_nonneg`, `meanInteriorTTRank_const`, `thresholdedMaterialIndicator`,
  `materialThresholdStd`, `avgMaterialThresholdStd`, `variance_thresholdedMaterialIndicator`,
  `materialThresholdStd_le_half`, `materialThresholdStd_eq_zero_iff`, and
  `exists_topologyCompliance_witness`.

## Source correspondence

- `sparsity2.tex` (`arXiv:2411.03989`, `2025-09-17` staged revision)
  lines 1261–1332 (`\eqref{eq:compliance}`–`\eqref{eq:matconstr}`, `\eqref{eq:compliance_pen}`,
  `\eqref{eq:std-material}`): `discreteCompliance`, `hasDerivAt_discreteCompliance`,
  `simpKleYoungModulus`, `helmholtzFilterMatrix`, `penalizedComplianceObjective`,
  `sequentialVolBoxProj`, `meanInteriorTTRank`, `materialThresholdStd`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03989

open Matrix MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### 1. Discrete Elastic Compliance and Self-Adjoint Sensitivity
(`sparsity2.tex`, lines 1261–1275) -/

section Compliance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Discrete elastic compliance `C(K, f) = f ⬝ᵥ (K⁻¹ *ᵥ f)` for stiffness `K` and load `f`. -/
def discreteCompliance (K : Matrix ι ι ℝ) (f : ι → ℝ) : ℝ := f ⬝ᵥ (K⁻¹ *ᵥ f)

theorem discreteCompliance_def (K : Matrix ι ι ℝ) (f : ι → ℝ) :
    discreteCompliance K f = f ⬝ᵥ (K⁻¹ *ᵥ f) := by rfl

@[simp, grind =] theorem discreteCompliance_apply (K : Matrix ι ι ℝ) (f : ι → ℝ) :
    discreteCompliance K f = f ⬝ᵥ (K⁻¹ *ᵥ f) := by rfl

/-- When `IsUnit K` and `K *ᵥ y = f`, `y = K⁻¹ *ᵥ f` and `f ⬝ᵥ y = discreteCompliance K f`. -/
theorem discreteCompliance_eq_of_isUnit_mulVec {K : Matrix ι ι ℝ} {f y : ι → ℝ}
    (hK : IsUnit K) (hy : K *ᵥ y = f) :
    y = K⁻¹ *ᵥ f ∧ f ⬝ᵥ y = discreteCompliance K f := by
  have hy_eq : y = K⁻¹ *ᵥ f := by
    rw [← hy, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det K).mp hK), Matrix.one_mulVec]
  exact ⟨hy_eq, by rw [hy_eq, discreteCompliance_def]⟩

/-- Positive-definite specialization: if `K.PosDef` and `K *ᵥ y = f`, then `y = K⁻¹ *ᵥ f` and
`f ⬝ᵥ y = discreteCompliance K f`. -/
theorem discreteCompliance_eq_of_mulVec {K : Matrix ι ι ℝ} {f y : ι → ℝ}
    (hK : K.PosDef) (hy : K *ᵥ y = f) :
    y = K⁻¹ *ᵥ f ∧ f ⬝ᵥ y = discreteCompliance K f :=
  discreteCompliance_eq_of_isUnit_mulVec hK.isUnit hy

/-- Nonnegativity of `discreteCompliance K f` for positive-definite stiffness matrix `K`. -/
theorem discreteCompliance_nonneg {K : Matrix ι ι ℝ} (hK : K.PosDef) (f : ι → ℝ) :
    0 ≤ discreteCompliance K f := by
  rw [discreteCompliance_def]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hK.inv.posSemidef).2 f

/-- Strict positivity of `discreteCompliance K f` for positive-definite `K` and nonzero load `f`. -/
theorem discreteCompliance_pos {K : Matrix ι ι ℝ} (hK : K.PosDef) {f : ι → ℝ} (hf : f ≠ 0) :
    0 < discreteCompliance K f :=
  by rw [discreteCompliance_def]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hK.inv).2 hf

private lemma continuousAt_finset_sum' {α : Type*} (s : Finset α) {g : α → ℝ → ℝ} {t₀ : ℝ}
    (hg : ∀ a ∈ s, ContinuousAt (g a) t₀) : ContinuousAt (fun t ↦ ∑ a ∈ s, g a t) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp only [ContinuousAt, Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).tendsto.add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)).tendsto

private lemma continuousAt_finset_prod' {α : Type*} (s : Finset α) {g : α → ℝ → ℝ} {t₀ : ℝ}
    (hg : ∀ a ∈ s, ContinuousAt (g a) t₀) : ContinuousAt (fun t ↦ ∏ a ∈ s, g a t) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp only [ContinuousAt, Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).tendsto.mul
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)).tendsto

private lemma continuousAt_matrix_det {M : ℝ → Matrix ι ι ℝ} {t₀ : ℝ}
    (hM : ∀ i j : ι, ContinuousAt (fun t ↦ M t i j) t₀) :
    ContinuousAt (fun t ↦ (M t).det) t₀ := by
  have hfn : (fun t ↦ (M t).det) =
      fun t ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, M t (σ i) i := by
    ext t; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hfn]
  refine continuousAt_finset_sum' Finset.univ fun σ _ ↦ ?_
  exact continuousAt_const.tendsto.mul
    (continuousAt_finset_prod' Finset.univ fun i _ ↦ hM (σ i) i).tendsto

private lemma continuousAt_matrix_inv_apply {K : ℝ → Matrix ι ι ℝ} {t₀ : ℝ}
    (hUnit : IsUnit (K t₀)) (hK : ∀ i j : ι, ContinuousAt (fun t ↦ K t i j) t₀) (i j : ι) :
    ContinuousAt (fun t ↦ (K t)⁻¹ i j) t₀ := by
  have hdet_ne : (K t₀).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hdet_cont : ContinuousAt (fun t ↦ (K t).det) t₀ := continuousAt_matrix_det hK
  have hadj_cont : ContinuousAt (fun t ↦ (K t).adjugate i j) t₀ := by
    have hadj_eq : (fun t ↦ (K t).adjugate i j) =
        fun t ↦ ((K t).updateRow j (Pi.single i 1)).det :=
      funext fun _ ↦ Matrix.adjugate_apply _ i j
    rw [hadj_eq]; refine continuousAt_matrix_det fun p q ↦ ?_
    by_cases hp : p = j <;> [subst hp; skip] <;> simp [*, continuousAt_const]
  have hinv_eq : (fun t ↦ (K t)⁻¹ i j) = fun t ↦ ((K t).det)⁻¹ * (K t).adjugate i j := by
    ext t; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]; exact (hdet_cont.inv₀ hdet_ne).tendsto.mul hadj_cont.tendsto

private lemma hasDerivAt_mul_of_right_eq_zero {u v : ℝ → ℝ} {v' t₀ : ℝ}
    (hu : ContinuousAt u t₀) (hv : HasDerivAt v v' t₀) (hv0 : v t₀ = 0) :
    HasDerivAt (fun t ↦ u t * v t) (u t₀ * v') t₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hv ⊢
  have hshift : Filter.Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝 0) (𝓝 t₀) := by
    simpa using (continuousAt_const (y := t₀)).tendsto.add (continuousAt_id (x := (0 : ℝ))).tendsto
  have hu_shift : Filter.Tendsto (fun h : ℝ ↦ u (t₀ + h)) (𝓝[≠] 0) (𝓝 (u t₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hu.tendsto.comp hshift)
  exact (hu_shift.mul hv).congr fun h ↦ by simp only [hv0, mul_zero, sub_zero, smul_eq_mul]; ring

/-- Self-adjoint compliance sensitivity: if `(K t₀)` is symmetric and nonsingular and `K` has
entrywise derivative `K'` at `t₀`, then `t ↦ discreteCompliance (K t) f` has derivative
`-((K t₀)⁻¹ *ᵥ f) ⬝ᵥ (K' *ᵥ ((K t₀)⁻¹ *ᵥ f))` at `t₀`. -/
theorem hasDerivAt_discreteCompliance (K : ℝ → Matrix ι ι ℝ) (K' : Matrix ι ι ℝ) (f : ι → ℝ)
    (t₀ : ℝ) (hSymm : (K t₀).IsSymm) (hUnit : IsUnit (K t₀))
    (hK' : ∀ i j : ι, HasDerivAt (fun t ↦ K t i j) (K' i j) t₀) :
    HasDerivAt (fun t ↦ discreteCompliance (K t) f)
      (-(((K t₀)⁻¹ *ᵥ f) ⬝ᵥ (K' *ᵥ ((K t₀)⁻¹ *ᵥ f)))) t₀ := by
  let y₀ : ι → ℝ := (K t₀)⁻¹ *ᵥ f
  have hK_cont : ∀ i j : ι, ContinuousAt (fun t ↦ K t i j) t₀ := fun i j ↦ (hK' i j).continuousAt
  have hdet0 : (K t₀).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hev_det : ∀ᶠ t in 𝓝 t₀, (K t).det ≠ 0 :=
    (continuousAt_matrix_det hK_cont).eventually_ne hdet0
  let r : ℝ → ι → ℝ := fun t ↦ ((K t)⁻¹)ᵀ *ᵥ f
  let w : ℝ → ι → ℝ := fun t ↦ (K t - K t₀) *ᵥ y₀
  have hr_t₀ : r t₀ = y₀ := by dsimp only [r, y₀]; rw [Matrix.transpose_nonsing_inv, hSymm.eq]
  have hr_cont (i : ι) : ContinuousAt (fun t ↦ r t i) t₀ := by
    have hfn : (fun t ↦ r t i) = fun t ↦ ∑ j : ι, (K t)⁻¹ j i * f j := by
      ext t; simp [r, Matrix.mulVec, dotProduct]
    rw [hfn]; exact continuousAt_finset_sum' Finset.univ fun j _ ↦
      (continuousAt_matrix_inv_apply hUnit hK_cont j i).tendsto.mul_const (f j)
  have hw_deriv (i : ι) : HasDerivAt (fun t ↦ w t i) ((K' *ᵥ y₀) i) t₀ := by
    have hfn : (fun t ↦ w t i) = fun t ↦ ∑ j : ι, (K t i j - K t₀ i j) * y₀ j := by
      ext t; simp [w, Matrix.mulVec, dotProduct]
    rw [hfn]; simpa [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum
      fun j (_ : j ∈ Finset.univ) ↦ ((hK' i j).sub_const (K t₀ i j)).mul_const (y₀ j)
  have hsum_deriv : HasDerivAt (fun t ↦ ∑ i : ι, r t i * w t i) (y₀ ⬝ᵥ (K' *ᵥ y₀)) t₀ := by
    simpa [hr_t₀, dotProduct] using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hasDerivAt_mul_of_right_eq_zero (hr_cont i) (hw_deriv i) (by simp [w])
  have hbase : HasDerivAt (fun t ↦ discreteCompliance (K t₀) f - ∑ i : ι, r t i * w t i)
      (-(y₀ ⬝ᵥ (K' *ᵥ y₀))) t₀ := by
    simpa using hsum_deriv.const_sub (discreteCompliance (K t₀) f)
  refine hbase.congr_of_eventuallyEq (hev_det.mono fun t ht ↦ ?_)
  have hres : (K t)⁻¹ *ᵥ f = y₀ - (K t)⁻¹ *ᵥ w t := by
    dsimp only [w, y₀]
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht), Matrix.one_mulVec,
      Matrix.mulVec_mulVec f (K t₀), Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet0),
      Matrix.one_mulVec, sub_sub_cancel]
  have hadj : f ⬝ᵥ ((K t)⁻¹ *ᵥ w t) = ∑ i : ι, r t i * w t i := by
    change f ⬝ᵥ ((K t)⁻¹ *ᵥ w t) = r t ⬝ᵥ w t
    dsimp only [r]; rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
  dsimp only; rw [discreteCompliance_def, discreteCompliance_def, hres, dotProduct_sub, hadj]

end Compliance

/-! ### 2. SIMP–KLE Young's Modulus and Helmholtz PDE Filter
(`sparsity2.tex`, lines 1277–1289, 1311–1315) -/

section MaterialAndFilter

/-- SIMP Young's modulus perturbed by a `d`-term Karhunen–Loève expansion with amplitude `1/50`. -/
def simpKleYoungModulus {X_x : Type*} (E_min E_0 : ℝ) {d : ℕ} (lam : Fin d → ℝ)
    (phi : Fin d → X_x → ℝ) (u_tilde : X_x → ℝ) (x : X_x) (ξ : Fin d → ℝ) : ℝ :=
  E_min + (u_tilde x) ^ 3 *
    (E_0 - E_min + (1 / 50 : ℝ) * ∑ k : Fin d, Real.sqrt (lam k) * phi k x * ξ k)

theorem simpKleYoungModulus_def {X_x : Type*} (E_min E_0 : ℝ) {d : ℕ} (lam : Fin d → ℝ)
    (phi : Fin d → X_x → ℝ) (u_tilde : X_x → ℝ) :
    simpKleYoungModulus E_min E_0 lam phi u_tilde = fun x ξ ↦
      E_min + (u_tilde x) ^ 3 *
        (E_0 - E_min + (1 / 50 : ℝ) * ∑ k : Fin d, Real.sqrt (lam k) * phi k x * ξ k) := by rfl

@[simp, grind =] theorem simpKleYoungModulus_apply {X_x : Type*} (E_min E_0 : ℝ) {d : ℕ}
    (lam : Fin d → ℝ) (phi : Fin d → X_x → ℝ) (u_tilde : X_x → ℝ) (x : X_x) (ξ : Fin d → ℝ) :
    simpKleYoungModulus E_min E_0 lam phi u_tilde x ξ =
      E_min + (u_tilde x) ^ 3 *
        (E_0 - E_min + (1 / 50 : ℝ) * ∑ k : Fin d, Real.sqrt (lam k) * phi k x * ξ k) := by rfl

/-- Void-material lower bound `E_min ≤ simpKleYoungModulus ...` when `0 ≤ u_tilde x` and the
perturbed pure-material contrast is nonnegative. -/
theorem le_simpKleYoungModulus {X_x : Type*} (E_min E_0 : ℝ) {d : ℕ} (lam : Fin d → ℝ)
    (phi : Fin d → X_x → ℝ) (u_tilde : X_x → ℝ) (x : X_x) (ξ : Fin d → ℝ) (hu : 0 ≤ u_tilde x)
    (hpert : 0 ≤ E_0 - E_min + (1 / 50 : ℝ) * ∑ k : Fin d, Real.sqrt (lam k) * phi k x * ξ k) :
    E_min ≤ simpKleYoungModulus E_min E_0 lam phi u_tilde x ξ := by
  rw [simpKleYoungModulus_apply]; exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hu 3) hpert)

/-- Strict positivity `0 < simpKleYoungModulus ...` when `0 < E_min`, `0 ≤ u_tilde x`, and the
perturbed pure-material contrast is nonnegative. -/
theorem simpKleYoungModulus_pos {X_x : Type*} {E_min : ℝ} (E_0 : ℝ) {d : ℕ} (lam : Fin d → ℝ)
    (phi : Fin d → X_x → ℝ) (u_tilde : X_x → ℝ) (x : X_x) (ξ : Fin d → ℝ)
    (hEmin : 0 < E_min) (hu : 0 ≤ u_tilde x)
    (hpert : 0 ≤ E_0 - E_min + (1 / 50 : ℝ) * ∑ k : Fin d, Real.sqrt (lam k) * phi k x * ξ k) :
    0 < simpKleYoungModulus E_min E_0 lam phi u_tilde x ξ :=
  lt_of_lt_of_le hEmin (le_simpKleYoungModulus E_min E_0 lam phi u_tilde x ξ hu hpert)

/-- Discrete Helmholtz PDE filter matrix `I + η L_h` representing `I - η Δ_h` for PSD `L_h = -Δ_h`.
-/
def helmholtzFilterMatrix {ι : Type*} [DecidableEq ι] (η : ℝ) (L_h : Matrix ι ι ℝ) :
    Matrix ι ι ℝ := 1 + η • L_h

theorem helmholtzFilterMatrix_def {ι : Type*} [DecidableEq ι] (η : ℝ) (L_h : Matrix ι ι ℝ) :
    helmholtzFilterMatrix η L_h = 1 + η • L_h := by rfl

@[simp, grind =] theorem helmholtzFilterMatrix_apply {ι : Type*} [DecidableEq ι] (η : ℝ)
    (L_h : Matrix ι ι ℝ) (i j : ι) :
    helmholtzFilterMatrix η L_h i j = (1 : Matrix ι ι ℝ) i j + η * L_h i j := by
  rw [helmholtzFilterMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- Positive definiteness of `helmholtzFilterMatrix η L_h` for `0 ≤ η` and PSD `L_h`. -/
theorem posDef_helmholtzFilterMatrix {ι : Type*} [DecidableEq ι] {η : ℝ}
    {L_h : Matrix ι ι ℝ} (hη : 0 ≤ η) (hL : L_h.PosSemidef) :
    (helmholtzFilterMatrix η L_h).PosDef := by
  rw [helmholtzFilterMatrix_def]; exact Matrix.PosDef.one.add_posSemidef (hL.smul hη)

/-- Nonsingularity of `helmholtzFilterMatrix η L_h` for `0 ≤ η` and PSD `L_h`. -/
theorem isUnit_helmholtzFilterMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {η : ℝ}
    {L_h : Matrix ι ι ℝ} (hη : 0 ≤ η) (hL : L_h.PosSemidef) :
    IsUnit (helmholtzFilterMatrix η L_h) :=
  (posDef_helmholtzFilterMatrix hη hL).isUnit

/-- Invertible Helmholtz filter relation
`u = (I + η L_h) *ᵥ u_tilde ↔ u_tilde = (I + η L_h)⁻¹ *ᵥ u`. -/
theorem helmholtzFilterMatrix_mulVec_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {η : ℝ}
    {L_h : Matrix ι ι ℝ} (hη : 0 ≤ η) (hL : L_h.PosSemidef) (u u_tilde : ι → ℝ) :
    u = helmholtzFilterMatrix η L_h *ᵥ u_tilde ↔
      u_tilde = (helmholtzFilterMatrix η L_h)⁻¹ *ᵥ u := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_helmholtzFilterMatrix hη hL)
  constructor
  · intro hu; rw [hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · intro hut; rw [hut, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

end MaterialAndFilter

/-! ### 3. Penalized Compliance Objective and Sequential Volume/Box Projection
(`sparsity2.tex`, lines 1264–1316) -/

section ObjectiveAndProjection

/-- Regularized topology-optimization objective combining expected compliance, `κ`-weighted
compliance standard deviation, and smoothed shared-sparsity penalty `lqPenalty`. -/
def penalizedComplianceObjective {Ω_ξ σ ι : Type*} [MeasurableSpace Ω_ξ]
    [Fintype σ] [Fintype ι] [DecidableEq ι] (μ_ξ : Measure Ω_ξ)
    (K : (σ × ι → ℝ) → Ω_ξ → Matrix ι ι ℝ) (f : ι → ℝ) (w_x : ι → ℝ) (w_ξ : σ → ℝ)
    (κ β ε : ℝ) (u : σ × ι → ℝ) : ℝ :=
  (∫ ξ, discreteCompliance (K u ξ) f ∂μ_ξ) +
    κ * Real.sqrt (variance (fun ξ ↦ discreteCompliance (K u ξ) f) μ_ξ) +
    lqPenalty w_x w_ξ β ε u

theorem penalizedComplianceObjective_def {Ω_ξ σ ι : Type*} [MeasurableSpace Ω_ξ]
    [Fintype σ] [Fintype ι] [DecidableEq ι] (μ_ξ : Measure Ω_ξ)
    (K : (σ × ι → ℝ) → Ω_ξ → Matrix ι ι ℝ) (f : ι → ℝ) (w_x : ι → ℝ) (w_ξ : σ → ℝ)
    (κ β ε : ℝ) (u : σ × ι → ℝ) :
    penalizedComplianceObjective μ_ξ K f w_x w_ξ κ β ε u =
      (∫ ξ, discreteCompliance (K u ξ) f ∂μ_ξ) +
        κ * Real.sqrt (variance (fun ξ ↦ discreteCompliance (K u ξ) f) μ_ξ) +
        lqPenalty w_x w_ξ β ε u := by rfl

/-- Nonnegativity of `penalizedComplianceObjective` when `K u ξ` is `μ_ξ`-a.e. positive definite,
the compliance map is square-integrable under probability measure `μ_ξ`, and `0 ≤ κ`, `0 ≤ β`,
`0 ≤ w_x`, `0 ≤ w_ξ`, `ε ≠ 0`. -/
theorem penalizedComplianceObjective_nonneg {Ω_ξ σ ι : Type*} [MeasurableSpace Ω_ξ]
    [Fintype σ] [Fintype ι] [DecidableEq ι] (μ_ξ : Measure Ω_ξ) [IsProbabilityMeasure μ_ξ]
    (K : (σ × ι → ℝ) → Ω_ξ → Matrix ι ι ℝ) (f : ι → ℝ) {w_x : ι → ℝ} {w_ξ : σ → ℝ}
    {κ β ε : ℝ} (u : σ × ι → ℝ) (hK : ∀ᵐ ξ ∂μ_ξ, (K u ξ).PosDef)
    (hmem : MemLp (fun ξ ↦ discreteCompliance (K u ξ) f) 2 μ_ξ)
    (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hw_x : ∀ i : ι, 0 ≤ w_x i) (hw_ξ : ∀ j : σ, 0 ≤ w_ξ j)
    (hε : ε ≠ 0) :
    0 ≤ penalizedComplianceObjective μ_ξ K f w_x w_ξ κ β ε u := by
  rw [penalizedComplianceObjective_def]
  have hint : 0 ≤ ∫ ξ, discreteCompliance (K u ξ) f ∂μ_ξ := by
    simpa only [Pi.zero_apply, integral_zero] using integral_mono_ae (integrable_zero Ω_ξ ℝ μ_ξ)
      (hmem.integrable one_le_two) (hK.mono fun _ hξ ↦ discreteCompliance_nonneg hξ f)
  have hstd : 0 ≤ κ * Real.sqrt (variance (fun ξ ↦ discreteCompliance (K u ξ) f) μ_ξ) :=
    mul_nonneg hκ (Real.sqrt_nonneg _)
  have hpen : 0 ≤ lqPenalty w_x w_ξ β ε u := by
    rw [lqPenalty_def]
    refine mul_nonneg hβ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_x i) ?_)
    exact (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_ξ j) (sq_nonneg _)) (sq_pos_of_ne_zero hε))).le
  linarith

/-- Affine hyperplane shift enforcing `(1 / n_x) ∑_i u_i = V_bar`. -/
def affineVolumeShift {n_x : ℕ} (V_bar : ℝ) (v : Fin n_x → ℝ) : Fin n_x → ℝ :=
  fun i ↦ v i + (V_bar - (n_x : ℝ)⁻¹ * ∑ j : Fin n_x, v j)

theorem affineVolumeShift_def {n_x : ℕ} (V_bar : ℝ) (v : Fin n_x → ℝ) :
    affineVolumeShift V_bar v =
      fun i ↦ v i + (V_bar - (n_x : ℝ)⁻¹ * ∑ j : Fin n_x, v j) := by rfl

@[simp, grind =] theorem affineVolumeShift_apply {n_x : ℕ} (V_bar : ℝ) (v : Fin n_x → ℝ)
    (i : Fin n_x) :
    affineVolumeShift V_bar v i = v i + (V_bar - (n_x : ℝ)⁻¹ * ∑ j : Fin n_x, v j) := by rfl

/-- `affineVolumeShift V_bar v` has exact spatial mean `V_bar` whenever `0 < n_x`. -/
theorem mean_affineVolumeShift {n_x : ℕ} (hn : 0 < n_x) (V_bar : ℝ) (v : Fin n_x → ℝ) :
    (n_x : ℝ)⁻¹ * ∑ i : Fin n_x, affineVolumeShift V_bar v i = V_bar := by
  have hn0 : (n_x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [affineVolumeShift_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]; ring

/-- Vectors satisfying `(1 / n_x) ∑_j v_j = V_bar` are fixed by `affineVolumeShift`. -/
theorem affineVolumeShift_eq_self_of_mean_eq {n_x : ℕ} {V_bar : ℝ} {v : Fin n_x → ℝ}
    (hmean : (n_x : ℝ)⁻¹ * ∑ j : Fin n_x, v j = V_bar) :
    affineVolumeShift V_bar v = v := by
  ext i; rw [affineVolumeShift_apply, hmean, sub_self, add_zero]

/-- Sequential constraint operator applying `affineVolumeShift V_bar` followed by pointwise
clamping onto `[0, 1]` via `OptimalControl.vecBoxProj`. -/
def sequentialVolBoxProj {n_x : ℕ} (V_bar : ℝ) (v : EuclideanSpace ℝ (Fin n_x)) :
    EuclideanSpace ℝ (Fin n_x) :=
  OptimalControl.vecBoxProj (u_a := 0) (u_b := WithLp.toLp 2 fun _ : Fin n_x ↦ (1 : ℝ))
    (fun _ ↦ by simp) (WithLp.toLp 2 (affineVolumeShift V_bar v.ofLp))

theorem sequentialVolBoxProj_def {n_x : ℕ} (V_bar : ℝ) (v : EuclideanSpace ℝ (Fin n_x)) :
    sequentialVolBoxProj V_bar v =
      OptimalControl.vecBoxProj (u_a := 0) (u_b := WithLp.toLp 2 fun _ : Fin n_x ↦ (1 : ℝ))
        (fun _ ↦ by simp) (WithLp.toLp 2 (affineVolumeShift V_bar v.ofLp)) := by rfl

/-- Coordinatewise expression of `sequentialVolBoxProj` via `Set.projIcc 0 1`. -/
theorem sequentialVolBoxProj_apply {n_x : ℕ} (V_bar : ℝ) (v : EuclideanSpace ℝ (Fin n_x))
    (i : Fin n_x) :
    sequentialVolBoxProj V_bar v i =
      (Set.projIcc (0 : ℝ) 1 zero_le_one (affineVolumeShift V_bar v.ofLp i) : ℝ) := by
  rw [sequentialVolBoxProj_def, OptimalControl.vecBoxProj_apply]; rfl

/-- Every coordinate of `sequentialVolBoxProj V_bar v` lies in `[0, 1]`. -/
theorem sequentialVolBoxProj_mem_unitInterval {n_x : ℕ} (V_bar : ℝ)
    (v : EuclideanSpace ℝ (Fin n_x)) (i : Fin n_x) :
    0 ≤ sequentialVolBoxProj V_bar v i ∧ sequentialVolBoxProj V_bar v i ≤ 1 := by
  rw [sequentialVolBoxProj_def]
  simpa using OptimalControl.vecBoxProj_mem_box
    (u_a := (0 : EuclideanSpace ℝ (Fin n_x))) (u_b := WithLp.toLp 2 fun _ : Fin n_x ↦ (1 : ℝ))
    (fun _ ↦ by simp) (WithLp.toLp 2 (affineVolumeShift V_bar v.ofLp)) i

/-- Any vector `v` satisfying both `(1 / n_x) ∑_j v_j = V_bar` and `0 ≤ v_i ≤ 1` is a fixed point
of `sequentialVolBoxProj V_bar`. -/
theorem sequentialVolBoxProj_eq_self {n_x : ℕ} {V_bar : ℝ} {v : EuclideanSpace ℝ (Fin n_x)}
    (hmean : (n_x : ℝ)⁻¹ * ∑ j : Fin n_x, v j = V_bar)
    (hbox : ∀ i : Fin n_x, 0 ≤ v i ∧ v i ≤ 1) :
    sequentialVolBoxProj V_bar v = v := by
  ext i; rw [sequentialVolBoxProj_apply]
  have hshift : affineVolumeShift V_bar v.ofLp i = v i :=
    congrFun (affineVolumeShift_eq_self_of_mean_eq hmean) i
  rw [hshift]; exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hbox i))

/-- Pointwise-in-`ξ` application of `sequentialVolBoxProj` across stochastic realizations. -/
def stochasticSequentialVolBoxProj {Ω_ξ : Type*} {n_x : ℕ} (V_bar : ℝ)
    (u : Ω_ξ → EuclideanSpace ℝ (Fin n_x)) : Ω_ξ → EuclideanSpace ℝ (Fin n_x) :=
  fun ξ ↦ sequentialVolBoxProj V_bar (u ξ)

theorem stochasticSequentialVolBoxProj_def {Ω_ξ : Type*} {n_x : ℕ} (V_bar : ℝ)
    (u : Ω_ξ → EuclideanSpace ℝ (Fin n_x)) :
    stochasticSequentialVolBoxProj V_bar u = fun ξ ↦ sequentialVolBoxProj V_bar (u ξ) := by rfl

@[simp, grind =] theorem stochasticSequentialVolBoxProj_apply {Ω_ξ : Type*} {n_x : ℕ} (V_bar : ℝ)
    (u : Ω_ξ → EuclideanSpace ℝ (Fin n_x)) (ξ : Ω_ξ) :
    stochasticSequentialVolBoxProj V_bar u ξ = sequentialVolBoxProj V_bar (u ξ) := by rfl

/-- Samplewise decoupling: `stochasticSequentialVolBoxProj V_bar u ξ` depends only on `u ξ` and
satisfies `[0, 1]` bounds pointwise in `ξ`. -/
theorem stochasticSequentialVolBoxProj_congr_and_mem {Ω_ξ : Type*} {n_x : ℕ} (V_bar : ℝ)
    {u₁ u₂ : Ω_ξ → EuclideanSpace ℝ (Fin n_x)} {ξ : Ω_ξ} (hξ : u₁ ξ = u₂ ξ) :
    stochasticSequentialVolBoxProj V_bar u₁ ξ = stochasticSequentialVolBoxProj V_bar u₂ ξ ∧
      ∀ i : Fin n_x,
        0 ≤ stochasticSequentialVolBoxProj V_bar u₁ ξ i ∧
          stochasticSequentialVolBoxProj V_bar u₁ ξ i ≤ 1 :=
  ⟨by rw [stochasticSequentialVolBoxProj_apply, stochasticSequentialVolBoxProj_apply, hξ],
    fun i ↦ sequentialVolBoxProj_mem_unitInterval V_bar (u₁ ξ) i⟩

/-- Filtered projected gradient iteration updating `u_tilde` via `(I + η L_h)` and
`sequentialVolBoxProj`. -/
def filteredProjectedGradStep {n_x : ℕ} (η V_bar τ : ℝ) (L_h : Matrix (Fin n_x) (Fin n_x) ℝ)
    (u_tilde grad_u : Fin n_x → ℝ) : Fin n_x → ℝ :=
  (helmholtzFilterMatrix η L_h)⁻¹ *ᵥ
    (sequentialVolBoxProj V_bar
      (WithLp.toLp 2 (helmholtzFilterMatrix η L_h *ᵥ u_tilde - τ • grad_u))).ofLp

theorem filteredProjectedGradStep_def {n_x : ℕ} (η V_bar τ : ℝ)
    (L_h : Matrix (Fin n_x) (Fin n_x) ℝ) (u_tilde grad_u : Fin n_x → ℝ) :
    filteredProjectedGradStep η V_bar τ L_h u_tilde grad_u =
      (helmholtzFilterMatrix η L_h)⁻¹ *ᵥ
        (sequentialVolBoxProj V_bar
          (WithLp.toLp 2 (helmholtzFilterMatrix η L_h *ᵥ u_tilde - τ • grad_u))).ofLp := by rfl

end ObjectiveAndProjection

/-! ### 4. Thresholded Material Indicator Standard Deviation
(`sparsity2.tex`, lines 1329–1332) -/

section ThresholdStd

/-- Indicator random variable `1_{u_h(x, ξ) > 1/2}` of material presence at spatial point `x`. -/
def thresholdedMaterialIndicator {X_x Ω_ξ : Type*} (u_h : X_x → Ω_ξ → ℝ) (x : X_x) : Ω_ξ → ℝ :=
  Set.indicator {ξ | (1 / 2 : ℝ) < u_h x ξ} 1

theorem thresholdedMaterialIndicator_def {X_x Ω_ξ : Type*} (u_h : X_x → Ω_ξ → ℝ) (x : X_x) :
    thresholdedMaterialIndicator u_h x = Set.indicator {ξ | (1 / 2 : ℝ) < u_h x ξ} 1 := by rfl

@[simp, grind =] theorem thresholdedMaterialIndicator_apply {X_x Ω_ξ : Type*}
    (u_h : X_x → Ω_ξ → ℝ) (x : X_x) (ξ : Ω_ξ) :
    thresholdedMaterialIndicator u_h x ξ =
      Set.indicator {ξ' | (1 / 2 : ℝ) < u_h x ξ'} 1 ξ := by rfl

/-- Pointwise standard deviation `Std[1_{u_h(x, ξ) > 1/2}]` with respect to `μ_ξ`. -/
def materialThresholdStd {X_x Ω_ξ : Type*} [MeasurableSpace Ω_ξ] (μ_ξ : Measure Ω_ξ)
    (u_h : X_x → Ω_ξ → ℝ) (x : X_x) : ℝ :=
  Real.sqrt (variance (thresholdedMaterialIndicator u_h x) μ_ξ)

theorem materialThresholdStd_def {X_x Ω_ξ : Type*} [MeasurableSpace Ω_ξ] (μ_ξ : Measure Ω_ξ)
    (u_h : X_x → Ω_ξ → ℝ) :
    materialThresholdStd μ_ξ u_h =
      fun x ↦ Real.sqrt (variance (thresholdedMaterialIndicator u_h x) μ_ξ) := by rfl

@[simp, grind =] theorem materialThresholdStd_apply {X_x Ω_ξ : Type*} [MeasurableSpace Ω_ξ]
    (μ_ξ : Measure Ω_ξ) (u_h : X_x → Ω_ξ → ℝ) (x : X_x) :
    materialThresholdStd μ_ξ u_h x =
      Real.sqrt (variance (thresholdedMaterialIndicator u_h x) μ_ξ) := by rfl

/-- Spatial integral `∫ x, materialThresholdStd μ_ξ u_h x ∂μ_x` of the thresholded material
standard deviation. -/
def avgMaterialThresholdStd {X_x Ω_ξ : Type*} [MeasurableSpace X_x] [MeasurableSpace Ω_ξ]
    (μ_x : Measure X_x) (μ_ξ : Measure Ω_ξ) (u_h : X_x → Ω_ξ → ℝ) : ℝ :=
  ∫ x, materialThresholdStd μ_ξ u_h x ∂μ_x

theorem avgMaterialThresholdStd_def {X_x Ω_ξ : Type*} [MeasurableSpace X_x] [MeasurableSpace Ω_ξ]
    (μ_x : Measure X_x) (μ_ξ : Measure Ω_ξ) (u_h : X_x → Ω_ξ → ℝ) :
    avgMaterialThresholdStd μ_x μ_ξ u_h = ∫ x, materialThresholdStd μ_ξ u_h x ∂μ_x := by rfl

/-- Bernoulli variance identity `Var(1_{u_h(x, ξ) > 1/2}) = p * (1 - p)` with
`p = μ_ξ.real {ξ | 1/2 < u_h x ξ}` under a probability measure `μ_ξ`. -/
theorem variance_thresholdedMaterialIndicator {X_x Ω_ξ : Type*} [MeasurableSpace Ω_ξ]
    (μ_ξ : Measure Ω_ξ) [IsProbabilityMeasure μ_ξ] (u_h : X_x → Ω_ξ → ℝ) (x : X_x)
    (hmeas : MeasurableSet {ξ : Ω_ξ | (1 / 2 : ℝ) < u_h x ξ}) :
    variance (thresholdedMaterialIndicator u_h x) μ_ξ =
      μ_ξ.real {ξ | (1 / 2 : ℝ) < u_h x ξ} * (1 - μ_ξ.real {ξ | (1 / 2 : ℝ) < u_h x ξ}) := by
  have hmem : MemLp (thresholdedMaterialIndicator u_h x) 2 μ_ξ := by
    rw [thresholdedMaterialIndicator_def]
    exact (memLp_const (1 : ℝ)).indicator hmeas.nullMeasurableSet
  have hsq : thresholdedMaterialIndicator u_h x ^ 2 = thresholdedMaterialIndicator u_h x := by
    ext ξ; rw [Pi.pow_apply, thresholdedMaterialIndicator_apply]
    by_cases hξ : ξ ∈ {ξ' | (1 / 2 : ℝ) < u_h x ξ'}
    · rw [Set.indicator_of_mem hξ]; norm_num
    · rw [Set.indicator_of_notMem hξ]; norm_num
  have hint : ∫ ξ, thresholdedMaterialIndicator u_h x ξ ∂μ_ξ =
      μ_ξ.real {ξ | (1 / 2 : ℝ) < u_h x ξ} := by
    rw [thresholdedMaterialIndicator_def, integral_indicator hmeas]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  rw [variance_eq_sub hmem, hsq, hint]; ring

/-- Sharp Popoviciu/Bernoulli bound `materialThresholdStd μ_ξ u_h x ≤ 1 / 2`. -/
theorem materialThresholdStd_le_half {X_x Ω_ξ : Type*} [MeasurableSpace Ω_ξ]
    (μ_ξ : Measure Ω_ξ) [IsProbabilityMeasure μ_ξ] (u_h : X_x → Ω_ξ → ℝ) (x : X_x)
    (hmeas : MeasurableSet {ξ : Ω_ξ | (1 / 2 : ℝ) < u_h x ξ}) :
    materialThresholdStd μ_ξ u_h x ≤ 1 / 2 := by
  rw [materialThresholdStd_apply, variance_thresholdedMaterialIndicator μ_ξ u_h x hmeas]
  let p := μ_ξ.real {ξ | (1 / 2 : ℝ) < u_h x ξ}
  have hp_le : p * (1 - p) ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
  exact (Real.sqrt_le_sqrt hp_le).trans_eq (Real.sqrt_sq (by positivity))

/-- Deterministic-threshold characterization: `materialThresholdStd μ_ξ u_h x = 0` if and only if
the exceedance probability `μ_ξ.real {ξ | 1/2 < u_h x ξ}` is `0` or `1`. -/
theorem materialThresholdStd_eq_zero_iff {X_x Ω_ξ : Type*} [MeasurableSpace Ω_ξ]
    (μ_ξ : Measure Ω_ξ) [IsProbabilityMeasure μ_ξ] (u_h : X_x → Ω_ξ → ℝ) (x : X_x)
    (hmeas : MeasurableSet {ξ : Ω_ξ | (1 / 2 : ℝ) < u_h x ξ}) :
    materialThresholdStd μ_ξ u_h x = 0 ↔
      μ_ξ.real {ξ | (1 / 2 : ℝ) < u_h x ξ} = 0 ∨
        μ_ξ.real {ξ | (1 / 2 : ℝ) < u_h x ξ} = 1 := by
  rw [materialThresholdStd_apply, variance_thresholdedMaterialIndicator μ_ξ u_h x hmeas]
  let p := μ_ξ.real {ξ | (1 / 2 : ℝ) < u_h x ξ}
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [Real.sqrt_eq_zero (mul_nonneg hp0 (sub_nonneg.mpr hp1)), mul_eq_zero, sub_eq_zero,
    @eq_comm ℝ 1 p]

/-- Mean interior TT rank `(1 / T) ∑_{i=1}^T (1 / (d - 1)) ∑_{k=1}^{d-1} r_k(u^{(i)})` across
`T` iterations and the `d - 1` interior TT bonds. -/
def meanInteriorTTRank {T d : ℕ} (r : Fin T → Fin (d + 1) → ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ i : Fin T, ((d - 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (d - 1), (r i ⟨k.1 + 1, by omega⟩ : ℝ)
theorem meanInteriorTTRank_def {T d : ℕ} (r : Fin T → Fin (d + 1) → ℕ) : meanInteriorTTRank r =
    (T : ℝ)⁻¹ * ∑ i : Fin T, ((d - 1 : ℕ) : ℝ)⁻¹ *
      ∑ k : Fin (d - 1), (r i ⟨k.1 + 1, by omega⟩ : ℝ) := by rfl
theorem meanInteriorTTRank_nonneg {T d : ℕ} (hT : T ≠ 0) (hd : 1 < d)
    (r : Fin T → Fin (d + 1) → ℕ) : 0 ≤ meanInteriorTTRank r := by
  have hT_pos : 0 < (T : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT))
  have hd_pos : 0 < ((d - 1 : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hd))
  rw [meanInteriorTTRank_def]
  exact mul_nonneg hT_pos.le (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg hd_pos.le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
theorem meanInteriorTTRank_const {T d : ℕ} (hT : T ≠ 0) (hd : 1 < d) (c : ℕ) :
    meanInteriorTTRank (T := T) (d := d) (fun _ _ ↦ c) = c := by
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  have hd0 : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [meanInteriorTTRank_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Concrete non-vacuity witness instantiating the nontrivial Neumann Laplacian `L_h`,
SIMP–KLE Young's modulus stiffness `K`, discrete compliance, SPD Helmholtz filter, penalized
compliance objective, volume/box projection, and maximal `1/2` threshold standard deviation. -/
theorem exists_topologyCompliance_witness :
    ∃ (K : Bool → Matrix (Fin 2) (Fin 2) ℝ) (L_h : Matrix (Fin 2) (Fin 2) ℝ) (f : Fin 2 → ℝ)
      (μ_ξ : Measure Bool) (_ : IsProbabilityMeasure μ_ξ) (u_h : Fin 2 → Bool → ℝ),
      L_h ≠ 0 ∧ L_h.PosSemidef ∧
      (∀ b : Bool, (K b).PosDef) ∧ K false ≠ K true ∧
      (∀ b : Bool, 0 < discreteCompliance (K b) f) ∧
      (helmholtzFilterMatrix (1 / 10 : ℝ) L_h).PosDef ∧
      (0 : ℝ) ≤ penalizedComplianceObjective μ_ξ (fun _ b ↦ K b) f ![1 / 2, 1 / 2]
        (fun _ ↦ 1 / 2) 3 1 (1 / 1000) (fun ⟨b, i⟩ ↦ u_h i b) ∧
      (2 : ℝ)⁻¹ * ∑ i : Fin 2, affineVolumeShift (1 / 2 : ℝ) ![0, 2] i = 1 / 2 ∧
      (∀ i : Fin 2,
        0 ≤ sequentialVolBoxProj (1 / 2 : ℝ) (WithLp.toLp 2 ![0, 2]) i ∧
          sequentialVolBoxProj (1 / 2 : ℝ) (WithLp.toLp 2 ![0, 2]) i ≤ 1) ∧
      materialThresholdStd μ_ξ u_h 0 = 1 / 2 := by
  let L_h : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![-1, 1]]
  have hL_ne : L_h ≠ 0 := fun h ↦ by
    have h00 : L_h 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := congrFun (congrFun h 0) 0
    norm_num [L_h] at h00
  have hL_symm : L_h.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [L_h]
  have hL_psd : L_h.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hL_symm, fun x ↦ by
    have hquad : star x ⬝ᵥ (L_h *ᵥ x) = (x 0 - x 1) ^ 2 := by
      simp [L_h, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hquad]; positivity⟩
  let u_h : Fin 2 → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  let lam_kle : Fin 1 → ℝ := ![1 / 4]
  let phi_kle : Fin 1 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else -1
  let K : Bool → Matrix (Fin 2) (Fin 2) ℝ := fun b ↦
    Matrix.diagonal fun i ↦ simpKleYoungModulus (1 / 10 ^ 9 : ℝ) 1 lam_kle phi_kle
      (fun _ ↦ 1) i (fun _ ↦ if b then 1 else -1)
  have hE_pos (b : Bool) (i : Fin 2) :
      0 < simpKleYoungModulus (1 / 10 ^ 9 : ℝ) 1 lam_kle phi_kle
        (fun _ ↦ 1) i (fun _ ↦ if b then 1 else -1) := by
    refine simpKleYoungModulus_pos 1 lam_kle phi_kle (fun _ ↦ 1) i
      (fun _ ↦ if b then 1 else -1) (by positivity) zero_le_one ?_
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    simp only [Fin.sum_univ_one, Fin.isValue, lam_kle, Matrix.cons_val_zero, hsqrt]
    fin_cases i <;> cases b <;> norm_num [phi_kle]
  have hK_pd (b : Bool) : (K b).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ hE_pos b i
  have hK_ne : K false ≠ K true := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    simp only [K, Matrix.diagonal_apply_eq, simpKleYoungModulus_apply, Bool.false_eq_true,
      ↓reduceIte, Fin.sum_univ_one, Fin.isValue, lam_kle, Matrix.cons_val_zero, hsqrt, phi_kle]
      at h00
    norm_num at h00
  let μ_ξ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac false +
    (1 / 2 : ENNReal) • Measure.dirac true
  have hprob : IsProbabilityMeasure μ_ξ := by
    refine ⟨?_⟩
    simp only [μ_ξ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]
  have hf_ne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  let Cmax : ℝ := max (|discreteCompliance (K false) ![1, 0]|)
    (|discreteCompliance (K true) ![1, 0]|)
  have hmem : MemLp (fun b ↦ discreteCompliance (K b) ![1, 0]) 2 μ_ξ := by
    refine MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) Cmax
      (Filter.Eventually.of_forall fun b ↦ ?_)
    cases b <;> [exact le_max_left _ _; exact le_max_right _ _]
  refine ⟨K, L_h, ![1, 0], μ_ξ, hprob, u_h, hL_ne, hL_psd, hK_pd, hK_ne,
    fun b ↦ discreteCompliance_pos (hK_pd b) hf_ne,
    posDef_helmholtzFilterMatrix (by positivity) hL_psd, ?_, ?_, ?_, ?_⟩
  · refine penalizedComplianceObjective_nonneg (w_x := ![1 / 2, 1 / 2]) (w_ξ := fun _ ↦ 1 / 2)
      (κ := 3) (β := 1) (ε := 1 / 1000) μ_ξ (fun _ b ↦ K b) ![1, 0] (fun ⟨b, i⟩ ↦ u_h i b)
      (Filter.Eventually.of_forall hK_pd) hmem (by positivity) (by positivity)
      (fun i ↦ by fin_cases i <;> norm_num) (fun _ ↦ by norm_num) (by norm_num)
  · exact mean_affineVolumeShift (by decide) (1 / 2 : ℝ) ![0, 2]
  · exact fun i ↦ sequentialVolBoxProj_mem_unitInterval (1 / 2 : ℝ) (WithLp.toLp 2 ![0, 2]) i
  · rw [materialThresholdStd_apply, variance_thresholdedMaterialIndicator μ_ξ u_h 0
      (DiscreteMeasurableSpace.forall_measurableSet _)]
    have hset : {ξ : Bool | (1 / 2 : ℝ) < u_h 0 ξ} = {true} := by
      ext b; cases b <;> norm_num [u_h]
    have hp : μ_ξ.real {true} = 1 / 2 := by
      simp [μ_ξ, Measure.real,
        Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet _)]
    have hquarter : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 := by ring
    rw [hset, hp, hquarter, Real.sqrt_sq (by positivity)]

end ThresholdStd

end Papers.arxiv_2411_03989

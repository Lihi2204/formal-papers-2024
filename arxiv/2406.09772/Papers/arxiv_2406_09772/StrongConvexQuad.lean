module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingrong Wei, Long Chen, "Accelerated
   Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
   Generalization", arXiv:2406.09772 (v2), https://arxiv.org/abs/2406.09772v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09772.StrongConvexFlow
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef

/-!
# Quadratic SPD Operator and Matrix Loewner Analysis for `AOR-HB`

Formalization of the Section 2 quadratic model analysis (`eq:ADalpha`, `eq: rel between Es`,
`eq:correctionIE`, `eq:Eqdiff`, `eq:xcross`, `eq:EalphaAbridge`, `eq: decay of E quadratic`,
`eq:Ealpharate`) and block matrix Loewner/spectral bounds for `AOR-HB` from Jingrong Wei and
Long Chen (`arXiv:2406.09772`, staged revision `arXiv:2406.09772v2`), generalized to symmetric
continuous linear operators on real inner product spaces and verified concretely for symmetric
positive definite real matrices `Matrix ι ι ℝ`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Operator quadratic model & convergence rate**: `quadGrad`, `inner_symm_pos_sq_le`, `quadObj`,
  `hasFDerivAt_quadObj`, `strongConvexOn_quadObj`, `quadLyapunov`, `quadModifiedLyapunov`,
  `quadLyapunov_eq_agdLyapunov`, `quadOp_loewner`, `quadOp_loewner_of_isSelfAdjoint`,
  `quadModifiedLyapunov_bounds`, `quad_aorhb_correctionIE`, `quadLyapunov_diff_eq`,
  `quadLyapunov_grad_step_eq`, `quadModifiedLyapunov_diff_eq`,
  `quadModifiedLyapunov_one_step_decay`, `quad_aorhb_convergence_rate`.
- **Matrix block Loewner & eigenpair bounds**: `quadBlockAsym`, `quadBlockD`,
  `matrix_posSemidef_dotProduct_sq_le`, `matrix_quad_bounds_of_eigenvalues`,
  `quadBlockD_posSemidef_loewner_lower`, `quadBlockD_posSemidef_loewner_upper`,
  `quadBlockD_add_smul_quadBlockAsym_posSemidef`, `quadBlockD_posSemidef_loewner_of_eigenvalues`,
  `quadBlockD_inv_mul_quadBlockAsym_eq`, `quadBlockD_inv_mul_quadBlockAsym_eigenvector_pos`,
  `quadBlockD_inv_mul_quadBlockAsym_eigenvector_neg`,
  `quadBlockD_inv_mul_quadBlockAsym_eigenvector_of_posDef`.

## Source correspondence

From `AOR-HB-ICLR.tex` (`arXiv:2406.09772`, `arXiv:2406.09772v2`,
Section 2, lines 424–525):

- Quadratic potential, symmetric inner-product bounds, and `eq:ADalpha` / `eq: rel between Es`:
  `quadObj`, `inner_symm_pos_sq_le`, `quadOp_loewner`, `quadModifiedLyapunov_bounds`,
  `quadBlockD`, `quadBlockAsym`, `quadBlockD_posSemidef_loewner_lower`,
  `quadBlockD_posSemidef_loewner_upper`, `quadBlockD_inv_mul_quadBlockAsym_eigenvector_of_posDef`.
- Correction identity (Eq. (17)), difference identity (Eq. (18)), cross term (Eq. (19)),
  telescoping bridge (Eq. (20)), and linear convergence (Eq. (22)):
  `quad_aorhb_correctionIE`, `quadLyapunov_diff_eq`, `quadLyapunov_grad_step_eq`,
  `quadModifiedLyapunov_diff_eq`, `quadModifiedLyapunov_one_step_decay`,
  `quad_aorhb_convergence_rate`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2406_09772

/-! ### Private Cauchy–Schwarz, Loewner, and geometric decay helpers -/

private lemma cs_of_nonneg_quad {a b c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  rcases hc.eq_or_lt with hc0 | hc_pos
  · rw [← hc0, mul_zero]
    have hb0 : b = 0 := by
      by_contra hb
      have hbad := hq (-(a + 1) / (2 * b))
      rw [← hc0, mul_zero, add_zero] at hbad
      have hid : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp
      linarith
    simp [hb0]
  · have hbad := hq (-b / c)
    have hmul := mul_le_mul_of_nonneg_left hbad hc_pos.le
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hid : c * (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) = a * c - b ^ 2 := by
      field_simp; ring
    linarith

private lemma loewner_abs_bound {μ L α a b c : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hα : 0 ≤ α)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcs : c ^ 2 ≤ a * (L * b)) :
    |2 * α * c| ≤ (α / Real.sqrt (μ / L)) * (a + μ * b) := by
  let s := Real.sqrt (L / μ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hL hμ)
  have hinv : s = 1 / Real.sqrt (μ / L) := by
    dsimp [s]; rw [Real.sqrt_div hL.le, Real.sqrt_div hμ.le, one_div_div]
  have hL_eq : L = s ^ 2 * μ := by rw [Real.sq_sqrt (div_pos hL hμ).le, div_mul_cancel₀ _ hμ.ne']
  have hprod : (2 * |c|) ^ 2 ≤ (s * (a + μ * b)) ^ 2 := by
    calc (2 * |c|) ^ 2 = 4 * c ^ 2 := by rw [mul_pow, sq_abs]; norm_num
      _ ≤ 4 * (a * (L * b)) := by linarith
      _ = 4 * ((s * a) * (s * (μ * b))) := by rw [hL_eq]; ring
      _ ≤ (s * a + s * (μ * b)) ^ 2 := by nlinarith [sq_nonneg (s * a - s * (μ * b))]
      _ = (s * (a + μ * b)) ^ 2 := by ring
  have habs : 2 * |c| ≤ (1 / Real.sqrt (μ / L)) * (a + μ * b) := by
    rw [← hinv]; exact (sq_le_sq₀ (by positivity) (by positivity)).mp hprod
  have hmul := mul_le_mul_of_nonneg_left habs hα
  rw [show |2 * α * c| = α * (2 * |c|) by
    rw [show 2 * α * c = α * (2 * c) by ring, abs_mul, abs_of_nonneg hα, abs_mul,
      abs_of_nonneg zero_le_two]]
  linarith [show α * ((1 / Real.sqrt (μ / L)) * (a + μ * b)) =
    (α / Real.sqrt (μ / L)) * (a + μ * b) by ring]

private lemma loewner_scalar_bound {μ L α a b c : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hα : 0 ≤ α)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcs : c ^ 2 ≤ a * (L * b)) :
    (1 - α / Real.sqrt (μ / L)) * (a + μ * b) ≤ a + μ * b + 2 * α * c ∧
      a + μ * b + 2 * α * c ≤ (1 + α / Real.sqrt (μ / L)) * (a + μ * b) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp (loewner_abs_bound hμ hL hα ha hb hcs)
  exact ⟨by linarith, by linarith⟩

private lemma geom_decay_of_step {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ m : ℕ, u (m + 1) - u m ≤ -c * u (m + 1)) (k : ℕ) :
    u k ≤ (1 / (1 + c)) ^ k * u 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hpos : 0 < 1 + c := by positivity
    have hstep : u (m + 1) ≤ (1 / (1 + c)) * u m := by
      calc u (m + 1) = (1 / (1 + c)) * ((1 + c) * u (m + 1)) := by field_simp
        _ ≤ (1 / (1 + c)) * u m := mul_le_mul_of_nonneg_left (by linarith [h m]) (by positivity)
    rw [pow_succ', mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (by positivity))

private lemma one_step_decay_of_bridge {α d e₁ e₀ s r : ℝ} (hα : 0 < α) (hr : 0 ≤ r)
    (hbridge : e₁ - e₀ = α * s - r) (hlyap : s ≤ -d) (hub : e₁ ≤ 2 * d) :
    e₁ - e₀ ≤ -α * d ∧ e₁ - e₀ ≤ -(α / 2) * e₁ :=
  ⟨by nlinarith, by nlinarith⟩

private lemma rate_of_one_step_decay {α : ℝ} (hα : 0 < α) {E E' : ℕ → ℝ}
    (hE'_nn : ∀ m : ℕ, 0 ≤ E' m)
    (hdec : ∀ m : ℕ, E' (m + 1) - E' m ≤ -α * E (m + 1) ∧
      E' (m + 1) - E' m ≤ -(α / 2) * E' (m + 1)) (k : ℕ) :
    E' k ≤ (1 / (1 + α / 2)) ^ k * E' 0 ∧
      E (k + 1) ≤ α⁻¹ * (1 / (1 + α / 2)) ^ k * E' 0 := by
  have hrate := geom_decay_of_step (u := E') (by positivity : 0 ≤ α / 2) fun m ↦ (hdec m).2
  refine ⟨hrate k, ?_⟩
  have h1 := (hdec k).1
  have hnn := hE'_nn (k + 1)
  calc E (k + 1) = α⁻¹ * (α * E (k + 1)) := by field_simp
    _ ≤ α⁻¹ * E' k := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hα.le)
    _ ≤ α⁻¹ * ((1 / (1 + α / 2)) ^ k * E' 0) :=
          mul_le_mul_of_nonneg_left (hrate k) (inv_nonneg.mpr hα.le)
    _ = α⁻¹ * (1 / (1 + α / 2)) ^ k * E' 0 := by ring

/-! ### Quadratic SPD operator model (Eqs. (15)–(22)) -/

section QuadGradDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gradient `A x - b` of `quadObj A b c`. -/
def quadGrad (A : E →L[ℝ] E) (b : E) (x : E) : E := A x - b

/-- Defining formula for `quadGrad`. -/
theorem quadGrad_def (A : E →L[ℝ] E) (b : E) (x : E) : quadGrad A b x = A x - b := rfl

end QuadGradDef

section QuadraticOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma quad_diff_sq_id {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (u v : E) :
    ⟪A u, u⟫_ℝ - ⟪A v, v⟫_ℝ = 2 * ⟪A u, u - v⟫_ℝ - ⟪A (u - v), u - v⟫_ℝ := by
  have hsym : ⟪A u, v⟫_ℝ = ⟪A v, u⟫_ℝ := (hA u v).trans (real_inner_comm _ _)
  simp only [map_sub, inner_sub_left, inner_sub_right, hsym]; ring

private lemma norm_sq_sub_eq (u v : E) :
    ‖u‖ ^ 2 - ‖v‖ ^ 2 = 2 * ⟪u, u - v⟫_ℝ - ‖u - v‖ ^ 2 := by
  have h := quad_diff_sq_id (A := ContinuousLinearMap.id ℝ E) (fun _ _ ↦ rfl) u v
  simpa [real_inner_self_eq_norm_sq] using h

private lemma quad_cross_diff_id {A : E →L[ℝ] E} (u u₀ v v₀ : E) :
    ⟪A u, v⟫_ℝ - ⟪A u₀, v₀⟫_ℝ =
      ⟪A u, v - v₀⟫_ℝ + ⟪A (u - u₀), v⟫_ℝ - ⟪A (u - u₀), v - v₀⟫_ℝ := by
  have hu₀ : u₀ = u - (u - u₀) := by abel
  have hv₀ : v₀ = v - (v - v₀) := by abel
  conv_lhs => rw [hu₀, hv₀]
  simp only [map_sub, inner_sub_left, inner_sub_right]; ring

/-- Cauchy–Schwarz inequality `⟪A u, v⟫_ℝ ^ 2 ≤ ⟪A u, u⟫_ℝ * ⟪A v, v⟫_ℝ` for symmetric PSD
operators `A : E →L[ℝ] E`. -/
theorem inner_symm_pos_sq_le {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hA_nonneg : ∀ w : E, 0 ≤ ⟪A w, w⟫_ℝ) (u v : E) :
    ⟪A u, v⟫_ℝ ^ 2 ≤ ⟪A u, u⟫_ℝ * ⟪A v, v⟫_ℝ := by
  have hsym : ⟪A v, u⟫_ℝ = ⟪A u, v⟫_ℝ := (hA v u).trans (real_inner_comm _ _)
  refine cs_of_nonneg_quad (hA_nonneg v) fun t ↦ ?_
  have h0 := hA_nonneg (u + t • v)
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hsym] at h0
  linarith

/-- Quadratic convex potential `f x = (1 / 2) * ⟪A x, x⟫_ℝ - ⟪b, x⟫_ℝ + c`. -/
def quadObj (A : E →L[ℝ] E) (b : E) (c : ℝ) (x : E) : ℝ :=
  (1 / 2) * ⟪A x, x⟫_ℝ - ⟪b, x⟫_ℝ + c

/-- Defining formula for `quadObj`. -/
theorem quadObj_def (A : E →L[ℝ] E) (b : E) (c : ℝ) (x : E) :
    quadObj A b c x = (1 / 2) * ⟪A x, x⟫_ℝ - ⟪b, x⟫_ℝ + c := rfl

/-- Fréchet derivative of `quadObj A b c` for symmetric `A`. -/
theorem hasFDerivAt_quadObj {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (b : E) (c : ℝ)
    (x : E) :
    HasFDerivAt (quadObj A b c) (innerSL ℝ (quadGrad A b x)) x := by
  have hbil : HasFDerivAt (fun z : E ↦ ⟪A z, z⟫_ℝ) ((2 : ℝ) • innerSL ℝ (A x)) x := by
    refine (A.hasFDerivAt.inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
    ext v
    have hsym : ⟪A v, x⟫_ℝ = ⟪A x, v⟫_ℝ := (hA v x).trans (real_inner_comm _ _)
    simp [fderivInnerCLM_apply, hsym, two_smul]
  refine (((hbil.const_mul (1 / 2 : ℝ)).sub (innerSL ℝ b).hasFDerivAt).add_const c).congr_fderiv ?_
  ext v; simp [quadGrad_def]

/-- Strong convexity of `quadObj A b c` when `A` is symmetric and `μ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ`. -/
theorem strongConvexOn_quadObj {μ : ℝ} {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hA_lb : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ) (b : E) (c : ℝ) :
    StrongConvexOn univ μ (quadObj A b c) := by
  rw [strongConvexOn_univ_iff_bregmanDivergence_ge (hasFDerivAt_quadObj hA b c)]
  intro x y
  rw [bregmanDivergence_eq_sub_inner (hasFDerivAt_quadObj hA b c x) y, quadObj_def, quadObj_def,
    quadGrad_def]
  have hsym : ⟪A y, x⟫_ℝ = ⟪A x, y⟫_ℝ := (hA y x).trans (real_inner_comm _ _)
  have hlin : (1 / 2 : ℝ) * ⟪A y, y⟫_ℝ - ⟪b, y⟫_ℝ + c - ((1 / 2 : ℝ) * ⟪A x, x⟫_ℝ - ⟪b, x⟫_ℝ + c) -
      ⟪A x - b, y - x⟫_ℝ = (1 / 2 : ℝ) * ⟪A (y - x), y - x⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hsym]; ring
  rw [hlin, norm_sub_rev x y]; linarith [hA_lb (y - x)]

/-- Quadratic Lyapunov energy `(1 / 2) * (⟪A (x - xStar), x - xStar⟫_ℝ + μ * ‖y - xStar‖ ^ 2)`.
-/
def quadLyapunov (A : E →L[ℝ] E) (μ : ℝ) (xStar x y : E) : ℝ :=
  (1 / 2) * (⟪A (x - xStar), x - xStar⟫_ℝ + μ * ‖y - xStar‖ ^ 2)

/-- Defining formula for `quadLyapunov`. -/
theorem quadLyapunov_def (A : E →L[ℝ] E) (μ : ℝ) (xStar x y : E) :
    quadLyapunov A μ xStar x y = (1 / 2) * (⟪A (x - xStar), x - xStar⟫_ℝ + μ * ‖y - xStar‖ ^ 2) :=
  rfl

/-- At `(xStar, xStar)`, `quadLyapunov` vanishes. -/
@[simp, grind =] theorem quadLyapunov_self (A : E →L[ℝ] E) (μ : ℝ) (xStar : E) :
    quadLyapunov A μ xStar xStar xStar = 0 := by simp [quadLyapunov_def]

/-- Modified quadratic Lyapunov energy
`ℰ^α(x, y) = quadLyapunov A μ xStar x y + α * ⟪A (x - xStar), y - xStar⟫_ℝ`. -/
def quadModifiedLyapunov (A : E →L[ℝ] E) (μ α : ℝ) (xStar x y : E) : ℝ :=
  quadLyapunov A μ xStar x y + α * ⟪A (x - xStar), y - xStar⟫_ℝ

/-- Defining formula for `quadModifiedLyapunov`. -/
theorem quadModifiedLyapunov_def (A : E →L[ℝ] E) (μ α : ℝ) (xStar x y : E) :
    quadModifiedLyapunov A μ α xStar x y =
      quadLyapunov A μ xStar x y + α * ⟪A (x - xStar), y - xStar⟫_ℝ := rfl

/-- At `(xStar, xStar)`, `quadModifiedLyapunov` vanishes. -/
@[simp, grind =] theorem quadModifiedLyapunov_self (A : E →L[ℝ] E) (μ α : ℝ) (xStar : E) :
    quadModifiedLyapunov A μ α xStar xStar xStar = 0 := by simp [quadModifiedLyapunov_def]

/-- Equivalence between `agdLyapunov μ (quadObj A b c)` and `quadLyapunov A μ` at `A xStar = b`.
-/
theorem quadLyapunov_eq_agdLyapunov {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (μ : ℝ) {b xStar : E} (hxStar : A xStar = b) (c : ℝ) (x y : E) :
    quadLyapunov A μ xStar x y = agdLyapunov μ (quadObj A b c) xStar x y := by
  rw [quadLyapunov_def, agdLyapunov_def, quadObj_def, quadObj_def, ← hxStar]
  have hsym : ⟪A xStar, x⟫_ℝ = ⟪A x, xStar⟫_ℝ := (hA xStar x).trans (real_inner_comm _ _)
  simp only [map_sub, inner_sub_left, inner_sub_right, hsym]; ring

/-- Two-sided quadratic-form Loewner inequalities for `𝒟` and `𝒟 + α 𝒜^sym`. -/
theorem quadOp_loewner {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hα : 0 ≤ α)
    {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hA_nonneg : ∀ w : E, 0 ≤ ⟪A w, w⟫_ℝ) (hA_ub : ∀ w : E, ⟪A w, w⟫_ℝ ≤ L * ‖w‖ ^ 2)
    (u v : E) :
    (1 - α / Real.sqrt (μ / L)) * (⟪A u, u⟫_ℝ + μ * ‖v‖ ^ 2) ≤
        ⟪A u, u⟫_ℝ + μ * ‖v‖ ^ 2 + 2 * α * ⟪A u, v⟫_ℝ ∧
      ⟪A u, u⟫_ℝ + μ * ‖v‖ ^ 2 + 2 * α * ⟪A u, v⟫_ℝ ≤
        (1 + α / Real.sqrt (μ / L)) * (⟪A u, u⟫_ℝ + μ * ‖v‖ ^ 2) :=
  loewner_scalar_bound hμ hL hα (hA_nonneg u) (sq_nonneg _)
    ((inner_symm_pos_sq_le hA hA_nonneg u v).trans
      (mul_le_mul_of_nonneg_left (hA_ub v) (hA_nonneg u)))

/-- `IsSelfAdjoint` Hilbert-space corollary of `quadOp_loewner`. -/
theorem quadOp_loewner_of_isSelfAdjoint [CompleteSpace E] {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hα : 0 ≤ α) {A : E →L[ℝ] E} (hA : IsSelfAdjoint A)
    (hA_lb : ∀ w : E, μ * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ) (hA_ub : ∀ w : E, ⟪A w, w⟫_ℝ ≤ L * ‖w‖ ^ 2)
    (u v : E) :
    (1 - α / Real.sqrt (μ / L)) * (⟪A u, u⟫_ℝ + μ * ‖v‖ ^ 2) ≤
        ⟪A u, u⟫_ℝ + μ * ‖v‖ ^ 2 + 2 * α * ⟪A u, v⟫_ℝ ∧
      ⟪A u, u⟫_ℝ + μ * ‖v‖ ^ 2 + 2 * α * ⟪A u, v⟫_ℝ ≤
        (1 + α / Real.sqrt (μ / L)) * (⟪A u, u⟫_ℝ + μ * ‖v‖ ^ 2) :=
  quadOp_loewner hμ hL hα hA.isSymmetric
    (fun w ↦ (by positivity : 0 ≤ μ * ‖w‖ ^ 2).trans (hA_lb w)) hA_ub u v

/-- Two-sided equivalence bounds between `quadLyapunov` and `quadModifiedLyapunov` for
`0 ≤ α ≤ √(μ / L)`. -/
theorem quadModifiedLyapunov_bounds {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hα0 : 0 ≤ α)
    (hα : α ≤ Real.sqrt (μ / L)) {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hA_nonneg : ∀ w : E, 0 ≤ ⟪A w, w⟫_ℝ) (hA_ub : ∀ w : E, ⟪A w, w⟫_ℝ ≤ L * ‖w‖ ^ 2)
    (xStar x y : E) :
    0 ≤ (1 - α / Real.sqrt (μ / L)) * quadLyapunov A μ xStar x y ∧
      (1 - α / Real.sqrt (μ / L)) * quadLyapunov A μ xStar x y ≤
        quadModifiedLyapunov A μ α xStar x y ∧
      quadModifiedLyapunov A μ α xStar x y ≤ 2 * quadLyapunov A μ xStar x y := by
  have hloew := quadOp_loewner hμ hL hα0 hA hA_nonneg hA_ub (x - xStar) (y - xStar)
  have hD_nn : 0 ≤ ⟪A (x - xStar), x - xStar⟫_ℝ + μ * ‖y - xStar‖ ^ 2 := by
    have := hA_nonneg (x - xStar); positivity
  have hsr : 0 < Real.sqrt (μ / L) := Real.sqrt_pos.mpr (div_pos hμ hL)
  have h1 : 0 ≤ 1 - α / Real.sqrt (μ / L) := sub_nonneg.mpr ((div_le_one hsr).mpr hα)
  have h2 : 1 + α / Real.sqrt (μ / L) ≤ 2 := by linarith [(div_le_one hsr).mpr hα]
  have heq : quadModifiedLyapunov A μ α xStar x y =
      (1 / 2) * (⟪A (x - xStar), x - xStar⟫_ℝ + μ * ‖y - xStar‖ ^ 2 +
        2 * α * ⟪A (x - xStar), y - xStar⟫_ℝ) := by
    rw [quadModifiedLyapunov_def, quadLyapunov_def]; ring
  rw [heq, quadLyapunov_def]
  exact ⟨by positivity, by linarith [hloew.1],
    by nlinarith [hloew.2, mul_le_mul_of_nonneg_right h2 hD_nn]⟩

/-- Implicit-Euler and over-relaxation correction identity for the quadratic objective. -/
theorem quad_aorhb_correctionIE {μ α : ℝ} (hα : α ≠ 0) {A : E →L[ℝ] E} {b : E}
    {x y : ℕ → E} {k : ℕ} (hk : IsAORHBTwoVarStep μ α (quadGrad A b) x y k) :
    x (k + 1) - x k = α • (y (k + 1) - x (k + 1)) - α • (y (k + 1) - y k) ∧
      y (k + 1) - y k =
        α • (x (k + 1) - y (k + 1) - μ⁻¹ • quadGrad A b (x (k + 1))) -
          α • (μ⁻¹ • A (x (k + 1) - x k)) := by
  simpa only [quadGrad_def, sub_sub_sub_cancel_right, ← map_sub] using
    aorhb_correctionIE_general hα hk

/-- One-step quadratic difference identity for `quadLyapunov`. -/
theorem quadLyapunov_diff_eq {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (μ : ℝ) (xStar : E) (x y : ℕ → E) (k : ℕ) :
    quadLyapunov A μ xStar (x (k + 1)) (y (k + 1)) - quadLyapunov A μ xStar (x k) (y k) =
      (⟪A (x (k + 1) - xStar), x (k + 1) - x k⟫_ℝ +
          μ * ⟪y (k + 1) - xStar, y (k + 1) - y k⟫_ℝ) -
        (1 / 2) * (⟪A (x (k + 1) - x k), x (k + 1) - x k⟫_ℝ + μ * ‖y (k + 1) - y k‖ ^ 2) := by
  have hx := quad_diff_sq_id hA (x (k + 1) - xStar) (x k - xStar)
  have hy := congrArg (μ * ·) (norm_sq_sub_eq (y (k + 1) - xStar) (y k - xStar))
  rw [show (x (k + 1) - xStar) - (x k - xStar) = x (k + 1) - x k by abel] at hx
  rw [show (y (k + 1) - xStar) - (y k - xStar) = y (k + 1) - y k by abel] at hy
  rw [quadLyapunov_def, quadLyapunov_def]; linarith

/-- Cross-term inner-product expansion along a quadratic `AOR-HB` step. -/
theorem quadLyapunov_grad_step_eq {μ α : ℝ} (hμ : μ ≠ 0) (hα : α ≠ 0)
    {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {b xStar : E} (hxStar : A xStar = b)
    {x y : ℕ → E} {k : ℕ} (hk : IsAORHBTwoVarStep μ α (quadGrad A b) x y k) :
    ⟪A (x (k + 1) - xStar), x (k + 1) - x k⟫_ℝ + μ * ⟪y (k + 1) - xStar, y (k + 1) - y k⟫_ℝ =
      α * ⟪agdLyapunovGrad μ (quadGrad A b) xStar (x (k + 1)) (y (k + 1)),
          agdFlowField μ (quadGrad A b) (WithLp.toLp 2 (x (k + 1), y (k + 1)))⟫_ℝ -
        α * (⟪A (x (k + 1) - xStar), y (k + 1) - y k⟫_ℝ +
          ⟪A (y (k + 1) - xStar), x (k + 1) - x k⟫_ℝ) := by
  obtain ⟨hx_step, hy_step⟩ := quad_aorhb_correctionIE hα hk
  have h1 : ⟪A (x (k + 1) - xStar), x (k + 1) - x k⟫_ℝ =
      α * ⟪quadGrad A b (x (k + 1)), y (k + 1) - x (k + 1)⟫_ℝ -
        α * ⟪A (x (k + 1) - xStar), y (k + 1) - y k⟫_ℝ := by
    rw [hx_step, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      quadGrad_def, ← hxStar, ← map_sub A (x (k + 1)) xStar]
  have h2 : μ * ⟪y (k + 1) - xStar, y (k + 1) - y k⟫_ℝ =
      α * ⟪μ • (y (k + 1) - xStar), x (k + 1) - y (k + 1) - μ⁻¹ • quadGrad A b (x (k + 1))⟫_ℝ -
        α * ⟪A (y (k + 1) - xStar), x (k + 1) - x k⟫_ℝ := by
    have hsym : ⟪y (k + 1) - xStar, A (x (k + 1) - x k)⟫_ℝ =
        ⟪A (y (k + 1) - xStar), x (k + 1) - x k⟫_ℝ := (hA _ _).symm
    rw [hy_step, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left, hsym, mul_sub, mul_left_comm μ α,
      mul_left_comm μ α, mul_inv_cancel_left₀ hμ]
  rw [WithLp.prod_inner_apply, agdLyapunovGrad_def, agdFlowField_def]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]; linarith

/-- Exact one-step telescoping bridge identity for `quadModifiedLyapunov`. -/
theorem quadModifiedLyapunov_diff_eq {μ α : ℝ} (hμ : μ ≠ 0) (hα : α ≠ 0)
    {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {b xStar : E} (hxStar : A xStar = b)
    {x y : ℕ → E} {k : ℕ} (hk : IsAORHBTwoVarStep μ α (quadGrad A b) x y k) :
    quadModifiedLyapunov A μ α xStar (x (k + 1)) (y (k + 1)) -
        quadModifiedLyapunov A μ α xStar (x k) (y k) =
      α * ⟪agdLyapunovGrad μ (quadGrad A b) xStar (x (k + 1)) (y (k + 1)),
          agdFlowField μ (quadGrad A b) (WithLp.toLp 2 (x (k + 1), y (k + 1)))⟫_ℝ -
        (1 / 2) * (⟪A (x (k + 1) - x k), x (k + 1) - x k⟫_ℝ + μ * ‖y (k + 1) - y k‖ ^ 2 +
          2 * α * ⟪A (x (k + 1) - x k), y (k + 1) - y k⟫_ℝ) := by
  have hdiff := quadLyapunov_diff_eq hA μ xStar x y k
  have hcross := quadLyapunov_grad_step_eq hμ hα hA hxStar hk
  have hid := quad_cross_diff_id (A := A) (x (k + 1) - xStar) (x k - xStar)
    (y (k + 1) - xStar) (y k - xStar)
  rw [show (x (k + 1) - xStar) - (x k - xStar) = x (k + 1) - x k by abel,
    show (y (k + 1) - xStar) - (y k - xStar) = y (k + 1) - y k by abel] at hid
  have hsym1 : ⟪A (x (k + 1) - x k), y (k + 1) - xStar⟫_ℝ =
      ⟪A (y (k + 1) - xStar), x (k + 1) - x k⟫_ℝ := (hA _ _).trans (real_inner_comm _ _)
  have hαid := congrArg (α * ·) hid
  rw [quadModifiedLyapunov_def, quadModifiedLyapunov_def]
  linear_combination hdiff + hcross + hαid + α * hsym1

/-- One-step quadratic Lyapunov decay: for `0 < α ≤ √(μ / L)`,
`ℰ^α(x_{k+1}, y_{k+1}) - ℰ^α(x_k, y_k) ≤ -α * ℰ(x_{k+1}, y_{k+1})` and `≤ -(α / 2) * ℰ^α`. -/
theorem quadModifiedLyapunov_one_step_decay {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hα0 : 0 < α) (hα : α ≤ Real.sqrt (μ / L))
    {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hA_lb : ∀ w : E, μ * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ) (hA_ub : ∀ w : E, ⟪A w, w⟫_ℝ ≤ L * ‖w‖ ^ 2)
    {b xStar : E} (hxStar : A xStar = b)
    {x y : ℕ → E} {k : ℕ} (hk : IsAORHBTwoVarStep μ α (quadGrad A b) x y k) :
    quadModifiedLyapunov A μ α xStar (x (k + 1)) (y (k + 1)) -
        quadModifiedLyapunov A μ α xStar (x k) (y k) ≤
      -α * quadLyapunov A μ xStar (x (k + 1)) (y (k + 1)) ∧
    quadModifiedLyapunov A μ α xStar (x (k + 1)) (y (k + 1)) -
        quadModifiedLyapunov A μ α xStar (x k) (y k) ≤
      -(α / 2) * quadModifiedLyapunov A μ α xStar (x (k + 1)) (y (k + 1)) := by
  have hA_nn : ∀ w : E, 0 ≤ ⟪A w, w⟫_ℝ := fun w ↦ (by positivity : 0 ≤ μ * ‖w‖ ^ 2).trans (hA_lb w)
  have hloew := (quadOp_loewner hμ hL hα0.le hA hA_nn hA_ub (x (k + 1) - x k) (y (k + 1) - y k)).1
  have h1 : 0 ≤ 1 - α / Real.sqrt (μ / L) :=
    sub_nonneg.mpr ((div_le_one (Real.sqrt_pos.mpr (div_pos hμ hL))).mpr hα)
  have hD_nn : 0 ≤ ⟪A (x (k + 1) - x k), x (k + 1) - x k⟫_ℝ + μ * ‖y (k + 1) - y k‖ ^ 2 := by
    have := hA_nn (x (k + 1) - x k); positivity
  have hslya := agdFlow_strong_lyapunov hμ.ne' (strongConvexOn_quadObj hA hA_lb b 0) xStar
    (hasFDerivAt_quadObj hA b 0 (x (k + 1))) (y (k + 1))
  have hE_eq := quadLyapunov_eq_agdLyapunov hA μ hxStar 0 (x (k + 1)) (y (k + 1))
  have hpos_diff : 0 ≤ (μ / 2) * ‖x (k + 1) - y (k + 1)‖ ^ 2 := by positivity
  have hbd := (quadModifiedLyapunov_bounds hμ hL hα0.le hα hA hA_nn hA_ub
    xStar (x (k + 1)) (y (k + 1))).2.2
  exact one_step_decay_of_bridge hα0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      ((mul_nonneg h1 hD_nn).trans hloew))
    (quadModifiedLyapunov_diff_eq hμ.ne' hα0.ne' hA hxStar hk) (by linarith) hbd

/-- Global accelerated linear convergence rate of `AOR-HB` for the quadratic model. -/
theorem quad_aorhb_convergence_rate {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hα0 : 0 < α) (hα : α ≤ Real.sqrt (μ / L))
    {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hA_lb : ∀ w : E, μ * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ) (hA_ub : ∀ w : E, ⟪A w, w⟫_ℝ ≤ L * ‖w‖ ^ 2)
    {b xStar : E} (hxStar : A xStar = b)
    {x y : ℕ → E} (hsteps : ∀ j : ℕ, IsAORHBTwoVarStep μ α (quadGrad A b) x y j) (k : ℕ) :
    quadModifiedLyapunov A μ α xStar (x k) (y k) ≤
        (1 / (1 + α / 2)) ^ k * quadModifiedLyapunov A μ α xStar (x 0) (y 0) ∧
      quadLyapunov A μ xStar (x (k + 1)) (y (k + 1)) ≤
        α⁻¹ * (1 / (1 + α / 2)) ^ k * quadModifiedLyapunov A μ α xStar (x 0) (y 0) := by
  have hA_nn : ∀ w : E, 0 ≤ ⟪A w, w⟫_ℝ := fun w ↦ (by positivity : 0 ≤ μ * ‖w‖ ^ 2).trans (hA_lb w)
  have hnn : ∀ m : ℕ, 0 ≤ quadModifiedLyapunov A μ α xStar (x m) (y m) := fun m ↦
    have hb := quadModifiedLyapunov_bounds hμ hL hα0.le hα hA hA_nn hA_ub xStar (x m) (y m)
    hb.1.trans hb.2.1
  exact rate_of_one_step_decay hα0
    (E := fun m ↦ quadLyapunov A μ xStar (x m) (y m))
    (E' := fun m ↦ quadModifiedLyapunov A μ α xStar (x m) (y m)) hnn
    (fun m ↦ quadModifiedLyapunov_one_step_decay hμ hL hα0 hα hA hA_lb hA_ub hxStar (hsteps m)) k

end QuadraticOperator

/-! ### Finite-dimensional block matrix Loewner bounds and eigenvectors -/

section MatrixAsymDefs

variable {ι : Type*}

/-- Symmetric off-diagonal coupling matrix `𝒜^sym = [[0, A], [A, 0]]` on `ι ⊕ ι`. -/
def quadBlockAsym (A : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks 0 A A 0

/-- Defining formula for `quadBlockAsym`. -/
theorem quadBlockAsym_def (A : Matrix ι ι ℝ) : quadBlockAsym A = Matrix.fromBlocks 0 A A 0 := rfl

/-- Top-left block entry of `quadBlockAsym`. -/
@[simp, grind =] theorem quadBlockAsym_apply₁₁ (A : Matrix ι ι ℝ) (i j : ι) :
    quadBlockAsym A (Sum.inl i) (Sum.inl j) = 0 := rfl

/-- Top-right block entry of `quadBlockAsym`. -/
@[simp, grind =] theorem quadBlockAsym_apply₁₂ (A : Matrix ι ι ℝ) (i j : ι) :
    quadBlockAsym A (Sum.inl i) (Sum.inr j) = A i j := rfl

/-- Bottom-left block entry of `quadBlockAsym`. -/
@[simp, grind =] theorem quadBlockAsym_apply₂₁ (A : Matrix ι ι ℝ) (i j : ι) :
    quadBlockAsym A (Sum.inr i) (Sum.inl j) = A i j := rfl

/-- Bottom-right block entry of `quadBlockAsym`. -/
@[simp, grind =] theorem quadBlockAsym_apply₂₂ (A : Matrix ι ι ℝ) (i j : ι) :
    quadBlockAsym A (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- Hermitian property of `quadBlockAsym A` for Hermitian `A : Matrix ι ι ℝ`. -/
theorem quadBlockAsym_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (quadBlockAsym A).IsHermitian :=
  Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero hA.eq Matrix.isHermitian_zero

end MatrixAsymDefs

section MatrixDDefs

variable {ι : Type*} [DecidableEq ι]

/-- Block diagonal Lyapunov matrix `𝒟 = [[A, 0], [0, μ • 1]]` on `ι ⊕ ι`. -/
def quadBlockD (A : Matrix ι ι ℝ) (μ : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks A 0 0 (μ • 1)

/-- Defining formula for `quadBlockD`. -/
theorem quadBlockD_def (A : Matrix ι ι ℝ) (μ : ℝ) :
    quadBlockD A μ = Matrix.fromBlocks A 0 0 (μ • 1) := rfl

/-- Top-left block entry of `quadBlockD`. -/
@[simp, grind =] theorem quadBlockD_apply₁₁ (A : Matrix ι ι ℝ) (μ : ℝ) (i j : ι) :
    quadBlockD A μ (Sum.inl i) (Sum.inl j) = A i j := rfl

/-- Top-right block entry of `quadBlockD`. -/
@[simp, grind =] theorem quadBlockD_apply₁₂ (A : Matrix ι ι ℝ) (μ : ℝ) (i j : ι) :
    quadBlockD A μ (Sum.inl i) (Sum.inr j) = 0 := rfl

/-- Bottom-left block entry of `quadBlockD`. -/
@[simp, grind =] theorem quadBlockD_apply₂₁ (A : Matrix ι ι ℝ) (μ : ℝ) (i j : ι) :
    quadBlockD A μ (Sum.inr i) (Sum.inl j) = 0 := rfl

/-- Bottom-right block entry of `quadBlockD`. -/
@[simp, grind =] theorem quadBlockD_apply₂₂ (A : Matrix ι ι ℝ) (μ : ℝ) (i j : ι) :
    quadBlockD A μ (Sum.inr i) (Sum.inr j) = (μ • (1 : Matrix ι ι ℝ)) i j := rfl

/-- Hermitian property of `quadBlockD A μ` for Hermitian `A : Matrix ι ι ℝ`. -/
theorem quadBlockD_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (μ : ℝ) :
    (quadBlockD A μ).IsHermitian :=
  Matrix.IsHermitian.fromBlocks hA (by simp) (Matrix.isHermitian_one.smul (star_trivial μ))

private lemma diagonal_posSemidef_real [Finite ι] {d : ι → ℝ} (hd : ∀ i : ι, 0 ≤ d i) :
    (Matrix.diagonal d).PosSemidef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_diagonal d, fun x ↦ ?_⟩
  simp only [star_trivial, Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ by
    have : x i * (d i * x i) = d i * (x i * x i) := by ring
    rw [this]; exact mul_nonneg (hd i) (mul_self_nonneg _)

end MatrixDDefs

section MatrixPSD

variable {ι : Type*} [Fintype ι]

/-- Cauchy–Schwarz inequality `(u ⬝ᵥ A *ᵥ v) ^ 2 ≤ (u ⬝ᵥ A *ᵥ u) * (v ⬝ᵥ A *ᵥ v)` for PSD
matrices `A : Matrix ι ι ℝ`. -/
theorem matrix_posSemidef_dotProduct_sq_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (u v : ι → ℝ) :
    (u ⬝ᵥ A *ᵥ v) ^ 2 ≤ (u ⬝ᵥ A *ᵥ u) * (v ⬝ᵥ A *ᵥ v) := by
  have hsym : v ⬝ᵥ A *ᵥ u = u ⬝ᵥ A *ᵥ v := by
    simpa [star_trivial] using hA.isHermitian.star_dotProduct_mulVec_comm v u
  have hvv : 0 ≤ v ⬝ᵥ A *ᵥ v := by simpa [star_trivial] using hA.dotProduct_mulVec_nonneg v
  refine cs_of_nonneg_quad hvv fun t ↦ ?_
  have h0 := hA.dotProduct_mulVec_nonneg (u + t • v)
  simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
    dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, hsym] at h0
  linarith

private lemma quadBlock_quadForm_bounds {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hα : 0 ≤ α)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hA_ub : ∀ v : ι → ℝ, v ⬝ᵥ A *ᵥ v ≤ L * (v ⬝ᵥ v))
    (u v : ι → ℝ) :
    (1 - α / Real.sqrt (μ / L)) * (u ⬝ᵥ A *ᵥ u + μ * (v ⬝ᵥ v)) ≤
        u ⬝ᵥ A *ᵥ u + μ * (v ⬝ᵥ v) + 2 * α * (u ⬝ᵥ A *ᵥ v) ∧
      u ⬝ᵥ A *ᵥ u + μ * (v ⬝ᵥ v) + 2 * α * (u ⬝ᵥ A *ᵥ v) ≤
        (1 + α / Real.sqrt (μ / L)) * (u ⬝ᵥ A *ᵥ u + μ * (v ⬝ᵥ v)) := by
  have huu : 0 ≤ u ⬝ᵥ A *ᵥ u := by simpa [star_trivial] using hA.dotProduct_mulVec_nonneg u
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  exact loewner_scalar_bound hμ hL hα huu hvv
    ((matrix_posSemidef_dotProduct_sq_le hA u v).trans (mul_le_mul_of_nonneg_left (hA_ub v) huu))

private lemma quadBlock_D_quadForm_nonneg {μ : ℝ} (hμ : 0 < μ) {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (x : ι ⊕ ι → ℝ) :
    0 ≤ (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) + μ * ((x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr)) := by
  have ha : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) := by
    simpa [star_trivial] using hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have hb : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  positivity

end MatrixPSD

section QuadraticMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral eigenvalue bounds `μ ≤ λ(A) ≤ L` imply `μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v ≤ L * (v ⬝ᵥ v)`
and `A.PosSemidef` when `0 ≤ μ`. -/
theorem matrix_quad_bounds_of_eigenvalues {μ L : ℝ} {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (heig : ∀ i : ι, μ ≤ Matrix.IsHermitian.eigenvalues hA i ∧
      Matrix.IsHermitian.eigenvalues hA i ≤ L) :
    (∀ v : ι → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v ∧ v ⬝ᵥ A *ᵥ v ≤ L * (v ⬝ᵥ v)) ∧
      (0 ≤ μ → A.PosSemidef) := by
  let U : Matrix ι ι ℝ := Matrix.IsHermitian.eigenvectorUnitary hA
  have hU : IsUnit U := Unitary.isUnit_coe
  have hconj_lb := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hU).mpr
    (diagonal_posSemidef_real fun i : ι ↦ sub_nonneg.mpr (heig i).1)
  have hconj_ub := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hU).mpr
    (diagonal_posSemidef_real fun i : ι ↦ sub_nonneg.mpr (heig i).2)
  have h1_eq : (1 : Matrix ι ι ℝ) = U * 1 * star U := by simp [U]
  have hA_eq : A = U * Matrix.diagonal (Matrix.IsHermitian.eigenvalues hA) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      Matrix.IsHermitian.spectral_theorem hA
  have hsub_lb : A - μ • (1 : Matrix ι ι ℝ) =
      U * (Matrix.diagonal fun i : ι ↦ Matrix.IsHermitian.eigenvalues hA i - μ) * star U := by
    have hdiag : Matrix.diagonal (Matrix.IsHermitian.eigenvalues hA) - μ • (1 : Matrix ι ι ℝ) =
        Matrix.diagonal fun i : ι ↦ Matrix.IsHermitian.eigenvalues hA i - μ := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp
    conv_lhs =>
      rw [hA_eq, h1_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub,
        hdiag]
  have hsub_ub : L • (1 : Matrix ι ι ℝ) - A =
      U * (Matrix.diagonal fun i : ι ↦ L - Matrix.IsHermitian.eigenvalues hA i) * star U := by
    have hdiag : L • (1 : Matrix ι ι ℝ) - Matrix.diagonal (Matrix.IsHermitian.eigenvalues hA) =
        Matrix.diagonal fun i : ι ↦ L - Matrix.IsHermitian.eigenvalues hA i := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp
    conv_lhs =>
      rw [hA_eq, h1_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub,
        hdiag]
  rw [← hsub_lb] at hconj_lb
  rw [← hsub_ub] at hconj_ub
  refine ⟨fun v ↦ ?_, fun hμ0 ↦ ?_⟩
  · have h1 := hconj_lb.dotProduct_mulVec_nonneg v
    have h2 := hconj_ub.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · exact (Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg hA).mpr fun i ↦
      hμ0.trans (heig i).1

private lemma quadBlock_dotProduct_eval (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (μ : ℝ)
    (x : ι ⊕ ι → ℝ) :
    x ⬝ᵥ quadBlockD A μ *ᵥ x =
        (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) + μ * ((x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr)) ∧
      x ⬝ᵥ quadBlockAsym A *ᵥ x = 2 * ((x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inr)) := by
  have hsym : (x ∘ Sum.inr) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) = (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inr) := by
    simpa [star_trivial] using hA.star_dotProduct_mulVec_comm (x ∘ Sum.inr) (x ∘ Sum.inl)
  constructor
  · rw [quadBlockD_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  · rw [quadBlockAsym_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [Matrix.zero_mulVec, zero_add, add_zero]
    change (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inr) + (x ∘ Sum.inr) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) =
      2 * ((x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inr))
    linarith

/-- Lower `Matrix.PosSemidef` Loewner inequality:
`(1 - α / √(μ / L)) • quadBlockD A μ ⪯ quadBlockD A μ + α • quadBlockAsym A`. -/
theorem quadBlockD_posSemidef_loewner_lower {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hα : 0 ≤ α)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hA_ub : ∀ v : ι → ℝ, v ⬝ᵥ A *ᵥ v ≤ L * (v ⬝ᵥ v)) :
    ((quadBlockD A μ + α • quadBlockAsym A) -
      (1 - α / Real.sqrt (μ / L)) • quadBlockD A μ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hD := quadBlockD_isHermitian hA.isHermitian μ
  refine ⟨(hD.add ((quadBlockAsym_isHermitian hA.isHermitian).smul (star_trivial α))).sub
    (hD.smul (star_trivial _)), fun x ↦ ?_⟩
  obtain ⟨hDx, hAx⟩ := quadBlock_dotProduct_eval A hA.isHermitian μ x
  have hlo := (quadBlock_quadForm_bounds hμ hL hα hA hA_ub (x ∘ Sum.inl) (x ∘ Sum.inr)).1
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hDx, hAx]
  linarith

/-- Upper `Matrix.PosSemidef` Loewner inequality:
`quadBlockD A μ + α • quadBlockAsym A ⪯ (1 + α / √(μ / L)) • quadBlockD A μ`. -/
theorem quadBlockD_posSemidef_loewner_upper {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hα : 0 ≤ α)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hA_ub : ∀ v : ι → ℝ, v ⬝ᵥ A *ᵥ v ≤ L * (v ⬝ᵥ v)) :
    ((1 + α / Real.sqrt (μ / L)) • quadBlockD A μ -
      (quadBlockD A μ + α • quadBlockAsym A)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hD := quadBlockD_isHermitian hA.isHermitian μ
  refine ⟨(hD.smul (star_trivial _)).sub
    (hD.add ((quadBlockAsym_isHermitian hA.isHermitian).smul (star_trivial α))), fun x ↦ ?_⟩
  obtain ⟨hDx, hAx⟩ := quadBlock_dotProduct_eval A hA.isHermitian μ x
  have hhi := (quadBlock_quadForm_bounds hμ hL hα hA hA_ub (x ∘ Sum.inl) (x ∘ Sum.inr)).2
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hDx, hAx]
  linarith

/-- Positive semidefiniteness of `quadBlockD A μ + α • quadBlockAsym A` and its upper bound by
`2 • quadBlockD A μ` for `0 ≤ α ≤ √(μ / L)`. -/
theorem quadBlockD_add_smul_quadBlockAsym_posSemidef {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hα0 : 0 ≤ α) (hα : α ≤ Real.sqrt (μ / L)) {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hA_ub : ∀ v : ι → ℝ, v ⬝ᵥ A *ᵥ v ≤ L * (v ⬝ᵥ v)) :
    (quadBlockD A μ + α • quadBlockAsym A).PosSemidef ∧
      (2 • quadBlockD A μ - (quadBlockD A μ + α • quadBlockAsym A)).PosSemidef := by
  have hsr : 0 < Real.sqrt (μ / L) := Real.sqrt_pos.mpr (div_pos hμ hL)
  have h1 : 0 ≤ 1 - α / Real.sqrt (μ / L) := sub_nonneg.mpr ((div_le_one hsr).mpr hα)
  have h2 : 1 + α / Real.sqrt (μ / L) ≤ 2 := by linarith [(div_le_one hsr).mpr hα]
  have hD := quadBlockD_isHermitian hA.isHermitian μ
  have hM := hD.add ((quadBlockAsym_isHermitian hA.isHermitian).smul (star_trivial α))
  have h2D : (2 • quadBlockD A μ).IsHermitian := by rw [two_nsmul]; exact hD.add hD
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM, fun x ↦ ?_⟩
    obtain ⟨hDx, hAx⟩ := quadBlock_dotProduct_eval A hA.isHermitian μ x
    have hlo := (quadBlock_quadForm_bounds hμ hL hα0 hA hA_ub (x ∘ Sum.inl) (x ∘ Sum.inr)).1
    have hnn := quadBlock_D_quadForm_nonneg hμ hA x
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hDx, hAx]
    nlinarith
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨h2D.sub hM, fun x ↦ ?_⟩
    obtain ⟨hDx, hAx⟩ := quadBlock_dotProduct_eval A hA.isHermitian μ x
    have hhi := (quadBlock_quadForm_bounds hμ hL hα0 hA hA_ub (x ∘ Sum.inl) (x ∘ Sum.inr)).2
    have hnn := quadBlock_D_quadForm_nonneg hμ hA x
    rw [two_nsmul (quadBlockD A μ)]
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hDx, hAx]
    nlinarith

/-- Eigenvalue-range corollary of the `quadBlockD` and `quadBlockAsym` Loewner inequalities. -/
theorem quadBlockD_posSemidef_loewner_of_eigenvalues {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hα0 : 0 ≤ α) {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (heig : ∀ i : ι, μ ≤ Matrix.IsHermitian.eigenvalues hA i ∧
      Matrix.IsHermitian.eigenvalues hA i ≤ L) :
    ((quadBlockD A μ + α • quadBlockAsym A) -
      (1 - α / Real.sqrt (μ / L)) • quadBlockD A μ).PosSemidef ∧
    ((1 + α / Real.sqrt (μ / L)) • quadBlockD A μ -
      (quadBlockD A μ + α • quadBlockAsym A)).PosSemidef := by
  obtain ⟨hbd, hpsd⟩ := matrix_quad_bounds_of_eigenvalues hA heig
  exact ⟨quadBlockD_posSemidef_loewner_lower hμ hL hα0 (hpsd hμ.le) fun v ↦ (hbd v).2,
    quadBlockD_posSemidef_loewner_upper hμ hL hα0 (hpsd hμ.le) fun v ↦ (hbd v).2⟩

/-- Explicit block form `(quadBlockD A μ)⁻¹ * quadBlockAsym A = [[0, 1], [μ⁻¹ • A, 0]]`. -/
theorem quadBlockD_inv_mul_quadBlockAsym_eq {μ : ℝ} (hμ : μ ≠ 0) {A : Matrix ι ι ℝ}
    (hA : IsUnit A) :
    (quadBlockD A μ)⁻¹ * quadBlockAsym A = Matrix.fromBlocks 0 1 (μ⁻¹ • A) 0 := by
  rw [Matrix.isUnit_iff_isUnit_det] at hA
  let B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks A⁻¹ 0 0 (μ⁻¹ • 1)
  have hmul : quadBlockD A μ * B = 1 := by
    rw [quadBlockD_def]; dsimp [B]; rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_nonsing_inv A hA, smul_smul, hμ]
  have hD_det : IsUnit (quadBlockD A μ).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]; exact isUnit_iff_exists_inv.mpr ⟨B, hmul⟩
  have hD_inv : (quadBlockD A μ)⁻¹ = B := calc
    (quadBlockD A μ)⁻¹ = (quadBlockD A μ)⁻¹ * (quadBlockD A μ * B) := by rw [hmul, Matrix.mul_one]
    _ = B := Matrix.nonsing_inv_mul_cancel_left _ _ hD_det
  rw [hD_inv, quadBlockAsym_def]; dsimp [B]; rw [Matrix.fromBlocks_multiply]
  simp [Matrix.nonsing_inv_mul A hA]

private lemma quadBlock_inv_mul_eigenvector_aux {μ lam s : ℝ} (hμ : μ ≠ 0) {A : Matrix ι ι ℝ}
    (hA : IsUnit A) {v : ι → ℝ} (hv : A *ᵥ v = lam • v) (hs : s ^ 2 = μ⁻¹ * lam) :
    ((quadBlockD A μ)⁻¹ * quadBlockAsym A) *ᵥ Sum.elim v (s • v) = s • Sum.elim v (s • v) := by
  rw [quadBlockD_inv_mul_quadBlockAsym_eq hμ hA, Matrix.fromBlocks_mulVec]
  ext (i | i) <;> simp [Matrix.smul_mulVec, hv, smul_smul, ← hs, pow_two, mul_assoc]

/-- Positive branch eigenvector `(v, √(λ/μ) v)` of `(quadBlockD A μ)⁻¹ * quadBlockAsym A`. -/
theorem quadBlockD_inv_mul_quadBlockAsym_eigenvector_pos {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    {A : Matrix ι ι ℝ} (hA : IsUnit A) {v : ι → ℝ} (hv : A *ᵥ v = lam • v) :
    ((quadBlockD A μ)⁻¹ * quadBlockAsym A) *ᵥ Sum.elim v (Real.sqrt (lam / μ) • v) =
      Real.sqrt (lam / μ) • Sum.elim v (Real.sqrt (lam / μ) • v) :=
  quadBlock_inv_mul_eigenvector_aux hμ.ne' hA hv
    (by rw [Real.sq_sqrt (div_nonneg hlam hμ.le), div_eq_inv_mul])

/-- Negative branch eigenvector `(v, -√(λ/μ) v)` of `(quadBlockD A μ)⁻¹ * quadBlockAsym A`. -/
theorem quadBlockD_inv_mul_quadBlockAsym_eigenvector_neg {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    {A : Matrix ι ι ℝ} (hA : IsUnit A) {v : ι → ℝ} (hv : A *ᵥ v = lam • v) :
    ((quadBlockD A μ)⁻¹ * quadBlockAsym A) *ᵥ Sum.elim v ((-Real.sqrt (lam / μ)) • v) =
      (-Real.sqrt (lam / μ)) • Sum.elim v ((-Real.sqrt (lam / μ)) • v) :=
  quadBlock_inv_mul_eigenvector_aux hμ.ne' hA hv
    (by rw [neg_sq, Real.sq_sqrt (div_nonneg hlam hμ.le), div_eq_inv_mul])

/-- Full eigenpair characterization `±√(λ/μ)` for SPD `A : Matrix ι ι ℝ` and `0 < μ`. -/
theorem quadBlockD_inv_mul_quadBlockAsym_eigenvector_of_posDef {μ lam : ℝ} (hμ : 0 < μ)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {v : ι → ℝ} (hv0 : v ≠ 0) (hv : A *ᵥ v = lam • v) :
    0 < lam ∧
      (Sum.elim v (Real.sqrt (lam / μ) • v) ≠ 0 ∧
        ((quadBlockD A μ)⁻¹ * quadBlockAsym A) *ᵥ Sum.elim v (Real.sqrt (lam / μ) • v) =
          Real.sqrt (lam / μ) • Sum.elim v (Real.sqrt (lam / μ) • v)) ∧
      (Sum.elim v ((-Real.sqrt (lam / μ)) • v) ≠ 0 ∧
        ((quadBlockD A μ)⁻¹ * quadBlockAsym A) *ᵥ Sum.elim v ((-Real.sqrt (lam / μ)) • v) =
          (-Real.sqrt (lam / μ)) • Sum.elim v ((-Real.sqrt (lam / μ)) • v)) := by
  have hpos : 0 < v ⬝ᵥ A *ᵥ v := by simpa [star_trivial] using hA.dotProduct_mulVec_pos hv0
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  rw [hv, dotProduct_smul, smul_eq_mul] at hpos
  have hlam : 0 < lam := pos_of_mul_pos_left hpos hvv
  have hne : ∀ s : ℝ, Sum.elim v (s • v) ≠ 0 := fun s hs ↦
    hv0 (funext fun i ↦ by simpa using congrFun hs (Sum.inl i))
  exact ⟨hlam,
    ⟨hne _, quadBlockD_inv_mul_quadBlockAsym_eigenvector_pos hμ hlam.le hA.isUnit hv⟩,
    ⟨hne _, quadBlockD_inv_mul_quadBlockAsym_eigenvector_neg hμ hlam.le hA.isUnit hv⟩⟩

end QuadraticMatrix

end Papers.arxiv_2406_09772

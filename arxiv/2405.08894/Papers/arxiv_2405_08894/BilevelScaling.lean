module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Tyburec, Michal Kočvara, Marouan
   Handa, Jan Zeman, "Global weight optimization of frame structures under free-vibration
   eigenvalue constraints", arXiv:2405.08894, https://arxiv.org/abs/2405.08894, DOI:
   https://doi.org/10.1137/24M1713934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08894.Formulation
public import Mathlib.Analysis.Convex.Quasiconvex

import PaperLib.Optimization.SumOfSquares.MomentCone

/-!
# Bilevel Reformulation, Rayleigh-Quotient Monotonicity, and Scaling

This module formalizes the first part of Section 3.2 of Marek Tyburec, Michal Kočvara,
Marouan Handa, and Jan Zeman, *Global weight optimization of frame structures under
free-vibration eigenvalue constraints* (`arXiv:2405.08894`).

## Main declarations

- Scaled element stiffness and mass aggregates:
  `hatStiffTerm`, `hatMass1`, `ker_affineMass_smul_eq`, `ker_polyStiffness_smul_eq`.
- Fundamental eigenvalue Rayleigh quotient:
  `rayleighMin`, `rayleighMin_eq_scaled`, `rayleighMin_mono`.
- Loewner monotonicity under scaling and compliance sufficiency (`[Tyburec2023]`):
  `posSemidef_polyStiffness_smul_sub`, `complianceBlock_smul_mono`, `posSemidef_fv_smul_mono`,
  `exists_pos_scaling_compliance_of_mem_range`.
- Lower-level scaling feasibility and quasiconvexity:
  `FrameProblem.IsLowerFeasible`, `FrameProblem.IsLowerFeasible.mono`,
  `FrameProblem.convex_pos_lowerFeasible`, `FrameProblem.quasiconvexOn_lowerObjective`,
  `FrameProblem.not_isLowerFeasible_zero_of_force_ne_zero`,
  `FrameProblem.convex_lowerFeasible_of_not_zero`,
  `FrameProblem.quasiconvexOn_lowerObjective_of_not_zero`,
  `FrameProblem.bilevel_feasible_iff`, `FrameProblem.bilevel_feasible_iff_of_ne_zero`.

## Source correspondence

Corresponds to `document_siopt2.tex`:
- `\label{eq:hatnotation}`: `hatStiffTerm`, `hatMass1`.
- `\label{eq:RQ}`, `\label{eq:RQs}`: `rayleighMin`, `rayleighMin_eq_scaled`.
- `\label{prop:monotonic}`: `rayleighMin_mono`.
- `\label{eq:bilevel}`, `\label{eq:bilevel-lower}`:
  `FrameProblem.IsLowerFeasible`, `FrameProblem.bilevel_feasible_iff`,
  `FrameProblem.quasiconvexOn_lowerObjective`,
  `FrameProblem.quasiconvexOn_lowerObjective_of_not_zero`.
-/

public section

open Filter Optimization.SumOfSquares Set Topology
open scoped Matrix

namespace Papers.arxiv_2405_08894

/-! ### Scaled Stiffness and Mass Aggregates -/

section HatAggregates

variable {Elem n : Type*}

/-- Degree-`i` stiffness aggregate `\hat{K}^{(i)}(\tilde{a}) = ∑ e, \tilde{a}_e^i K^{(i)}_e`
(`\\label{eq:hatnotation}`). -/
@[expose] def hatStiffTerm [Fintype Elem] (K : Elem → Matrix n n ℝ) (i : ℕ) (aHat : Elem → ℝ) :
    Matrix n n ℝ :=
  ∑ e : Elem, aHat e ^ i • K e

/-- Definitional formula for `hatStiffTerm`. -/
theorem hatStiffTerm_def [Fintype Elem] (K : Elem → Matrix n n ℝ) (i : ℕ) (aHat : Elem → ℝ) :
    hatStiffTerm K i aHat = ∑ e : Elem, aHat e ^ i • K e := rfl

/-- Linear mass aggregate `\hat{M}^{(1)}(\tilde{a}) = ∑ e, \tilde{a}_e M^{(1)}_e`
(`\\label{eq:hatnotation}`). -/
@[expose] def hatMass1 [Fintype Elem] (M1 : Elem → Matrix n n ℝ) (aHat : Elem → ℝ) :
    Matrix n n ℝ :=
  ∑ e : Elem, aHat e • M1 e

/-- Definitional formula for `hatMass1`. -/
theorem hatMass1_def [Fintype Elem] (M1 : Elem → Matrix n n ℝ) (aHat : Elem → ℝ) :
    hatMass1 M1 aHat = ∑ e : Elem, aHat e • M1 e := rfl

/-- Positive semidefiniteness of `hatStiffTerm` for nonnegative `aHat` and PSD elements. -/
theorem posSemidef_hatStiffTerm [Fintype Elem] {K : Elem → Matrix n n ℝ}
    (hK : ∀ e, (K e).PosSemidef) (i : ℕ) {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e) :
    (hatStiffTerm K i aHat).PosSemidef := by
  classical
  rw [hatStiffTerm_def]
  exact Finset.sum_induction _ (fun M : Matrix n n ℝ ↦ M.PosSemidef)
    (fun _ _ haM hbM ↦ haM.add hbM) Matrix.PosSemidef.zero
    fun e _ ↦ (hK e).smul (pow_nonneg (ha e) i)

/-- Positive semidefiniteness of `hatMass1` for nonnegative `aHat` and PSD elements. -/
theorem posSemidef_hatMass1 [Fintype Elem] {M1 : Elem → Matrix n n ℝ}
    (hM1 : ∀ e, (M1 e).PosSemidef) {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e) :
    (hatMass1 M1 aHat).PosSemidef := by
  rw [hatMass1_def]
  have h := posSemidef_hatStiffTerm hM1 1 ha
  rw [hatStiffTerm_def] at h
  simpa only [pow_one] using h

/-- Scaling expansion of `polyStiffness` in terms of `hatStiffTerm`. -/
theorem polyStiffness_smul_eq_hatStiff [Fintype Elem] (K1 K2 K3 : Elem → Matrix n n ℝ)
    (δ : ℝ) (aHat : Elem → ℝ) :
    polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e) =
      δ • hatStiffTerm K1 1 aHat + δ ^ 2 • hatStiffTerm K2 2 aHat +
        δ ^ 3 • hatStiffTerm K3 3 aHat := by
  simpa only [hatStiffTerm_def, pow_one] using polyStiffness_smul K1 K2 K3 δ aHat

/-- Unscaled `polyStiffness` equals `hatK1 + hatK2 + hatK3`. -/
theorem polyStiffness_eq_hatStiff_add [Fintype Elem] (K1 K2 K3 : Elem → Matrix n n ℝ)
    (aHat : Elem → ℝ) :
    polyStiffness K1 K2 K3 aHat =
      hatStiffTerm K1 1 aHat + hatStiffTerm K2 2 aHat + hatStiffTerm K3 3 aHat := by
  have h := polyStiffness_smul_eq_hatStiff K1 K2 K3 1 aHat
  simpa only [one_mul, one_pow, one_smul] using h

/-- Scaling expansion of `affineMass` in terms of `M0` and `hatMass1`. -/
theorem affineMass_smul_eq_hatMass [Fintype Elem] (M0 : Matrix n n ℝ)
    (M1 : Elem → Matrix n n ℝ) (δ : ℝ) (aHat : Elem → ℝ) :
    affineMass M0 M1 (fun e ↦ δ * aHat e) = M0 + δ • hatMass1 M1 aHat := by
  simpa only [hatMass1_def] using affineMass_smul M0 M1 δ aHat

/-- For `δ > 0`, `aHat ≥ 0`, and PSD mass blocks, scaling `aHat` by `δ` preserves the kernel of
`affineMass`. -/
theorem ker_affineMass_smul_eq [Fintype Elem] [Fintype n] {M0 : Matrix n n ℝ}
    {M1 : Elem → Matrix n n ℝ} (hM0 : M0.PosSemidef) (hM1 : ∀ e, (M1 e).PosSemidef)
    {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e) {δ : ℝ} (hδ : 0 < δ) :
    LinearMap.ker (affineMass M0 M1 (fun e ↦ δ * aHat e)).mulVecLin =
      LinearMap.ker (affineMass M0 M1 aHat).mulVecLin := by
  have hhat := posSemidef_hatMass1 hM1 ha
  rw [affineMass_smul_eq_hatMass, affineMass_def, ← hatMass1_def]
  rw [hM0.ker_add_eq_inf (hhat.smul hδ.le), hM0.ker_add_eq_inf hhat]
  congr 1
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.smul_mulVec, smul_eq_zero,
    hδ.ne', false_or]

/-- For `δ > 0`, `aHat ≥ 0`, and PSD stiffness blocks, scaling `aHat` by `δ` preserves the kernel
of `polyStiffness`. -/
theorem ker_polyStiffness_smul_eq [Fintype Elem] [Fintype n] {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef) {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e)
    {δ : ℝ} (hδ : 0 < δ) :
    LinearMap.ker (polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e)).mulVecLin =
      LinearMap.ker (polyStiffness K1 K2 K3 aHat).mulVecLin := by
  have h1 := posSemidef_hatStiffTerm hK1 1 ha
  have h2 := posSemidef_hatStiffTerm hK2 2 ha
  have h3 := posSemidef_hatStiffTerm hK3 3 ha
  rw [polyStiffness_smul_eq_hatStiff, polyStiffness_eq_hatStiff_add,
    (h1.smul hδ.le |>.add (h2.smul (sq_nonneg δ))).ker_add_eq_inf (h3.smul (pow_nonneg hδ.le 3)),
    (h1.smul hδ.le).ker_add_eq_inf (h2.smul (sq_nonneg δ)),
    (h1.add h2).ker_add_eq_inf h3, h1.ker_add_eq_inf h2]
  have hsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hcb : 0 < δ ^ 3 := pow_pos hδ 3
  ext v
  simp only [Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.smul_mulVec,
    smul_eq_zero, hδ.ne', hsq.ne', hcb.ne', false_or]

end HatAggregates

/-! ### Rayleigh Quotient and Monotonicity -/

section RayleighAndMonotonicity

variable {Elem n : Type*} [Fintype Elem] [Fintype n]

/-- Fundamental generalized Rayleigh quotient minimum `\lambda_{\min, j}(\delta \tilde{a})`. -/
@[expose] noncomputable def rayleighMin (K1 K2 K3 : Elem → Matrix n n ℝ) (M0 : Matrix n n ℝ)
    (M1 : Elem → Matrix n n ℝ) (aHat : Elem → ℝ) (δ : ℝ) : ℝ :=
  sInf ((fun v : n → ℝ ↦
      dotProduct v ((polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e)).mulVec v) /
        dotProduct v ((affineMass M0 M1 (fun e ↦ δ * aHat e)).mulVec v)) ''
    {v : n → ℝ | v ∉ LinearMap.ker (affineMass M0 M1 aHat).mulVecLin})

/-- Definitional formula for `rayleighMin`. -/
theorem rayleighMin_def (K1 K2 K3 : Elem → Matrix n n ℝ) (M0 : Matrix n n ℝ)
    (M1 : Elem → Matrix n n ℝ) (aHat : Elem → ℝ) (δ : ℝ) :
    rayleighMin K1 K2 K3 M0 M1 aHat δ =
      sInf ((fun v : n → ℝ ↦
          dotProduct v ((polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e)).mulVec v) /
            dotProduct v ((affineMass M0 M1 (fun e ↦ δ * aHat e)).mulVec v)) ''
        {v : n → ℝ | v ∉ LinearMap.ker (affineMass M0 M1 aHat).mulVecLin}) := rfl

/-- Polynomial expansion of the stiffness quadratic form under scalar scaling `δ`. -/
theorem dotProduct_polyStiffness_smul (K1 K2 K3 : Elem → Matrix n n ℝ) (aHat : Elem → ℝ)
    (δ : ℝ) (v : n → ℝ) :
    dotProduct v ((polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e)).mulVec v) =
      δ * dotProduct v ((hatStiffTerm K1 1 aHat).mulVec v) +
        δ ^ 2 * dotProduct v ((hatStiffTerm K2 2 aHat).mulVec v) +
        δ ^ 3 * dotProduct v ((hatStiffTerm K3 3 aHat).mulVec v) := by
  rw [polyStiffness_smul_eq_hatStiff, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- Affine expansion of the mass quadratic form under scalar scaling `δ`. -/
theorem dotProduct_affineMass_smul (M0 : Matrix n n ℝ) (M1 : Elem → Matrix n n ℝ)
    (aHat : Elem → ℝ) (δ : ℝ) (v : n → ℝ) :
    dotProduct v ((affineMass M0 M1 (fun e ↦ δ * aHat e)).mulVec v) =
      dotProduct v (M0.mulVec v) + δ * dotProduct v ((hatMass1 M1 aHat).mulVec v) := by
  rw [affineMass_smul_eq_hatMass, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

/-- Scaled identity `\label{eq:RQs}`: for `δ > 0`, dividing numerator and denominator by `δ`
expresses `rayleighMin` as the infimum of
`(vᵀ \hat{K}_1 v + δ vᵀ \hat{K}_2 v + δ^2 vᵀ \hat{K}_3 v) / (δ^{-1} vᵀ M_0 v + vᵀ \hat{M}_1 v)`. -/
theorem rayleighMin_eq_scaled (K1 K2 K3 : Elem → Matrix n n ℝ) (M0 : Matrix n n ℝ)
    (M1 : Elem → Matrix n n ℝ) (aHat : Elem → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    rayleighMin K1 K2 K3 M0 M1 aHat δ =
      sInf ((fun v : n → ℝ ↦
          (dotProduct v ((hatStiffTerm K1 1 aHat).mulVec v) +
              δ * dotProduct v ((hatStiffTerm K2 2 aHat).mulVec v) +
              δ ^ 2 * dotProduct v ((hatStiffTerm K3 3 aHat).mulVec v)) /
            (δ⁻¹ * dotProduct v (M0.mulVec v) +
              dotProduct v ((hatMass1 M1 aHat).mulVec v))) ''
        {v : n → ℝ | v ∉ LinearMap.ker (affineMass M0 M1 aHat).mulVecLin}) := by
  rw [rayleighMin_def]
  congr 1
  ext r
  simp only [Set.mem_image]
  constructor <;> rintro ⟨v, hv, rfl⟩ <;> refine ⟨v, hv, ?_⟩
  · have h1 : dotProduct v ((polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e)).mulVec v) /
        dotProduct v ((affineMass M0 M1 (fun e ↦ δ * aHat e)).mulVec v) =
        (δ * (dotProduct v ((hatStiffTerm K1 1 aHat).mulVec v) +
          δ * dotProduct v ((hatStiffTerm K2 2 aHat).mulVec v) +
          δ ^ 2 * dotProduct v ((hatStiffTerm K3 3 aHat).mulVec v))) /
        (δ * (δ⁻¹ * dotProduct v (M0.mulVec v) +
          dotProduct v ((hatMass1 M1 aHat).mulVec v))) := by
      rw [dotProduct_polyStiffness_smul, dotProduct_affineMass_smul]
      congr 1
      · ring
      · rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
    rw [h1, mul_div_mul_left _ _ hδ.ne']
  · have h1 : (δ * (dotProduct v ((hatStiffTerm K1 1 aHat).mulVec v) +
          δ * dotProduct v ((hatStiffTerm K2 2 aHat).mulVec v) +
          δ ^ 2 * dotProduct v ((hatStiffTerm K3 3 aHat).mulVec v))) /
        (δ * (δ⁻¹ * dotProduct v (M0.mulVec v) +
          dotProduct v ((hatMass1 M1 aHat).mulVec v))) =
        dotProduct v ((polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e)).mulVec v) /
          dotProduct v ((affineMass M0 M1 (fun e ↦ δ * aHat e)).mulVec v) := by
      rw [dotProduct_polyStiffness_smul, dotProduct_affineMass_smul]
      congr 1
      · ring
      · rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
    rw [← h1, mul_div_mul_left _ _ hδ.ne']

/-- Monotonicity of `rayleighMin` in `δ > 0`. -/
theorem rayleighMin_mono {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef)
    {M0 : Matrix n n ℝ} (hM0 : M0.PosSemidef)
    {M1 : Elem → Matrix n n ℝ} (hM1 : ∀ e, (M1 e).PosSemidef)
    {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e)
    (hM_ne : ∃ v : n → ℝ, v ∉ LinearMap.ker (affineMass M0 M1 aHat).mulVecLin)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    rayleighMin K1 K2 K3 M0 M1 aHat δ₁ ≤ rayleighMin K1 K2 K3 M0 M1 aHat δ₂ := by
  have hδ₂ : 0 < δ₂ := hδ₁.trans_le hδ
  rw [rayleighMin_eq_scaled K1 K2 K3 M0 M1 aHat hδ₁,
    rayleighMin_eq_scaled K1 K2 K3 M0 M1 aHat hδ₂]
  have hhatK1 := posSemidef_hatStiffTerm hK1 1 ha
  have hhatK2 := posSemidef_hatStiffTerm hK2 2 ha
  have hhatK3 := posSemidef_hatStiffTerm hK3 3 ha
  have hhatM1 := posSemidef_hatMass1 hM1 ha
  have hM := posSemidef_affineMass hM0 hM1 ha
  obtain ⟨v₀, hv₀⟩ := hM_ne
  refine le_csInf ⟨_, ⟨v₀, hv₀, rfl⟩⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  have hq1 : 0 ≤ dotProduct v ((hatStiffTerm K1 1 aHat).mulVec v) := by
    simpa only [star_trivial] using hhatK1.dotProduct_mulVec_nonneg v
  have hq2 : 0 ≤ dotProduct v ((hatStiffTerm K2 2 aHat).mulVec v) := by
    simpa only [star_trivial] using hhatK2.dotProduct_mulVec_nonneg v
  have hq3 : 0 ≤ dotProduct v ((hatStiffTerm K3 3 aHat).mulVec v) := by
    simpa only [star_trivial] using hhatK3.dotProduct_mulVec_nonneg v
  have hm0 : 0 ≤ dotProduct v (M0.mulVec v) := by
    simpa only [star_trivial] using hM0.dotProduct_mulVec_nonneg v
  have hm1 : 0 ≤ dotProduct v ((hatMass1 M1 aHat).mulVec v) := by
    simpa only [star_trivial] using hhatM1.dotProduct_mulVec_nonneg v
  have hM_pos : 0 < dotProduct v ((affineMass M0 M1 aHat).mulVec v) :=
    lt_of_le_of_ne (by simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v)
      (Ne.symm (mt (hM.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr hv))
  have hM_eq : dotProduct v ((affineMass M0 M1 aHat).mulVec v) =
      dotProduct v (M0.mulVec v) + dotProduct v ((hatMass1 M1 aHat).mulVec v) := by
    rw [affineMass_def, ← hatMass1_def, Matrix.add_mulVec, dotProduct_add]
  have hD₂_pos : 0 < δ₂⁻¹ * dotProduct v (M0.mulVec v) +
      dotProduct v ((hatMass1 M1 aHat).mulVec v) := by
    by_cases hm0_pos : 0 < dotProduct v (M0.mulVec v)
    · have : 0 < δ₂⁻¹ * dotProduct v (M0.mulVec v) := mul_pos (inv_pos.mpr hδ₂) hm0_pos
      linarith
    · have hm0_zero : dotProduct v (M0.mulVec v) = 0 := le_antisymm (not_lt.mp hm0_pos) hm0
      rw [hm0_zero, mul_zero, zero_add]
      linarith
  have hnum_le : dotProduct v ((hatStiffTerm K1 1 aHat).mulVec v) +
        δ₁ * dotProduct v ((hatStiffTerm K2 2 aHat).mulVec v) +
        δ₁ ^ 2 * dotProduct v ((hatStiffTerm K3 3 aHat).mulVec v) ≤
      dotProduct v ((hatStiffTerm K1 1 aHat).mulVec v) +
        δ₂ * dotProduct v ((hatStiffTerm K2 2 aHat).mulVec v) +
        δ₂ ^ 2 * dotProduct v ((hatStiffTerm K3 3 aHat).mulVec v) := by
    have hsq : δ₁ ^ 2 ≤ δ₂ ^ 2 := by nlinarith
    nlinarith
  have hden_le : δ₂⁻¹ * dotProduct v (M0.mulVec v) +
        dotProduct v ((hatMass1 M1 aHat).mulVec v) ≤
      δ₁⁻¹ * dotProduct v (M0.mulVec v) +
        dotProduct v ((hatMass1 M1 aHat).mulVec v) := by
    have hinv : δ₂⁻¹ ≤ δ₁⁻¹ := inv_anti₀ hδ₁ hδ
    nlinarith
  have hnum_nn : 0 ≤ dotProduct v ((hatStiffTerm K1 1 aHat).mulVec v) +
      δ₁ * dotProduct v ((hatStiffTerm K2 2 aHat).mulVec v) +
      δ₁ ^ 2 * dotProduct v ((hatStiffTerm K3 3 aHat).mulVec v) := by positivity
  have hpt : (dotProduct v ((hatStiffTerm K1 1 aHat).mulVec v) +
        δ₁ * dotProduct v ((hatStiffTerm K2 2 aHat).mulVec v) +
        δ₁ ^ 2 * dotProduct v ((hatStiffTerm K3 3 aHat).mulVec v)) /
      (δ₁⁻¹ * dotProduct v (M0.mulVec v) + dotProduct v ((hatMass1 M1 aHat).mulVec v)) ≤
      (dotProduct v ((hatStiffTerm K1 1 aHat).mulVec v) +
        δ₂ * dotProduct v ((hatStiffTerm K2 2 aHat).mulVec v) +
        δ₂ ^ 2 * dotProduct v ((hatStiffTerm K3 3 aHat).mulVec v)) /
      (δ₂⁻¹ * dotProduct v (M0.mulVec v) + dotProduct v ((hatMass1 M1 aHat).mulVec v)) :=
    div_le_div₀ (hnum_nn.trans hnum_le) hnum_le hD₂_pos hden_le
  have hbdd : BddBelow ((fun v : n → ℝ ↦
        (dotProduct v ((hatStiffTerm K1 1 aHat).mulVec v) +
          δ₁ * dotProduct v ((hatStiffTerm K2 2 aHat).mulVec v) +
          δ₁ ^ 2 * dotProduct v ((hatStiffTerm K3 3 aHat).mulVec v)) /
        (δ₁⁻¹ * dotProduct v (M0.mulVec v) + dotProduct v ((hatMass1 M1 aHat).mulVec v))) ''
      {v : n → ℝ | v ∉ LinearMap.ker (affineMass M0 M1 aHat).mulVecLin}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    have hw1 : 0 ≤ dotProduct w ((hatStiffTerm K1 1 aHat).mulVec w) := by
      simpa only [star_trivial] using hhatK1.dotProduct_mulVec_nonneg w
    have hw2 : 0 ≤ dotProduct w ((hatStiffTerm K2 2 aHat).mulVec w) := by
      simpa only [star_trivial] using hhatK2.dotProduct_mulVec_nonneg w
    have hw3 : 0 ≤ dotProduct w ((hatStiffTerm K3 3 aHat).mulVec w) := by
      simpa only [star_trivial] using hhatK3.dotProduct_mulVec_nonneg w
    have hwm0 : 0 ≤ dotProduct w (M0.mulVec w) := by
      simpa only [star_trivial] using hM0.dotProduct_mulVec_nonneg w
    have hwm1 : 0 ≤ dotProduct w ((hatMass1 M1 aHat).mulVec w) := by
      simpa only [star_trivial] using hhatM1.dotProduct_mulVec_nonneg w
    exact div_nonneg (by positivity) (by positivity)
  exact (csInf_le hbdd ⟨v, hv, rfl⟩).trans hpt

end RayleighAndMonotonicity

/-! ### Scaling Monotonicity, Lower-Level Quasiconvexity, and Static Scaling -/

section ScalingMonotonicityNoFintype

variable {Elem n : Type*} [Fintype Elem]

/-- Loewner monotonicity of `polyStiffness` under positive scaling `δ₁ ≤ δ₂`. -/
theorem posSemidef_polyStiffness_smul_sub {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef) {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) :
    (polyStiffness K1 K2 K3 (fun e ↦ δ₂ * aHat e) -
      polyStiffness K1 K2 K3 (fun e ↦ δ₁ * aHat e)).PosSemidef := by
  have hrew : polyStiffness K1 K2 K3 (fun e ↦ δ₂ * aHat e) -
      polyStiffness K1 K2 K3 (fun e ↦ δ₁ * aHat e) =
      (δ₂ - δ₁) • hatStiffTerm K1 1 aHat + (δ₂ ^ 2 - δ₁ ^ 2) • hatStiffTerm K2 2 aHat +
        (δ₂ ^ 3 - δ₁ ^ 3) • hatStiffTerm K3 3 aHat := by
    rw [polyStiffness_smul_eq_hatStiff, polyStiffness_smul_eq_hatStiff]
    ext i j; simp; ring
  rw [hrew]
  have h1 : 0 ≤ δ₂ - δ₁ := sub_nonneg.mpr hδ
  have h2 : 0 ≤ δ₂ ^ 2 - δ₁ ^ 2 := by nlinarith
  have h3 : 0 ≤ δ₂ ^ 3 - δ₁ ^ 3 := by
    have : δ₁ ^ 2 ≤ δ₂ ^ 2 := by nlinarith
    nlinarith
  exact (((posSemidef_hatStiffTerm hK1 1 ha).smul h1).add
    ((posSemidef_hatStiffTerm hK2 2 ha).smul h2)).add
    ((posSemidef_hatStiffTerm hK3 3 ha).smul h3)

private lemma posSemidef_fromBlocks_zero_left {m n : Type*} {D : Matrix n n ℝ}
    (hD : D.PosSemidef) :
    (Matrix.fromBlocks (0 : Matrix m m ℝ) 0 0 D).PosSemidef := by
  classical
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    cases i with
    | inl i => cases j <;> simp
    | inr i =>
      cases j with
      | inl j => simp
      | inr j =>
        simpa [Matrix.transpose_apply] using
          congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hD.isHermitian) i) j
  · let y : n →₀ ℝ := x.comapDomain Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
    have hsupp : x.support.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h) = y.support := rfl
    have hsplit_inner : ∀ a : n, (x.sum fun j xj ↦
        star (x (Sum.inr a)) * (Matrix.fromBlocks (0 : Matrix m m ℝ) 0 0 D) (Sum.inr a) j * xj) =
        y.sum fun b yb ↦ star (y a) * D a b * yb := fun a ↦
      calc (x.sum fun j xj ↦
            star (x (Sum.inr a)) * (Matrix.fromBlocks (0 : Matrix m m ℝ) 0 0 D) (Sum.inr a) j * xj)
          = ∑ j ∈ x.support, star (x (Sum.inr a)) *
              (Matrix.fromBlocks (0 : Matrix m m ℝ) 0 0 D) (Sum.inr a) j * x j := rfl
        _ = ∑ b ∈ x.support.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h),
              star (y a) * D a b * y b := by
            rw [← Finset.sum_preimage Sum.inr x.support (fun _ _ _ _ h ↦ Sum.inr.inj h)]
            · exact Finset.sum_congr rfl fun b _ ↦ rfl
            · rintro (b | b) _ hb
              · simp
              · exact absurd ⟨b, rfl⟩ hb
        _ = ∑ b ∈ y.support, star (y a) * D a b * y b := by rw [hsupp]
        _ = y.sum fun b yb ↦ star (y a) * D a b * yb := rfl
    have hsplit : (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * (Matrix.fromBlocks (0 : Matrix m m ℝ) 0 0 D) i j * xj) =
        y.sum fun a ya ↦ y.sum fun b yb ↦ star ya * D a b * yb :=
      calc (x.sum fun i xi ↦ x.sum fun j xj ↦
            star xi * (Matrix.fromBlocks (0 : Matrix m m ℝ) 0 0 D) i j * xj)
          = ∑ i ∈ x.support, x.sum fun j xj ↦
              star (x i) * (Matrix.fromBlocks (0 : Matrix m m ℝ) 0 0 D) i j * xj := rfl
        _ = ∑ a ∈ x.support.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h),
              y.sum fun b yb ↦ star (y a) * D a b * yb := by
            rw [← Finset.sum_preimage Sum.inr x.support (fun _ _ _ _ h ↦ Sum.inr.inj h)]
            · exact Finset.sum_congr rfl fun a _ ↦ hsplit_inner a
            · rintro (a | a) _ ha
              · exact Finset.sum_eq_zero fun b _ ↦ by cases b <;> simp
              · exact absurd ⟨a, rfl⟩ ha
        _ = ∑ a ∈ y.support, y.sum fun b yb ↦ star (y a) * D a b * yb := by rw [hsupp]
        _ = y.sum fun a ya ↦ y.sum fun b yb ↦ star ya * D a b * yb := rfl
    rw [hsplit]
    exact hD.2 y

/-- Compliance-block monotonicity in `δ` (`[Tyburec2023, Proposition 1]`): if
`complianceBlock cBar f (K(δ₁ aHat)) ⪰ 0` and `0 ≤ δ₁ ≤ δ₂`, then
`complianceBlock cBar f (K(δ₂ aHat)) ⪰ 0`. -/
theorem complianceBlock_smul_mono {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef) {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e)
    {cBar : ℝ} {f : n → ℝ} {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂)
    (hblk : (complianceBlock cBar f (polyStiffness K1 K2 K3 (fun e ↦ δ₁ * aHat e))).PosSemidef) :
    (complianceBlock cBar f (polyStiffness K1 K2 K3 (fun e ↦ δ₂ * aHat e))).PosSemidef := by
  have hdiff := posSemidef_polyStiffness_smul_sub hK1 hK2 hK3 ha hδ₁ hδ
  have hadd : complianceBlock cBar f (polyStiffness K1 K2 K3 (fun e ↦ δ₂ * aHat e)) =
      complianceBlock cBar f (polyStiffness K1 K2 K3 (fun e ↦ δ₁ * aHat e)) +
        Matrix.fromBlocks 0 0 0
          (polyStiffness K1 K2 K3 (fun e ↦ δ₂ * aHat e) -
            polyStiffness K1 K2 K3 (fun e ↦ δ₁ * aHat e)) := by
    ext i j
    cases i <;> cases j <;> simp [complianceBlock_def]
  rw [hadd]
  exact hblk.add (posSemidef_fromBlocks_zero_left hdiff)

/-- Free-vibration LMI scaling monotonicity in `δ > 0`: if `(K(δ₁ aHat) - λ M(δ₁ aHat)).PosSemidef`
with `0 < δ₁ ≤ δ₂` and `0 ≤ λ`, then `(K(δ₂ aHat) - λ M(δ₂ aHat)).PosSemidef`. -/
theorem posSemidef_fv_smul_mono {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK2 : ∀ e, (K2 e).PosSemidef) (hK3 : ∀ e, (K3 e).PosSemidef)
    {M0 : Matrix n n ℝ} (hM0 : M0.PosSemidef) {M1 : Elem → Matrix n n ℝ}
    {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e) {lam : ℝ} (hlam : 0 ≤ lam)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂)
    (hpsd : (polyStiffness K1 K2 K3 (fun e ↦ δ₁ * aHat e) -
      lam • affineMass M0 M1 (fun e ↦ δ₁ * aHat e)).PosSemidef) :
    (polyStiffness K1 K2 K3 (fun e ↦ δ₂ * aHat e) -
      lam • affineMass M0 M1 (fun e ↦ δ₂ * aHat e)).PosSemidef := by
  have hδ₂ : 0 < δ₂ := hδ₁.trans_le hδ
  have hrew : δ₂⁻¹ • (polyStiffness K1 K2 K3 (fun e ↦ δ₂ * aHat e) -
        lam • affineMass M0 M1 (fun e ↦ δ₂ * aHat e)) =
      δ₁⁻¹ • (polyStiffness K1 K2 K3 (fun e ↦ δ₁ * aHat e) -
        lam • affineMass M0 M1 (fun e ↦ δ₁ * aHat e)) +
      ((δ₂ - δ₁) • hatStiffTerm K2 2 aHat + (δ₂ ^ 2 - δ₁ ^ 2) • hatStiffTerm K3 3 aHat +
        (lam * (δ₁⁻¹ - δ₂⁻¹)) • M0) := by
    rw [polyStiffness_smul_eq_hatStiff, polyStiffness_smul_eq_hatStiff,
      affineMass_smul_eq_hatMass, affineMass_smul_eq_hatMass]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    field_simp [hδ₁.ne', hδ₂.ne']
    ring
  have hdiff : ((δ₂ - δ₁) • hatStiffTerm K2 2 aHat + (δ₂ ^ 2 - δ₁ ^ 2) • hatStiffTerm K3 3 aHat +
      (lam * (δ₁⁻¹ - δ₂⁻¹)) • M0).PosSemidef := by
    have h2 : 0 ≤ δ₂ - δ₁ := sub_nonneg.mpr hδ
    have h3 : 0 ≤ δ₂ ^ 2 - δ₁ ^ 2 := by nlinarith
    have hm : 0 ≤ lam * (δ₁⁻¹ - δ₂⁻¹) :=
      mul_nonneg hlam (sub_nonneg.mpr (inv_anti₀ hδ₁ hδ))
    exact (((posSemidef_hatStiffTerm hK2 2 ha).smul h2).add
      ((posSemidef_hatStiffTerm hK3 3 ha).smul h3)).add (hM0.smul hm)
  have hscaled : (δ₂⁻¹ • (polyStiffness K1 K2 K3 (fun e ↦ δ₂ * aHat e) -
      lam • affineMass M0 M1 (fun e ↦ δ₂ * aHat e))).PosSemidef := by
    rw [hrew]
    exact (hpsd.smul (inv_nonneg.mpr hδ₁.le)).add hdiff
  have hback : polyStiffness K1 K2 K3 (fun e ↦ δ₂ * aHat e) -
      lam • affineMass M0 M1 (fun e ↦ δ₂ * aHat e) =
      δ₂ • (δ₂⁻¹ • (polyStiffness K1 K2 K3 (fun e ↦ δ₂ * aHat e) -
        lam • affineMass M0 M1 (fun e ↦ δ₂ * aHat e))) := by
    rw [smul_smul, mul_inv_cancel₀ hδ₂.ne', one_smul]
  rw [hback]
  exact hscaled.smul hδ₂.le

end ScalingMonotonicityNoFintype

section StaticScalingFintype

variable {Elem n : Type*} [Fintype Elem] [Fintype n]

/-- Static compliance scaling sufficiency (`[Tyburec2023, Proposition 5]`): if `cBar > 0`,
`aHat ≥ 0`, and `f ∈ Im(K(aHat))`, then there exists `δ₀ > 0` such that
`complianceBlock cBar f (K(δ aHat)) ⪰ 0` for all `δ ≥ δ₀`. -/
theorem exists_pos_scaling_compliance_of_mem_range
    {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef) {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e)
    {cBar : ℝ} (hc : 0 < cBar) {f : n → ℝ}
    (hf : f ∈ LinearMap.range (polyStiffness K1 K2 K3 aHat).mulVecLin) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≥ δ₀,
      (complianceBlock cBar f (polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e))).PosSemidef := by
  have hK := posSemidef_polyStiffness hK1 hK2 hK3 ha
  obtain ⟨γ, _, hblkγ⟩ := exists_pos_compliance_of_mem_range hK hf
  obtain ⟨u, hu, hfu⟩ := (exists_disp_compliance_iff_complianceBlock_posSemidef hK).mpr hblkγ
  let δ₀ : ℝ := max 1 (γ / cBar)
  have hδ₀_pos : 0 < δ₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨δ₀, hδ₀_pos, fun δ hδ ↦ ?_⟩
  have hδ_ge1 : 1 ≤ δ := (le_max_left _ _).trans hδ
  have hδ_pos : 0 < δ := zero_lt_one.trans_le hδ_ge1
  have hδc : γ ≤ δ * cBar := (div_le_iff₀ hc).mp ((le_max_right 1 (γ / cBar)).trans hδ)
  have h1 : (complianceBlock cBar f (δ • polyStiffness K1 K2 K3 aHat)).PosSemidef := by
    refine (exists_disp_compliance_iff_complianceBlock_posSemidef (hK.smul hδ_pos.le)).mp ?_
    refine ⟨δ⁻¹ • u, ?_, ?_⟩
    · rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hδ_pos.ne',
        one_smul, hu]
    · rw [dotProduct_smul, smul_eq_mul]
      exact (inv_mul_le_iff₀ hδ_pos).mpr (hfu.trans hδc)
  have hKδ : (polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e) -
      δ • polyStiffness K1 K2 K3 aHat).PosSemidef := by
    have hrew : polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e) - δ • polyStiffness K1 K2 K3 aHat =
        (δ ^ 2 - δ) • hatStiffTerm K2 2 aHat + (δ ^ 3 - δ) • hatStiffTerm K3 3 aHat := by
      rw [polyStiffness_smul_eq_hatStiff, polyStiffness_eq_hatStiff_add, smul_add, smul_add]
      ext i j; simp; ring
    rw [hrew]
    have h2 : 0 ≤ δ ^ 2 - δ := by nlinarith
    have h3 : 0 ≤ δ ^ 3 - δ := by nlinarith
    exact ((posSemidef_hatStiffTerm hK2 2 ha).smul h2).add
      ((posSemidef_hatStiffTerm hK3 3 ha).smul h3)
  have hadd : complianceBlock cBar f (polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e)) =
      complianceBlock cBar f (δ • polyStiffness K1 K2 K3 aHat) +
        Matrix.fromBlocks 0 0 0
          (polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e) - δ • polyStiffness K1 K2 K3 aHat) := by
    ext i j
    cases i <;> cases j <;> simp [complianceBlock_def]
  rw [hadd]
  exact h1.add (posSemidef_fromBlocks_zero_left hKδ)

end StaticScalingFintype

/-! ### Bilevel Formulation and Lower-Level Quasiconvexity -/

namespace FrameProblem

section BilevelLower

variable {Elem Ls Lfv : Type*} {DofS : Ls → Type*} {DofV : Lfv → Type*}
  [Fintype Elem] (P : FrameProblem Elem Ls Lfv DofS DofV)

/-- Feasibility predicate for the lower-level scaling variable `δ` at fixed ratios `aHat`. -/
@[expose] def IsLowerFeasible (aHat : Elem → ℝ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧
    (∀ j : Ls, (P.staticBlock j (fun e ↦ δ * aHat e)).PosSemidef) ∧
    (∀ j : Lfv, (P.vibK j (fun e ↦ δ * aHat e) -
      P.lambdaBar j • P.vibM j (fun e ↦ δ * aHat e)).PosSemidef)

/-- Definitional formula for `FrameProblem.IsLowerFeasible`. -/
theorem isLowerFeasible_def (aHat : Elem → ℝ) (δ : ℝ) :
    P.IsLowerFeasible aHat δ =
      (0 ≤ δ ∧
        (∀ j : Ls, (P.staticBlock j (fun e ↦ δ * aHat e)).PosSemidef) ∧
        (∀ j : Lfv, (P.vibK j (fun e ↦ δ * aHat e) -
          P.lambdaBar j • P.vibM j (fun e ↦ δ * aHat e)).PosSemidef)) := rfl

/-- Upward closure of the lower-level feasible set on `(0, ∞)` when `aHat ≥ 0`. -/
theorem IsLowerFeasible.mono
    {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) (h1 : P.IsLowerFeasible aHat δ₁) :
    P.IsLowerFeasible aHat δ₂ := by
  refine ⟨(hδ₁.trans_le hδ).le, fun j ↦ ?_, fun j ↦ ?_⟩
  · exact complianceBlock_smul_mono (P.staticK1PSD j) (P.staticK2PSD j) (P.staticK3PSD j)
      ha hδ₁.le hδ (h1.2.1 j)
  · exact posSemidef_fv_smul_mono (P.vibK2PSD j) (P.vibK3PSD j) (P.mass0PSD j)
      ha (P.lambdaBarPos j).le hδ₁ hδ (h1.2.2 j)

/-- The positive lower-level feasible interval `{δ | 0 < δ ∧ P.IsLowerFeasible aHat δ}` is
convex in `ℝ` whenever `aHat ≥ 0` (the restriction `0 < δ` avoids the isolated `δ = 0` feasibility
point that occurs when `M₀ = 0` and `force = 0`, see `README.md#formalization-notes`). -/
theorem convex_pos_lowerFeasible
    {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e) :
    Convex ℝ {δ : ℝ | 0 < δ ∧ P.IsLowerFeasible aHat δ} := by
  intro x hx y hy a b ha0 hb0 hab
  have hxy : min x y ≤ a * x + b * y := by
    have h1 : a * min x y ≤ a * x := mul_le_mul_of_nonneg_left (min_le_left x y) ha0
    have h2 : b * min x y ≤ b * y := mul_le_mul_of_nonneg_left (min_le_right x y) hb0
    have hmin : min x y = a * min x y + b * min x y := by rw [← add_mul, hab, one_mul]
    linarith
  rcases le_total x y with hle | hle
  · rw [min_eq_left hle] at hxy
    exact ⟨hx.1.trans_le hxy, hx.2.mono P ha hx.1 hxy⟩
  · rw [min_eq_right hle] at hxy
    exact ⟨hy.1.trans_le hxy, hy.2.mono P ha hy.1 hxy⟩

/-- Repaired `\label{eq:bilevel-lower}` quasiconvexity on the positive domain `0 < δ`. -/
theorem quasiconvexOn_lowerObjective
    {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e) :
    QuasiconvexOn ℝ {δ : ℝ | 0 < δ ∧ P.IsLowerFeasible aHat δ} id :=
  (monotone_id.monotoneOn _).quasiconvexOn (P.convex_pos_lowerFeasible ha)

/-- A nonzero static load `P.force j ≠ 0` excludes `δ = 0` from `{δ | P.IsLowerFeasible aHat δ}`. -/
theorem not_isLowerFeasible_zero_of_force_ne_zero {j : Ls} [Finite (DofS j)]
    (aHat : Elem → ℝ) (hf : P.force j ≠ 0) :
    ¬ P.IsLowerFeasible aHat 0 := by
  let _ := Fintype.ofFinite (DofS j)
  intro h0
  have hK0 : P.staticK j (fun _ ↦ 0) = 0 := by
    simp [staticK_def, polyStiffness_def]
  have hblk : (complianceBlock (P.cBar j) (P.force j) (P.staticK j (fun _ ↦ 0))).PosSemidef := by
    simpa only [staticBlock_def, zero_mul] using h0.2.1 j
  have hrange := mem_range_of_complianceBlock_posSemidef
    (P.posSemidef_staticK j (fun _ ↦ le_rfl)).isHermitian hblk
  rw [hK0, Matrix.mulVecLin_zero, LinearMap.range_zero, Submodule.mem_bot] at hrange
  exact hf hrange

/-- Full-domain convexity of `\label{eq:bilevel-lower}` (`0 ≤ δ`) whenever `δ = 0` is infeasible
(e.g., whenever some static load `P.force j ≠ 0` by `not_isLowerFeasible_zero_of_force_ne_zero`). -/
theorem convex_lowerFeasible_of_not_zero
    {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e) (h0 : ¬ P.IsLowerFeasible aHat 0) :
    Convex ℝ {δ : ℝ | P.IsLowerFeasible aHat δ} := by
  have heq : {δ : ℝ | P.IsLowerFeasible aHat δ} =
      {δ : ℝ | 0 < δ ∧ P.IsLowerFeasible aHat δ} := by
    ext δ
    refine ⟨fun h ↦ ⟨lt_of_le_of_ne h.1 ?_, h⟩, fun h ↦ h.2⟩
    intro hzero
    exact h0 (hzero ▸ h)
  rw [heq]
  exact P.convex_pos_lowerFeasible ha

/-- Full-domain quasiconvexity of `\label{eq:bilevel-lower}` (`0 ≤ δ`) whenever `δ = 0` is
infeasible. -/
theorem quasiconvexOn_lowerObjective_of_not_zero
    {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e) (h0 : ¬ P.IsLowerFeasible aHat 0) :
    QuasiconvexOn ℝ {δ : ℝ | P.IsLowerFeasible aHat δ} id :=
  (monotone_id.monotoneOn _).quasiconvexOn (P.convex_lowerFeasible_of_not_zero ha h0)

/-- Bilevel-to-single-level feasibility equivalence (`\label{eq:bilevel}` ↔ `\label{eq:opt}`):
for `aHat ≥ 0`, `0 ≤ δ` and `δ • aHat` feasible for `\label{eq:opt}` iff `δ` is lower-level
feasible for `aHat`. -/
theorem bilevel_feasible_iff {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e) {δ : ℝ} :
    (0 ≤ δ ∧ P.IsSdpFeasible (fun e ↦ δ * aHat e)) ↔ P.IsLowerFeasible aHat δ := by
  rw [isSdpFeasible_def, isLowerFeasible_def]
  exact ⟨fun ⟨hδ, _, hfv, hst⟩ ↦ ⟨hδ, hst, hfv⟩,
    fun ⟨hδ, hst, hfv⟩ ↦ ⟨hδ, fun e ↦ mul_nonneg hδ (ha e), hfv, hst⟩⟩

/-- When `aHat ≠ 0` and `aHat ≥ 0`, `δ • aHat` is feasible for `\label{eq:opt}` iff `δ` is
lower-level feasible for `aHat`. -/
theorem bilevel_feasible_iff_of_ne_zero {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e)
    (hne : ∃ e, aHat e ≠ 0) {δ : ℝ} :
    P.IsSdpFeasible (fun e ↦ δ * aHat e) ↔ P.IsLowerFeasible aHat δ := by
  rw [← P.bilevel_feasible_iff ha]
  refine ⟨fun hsdp ↦ ⟨?_, hsdp⟩, fun h ↦ h.2⟩
  obtain ⟨e₀, he₀⟩ := hne
  have hpos : 0 < aHat e₀ := lt_of_le_of_ne (ha e₀) he₀.symm
  exact nonneg_of_mul_nonneg_left (hsdp.1 e₀) hpos

end BilevelLower

end FrameProblem

end Papers.arxiv_2405_08894

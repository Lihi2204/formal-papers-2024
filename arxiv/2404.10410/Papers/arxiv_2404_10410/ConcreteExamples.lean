module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, "On the Stability of
   Generalized Hyperbolic Operators", arXiv:2404.10410, https://arxiv.org/abs/2404.10410.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10410.UniquenessAndRemarks

/-!
# Concrete Finite- and Infinite-Dimensional Operator Instantiations

This module constructs two concrete intended-domain operator families on real Banach spaces and
verifies their spectral, stability, and uniqueness properties from
Nilson C. Bernardes Jr., *"On the Stability of Generalized Hyperbolic Operators"*
(`arXiv:2404.10410`):

1. **Hyperbolic diagonal operator (`hyperbolicDiag2D`)**:
   `(x, y) ↦ ((1 / 2) • x, (2 : ℝ) • y)` on `ℝ × ℝ`, whose complex spectrum avoids `𝕊¹`,
   illustrating `IsHyperbolic`, `IsGeneralizedHyperbolic`, `IsTimeDependentStable`,
   `IsAbsolutelyStructurallyStable`, and uniqueness of conjugacies.
2. **Non-hyperbolic generalized hyperbolic bilateral weighted shift (`weightedBilateralShift`)**:
   `(T x)_n = w_n x_{n - 1}` with `w_n = 1 / 2` for `n ≥ 1` and `w_n = 2` for `n ≤ 0` on
   `(ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)`, demonstrating joint satisfiability of
   `IsGeneralizedHyperbolic T ∧ ¬ IsHyperbolic T` on an infinite-dimensional Banach space
   (where `1` is an eigenvalue, so conjugacies are non-unique while time-dependent stability still
   holds).

## Main declarations

* `Papers.arxiv_2404_10410.hyperbolicDiag2D`
* `Papers.arxiv_2404_10410.isHyperbolic_hyperbolicDiag2D`
* `Papers.arxiv_2404_10410.weightedBilateralShift`
* `Papers.arxiv_2404_10410.isGeneralizedHyperbolic_and_not_isHyperbolic_weightedBilateralShift`

## Source correspondence

* `Manuscript.tex`:
  - Section 1 (lines 185–188, citing Bernardes–Messaoudi) and Section 3 (lines 304–336, 832–855):
    non-vacuity instantiations of hyperbolic and non-hyperbolic generalized hyperbolic operators.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_2404_10410

/-! ### Finite-dimensional hyperbolic diagonal operator -/

/-- Diagonal hyperbolic operator `(x, y) ↦ ((1 / 2) • x, (2 : ℝ) • y)` on `ℝ × ℝ`. -/
def hyperbolicDiag2D : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toLinearEquiv :=
    { toFun := fun p ↦ ((1 / 2 : ℝ) * p.1, (2 : ℝ) * p.2)
      invFun := fun p ↦ ((2 : ℝ) * p.1, (1 / 2 : ℝ) * p.2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      map_smul' := fun r p ↦ by ext <;> simp <;> ring }
  continuous_toFun :=
    (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  continuous_invFun :=
    (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)

private lemma hyperbolicDiag2D_apply (p : ℝ × ℝ) :
    hyperbolicDiag2D p = ((1 / 2 : ℝ) * p.1, (2 : ℝ) * p.2) := by
  simp only [hyperbolicDiag2D, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]

private lemma complexify_hyperbolicDiag2D_apply (w : TauCeti.Complexification (ℝ × ℝ)) :
    (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify w =
      { re := ((1 / 2 : ℝ) * w.re.1, (2 : ℝ) * w.re.2)
        im := ((1 / 2 : ℝ) * w.im.1, (2 : ℝ) * w.im.2) } := by
  apply TauCeti.Complexification.ext
  · simp [ContinuousLinearMap.complexify_apply_re, hyperbolicDiag2D_apply]
  · simp [ContinuousLinearMap.complexify_apply_im, hyperbolicDiag2D_apply]

/-- `hyperbolicDiag2D` is hyperbolic (`complexSpectrum` is disjoint from `𝕊¹`), hence
generalized hyperbolic, time-dependent stable, and absolutely structurally stable. -/
theorem isHyperbolic_hyperbolicDiag2D : IsHyperbolic hyperbolicDiag2D := by
  rw [isHyperbolic_iff, complexSpectrum_real, Set.disjoint_left]
  intro μ hμ hμS
  have hμ_norm : ‖μ‖ = 1 := by simpa [Metric.mem_sphere] using hμS
  have hnot_unit : ¬ IsUnit (algebraMap ℂ _ μ -
      (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify) := hμ
  apply hnot_unit
  have hhalf : μ - (1 / 2 : ℂ) ≠ 0 := by
    intro h0
    have heq : μ = (1 / 2 : ℂ) := sub_eq_zero.mp h0
    rw [heq] at hμ_norm
    norm_num at hμ_norm
  have htwo : μ - (2 : ℂ) ≠ 0 := by
    intro h0
    have heq : μ = (2 : ℂ) := sub_eq_zero.mp h0
    rw [heq] at hμ_norm
    norm_num at hμ_norm
  let invCLM : TauCeti.Complexification (ℝ × ℝ) →L[ℂ] TauCeti.Complexification (ℝ × ℝ) :=
    { toLinearMap :=
        { toFun := fun w ↦
            { re := (((μ - (1 / 2 : ℂ))⁻¹ * ⟨w.re.1, w.im.1⟩).re,
                     ((μ - (2 : ℂ))⁻¹ * ⟨w.re.2, w.im.2⟩).re)
              im := (((μ - (1 / 2 : ℂ))⁻¹ * ⟨w.re.1, w.im.1⟩).im,
                     ((μ - (2 : ℂ))⁻¹ * ⟨w.re.2, w.im.2⟩).im) }
          map_add' := fun w₁ w₂ ↦ by
            ext <;> simp [mul_add] <;> ring
          map_smul' := fun c w ↦ by
            ext <;> simp [TauCeti.Complexification.smul_re, TauCeti.Complexification.smul_im] <;>
              ring }
      cont := by
        have hre : Continuous (TauCeti.Complexification.re :
            TauCeti.Complexification (ℝ × ℝ) → ℝ × ℝ) := by
          simpa only [← funext (TauCeti.Complexification.reCLM_apply (X := ℝ × ℝ))] using
            (TauCeti.Complexification.reCLM (ℝ × ℝ)).continuous
        have him : Continuous (TauCeti.Complexification.im :
            TauCeti.Complexification (ℝ × ℝ) → ℝ × ℝ) := by
          simpa only [← funext (TauCeti.Complexification.imCLM_apply (X := ℝ × ℝ))] using
            (TauCeti.Complexification.imCLM (ℝ × ℝ)).continuous
        have hc1 : Continuous fun _ : TauCeti.Complexification (ℝ × ℝ) ↦ (μ - (1 / 2 : ℂ))⁻¹ :=
          continuous_const
        have hc2 : Continuous fun _ : TauCeti.Complexification (ℝ × ℝ) ↦ (μ - (2 : ℂ))⁻¹ :=
          continuous_const
        have hcI : Continuous fun _ : TauCeti.Complexification (ℝ × ℝ) ↦ Complex.I :=
          continuous_const
        refine ((TauCeti.Complexification.equivProd (ℝ × ℝ)).symm.continuous.comp
          (Continuous.prodMk
            (((Complex.continuous_re.comp (hc1.mul
              ((Complex.continuous_ofReal.comp (continuous_fst.comp hre)).add
                ((Complex.continuous_ofReal.comp (continuous_fst.comp him)).mul
                  hcI)))).prodMk
              (Complex.continuous_re.comp (hc2.mul
                ((Complex.continuous_ofReal.comp (continuous_snd.comp hre)).add
                  ((Complex.continuous_ofReal.comp (continuous_snd.comp him)).mul
                    hcI))))))
            (((Complex.continuous_im.comp (hc1.mul
              ((Complex.continuous_ofReal.comp (continuous_fst.comp hre)).add
                ((Complex.continuous_ofReal.comp (continuous_fst.comp him)).mul
                  hcI)))).prodMk
              (Complex.continuous_im.comp (hc2.mul
                ((Complex.continuous_ofReal.comp (continuous_snd.comp hre)).add
                  ((Complex.continuous_ofReal.comp (continuous_snd.comp him)).mul
                    hcI)))))))).congr fun w ↦ ?_
        dsimp only [Function.comp_apply]
        rw [TauCeti.Complexification.equivProd_symm_apply]
        ext <;> simp }
  have hinv_apply : ∀ w : TauCeti.Complexification (ℝ × ℝ),
      invCLM w =
        { re := (((μ - (1 / 2 : ℂ))⁻¹ * ⟨w.re.1, w.im.1⟩).re,
                 ((μ - (2 : ℂ))⁻¹ * ⟨w.re.2, w.im.2⟩).re)
          im := (((μ - (1 / 2 : ℂ))⁻¹ * ⟨w.re.1, w.im.1⟩).im,
                 ((μ - (2 : ℂ))⁻¹ * ⟨w.re.2, w.im.2⟩).im) } := fun _ ↦ rfl
  refine ⟨⟨algebraMap ℂ _ μ - (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify, invCLM,
    ?_, ?_⟩, rfl⟩
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    have hc1 : (⟨((algebraMap ℂ _ μ -
        (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify) (invCLM w)).re.1,
        ((algebraMap ℂ _ μ -
        (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify) (invCLM w)).im.1⟩ : ℂ) =
        ⟨w.re.1, w.im.1⟩ := by
      have h1 : (⟨((algebraMap ℂ _ μ -
          (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify) (invCLM w)).re.1,
          ((algebraMap ℂ _ μ -
          (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify) (invCLM w)).im.1⟩ : ℂ) =
          (μ - (1 / 2 : ℂ)) * ((μ - (1 / 2 : ℂ))⁻¹ * ⟨w.re.1, w.im.1⟩) := by
        apply Complex.ext
        · simp [ContinuousLinearMap.algebraMap_apply, TauCeti.Complexification.sub_re,
            TauCeti.Complexification.smul_re, complexify_hyperbolicDiag2D_apply, hinv_apply]
          ring
        · simp [ContinuousLinearMap.algebraMap_apply, TauCeti.Complexification.sub_im,
            TauCeti.Complexification.smul_im, complexify_hyperbolicDiag2D_apply, hinv_apply]
          ring
      rw [h1, ← mul_assoc, mul_inv_cancel₀ hhalf, one_mul]
    have hc2 : (⟨((algebraMap ℂ _ μ -
        (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify) (invCLM w)).re.2,
        ((algebraMap ℂ _ μ -
        (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify) (invCLM w)).im.2⟩ : ℂ) =
        ⟨w.re.2, w.im.2⟩ := by
      have h2 : (⟨((algebraMap ℂ _ μ -
          (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify) (invCLM w)).re.2,
          ((algebraMap ℂ _ μ -
          (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify) (invCLM w)).im.2⟩ : ℂ) =
          (μ - (2 : ℂ)) * ((μ - (2 : ℂ))⁻¹ * ⟨w.re.2, w.im.2⟩) := by
        apply Complex.ext
        · simp [ContinuousLinearMap.algebraMap_apply, TauCeti.Complexification.sub_re,
            TauCeti.Complexification.smul_re, complexify_hyperbolicDiag2D_apply, hinv_apply]
          ring
        · simp [ContinuousLinearMap.algebraMap_apply, TauCeti.Complexification.sub_im,
            TauCeti.Complexification.smul_im, complexify_hyperbolicDiag2D_apply, hinv_apply]
          ring
      rw [h2, ← mul_assoc, mul_inv_cancel₀ htwo, one_mul]
    refine TauCeti.Complexification.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact congrArg Complex.re hc1
    · exact congrArg Complex.re hc2
    · exact congrArg Complex.im hc1
    · exact congrArg Complex.im hc2
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    have hc1 : (⟨(invCLM ((algebraMap ℂ _ μ -
        (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify) w)).re.1,
        (invCLM ((algebraMap ℂ _ μ -
        (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify) w)).im.1⟩ : ℂ) =
        ⟨w.re.1, w.im.1⟩ := by
      have h1 : (⟨(invCLM ((algebraMap ℂ _ μ -
          (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify) w)).re.1,
          (invCLM ((algebraMap ℂ _ μ -
          (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify) w)).im.1⟩ : ℂ) =
          (μ - (1 / 2 : ℂ))⁻¹ * ((μ - (1 / 2 : ℂ)) * ⟨w.re.1, w.im.1⟩) := by
        apply Complex.ext
        · simp [ContinuousLinearMap.algebraMap_apply, TauCeti.Complexification.sub_re,
            TauCeti.Complexification.smul_re, complexify_hyperbolicDiag2D_apply, hinv_apply]
          ring
        · simp [ContinuousLinearMap.algebraMap_apply, TauCeti.Complexification.sub_im,
            TauCeti.Complexification.smul_im, complexify_hyperbolicDiag2D_apply, hinv_apply]
          ring
      rw [h1, ← mul_assoc, inv_mul_cancel₀ hhalf, one_mul]
    have hc2 : (⟨(invCLM ((algebraMap ℂ _ μ -
        (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify) w)).re.2,
        (invCLM ((algebraMap ℂ _ μ -
        (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify) w)).im.2⟩ : ℂ) =
        ⟨w.re.2, w.im.2⟩ := by
      have h2 : (⟨(invCLM ((algebraMap ℂ _ μ -
          (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify) w)).re.2,
          (invCLM ((algebraMap ℂ _ μ -
          (hyperbolicDiag2D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify) w)).im.2⟩ : ℂ) =
          (μ - (2 : ℂ))⁻¹ * ((μ - (2 : ℂ)) * ⟨w.re.2, w.im.2⟩) := by
        apply Complex.ext
        · simp [ContinuousLinearMap.algebraMap_apply, TauCeti.Complexification.sub_re,
            TauCeti.Complexification.smul_re, complexify_hyperbolicDiag2D_apply, hinv_apply]
          ring
        · simp [ContinuousLinearMap.algebraMap_apply, TauCeti.Complexification.sub_im,
            TauCeti.Complexification.smul_im, complexify_hyperbolicDiag2D_apply, hinv_apply]
          ring
      rw [h2, ← mul_assoc, inv_mul_cancel₀ htwo, one_mul]
    refine TauCeti.Complexification.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact congrArg Complex.re hc1
    · exact congrArg Complex.re hc2
    · exact congrArg Complex.im hc1
    · exact congrArg Complex.im hc2

/-! ### Infinite-dimensional non-hyperbolic generalized hyperbolic weighted shift -/

private noncomputable def bcfRightShift : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ) :=
  let f : (ℕ →ᵇ ℝ) →ₗ[ℝ] (ℕ →ᵇ ℝ) :=
    { toFun := fun u ↦ BoundedContinuousFunction.mkOfBound
        ⟨fun k : ℕ ↦ match k with | 0 => 0 | k + 1 => u k, continuous_of_discreteTopology⟩
        (2 * ‖u‖) (fun k₁ k₂ ↦ by
          have hb : ∀ k : ℕ, ‖(match k with | 0 => (0 : ℝ) | k + 1 => u k)‖ ≤ ‖u‖ := fun k ↦ by
            cases k with | zero => simp | succ m => exact u.norm_coe_le_norm m
          exact (dist_le_norm_add_norm _ _).trans
            ((add_le_add (hb k₁) (hb k₂)).trans_eq (two_mul _).symm))
      map_add' := fun u₁ u₂ ↦ by ext k; cases k <;> simp
      map_smul' := fun c u ↦ by ext k; cases k <;> simp }
  f.mkContinuous 1 fun u ↦
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun k ↦ by
      cases k with
      | zero => simp [f]
      | succ m => simpa [f] using u.norm_coe_le_norm m

private lemma norm_bcfRightShift_le : ‖bcfRightShift‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg u)).mpr fun k ↦ ?_
  cases k with
  | zero => simp [bcfRightShift]
  | succ m => simpa [bcfRightShift] using u.norm_coe_le_norm m

private lemma bcfRightShift_apply (u : ℕ →ᵇ ℝ) (k : ℕ) :
    bcfRightShift u k = match k with | 0 => 0 | k + 1 => u k :=
  rfl

private noncomputable def bcfLeftShift : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ) :=
  let f : (ℕ →ᵇ ℝ) →ₗ[ℝ] (ℕ →ᵇ ℝ) :=
    { toFun := fun v ↦ BoundedContinuousFunction.mkOfBound
        ⟨fun k : ℕ ↦ v (k + 1), continuous_of_discreteTopology⟩
        (2 * ‖v‖) (fun k₁ k₂ ↦
          (dist_le_norm_add_norm _ _).trans
            ((add_le_add (v.norm_coe_le_norm _) (v.norm_coe_le_norm _)).trans_eq (two_mul _).symm))
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl }
  f.mkContinuous 1 fun v ↦
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun k ↦ by
      simpa [f] using v.norm_coe_le_norm (k + 1)

private lemma bcfLeftShift_apply (v : ℕ →ᵇ ℝ) (k : ℕ) : bcfLeftShift v k = v (k + 1) := rfl

private noncomputable def bcfZeroCoupling : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ) :=
  let f : (ℕ →ᵇ ℝ) →ₗ[ℝ] (ℕ →ᵇ ℝ) :=
    { toFun := fun v ↦ BoundedContinuousFunction.mkOfBound
        ⟨fun k : ℕ ↦ match k with | 0 => v 0 | _ + 1 => 0, continuous_of_discreteTopology⟩
        (2 * ‖v‖) (fun k₁ k₂ ↦ by
          have hb : ∀ k : ℕ, ‖(match k with | 0 => v 0 | _ + 1 => (0 : ℝ))‖ ≤ ‖v‖ := fun k ↦ by
            cases k with | zero => exact v.norm_coe_le_norm 0 | succ _ => simp
          exact (dist_le_norm_add_norm _ _).trans
            ((add_le_add (hb k₁) (hb k₂)).trans_eq (two_mul _).symm))
      map_add' := fun v₁ v₂ ↦ by ext k; cases k <;> simp
      map_smul' := fun c v ↦ by ext k; cases k <;> simp }
  f.mkContinuous 1 fun v ↦
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun k ↦ by
      cases k with
      | zero => simpa [f] using v.norm_coe_le_norm 0
      | succ _ => simp [f]

private lemma bcfZeroCoupling_apply (v : ℕ →ᵇ ℝ) (k : ℕ) :
    bcfZeroCoupling v k = match k with | 0 => v 0 | _ + 1 => 0 :=
  rfl

/-- Bilateral weighted shift `(T x)_n = w_n x_{n - 1}` (`w_n = 1/2` for `n ≥ 1`,
`w_n = 2` for `n ≤ 0`) on the infinite-dimensional Banach space `(ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)`. -/
noncomputable def weightedBilateralShift :
    ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) ≃L[ℝ] ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) :=
  { toLinearEquiv :=
      { toFun := fun p ↦
          ((1 / 2 : ℝ) • (bcfRightShift p.1 + bcfZeroCoupling p.2),
           (2 : ℝ) • bcfLeftShift p.2)
        invFun := fun q ↦
          ((2 : ℝ) • bcfLeftShift q.1,
           (1 / 2 : ℝ) • bcfRightShift q.2 + (2 : ℝ) • bcfZeroCoupling q.1)
        left_inv := fun p ↦ by
          ext k
          · simp [bcfLeftShift_apply, bcfRightShift_apply, bcfZeroCoupling_apply]
          · cases k <;> simp [bcfLeftShift_apply, bcfRightShift_apply, bcfZeroCoupling_apply]
        right_inv := fun q ↦ by
          ext k
          · cases k <;> simp [bcfLeftShift_apply, bcfRightShift_apply, bcfZeroCoupling_apply]
          · simp [bcfLeftShift_apply, bcfRightShift_apply, bcfZeroCoupling_apply]
        map_add' := fun p₁ p₂ ↦ by
          ext k
          · simp; ring
          · simp
        map_smul' := fun c p ↦ by ext k <;> simp <;> ring }
    continuous_toFun :=
      (((bcfRightShift.continuous.comp continuous_fst).add
        (bcfZeroCoupling.continuous.comp continuous_snd)).const_smul (1 / 2 : ℝ)).prodMk
        ((bcfLeftShift.continuous.comp continuous_snd).const_smul (2 : ℝ))
    continuous_invFun :=
      ((bcfLeftShift.continuous.comp continuous_fst).const_smul (2 : ℝ)).prodMk
        (((bcfRightShift.continuous.comp continuous_snd).const_smul (1 / 2 : ℝ)).add
          ((bcfZeroCoupling.continuous.comp continuous_fst).const_smul (2 : ℝ))) }

private lemma weightedBilateralShift_apply (p : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) :
    weightedBilateralShift p =
      ((1 / 2 : ℝ) • (bcfRightShift p.1 + bcfZeroCoupling p.2),
       (2 : ℝ) • bcfLeftShift p.2) := by
  simp only [weightedBilateralShift, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]

private lemma weightedBilateralShift_symm_apply (q : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) :
    weightedBilateralShift.symm q =
      ((2 : ℝ) • bcfLeftShift q.1,
       (1 / 2 : ℝ) • bcfRightShift q.2 + (2 : ℝ) • bcfZeroCoupling q.1) := by
  apply weightedBilateralShift.injective
  rw [weightedBilateralShift.apply_symm_apply, weightedBilateralShift_apply]
  ext k
  · cases k <;> simp [bcfLeftShift_apply, bcfRightShift_apply, bcfZeroCoupling_apply]
  · simp [bcfLeftShift_apply, bcfRightShift_apply, bcfZeroCoupling_apply]

/-- `weightedBilateralShift` is generalized hyperbolic (`‖T|_M‖ ≤ 1/2` and `‖T⁻¹|_N‖ ≤ 1/2` on
`M = (ℕ →ᵇ ℝ) × {0}` and `N = {0} × (ℕ →ᵇ ℝ)`) yet NOT hyperbolic (`1` is an eigenvalue),
demonstrating joint satisfiability of `IsGeneralizedHyperbolic T ∧ ¬ IsHyperbolic T` on an
infinite-dimensional Banach space. -/
theorem isGeneralizedHyperbolic_and_not_isHyperbolic_weightedBilateralShift :
    IsGeneralizedHyperbolic weightedBilateralShift ∧
      ¬ IsHyperbolic weightedBilateralShift := by
  let M : Submodule ℝ ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) := Submodule.fst ℝ (ℕ →ᵇ ℝ) (ℕ →ᵇ ℝ)
  let N : Submodule ℝ ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) := Submodule.snd ℝ (ℕ →ᵇ ℝ) (ℕ →ᵇ ℝ)
  let P : ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) →L[ℝ] ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) :=
    { toLinearMap :=
        { toFun := fun p ↦ (p.1, 0), map_add' := fun _ _ ↦ by ext <;> simp,
          map_smul' := fun _ _ ↦ by ext <;> simp }
      cont := continuous_fst.prodMk continuous_const }
  have hP_idem : IsIdempotentElem P := ContinuousLinearMap.ext fun p ↦ by ext <;> simp [P]
  have hM_eq : M = LinearMap.range P.toLinearMap := by
    ext p
    change p.2 = 0 ↔ ∃ q : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ), (q.1, (0 : ℕ →ᵇ ℝ)) = p
    exact ⟨fun hp2 ↦ ⟨(p.1, 0), Prod.ext rfl hp2.symm⟩, fun ⟨_, hq⟩ ↦ (congrArg Prod.snd hq).symm⟩
  have hN_eq : N = LinearMap.ker P.toLinearMap := by
    ext p
    change p.1 = 0 ↔ (p.1, (0 : ℕ →ᵇ ℝ)) = 0
    simp
  have hcompl : Submodule.IsTopCompl M N := by
    rw [hM_eq, hN_eq]
    exact ContinuousLinearMap.IsIdempotentElem.isTopCompl hP_idem
  have hM : ∀ p ∈ M, weightedBilateralShift p ∈ M := by
    intro p hp
    have hp2 : p.2 = 0 := hp
    change (weightedBilateralShift p).2 = 0
    rw [weightedBilateralShift_apply, hp2]
    simp
  have hN : ∀ p ∈ N, weightedBilateralShift.symm p ∈ N := by
    intro p hp
    have hp1 : p.1 = 0 := hp
    change (weightedBilateralShift.symm p).1 = 0
    rw [weightedBilateralShift_symm_apply, hp1]
    simp
  have hM_closed : IsClosed (M : Set ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))) := by
    have heq : (M : Set ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))) = Prod.snd ⁻¹' {(0 : ℕ →ᵇ ℝ)} := by
      ext p; rfl
    rw [heq]
    exact isClosed_singleton.preimage continuous_snd
  have hN_closed : IsClosed (N : Set ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))) := by
    have heq : (N : Set ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))) = Prod.fst ⁻¹' {(0 : ℕ →ᵇ ℝ)} := by
      ext p; rfl
    rw [heq]
    exact isClosed_singleton.preimage continuous_fst
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have : CompleteSpace N := hN_closed.completeSpace_coe
  have hM_norm :
      ‖restrictInvariant (weightedBilateralShift : _ →L[ℝ] _) M hM‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    have hy2 : y.1.2 = 0 := y.2
    have hval : ((restrictInvariant (weightedBilateralShift : _ →L[ℝ] _) M hM y : M) :
        (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) = ((1 / 2 : ℝ) • bcfRightShift y.1.1, 0) := by
      ext k
      · change (weightedBilateralShift (y : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))).1 k =
          ((1 / 2 : ℝ) • bcfRightShift y.1.1) k
        rw [weightedBilateralShift_apply, hy2, map_zero, add_zero]
      · change (weightedBilateralShift (y : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))).2 k = 0
        rw [weightedBilateralShift_apply, hy2]
        simp
    change ‖((restrictInvariant (weightedBilateralShift : _ →L[ℝ] _) M hM y : M) :
        (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))‖ ≤ 1 / 2 * ‖(y : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))‖
    rw [hval, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    have hr : ‖bcfRightShift y.1.1‖ ≤ ‖y.1.1‖ :=
      (bcfRightShift.le_opNorm y.1.1).trans
        (mul_le_of_le_one_left (norm_nonneg _) norm_bcfRightShift_le)
    have hy1 : ‖y.1.1‖ ≤ ‖(y : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))‖ := norm_fst_le y.1
    linarith
  have hN_norm :
      ‖restrictInvariant (weightedBilateralShift.symm : _ →L[ℝ] _) N hN‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z ↦ ?_
    have hz1 : z.1.1 = 0 := z.2
    have hval : ((restrictInvariant (weightedBilateralShift.symm : _ →L[ℝ] _) N hN z : N) :
        (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) = (0, (1 / 2 : ℝ) • bcfRightShift z.1.2) := by
      ext k
      · change (weightedBilateralShift.symm (z : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))).1 k = 0
        rw [weightedBilateralShift_symm_apply, hz1]
        simp
      · change (weightedBilateralShift.symm (z : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))).2 k =
          ((1 / 2 : ℝ) • bcfRightShift z.1.2) k
        rw [weightedBilateralShift_symm_apply, hz1]
        simp
    change ‖((restrictInvariant (weightedBilateralShift.symm : _ →L[ℝ] _) N hN z : N) :
        (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))‖ ≤ 1 / 2 * ‖(z : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))‖
    rw [hval, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    have hr : ‖bcfRightShift z.1.2‖ ≤ ‖z.1.2‖ :=
      (bcfRightShift.le_opNorm z.1.2).trans
        (mul_le_of_le_one_left (norm_nonneg _) norm_bcfRightShift_le)
    have hz2 : ‖z.1.2‖ ≤ ‖(z : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))‖ := norm_snd_le z.1
    linarith
  have hMspec : complexSpectrum (restrictInvariant (weightedBilateralShift : _ →L[ℝ] _) M hM) ⊆
      Metric.ball (0 : ℂ) 1 := by
    rw [complexSpectrum_subset_ball_iff_gelfandRadius_lt_one]
    exact (gelfandRadius_le_norm _).trans_lt (hM_norm.trans_lt (by norm_num))
  have hNspec :
      complexSpectrum (restrictInvariant (weightedBilateralShift.symm : _ →L[ℝ] _) N hN) ⊆
        Metric.ball (0 : ℂ) 1 := by
    rw [complexSpectrum_subset_ball_iff_gelfandRadius_lt_one]
    exact (gelfandRadius_le_norm _).trans_lt (hN_norm.trans_lt (by norm_num))
  refine ⟨⟨M, N, hcompl, hM, hN, hMspec, hNspec⟩, fun hhyp ↦ ?_⟩
  let u₀ : ℕ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun k : ℕ ↦ (1 / 2 : ℝ) ^ k, continuous_of_discreteTopology⟩ 2
    (fun k₁ k₂ ↦ by
      have hb : ∀ k : ℕ, ‖(1 / 2 : ℝ) ^ k‖ ≤ 1 := fun k ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      exact (dist_le_norm_add_norm _ _).trans ((add_le_add (hb k₁) (hb k₂)).trans_eq (by norm_num)))
  let v₀ : ℕ →ᵇ ℝ := (2 : ℝ) • u₀
  have hfix : weightedBilateralShift (u₀, v₀) = (u₀, v₀) := by
    rw [weightedBilateralShift_apply]
    ext k
    · cases k with
      | zero =>
        change (1 / 2 : ℝ) * (0 + (2 : ℝ) * (1 / 2 : ℝ) ^ 0) = (1 / 2 : ℝ) ^ 0
        norm_num
      | succ m =>
        change (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m + 0) = (1 / 2 : ℝ) ^ (m + 1)
        rw [pow_succ']
        ring
    · change (2 : ℝ) * ((2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) = (2 : ℝ) * (1 / 2 : ℝ) ^ k
      rw [pow_succ']
      ring
  have hne : (u₀, v₀) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) ↦ p.1 0) h0
    change (1 / 2 : ℝ) ^ 0 = 0 at h1
    norm_num at h1
  let T_clm : ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) →L[ℝ] ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) := weightedBilateralShift
  have h1_spec : (1 : ℂ) ∈ complexSpectrum T_clm := by
    rw [complexSpectrum_real, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul]
    rintro ⟨u, hu⟩
    let w : TauCeti.Complexification ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) := ⟨(u₀, v₀), 0⟩
    have hw_fix : T_clm.complexify w = w := by
      apply TauCeti.Complexification.ext
      · simp only [ContinuousLinearMap.complexify_apply_re, w, T_clm,
          ContinuousLinearEquiv.coe_coe]
        exact hfix
      · simp [ContinuousLinearMap.complexify_apply_im, w]
    let ucoe :
        TauCeti.Complexification ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) →L[ℂ]
          TauCeti.Complexification ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) :=
      u
    let uinv :
        TauCeti.Complexification ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) →L[ℂ]
          TauCeti.Complexification ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) :=
      u.inv
    have h0 : (uinv * ucoe) w = (uinv * (1 - T_clm.complexify)) w :=
      DFunLike.congr_fun (congrArg (fun a ↦ uinv * a) hu) w
    have hinv : uinv * ucoe = 1 := u.inv_mul
    rw [hinv, one_apply_eq_self, mul_apply_eq_comp, sub_apply, one_apply_eq_self, hw_fix,
      sub_self, map_zero] at h0
    exact hne (congrArg TauCeti.Complexification.re h0)
  exact Set.disjoint_left.mp (isHyperbolic_iff.mp hhyp) h1_spec (by simp)

end Papers.arxiv_2404_10410

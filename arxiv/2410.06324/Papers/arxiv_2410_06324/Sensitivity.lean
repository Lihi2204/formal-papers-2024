module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor W. Magoon, Fengyu Yang, Noam
   Aigerman, Shahar Z. Kovalsky, "Differentiation Through Black-Box Quadratic Programming
   Solvers", arXiv:2410.06324 (v1), https://arxiv.org/abs/2410.06324. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06324.KKT
public import PaperLib.Optimization.NonlinearProgramming.QuadraticSensitivity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Explicit Differentiation and Local Sensitivity of Mixed Quadratic Programs

Banach-space parametric sensitivity theory for nondegenerate strictly convex mixed QPs and
formalization of **Theorem 1** (`thm:explicit_diff`) of `arXiv:2410.06324v1`:

1. **Matrix-inverse vector differentiation (`eqn:explicit_diff_derivation`)**: exact Fréchet,
   strict Fréchet, and $C^n$ derivatives of $\theta \mapsto K(\theta)^{-1} v(\theta)$ using
   `ContinuousLinearMap.inverse` differentiation (`clm_inverse_of_completeSpace`).
2. **Explicit differential operators (`eqn:explicit_diff`)**: `mixedQPReducedFDeriv`,
   `mixedQPPrimalFDeriv`, `mixedQPLamFDeriv`, `mixedQPMuJFDeriv`, and `mixedQPMuFDeriv`, plus
   agreement with the full implicit KKT Jacobian system (`eqn:full_derivative`).
3. **Parametric sensitivity & active-set persistence (`sect:opt_sens`, `thm:explicit_diff`)**:
   Banach-space implicit function theorem on the mixed KKT map, local persistence of `PosDef`,
   active LICQ, strict complementarity, and the active set `J₀`, local equivalence between `eqn:QP`
   and `eqn:rQP`, explicit closed form `eqn:explicit_soln`, and explicit Fréchet / strict Fréchet
   / $C^1$ / coordinate-partial differentiation formulas for `mixedQPMinimizer`.

## Main declarations

- Matrix-inverse differentiation: `hasFDerivAt_matrix_inv_mulVec`,
  `hasStrictFDerivAt_matrix_inv_mulVec`, `contDiffAt_matrix_inv_mulVec`.
- Explicit differential operators: `mixedQPReducedFDeriv`, `mixedQPPrimalFDeriv`,
  `mixedQPLamFDeriv`, `mixedQPMuJFDeriv`, `mixedQPMuFDeriv`,
  `fullKKTMatrix_mulVec_mixedQPReducedFDeriv`.
- Theorem 1 (`thm:explicit_diff`) & `mixedQPMinimizer` regularity:
  `exists_eventually_isNondegenerateMixedQPKKT_and_hasStrictFDerivAt`,
  `exists_eventually_reducedEq_equiv_and_explicit_soln`,
  `hasStrictFDerivAt_mixedQPMinimizer`, `hasFDerivAt_mixedQPMinimizer`,
  `contDiffAt_one_mixedQPMinimizer`, `hasDerivAt_mixedQPMinimizer_coord`.

## Source correspondence

- `sections/preliminaries.tex:49-84`: local KKT sensitivity, constant active set, and equivalence
  with `eqn:full_derivative` / `eqn:active_derivative`.
- `sections/method.tex:20-79`, `sections/appendix.tex:61-154`: reduced QP `\label{eqn:rQP}`,
  Theorem 1 `\label{thm:explicit_diff}`, closed form `\label{eqn:explicit_soln}`, explicit
  derivative `\label{eqn:explicit_diff}`, and derivation
  `\label{eqn:explicit_diff_derivation}`.

## Formalization Notes

None; active LICQ (`HasMixedQPActiveLICQ`) and strict complementarity are explicit hypotheses.
-/

public section

open Filter Matrix Set
open scoped Topology BigOperators ContDiff Matrix.Norms.Elementwise

namespace Papers.arxiv_2410_06324

/-! ### 1. Matrix-Inverse Vector Differentiation (`eqn:explicit_diff_derivation`) -/

section MatrixInverseCalculus

/-- Left matrix-vector multiplication `M ↦ (v ↦ M *ᵥ v)` as a continuous linear map. -/
noncomputable def mulVecCLM {α : Type*} [Fintype α] :
    Matrix α α ℝ →L[ℝ] ((α → ℝ) →L[ℝ] (α → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (Matrix.mulVecLin M).toContinuousLinearMap
      map_add' := fun M N ↦ by ext v i; simp [mulVec, dotProduct]
      map_smul' := fun c M ↦ by ext v i; simp [mulVec, dotProduct, Finset.mul_sum] }

@[simp]
lemma mulVecCLM_apply {α : Type*} [Fintype α] (M : Matrix α α ℝ) (v : α → ℝ) :
    mulVecCLM M v = M *ᵥ v := by
  rfl

/-- Matrix-vector evaluation `M ↦ M *ᵥ v` at a fixed vector `v` as a continuous linear map. -/
noncomputable def mulVecAtCLM {α : Type*} [Fintype α] (v : α → ℝ) :
    Matrix α α ℝ →L[ℝ] (α → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M N ↦ add_mulVec M N v
      map_smul' := fun c M ↦ smul_mulVec c M v }

@[simp]
lemma mulVecAtCLM_apply {α : Type*} [Fintype α] (v : α → ℝ) (M : Matrix α α ℝ) :
    mulVecAtCLM v M = M *ᵥ v := by
  rfl

private lemma isInvertible_mulVecCLM {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hu : IsUnit M) :
    (mulVecCLM M).IsInvertible ∧ (mulVecCLM M).inverse = mulVecCLM M⁻¹ := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hu
  let e : (α → ℝ) ≃L[ℝ] (α → ℝ) :=
    { toFun := mulVecCLM M
      invFun := mulVecCLM M⁻¹
      map_add' := (mulVecCLM M).map_add
      map_smul' := (mulVecCLM M).map_smul
      left_inv := fun x ↦ by
        simp [mulVecCLM_apply, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet]
      right_inv := fun x ↦ by
        simp [mulVecCLM_apply, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet]
      continuous_toFun := (mulVecCLM M).continuous
      continuous_invFun := (mulVecCLM M⁻¹).continuous }
  have he : mulVecCLM M = (e : (α → ℝ) →L[ℝ] (α → ℝ)) := by ext x i; rfl
  refine ⟨⟨e, he.symm⟩, ?_⟩
  rw [he, ContinuousLinearMap.inverse_equiv]
  ext x i
  rfl

private lemma eventually_isUnit_matrix {Θ α : Type*} [TopologicalSpace Θ] [Fintype α]
    [DecidableEq α] {K : Θ → Matrix α α ℝ} {θ₀ : Θ}
    (hK_cont : ContinuousAt K θ₀) (hK₀ : IsUnit (K θ₀)) :
    ∀ᶠ θ in 𝓝 θ₀, IsUnit (K θ) := by
  have hdet₀ : (K θ₀).det ≠ 0 := (K θ₀).isUnit_iff_isUnit_det.mp hK₀ |>.ne_zero
  have hdet_cont : ContinuousAt (fun θ ↦ (K θ).det) θ₀ :=
    (continuous_id.matrix_det (n := α) (R := ℝ)).continuousAt.comp hK_cont
  filter_upwards [hdet_cont.eventually_ne hdet₀] with θ hdet
  exact (K θ).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)

private lemma eventually_mulVecCLM_inverse_eq {Θ α : Type*} [TopologicalSpace Θ] [Fintype α]
    [DecidableEq α] {K : Θ → Matrix α α ℝ} {v : Θ → (α → ℝ)} {θ₀ : Θ}
    (hK_cont : ContinuousAt K θ₀) (hK₀ : IsUnit (K θ₀)) :
    (fun θ ↦ (mulVecCLM (K θ)).inverse (v θ)) =ᶠ[𝓝 θ₀] (fun θ ↦ (K θ)⁻¹ *ᵥ v θ) := by
  filter_upwards [eventually_isUnit_matrix hK_cont hK₀] with θ hKu
  rw [(isInvertible_mulVecCLM hKu).2, mulVecCLM_apply]

variable {Θ α : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype α] [DecidableEq α]

/-- Explicit matrix-inverse vector differentiation (`eqn:explicit_diff_derivation`) for ordinary
Fréchet derivatives: `D(θ ↦ K(θ)⁻¹ *ᵥ v(θ)) w = K(θ₀)⁻¹ *ᵥ (dv w - dK w *ᵥ (K(θ₀)⁻¹ *ᵥ v θ₀))`. -/
theorem hasFDerivAt_matrix_inv_mulVec {K : Θ → Matrix α α ℝ} {v : Θ → (α → ℝ)} {θ₀ : Θ}
    {dK : Θ →L[ℝ] Matrix α α ℝ} {dv : Θ →L[ℝ] (α → ℝ)}
    (hK₀ : IsUnit (K θ₀)) (hK : HasFDerivAt K dK θ₀) (hv : HasFDerivAt v dv θ₀) :
    HasFDerivAt (fun θ ↦ (K θ)⁻¹ *ᵥ v θ)
      ((mulVecCLM (K θ₀)⁻¹).comp (dv - (mulVecAtCLM ((K θ₀)⁻¹ *ᵥ v θ₀)).comp dK)) θ₀ := by
  obtain ⟨hinv₀, hinv_eq⟩ := isInvertible_mulVecCLM hK₀
  have hKclm : HasFDerivAt (fun θ ↦ mulVecCLM (K θ)) (mulVecCLM.comp dK) θ₀ :=
    mulVecCLM.hasFDerivAt.comp θ₀ hK
  have hinv_clm := hKclm.clm_inverse_of_completeSpace hinv₀
  have happ := hinv_clm.clm_apply hv
  have heq : (fun θ ↦ (K θ)⁻¹ *ᵥ v θ) =ᶠ[𝓝 θ₀] fun θ ↦ (mulVecCLM (K θ)).inverse (v θ) :=
    (eventually_mulVecCLM_inverse_eq hK.continuousAt hK₀).symm
  have happ' := happ.congr_of_eventuallyEq heq
  have hd_eq : (mulVecCLM (K θ₀)).inverse ∘SL dv +
      (-(((ContinuousLinearMap.compL ℝ (α → ℝ) (α → ℝ) (α → ℝ)).bilinearRestrictScalars ℝ
          (mulVecCLM (K θ₀)).inverse).comp
        ((((ContinuousLinearMap.compL ℝ (α → ℝ) (α → ℝ) (α → ℝ)).bilinearRestrictScalars ℝ).flip
            (mulVecCLM (K θ₀)).inverse).comp
          (mulVecCLM.comp dK)))).flip (v θ₀) =
      (mulVecCLM (K θ₀)⁻¹).comp (dv - (mulVecAtCLM ((K θ₀)⁻¹ *ᵥ v θ₀)).comp dK) := by
    ext w i
    have hdiff_inv := hKclm.differentiableAt.fderiv_clm_inverse hinv₀ w
    rw [hKclm.fderiv] at hdiff_inv
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      sub_apply, ← hinv_clm.fderiv]
    have hterm := congrArg (fun L : (α → ℝ) →L[ℝ] (α → ℝ) ↦ L (v θ₀)) hdiff_inv
    simp only [neg_apply, ContinuousLinearMap.comp_apply, mulVecCLM_apply] at hterm
    rw [hterm, hinv_eq]
    simp only [mulVecCLM_apply, mulVecAtCLM_apply, sub_eq_add_neg, mulVec_add, mulVec_neg,
      Pi.add_apply, Pi.neg_apply, add_comm]
  rwa [← hd_eq]

/-- Explicit matrix-inverse vector differentiation (`eqn:explicit_diff_derivation`) for strict
Fréchet derivatives. -/
theorem hasStrictFDerivAt_matrix_inv_mulVec {K : Θ → Matrix α α ℝ} {v : Θ → (α → ℝ)} {θ₀ : Θ}
    {dK : Θ →L[ℝ] Matrix α α ℝ} {dv : Θ →L[ℝ] (α → ℝ)}
    (hK₀ : IsUnit (K θ₀)) (hK : HasStrictFDerivAt K dK θ₀) (hv : HasStrictFDerivAt v dv θ₀) :
    HasStrictFDerivAt (fun θ ↦ (K θ)⁻¹ *ᵥ v θ)
      ((mulVecCLM (K θ₀)⁻¹).comp (dv - (mulVecAtCLM ((K θ₀)⁻¹ *ᵥ v θ₀)).comp dK)) θ₀ := by
  obtain ⟨hinv₀, hinv_eq⟩ := isInvertible_mulVecCLM hK₀
  have hinv_map : HasStrictFDerivAt ContinuousLinearMap.inverse
      (fderiv ℝ (ContinuousLinearMap.inverse (R := ℝ) (M := α → ℝ) (M₂ := α → ℝ))
        (mulVecCLM (K θ₀)))
      (mulVecCLM (K θ₀)) :=
    (hinv₀.contDiffAt_map_inverse (𝕜 := ℝ) (n := 1)).hasStrictFDerivAt_fderiv one_ne_zero
  have hKclm : HasStrictFDerivAt (fun θ ↦ mulVecCLM (K θ)) (mulVecCLM.comp dK) θ₀ :=
    mulVecCLM.hasStrictFDerivAt.comp θ₀ hK
  have hinv_comp := hinv_map.comp θ₀ hKclm
  have happ := hinv_comp.clm_apply hv
  have heq : (fun θ ↦ (mulVecCLM (K θ)).inverse (v θ)) =ᶠ[𝓝 θ₀] fun θ ↦ (K θ)⁻¹ *ᵥ v θ :=
    eventually_mulVecCLM_inverse_eq hK.continuousAt hK₀
  have happ' := happ.congr_of_eventuallyEq heq
  have hd_eq : (mulVecCLM (K θ₀)).inverse ∘SL dv +
      ((fderiv ℝ (ContinuousLinearMap.inverse (R := ℝ) (M := α → ℝ) (M₂ := α → ℝ))
          (mulVecCLM (K θ₀))).comp (mulVecCLM.comp dK)).flip (v θ₀) =
      (mulVecCLM (K θ₀)⁻¹).comp (dv - (mulVecAtCLM ((K θ₀)⁻¹ *ᵥ v θ₀)).comp dK) := by
    ext w i
    have hid := (differentiableAt_id (𝕜 := ℝ) (E := (α → ℝ) →L[ℝ] (α → ℝ))
      (x := mulVecCLM (K θ₀))).fderiv_clm_inverse (f := id) hinv₀ (mulVecCLM (dK w))
    rw [fderiv_id, ContinuousLinearMap.id_apply] at hid
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      sub_apply]
    have hterm := congrArg (fun L : (α → ℝ) →L[ℝ] (α → ℝ) ↦ L (v θ₀)) hid
    simp only [neg_apply, ContinuousLinearMap.comp_apply, mulVecCLM_apply] at hterm
    change ((fderiv ℝ ContinuousLinearMap.inverse (mulVecCLM (K θ₀))) (mulVecCLM (dK w)))
        (v θ₀) =
      -((mulVecCLM (K θ₀)).inverse (dK w *ᵥ (mulVecCLM (K θ₀)).inverse (v θ₀))) at hterm
    rw [hterm, hinv_eq]
    simp only [mulVecCLM_apply, mulVecAtCLM_apply, sub_eq_add_neg, mulVec_add, mulVec_neg,
      Pi.add_apply, Pi.neg_apply, add_comm]
  rwa [← hd_eq]

/-- Smoothness (`ContDiffAt ℝ n`) of `θ ↦ (K θ)⁻¹ *ᵥ v θ` when `K` and `v` are `C^n` and `K θ₀`
is invertible. -/
theorem contDiffAt_matrix_inv_mulVec {K : Θ → Matrix α α ℝ} {v : Θ → (α → ℝ)} {θ₀ : Θ}
    {n : ℕ∞ω} (hK₀ : IsUnit (K θ₀)) (hK : ContDiffAt ℝ n K θ₀) (hv : ContDiffAt ℝ n v θ₀) :
    ContDiffAt ℝ n (fun θ ↦ (K θ)⁻¹ *ᵥ v θ) θ₀ := by
  obtain ⟨hinv₀, _⟩ := isInvertible_mulVecCLM hK₀
  have hKclm : ContDiffAt ℝ n (fun θ ↦ mulVecCLM (K θ)) θ₀ :=
    ((mulVecCLM (α := α)).contDiff (n := n)).contDiffAt.comp θ₀ hK
  have happ : ContDiffAt ℝ n (fun θ ↦ (mulVecCLM (K θ)).inverse (v θ)) θ₀ :=
    (hKclm.clm_inverse hinv₀).clm_apply hv
  exact happ.congr_of_eventuallyEq
    ((eventually_mulVecCLM_inverse_eq hK.continuousAt hK₀).symm)

end MatrixInverseCalculus

/-! ### 2. Explicit Reduced-KKT Differential Operators (`eqn:explicit_diff`) -/

section ExplicitDiffOps

/-- Continuous linear assembly `(P, A, C) ↦ reducedKKTMatrix P A C J`. -/
noncomputable def reducedKKTFromTupleCLM {ι ιEq ιIneq : Type*} (J : Finset ιIneq) :
    Matrix ι ι ℝ × (Matrix ιEq ι ℝ × Matrix ιIneq ι ℝ) →L[ℝ]
      Matrix (ι ⊕ (ιEq ⊕ ↥J)) (ι ⊕ (ιEq ⊕ ↥J)) ℝ where
  toFun p := reducedKKTMatrix p.1 p.2.1 p.2.2 J
  map_add' p₁ p₂ := by ext (i | i | j) (k | k | l) <;> simp
  map_smul' c p := by ext (i | i | j) (k | k | l) <;> simp
  cont := continuous_pi_iff.mpr fun r ↦ continuous_pi_iff.mpr fun c ↦ by
    rcases r with i | i | j <;> rcases c with k | k | l <;>
      simp only [reducedKKTMatrix_inl_inl, reducedKKTMatrix_inl_inr, reducedKKTMatrix_inr_inl,
        reducedKKTMatrix_inr_inr, reducedConstraintMatrix_inl, reducedConstraintMatrix_inr] <;>
      fun_prop

@[simp]
lemma reducedKKTFromTupleCLM_apply {ι ιEq ιIneq : Type*} (J : Finset ιIneq)
    (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) :
    reducedKKTFromTupleCLM J (P, (A, C)) = reducedKKTMatrix P A C J := by
  rfl

/-- Continuous linear assembly `(q, b, d) ↦ reducedKKTRhs q b d J`. -/
noncomputable def reducedKKTRhsFromTupleCLM {ι ιEq ιIneq : Type*} (J : Finset ιIneq) :
    (ι → ℝ) × ((ιEq → ℝ) × (ιIneq → ℝ)) →L[ℝ] (ι ⊕ (ιEq ⊕ ↥J) → ℝ) where
  toFun p := reducedKKTRhs p.1 p.2.1 p.2.2 J
  map_add' p₁ p₂ := by ext (i | i | j) <;> simp [add_comm]
  map_smul' c p := by ext (i | i | j) <;> simp
  cont := continuous_pi_iff.mpr fun r ↦ by
    rcases r with i | i | j <;>
      simp only [reducedKKTRhs_inl, reducedKKTRhs_inr_inl, reducedKKTRhs_inr_inr] <;> fun_prop

@[simp]
lemma reducedKKTRhsFromTupleCLM_apply {ι ιEq ιIneq : Type*} (J : Finset ιIneq)
    (q : ι → ℝ) (b : ιEq → ℝ) (d : ιIneq → ℝ) :
    reducedKKTRhsFromTupleCLM J (q, (b, d)) = reducedKKTRhs q b d J := by
  rfl

section WithDecidableEq
variable {Θ ι ιEq ιIneq : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [Fintype ι] [Fintype ιEq] [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]

/-- Bundled reduced KKT differential operator (`eqn:explicit_diff`) mapping a parameter
perturbation `v : Θ` to `(dz, dlam, dmuJ)` via
`K_J⁻¹ *ᵥ (v_J(dq, db, dd) - K_J(dP, dA, dC) *ᵥ (z₀, lam₀, muJ₀))`. -/
noncomputable def mixedQPReducedFDeriv (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ)
    (C₀ : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ)) :
    Θ →L[ℝ] (ι ⊕ (ιEq ⊕ ↥J) → ℝ) :=
  (mulVecCLM (reducedKKTMatrix P₀ A₀ C₀ J)⁻¹).comp
    ((reducedKKTRhsFromTupleCLM J).comp (dq.prod (db.prod dd)) -
      (mulVecAtCLM (Sum.elim z₀ (Sum.elim lam₀ muJ₀))).comp
        ((reducedKKTFromTupleCLM J).comp (dP.prod (dA.prod dC))))

lemma mixedQPReducedFDeriv_def (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ)
    (C₀ : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ)) :
    mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd =
      (mulVecCLM (reducedKKTMatrix P₀ A₀ C₀ J)⁻¹).comp
        ((reducedKKTRhsFromTupleCLM J).comp (dq.prod (db.prod dd)) -
          (mulVecAtCLM (Sum.elim z₀ (Sum.elim lam₀ muJ₀))).comp
            ((reducedKKTFromTupleCLM J).comp (dP.prod (dA.prod dC)))) := by
  rfl

/-- Evaluation of `mixedQPReducedFDeriv` matches Equation (`eqn:explicit_diff`) directly. -/
@[simp, grind =]
lemma mixedQPReducedFDeriv_apply (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ)
    (C₀ : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ))
    (v : Θ) :
    mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v =
      (reducedKKTMatrix P₀ A₀ C₀ J)⁻¹ *ᵥ
        (reducedKKTRhs (dq v) (db v) (dd v) J -
          reducedKKTMatrix (dP v) (dA v) (dC v) J *ᵥ
            Sum.elim z₀ (Sum.elim lam₀ muJ₀)) := by
  rw [mixedQPReducedFDeriv_def]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, mulVecCLM_apply, mulVecAtCLM_apply,
    reducedKKTFromTupleCLM_apply, reducedKKTRhsFromTupleCLM_apply, ContinuousLinearMap.prod_apply,
    mulVec_sub]

/-- Primal differential block `D_θ z*` extracted from `mixedQPReducedFDeriv`. -/
noncomputable def mixedQPPrimalFDeriv (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ)
    (C₀ : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ)) :
    Θ →L[ℝ] (ι → ℝ) :=
  (ContinuousLinearMap.pi fun i : ι ↦ ContinuousLinearMap.proj (Sum.inl i)).comp
    (mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd)

lemma mixedQPPrimalFDeriv_def (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ)
    (C₀ : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ)) :
    mixedQPPrimalFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd =
      (ContinuousLinearMap.pi fun i : ι ↦ ContinuousLinearMap.proj (Sum.inl i)).comp
        (mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd) := by
  rfl

@[simp, grind =]
lemma mixedQPPrimalFDeriv_apply (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ)
    (C₀ : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ))
    (v : Θ) (i : ι) :
    mixedQPPrimalFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v i =
      mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v (Sum.inl i) := by
  rfl

/-- Equality-multiplier differential block `D_θ lam*` extracted from `mixedQPReducedFDeriv`. -/
noncomputable def mixedQPLamFDeriv (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ)
    (C₀ : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ)) :
    Θ →L[ℝ] (ιEq → ℝ) :=
  (ContinuousLinearMap.pi fun i : ιEq ↦
      ContinuousLinearMap.proj (Sum.inr (Sum.inl i))).comp
    (mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd)

lemma mixedQPLamFDeriv_def (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ)
    (C₀ : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ)) :
    mixedQPLamFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd =
      (ContinuousLinearMap.pi fun i : ιEq ↦
          ContinuousLinearMap.proj (Sum.inr (Sum.inl i))).comp
        (mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd) := by
  rfl

@[simp, grind =]
lemma mixedQPLamFDeriv_apply (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ)
    (C₀ : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ))
    (v : Θ) (i : ιEq) :
    mixedQPLamFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v i =
      mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v
        (Sum.inr (Sum.inl i)) := by
  rfl

/-- Active inequality-multiplier differential block `D_θ mu_J*`. -/
noncomputable def mixedQPMuJFDeriv (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ)
    (C₀ : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ)) :
    Θ →L[ℝ] (↥J → ℝ) :=
  (ContinuousLinearMap.pi fun j : ↥J ↦
      ContinuousLinearMap.proj (Sum.inr (Sum.inr j))).comp
    (mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd)

lemma mixedQPMuJFDeriv_def (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ)
    (C₀ : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ)) :
    mixedQPMuJFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd =
      (ContinuousLinearMap.pi fun j : ↥J ↦
          ContinuousLinearMap.proj (Sum.inr (Sum.inr j))).comp
        (mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd) := by
  rfl

@[simp, grind =]
lemma mixedQPMuJFDeriv_apply (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ)
    (C₀ : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ))
    (v : Θ) (j : ↥J) :
    mixedQPMuJFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v j =
      mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v
        (Sum.inr (Sum.inr j)) := by
  rfl

/-- Full inequality-multiplier differential `D_θ mu*` obtained by extending `D_θ mu_J*` with `0`
on inactive inequality constraints `j ∉ J`. -/
noncomputable def mixedQPMuFDeriv (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ)
    (C₀ : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ)) :
    Θ →L[ℝ] (ιIneq → ℝ) :=
  let extCLM : (↥J → ℝ) →L[ℝ] (ιIneq → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := extendActiveDual J
        map_add' := fun u w ↦ by
          ext j
          by_cases hj : j ∈ J <;> simp [hj]
        map_smul' := fun c u ↦ by
          ext j
          by_cases hj : j ∈ J <;> simp [hj] }
  extCLM.comp (mixedQPMuJFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd)

lemma mixedQPMuFDeriv_def (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ)
    (C₀ : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ)) :
    mixedQPMuFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd =
      (LinearMap.toContinuousLinearMap
        { toFun := extendActiveDual J
          map_add' := fun u w ↦ by ext j; by_cases hj : j ∈ J <;> simp [hj]
          map_smul' := fun c u ↦ by ext j; by_cases hj : j ∈ J <;> simp [hj] }).comp
        (mixedQPMuJFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd) := by
  rfl

@[simp, grind =]
lemma mixedQPMuFDeriv_apply (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ)
    (C₀ : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ))
    (v : Θ) :
    mixedQPMuFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v =
      extendActiveDual J (mixedQPMuJFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v) := by
  rfl

/-- Compatibility of the explicit reduced differential (`eqn:explicit_diff`) with the full
implicit KKT derivative system (`eqn:full_derivative`, `sections/method.tex:77-78`). -/
theorem fullKKTMatrix_mulVec_mixedQPReducedFDeriv [Fintype ιIneq] {P₀ : Matrix ι ι ℝ}
    {q₀ : ι → ℝ} {A₀ : Matrix ιEq ι ℝ} {b₀ : ιEq → ℝ} {C₀ : Matrix ιIneq ι ℝ} {d₀ : ιIneq → ℝ}
    {z₀ : ι → ℝ} {lam₀ : ιEq → ℝ} {mu₀ : ιIneq → ℝ}
    (hnd : IsNondegenerateMixedQPKKT P₀ q₀ A₀ b₀ C₀ d₀ z₀ lam₀ mu₀)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ))
    (v : Θ) :
    let J := mixedQPActiveFinset C₀ d₀ z₀
    let muJ₀ := restrictActiveDual J mu₀
    fullKKTMatrix P₀ A₀ C₀ d₀ z₀ mu₀ *ᵥ
        Sum.elim (mixedQPPrimalFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v)
          (Sum.elim (mixedQPLamFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v)
            (mixedQPMuFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v)) =
      fullKKTRhs z₀ lam₀ mu₀ (dP v) (dq v) (dA v) (db v) (dC v) (dd v) := by
  intro J muJ₀
  rw [fullKKTSystem_iff_reducedKKTSystem hnd]
  have hlicq : HasMixedQPSubsetLICQ A₀ C₀ (J : Set ιIneq) := by
    simpa [J, coe_mixedQPActiveFinset] using hnd.hasLICQ
  have hdet : IsUnit (reducedKKTMatrix P₀ A₀ C₀ J).det :=
    isUnit_det_reducedKKTMatrix hnd.posDef A₀ C₀ J hlicq
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [mixedQPMuFDeriv_apply, extendActiveDual_of_notMem _ hj]
  · have hsplit :
        Sum.elim (mixedQPPrimalFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v)
          (Sum.elim (mixedQPLamFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v)
            (restrictActiveDual J
              (mixedQPMuFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v))) =
          mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v := by
      ext (i | i | j)
      · rfl
      · rfl
      · simp only [Sum.elim_inr, restrictActiveDual_apply, mixedQPMuFDeriv_apply,
          extendActiveDual_of_mem _ j.2]
        rfl
    rw [hsplit, mixedQPReducedFDeriv_apply, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, one_mulVec]

end WithDecidableEq
end ExplicitDiffOps

/-! ### 3. Parametric Mixed-KKT Implicit Function Theorem -/

section MixedKKTImplicit

variable {Θ ι ιEq ιIneq : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [CompleteSpace Θ]
  [Fintype ι] [Fintype ιEq] [Fintype ιIneq]

private noncomputable def matrixEntryCLM {m n : Type*} (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

@[simp]
private lemma matrixEntryCLM_apply {m n : Type*} (i : m) (j : n) (M : Matrix m n ℝ) :
    matrixEntryCLM i j M = M i j := rfl

private abbrev MixedState (ι ιEq ιIneq : Type*) :=
  (ι → ℝ) × ((ιEq → ℝ) × (ιIneq → ℝ))

private def mixedQPKKTMap (P : Θ → Matrix ι ι ℝ) (q : Θ → (ι → ℝ))
    (A : Θ → Matrix ιEq ι ℝ) (b : Θ → (ιEq → ℝ))
    (C : Θ → Matrix ιIneq ι ℝ) (d : Θ → (ιIneq → ℝ))
    (u : Θ × MixedState ι ιEq ιIneq) : MixedState ι ιEq ιIneq :=
  (q u.1 + P u.1 *ᵥ u.2.1 + (A u.1)ᵀ *ᵥ u.2.2.1 + (C u.1)ᵀ *ᵥ u.2.2.2,
    (A u.1 *ᵥ u.2.1 - b u.1,
     fun j ↦ u.2.2.2 j * ((C u.1 *ᵥ u.2.1) j - d u.1 j)))

private noncomputable def mixedQPKKTMapDeriv (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ)
    (C₀ : Matrix ιIneq ι ℝ) (d₀ : ιIneq → ℝ) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (mu₀ : ιIneq → ℝ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ)) :
    Θ × MixedState ι ιEq ιIneq →L[ℝ] MixedState ι ιEq ιIneq :=
  let πθ := ContinuousLinearMap.fst ℝ Θ (MixedState ι ιEq ιIneq)
  let πs := ContinuousLinearMap.snd ℝ Θ (MixedState ι ιEq ιIneq)
  let πz := (ContinuousLinearMap.fst ℝ (ι → ℝ) ((ιEq → ℝ) × (ιIneq → ℝ))).comp πs
  let πdual := (ContinuousLinearMap.snd ℝ (ι → ℝ) ((ιEq → ℝ) × (ιIneq → ℝ))).comp πs
  let πlam := (ContinuousLinearMap.fst ℝ (ιEq → ℝ) (ιIneq → ℝ)).comp πdual
  let πmu := (ContinuousLinearMap.snd ℝ (ιEq → ℝ) (ιIneq → ℝ)).comp πdual
  (ContinuousLinearMap.pi fun i : ι ↦
    ((ContinuousLinearMap.proj i).comp dq).comp πθ +
    (∑ k : ι, (P₀ i k • ((ContinuousLinearMap.proj k).comp πz) +
      z₀ k • (((matrixEntryCLM i k).comp dP).comp πθ))) +
    (∑ l : ιEq, (A₀ l i • ((ContinuousLinearMap.proj l).comp πlam) +
      lam₀ l • (((matrixEntryCLM l i).comp dA).comp πθ))) +
    (∑ j : ιIneq, (C₀ j i • ((ContinuousLinearMap.proj j).comp πmu) +
      mu₀ j • (((matrixEntryCLM j i).comp dC).comp πθ)))).prod
  ((ContinuousLinearMap.pi fun i : ιEq ↦
    (∑ k : ι, (A₀ i k • ((ContinuousLinearMap.proj k).comp πz) +
      z₀ k • (((matrixEntryCLM i k).comp dA).comp πθ))) -
    ((ContinuousLinearMap.proj i).comp db).comp πθ).prod
  (ContinuousLinearMap.pi fun j : ιIneq ↦
    mu₀ j • ((∑ k : ι, (C₀ j k • ((ContinuousLinearMap.proj k).comp πz) +
      z₀ k • (((matrixEntryCLM j k).comp dC).comp πθ))) -
      ((ContinuousLinearMap.proj j).comp dd).comp πθ) +
    ((C₀ *ᵥ z₀) j - d₀ j) • ((ContinuousLinearMap.proj j).comp πmu)))

omit [CompleteSpace Θ] in
private lemma mixedQPKKTMapDeriv_apply (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ)
    (C₀ : Matrix ιIneq ι ℝ) (d₀ : ιIneq → ℝ) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (mu₀ : ιIneq → ℝ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ))
    (w : Θ × MixedState ι ιEq ιIneq) :
    mixedQPKKTMapDeriv P₀ A₀ C₀ d₀ z₀ lam₀ mu₀ dP dq dA db dC dd w =
      (dq w.1 + dP w.1 *ᵥ z₀ + P₀ *ᵥ w.2.1 + (dA w.1)ᵀ *ᵥ lam₀ + A₀ᵀ *ᵥ w.2.2.1 +
          (dC w.1)ᵀ *ᵥ mu₀ + C₀ᵀ *ᵥ w.2.2.2,
        (dA w.1 *ᵥ z₀ + A₀ *ᵥ w.2.1 - db w.1,
         fun j ↦ ((C₀ *ᵥ z₀) j - d₀ j) * w.2.2.2 j +
           mu₀ j * ((dC w.1 *ᵥ z₀) j + (C₀ *ᵥ w.2.1) j - dd w.1 j))) := by
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_))
  · simp only [mixedQPKKTMapDeriv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
      add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      matrixEntryCLM_apply, Pi.add_apply, mulVec, dotProduct, transpose_apply, smul_eq_mul,
      Finset.sum_add_distrib]
    have hP : ∑ k : ι, z₀ k * dP w.1 i k = ∑ k : ι, dP w.1 i k * z₀ k :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hA : ∑ l : ιEq, lam₀ l * dA w.1 l i = ∑ l : ιEq, dA w.1 l i * lam₀ l :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hC : ∑ j : ιIneq, mu₀ j * dC w.1 j i = ∑ j : ιIneq, dC w.1 j i * mu₀ j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hP, hA, hC]; ring
  · simp only [mixedQPKKTMapDeriv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
      add_apply, sub_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      matrixEntryCLM_apply, Pi.add_apply, Pi.sub_apply, mulVec, dotProduct, smul_eq_mul,
      Finset.sum_add_distrib]
    have hA : ∑ k : ι, z₀ k * dA w.1 i k = ∑ k : ι, dA w.1 i k * z₀ k :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hA]; ring
  · simp only [mixedQPKKTMapDeriv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
      add_apply, sub_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      matrixEntryCLM_apply, mulVec, dotProduct, smul_eq_mul, Finset.sum_add_distrib]
    have hC : ∑ k : ι, z₀ k * dC w.1 j k = ∑ k : ι, dC w.1 j k * z₀ k :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hC]; ring

omit [CompleteSpace Θ] in
private lemma hasStrictFDerivAt_mixedQPKKTMap {P : Θ → Matrix ι ι ℝ} {q : Θ → (ι → ℝ)}
    {A : Θ → Matrix ιEq ι ℝ} {b : Θ → (ιEq → ℝ)}
    {C : Θ → Matrix ιIneq ι ℝ} {d : Θ → (ιIneq → ℝ)}
    {θ₀ : Θ} {z₀ : ι → ℝ} {lam₀ : ιEq → ℝ} {mu₀ : ιIneq → ℝ}
    {dP : Θ →L[ℝ] Matrix ι ι ℝ} {dq : Θ →L[ℝ] (ι → ℝ)} {dA : Θ →L[ℝ] Matrix ιEq ι ℝ}
    {db : Θ →L[ℝ] (ιEq → ℝ)} {dC : Θ →L[ℝ] Matrix ιIneq ι ℝ} {dd : Θ →L[ℝ] (ιIneq → ℝ)}
    (hP : HasStrictFDerivAt P dP θ₀) (hq : HasStrictFDerivAt q dq θ₀)
    (hA : HasStrictFDerivAt A dA θ₀) (hb : HasStrictFDerivAt b db θ₀)
    (hC : HasStrictFDerivAt C dC θ₀) (hd : HasStrictFDerivAt d dd θ₀) :
    HasStrictFDerivAt (mixedQPKKTMap P q A b C d)
      (mixedQPKKTMapDeriv (P θ₀) (A θ₀) (C θ₀) (d θ₀) z₀ lam₀ mu₀ dP dq dA db dC dd)
      (θ₀, (z₀, (lam₀, mu₀))) := by
  let u₀ : Θ × MixedState ι ιEq ιIneq := (θ₀, (z₀, (lam₀, mu₀)))
  let πθ := ContinuousLinearMap.fst ℝ Θ (MixedState ι ιEq ιIneq)
  let πs := ContinuousLinearMap.snd ℝ Θ (MixedState ι ιEq ιIneq)
  let πz := (ContinuousLinearMap.fst ℝ (ι → ℝ) ((ιEq → ℝ) × (ιIneq → ℝ))).comp πs
  let πdual := (ContinuousLinearMap.snd ℝ (ι → ℝ) ((ιEq → ℝ) × (ιIneq → ℝ))).comp πs
  let πlam := (ContinuousLinearMap.fst ℝ (ιEq → ℝ) (ιIneq → ℝ)).comp πdual
  let πmu := (ContinuousLinearMap.snd ℝ (ιEq → ℝ) (ιIneq → ℝ)).comp πdual
  have hfst : HasStrictFDerivAt Prod.fst πθ u₀ := πθ.hasStrictFDerivAt
  have hπz : ∀ k : ι, HasStrictFDerivAt (fun u : Θ × MixedState ι ιEq ιIneq ↦ u.2.1 k)
      ((ContinuousLinearMap.proj k).comp πz) u₀ :=
    fun k ↦ ((ContinuousLinearMap.proj k).comp πz).hasStrictFDerivAt
  have hπlam : ∀ l : ιEq, HasStrictFDerivAt (fun u : Θ × MixedState ι ιEq ιIneq ↦ u.2.2.1 l)
      ((ContinuousLinearMap.proj l).comp πlam) u₀ :=
    fun l ↦ ((ContinuousLinearMap.proj l).comp πlam).hasStrictFDerivAt
  have hπmu : ∀ j : ιIneq, HasStrictFDerivAt (fun u : Θ × MixedState ι ιEq ιIneq ↦ u.2.2.2 j)
      ((ContinuousLinearMap.proj j).comp πmu) u₀ :=
    fun j ↦ ((ContinuousLinearMap.proj j).comp πmu).hasStrictFDerivAt
  have hPik : ∀ i k : ι, HasStrictFDerivAt (fun u : Θ × MixedState ι ιEq ιIneq ↦ P u.1 i k)
      (((matrixEntryCLM i k).comp dP).comp πθ) u₀ :=
    fun i k ↦ HasStrictFDerivAt.comp u₀ ((matrixEntryCLM i k).hasStrictFDerivAt.comp θ₀ hP) hfst
  have hAlk : ∀ (l : ιEq) (k : ι),
      HasStrictFDerivAt (fun u : Θ × MixedState ι ιEq ιIneq ↦ A u.1 l k)
        (((matrixEntryCLM l k).comp dA).comp πθ) u₀ :=
    fun l k ↦ HasStrictFDerivAt.comp u₀ ((matrixEntryCLM l k).hasStrictFDerivAt.comp θ₀ hA) hfst
  have hCjk : ∀ (j : ιIneq) (k : ι),
      HasStrictFDerivAt (fun u : Θ × MixedState ι ιEq ιIneq ↦ C u.1 j k)
        (((matrixEntryCLM j k).comp dC).comp πθ) u₀ :=
    fun j k ↦ HasStrictFDerivAt.comp u₀ ((matrixEntryCLM j k).hasStrictFDerivAt.comp θ₀ hC) hfst
  have hqi : ∀ i : ι, HasStrictFDerivAt (fun u : Θ × MixedState ι ιEq ιIneq ↦ q u.1 i)
      (((ContinuousLinearMap.proj i).comp dq).comp πθ) u₀ := fun i ↦
    HasStrictFDerivAt.comp u₀
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasStrictFDerivAt.comp θ₀ hq)
      hfst
  have hbl : ∀ l : ιEq, HasStrictFDerivAt (fun u : Θ × MixedState ι ιEq ιIneq ↦ b u.1 l)
      (((ContinuousLinearMap.proj l).comp db).comp πθ) u₀ := fun l ↦
    HasStrictFDerivAt.comp u₀
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιEq ↦ ℝ) l).hasStrictFDerivAt.comp θ₀ hb)
      hfst
  have hdj : ∀ j : ιIneq, HasStrictFDerivAt (fun u : Θ × MixedState ι ιEq ιIneq ↦ d u.1 j)
      (((ContinuousLinearMap.proj j).comp dd).comp πθ) u₀ := fun j ↦
    HasStrictFDerivAt.comp u₀
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιIneq ↦ ℝ) j).hasStrictFDerivAt.comp θ₀ hd)
      hfst
  refine HasStrictFDerivAt.prodMk (hasStrictFDerivAt_pi.mpr fun i ↦ ?_)
    (HasStrictFDerivAt.prodMk (hasStrictFDerivAt_pi.mpr fun l ↦ ?_)
      (hasStrictFDerivAt_pi.mpr fun j ↦ ?_))
  · have htop := (((hqi i).add (HasStrictFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
        (hPik i k).mul (hπz k))).add (HasStrictFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
        (hAlk l i).mul (hπlam l))).add (HasStrictFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        (hCjk j i).mul (hπmu j))
    have hfun : (fun u : Θ × MixedState ι ιEq ιIneq ↦
        q u.1 i + (∑ k : ι, P u.1 i k * u.2.1 k) + (∑ l : ιEq, A u.1 l i * u.2.2.1 l) +
          ∑ j : ιIneq, C u.1 j i * u.2.2.2 j) =
        fun u ↦ (mixedQPKKTMap P q A b C d u).1 i := by
      ext u; simp [mixedQPKKTMap, mulVec, dotProduct]
    change HasStrictFDerivAt (fun u ↦ (mixedQPKKTMap P q A b C d u).1 i) _ u₀
    rw [← hfun]; exact htop
  · have heq := (HasStrictFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
        (hAlk l k).mul (hπz k)).sub (hbl l)
    have hfun : (fun u : Θ × MixedState ι ιEq ιIneq ↦
        (∑ k : ι, A u.1 l k * u.2.1 k) - b u.1 l) =
        fun u ↦ (mixedQPKKTMap P q A b C d u).2.1 l := by
      ext u; simp [mixedQPKKTMap, mulVec, dotProduct]
    change HasStrictFDerivAt (fun u ↦ (mixedQPKKTMap P q A b C d u).2.1 l) _ u₀
    rw [← hfun]; exact heq
  · have hbot := (hπmu j).mul ((HasStrictFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
        (hCjk j k).mul (hπz k)).sub (hdj j))
    have hfun : (fun u : Θ × MixedState ι ιEq ιIneq ↦
        u.2.2.2 j * ((∑ k : ι, C u.1 j k * u.2.1 k) - d u.1 j)) =
        fun u ↦ (mixedQPKKTMap P q A b C d u).2.2 j := by
      ext u; simp [mixedQPKKTMap, mulVec, dotProduct]
    have hval : ((fun a : Θ × MixedState ι ιEq ιIneq ↦
        ∑ c : ι, ((fun u : Θ × MixedState ι ιEq ιIneq ↦ C u.1 j c) *
          fun u : Θ × MixedState ι ιEq ιIneq ↦ u.2.1 c) a) -
        fun u : Θ × MixedState ι ιEq ιIneq ↦ d u.1 j) u₀ = (C θ₀ *ᵥ z₀) j - d θ₀ j := rfl
    rw [hval] at hbot
    change HasStrictFDerivAt (fun u ↦ (mixedQPKKTMap P q A b C d u).2.2 j) _ u₀
    rw [← hfun]; exact hbot

omit [CompleteSpace Θ] in
private lemma contDiffAt_mixedQPKKTMap {P : Θ → Matrix ι ι ℝ} {q : Θ → (ι → ℝ)}
    {A : Θ → Matrix ιEq ι ℝ} {b : Θ → (ιEq → ℝ)}
    {C : Θ → Matrix ιIneq ι ℝ} {d : Θ → (ιIneq → ℝ)}
    {θ₀ : Θ} (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (mu₀ : ιIneq → ℝ)
    (hP : ContDiffAt ℝ 1 P θ₀) (hq : ContDiffAt ℝ 1 q θ₀)
    (hA : ContDiffAt ℝ 1 A θ₀) (hb : ContDiffAt ℝ 1 b θ₀)
    (hC : ContDiffAt ℝ 1 C θ₀) (hd : ContDiffAt ℝ 1 d θ₀) :
    ContDiffAt ℝ 1 (mixedQPKKTMap P q A b C d) (θ₀, (z₀, (lam₀, mu₀))) := by
  let u₀ : Θ × MixedState ι ιEq ιIneq := (θ₀, (z₀, (lam₀, mu₀)))
  let πs := ContinuousLinearMap.snd ℝ Θ (MixedState ι ιEq ιIneq)
  let πz := (ContinuousLinearMap.fst ℝ (ι → ℝ) ((ιEq → ℝ) × (ιIneq → ℝ))).comp πs
  let πdual := (ContinuousLinearMap.snd ℝ (ι → ℝ) ((ιEq → ℝ) × (ιIneq → ℝ))).comp πs
  let πlam := (ContinuousLinearMap.fst ℝ (ιEq → ℝ) (ιIneq → ℝ)).comp πdual
  let πmu := (ContinuousLinearMap.snd ℝ (ιEq → ℝ) (ιIneq → ℝ)).comp πdual
  have hPik : ∀ i k : ι, ContDiffAt ℝ 1 (fun u : Θ × MixedState ι ιEq ιIneq ↦ P u.1 i k) u₀ :=
    fun i k ↦ ((matrixEntryCLM i k).contDiff.contDiffAt.comp θ₀ hP).comp u₀ contDiffAt_fst
  have hAlk : ∀ (l : ιEq) (k : ι),
      ContDiffAt ℝ 1 (fun u : Θ × MixedState ι ιEq ιIneq ↦ A u.1 l k) u₀ :=
    fun l k ↦ ((matrixEntryCLM l k).contDiff.contDiffAt.comp θ₀ hA).comp u₀ contDiffAt_fst
  have hCjk : ∀ (j : ιIneq) (k : ι),
      ContDiffAt ℝ 1 (fun u : Θ × MixedState ι ιEq ιIneq ↦ C u.1 j k) u₀ :=
    fun j k ↦ ((matrixEntryCLM j k).contDiff.contDiffAt.comp θ₀ hC).comp u₀ contDiffAt_fst
  have hqi : ∀ i : ι, ContDiffAt ℝ 1 (fun u : Θ × MixedState ι ιEq ιIneq ↦ q u.1 i) u₀ := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.contDiffAt.comp θ₀
      hq).comp u₀ contDiffAt_fst
  have hbl : ∀ l : ιEq,
      ContDiffAt ℝ 1 (fun u : Θ × MixedState ι ιEq ιIneq ↦ b u.1 l) u₀ := fun l ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιEq ↦ ℝ) l).contDiff.contDiffAt.comp θ₀
      hb).comp u₀ contDiffAt_fst
  have hdj : ∀ j : ιIneq,
      ContDiffAt ℝ 1 (fun u : Θ × MixedState ι ιEq ιIneq ↦ d u.1 j) u₀ := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιIneq ↦ ℝ) j).contDiff.contDiffAt.comp θ₀
      hd).comp u₀ contDiffAt_fst
  have hπz : ∀ k : ι, ContDiffAt ℝ 1 (fun u : Θ × MixedState ι ιEq ιIneq ↦ u.2.1 k) u₀ :=
    fun k ↦ ((ContinuousLinearMap.proj k).comp πz).contDiff.contDiffAt
  have hπlam : ∀ l : ιEq, ContDiffAt ℝ 1 (fun u : Θ × MixedState ι ιEq ιIneq ↦ u.2.2.1 l) u₀ :=
    fun l ↦ ((ContinuousLinearMap.proj l).comp πlam).contDiff.contDiffAt
  have hπmu : ∀ j : ιIneq, ContDiffAt ℝ 1 (fun u : Θ × MixedState ι ιEq ιIneq ↦ u.2.2.2 j) u₀ :=
    fun j ↦ ((ContinuousLinearMap.proj j).comp πmu).contDiff.contDiffAt
  refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun i ↦ ?_)
    (ContDiffAt.prodMk (contDiffAt_pi.mpr fun l ↦ ?_) (contDiffAt_pi.mpr fun j ↦ ?_))
  · exact (((hqi i).add (ContDiffAt.sum fun k _ ↦ (hPik i k).mul (hπz k))).add
      (ContDiffAt.sum fun l _ ↦ (hAlk l i).mul (hπlam l))).add
      (ContDiffAt.sum fun j _ ↦ (hCjk j i).mul (hπmu j))
  · exact (ContDiffAt.sum fun k _ ↦ (hAlk l k).mul (hπz k)).sub (hbl l)
  · exact (hπmu j).mul ((ContDiffAt.sum fun k _ ↦ (hCjk j k).mul (hπz k)).sub (hdj j))

omit [CompleteSpace Θ] in
private lemma isInvertible_mixedQPKKTMapDeriv_inr {P₀ : Matrix ι ι ℝ}
    {q₀ : ι → ℝ} {A₀ : Matrix ιEq ι ℝ} {b₀ : ιEq → ℝ} {C₀ : Matrix ιIneq ι ℝ} {d₀ : ιIneq → ℝ}
    {z₀ : ι → ℝ} {lam₀ : ιEq → ℝ} {mu₀ : ιIneq → ℝ}
    (hnd : IsNondegenerateMixedQPKKT P₀ q₀ A₀ b₀ C₀ d₀ z₀ lam₀ mu₀)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ)) :
    (mixedQPKKTMapDeriv P₀ A₀ C₀ d₀ z₀ lam₀ mu₀ dP dq dA db dC dd ∘L
      ContinuousLinearMap.inr ℝ Θ (MixedState ι ιEq ιIneq)).IsInvertible := by
  classical
  let L₂ := mixedQPKKTMapDeriv P₀ A₀ C₀ d₀ z₀ lam₀ mu₀ dP dq dA db dC dd ∘L
    ContinuousLinearMap.inr ℝ Θ (MixedState ι ιEq ιIneq)
  have hL₂_eval : ∀ w : MixedState ι ιEq ιIneq,
      Sum.elim (L₂ w).1 (Sum.elim (L₂ w).2.1 (L₂ w).2.2) =
        fullKKTMatrix P₀ A₀ C₀ d₀ z₀ mu₀ *ᵥ Sum.elim w.1 (Sum.elim w.2.1 w.2.2) := fun w ↦ by
    have hw : L₂ w = mixedQPKKTMapDeriv P₀ A₀ C₀ d₀ z₀ lam₀ mu₀ dP dq dA db dC dd (0, w) := rfl
    rw [hw, mixedQPKKTMapDeriv_apply]
    ext (i | l | j)
    · simp [add_assoc]
    · simp
    · simp [add_comm]
  have hinj : Function.Injective L₂ := fun w₁ w₂ hw ↦ by
    have hmul_eq : fullKKTMatrix P₀ A₀ C₀ d₀ z₀ mu₀ *ᵥ Sum.elim w₁.1 (Sum.elim w₁.2.1 w₁.2.2) =
        fullKKTMatrix P₀ A₀ C₀ d₀ z₀ mu₀ *ᵥ Sum.elim w₂.1 (Sum.elim w₂.2.1 w₂.2.2) := by
      rw [← hL₂_eval w₁, ← hL₂_eval w₂, hw]
    have hsum := mulVec_fullKKTMatrix_injective_of_isNondegenerate hnd hmul_eq
    exact Prod.ext (funext fun i ↦ congr_fun hsum (Sum.inl i))
      (Prod.ext (funext fun l ↦ congr_fun hsum (Sum.inr (Sum.inl l)))
        (funext fun j ↦ congr_fun hsum (Sum.inr (Sum.inr j))))
  exact ⟨ContinuousLinearEquiv.ofBijective L₂ (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj)), rfl⟩

/-- **Parametric mixed-QP sensitivity and active-set persistence (`sect:opt_sens`)**:
around a nondegenerate mixed KKT point `(z₀, lam₀, mu₀)` at `θ₀` on any complete real normed
parameter space `Θ`, if `P, q, A, b, C, d` are strictly Fréchet differentiable at `θ₀` and
`P θ` is symmetric near `θ₀`, there exist primal-dual solution maps `(zStar, lamStar, muStar)`
strictly Fréchet differentiable at `θ₀` through `(z₀, lam₀, mu₀)` preserving `mixedQPActiveSet`,
remaining nondegenerate KKT solutions with `zStar θ = mixedQPMinimizer ... θ` near `θ₀`, and
satisfying the full implicit KKT derivative system (`eqn:full_derivative`). -/
theorem exists_eventually_isNondegenerateMixedQPKKT_and_hasStrictFDerivAt [DecidableEq ιIneq]
    {P : Θ → Matrix ι ι ℝ} {q : Θ → (ι → ℝ)} {A : Θ → Matrix ιEq ι ℝ} {b : Θ → (ιEq → ℝ)}
    {C : Θ → Matrix ιIneq ι ℝ} {d : Θ → (ιIneq → ℝ)}
    {θ₀ : Θ} {z₀ : ι → ℝ} {lam₀ : ιEq → ℝ} {mu₀ : ιIneq → ℝ}
    {dP : Θ →L[ℝ] Matrix ι ι ℝ} {dq : Θ →L[ℝ] (ι → ℝ)} {dA : Θ →L[ℝ] Matrix ιEq ι ℝ}
    {db : Θ →L[ℝ] (ιEq → ℝ)} {dC : Θ →L[ℝ] Matrix ιIneq ι ℝ} {dd : Θ →L[ℝ] (ιIneq → ℝ)}
    (hnd : IsNondegenerateMixedQPKKT (P θ₀) (q θ₀) (A θ₀) (b θ₀) (C θ₀) (d θ₀) z₀ lam₀ mu₀)
    (hsym : ∀ᶠ θ in 𝓝 θ₀, (P θ).IsSymm)
    (hP : HasStrictFDerivAt P dP θ₀) (hq : HasStrictFDerivAt q dq θ₀)
    (hA : HasStrictFDerivAt A dA θ₀) (hb : HasStrictFDerivAt b db θ₀)
    (hC : HasStrictFDerivAt C dC θ₀) (hd : HasStrictFDerivAt d dd θ₀) :
    ∃ (zStar : Θ → (ι → ℝ)) (lamStar : Θ → (ιEq → ℝ)) (muStar : Θ → (ιIneq → ℝ))
      (dz : Θ →L[ℝ] (ι → ℝ)) (dlam : Θ →L[ℝ] (ιEq → ℝ)) (dmu : Θ →L[ℝ] (ιIneq → ℝ)),
      zStar θ₀ = z₀ ∧ lamStar θ₀ = lam₀ ∧ muStar θ₀ = mu₀ ∧
      HasStrictFDerivAt zStar dz θ₀ ∧ HasStrictFDerivAt lamStar dlam θ₀ ∧
      HasStrictFDerivAt muStar dmu θ₀ ∧
      (∀ᶠ θ in 𝓝 θ₀,
        mixedQPActiveSet (C θ) (d θ) (zStar θ) = mixedQPActiveSet (C θ₀) (d θ₀) z₀ ∧
        IsNondegenerateMixedQPKKT (P θ) (q θ) (A θ) (b θ) (C θ) (d θ)
          (zStar θ) (lamStar θ) (muStar θ) ∧
        zStar θ = mixedQPMinimizer (P θ) (q θ) (A θ) (b θ) (C θ) (d θ)) ∧
      (∀ v : Θ,
        fullKKTMatrix (P θ₀) (A θ₀) (C θ₀) (d θ₀) z₀ mu₀ *ᵥ
            Sum.elim (dz v) (Sum.elim (dlam v) (dmu v)) =
          fullKKTRhs z₀ lam₀ mu₀ (dP v) (dq v) (dA v) (db v) (dC v) (dd v)) := by
  have hdf := hasStrictFDerivAt_mixedQPKKTMap (z₀ := z₀) (lam₀ := lam₀) (mu₀ := mu₀)
    hP hq hA hb hC hd
  have hif₂ := isInvertible_mixedQPKKTMapDeriv_inr hnd dP dq dA db dC dd
  let L₂ := mixedQPKKTMapDeriv (P θ₀) (A θ₀) (C θ₀) (d θ₀) z₀ lam₀ mu₀ dP dq dA db dC dd ∘L
    ContinuousLinearMap.inr ℝ Θ (MixedState ι ιEq ιIneq)
  let L₁ := mixedQPKKTMapDeriv (P θ₀) (A θ₀) (C θ₀) (d θ₀) z₀ lam₀ mu₀ dP dq dA db dC dd ∘L
    ContinuousLinearMap.inl ℝ Θ (MixedState ι ιEq ιIneq)
  let ψ : Θ → MixedState ι ιEq ιIneq := hdf.implicitFunctionOfProdDomain hif₂
  let Dψ : Θ →L[ℝ] MixedState ι ιEq ιIneq := -L₂.inverse ∘L L₁
  have hψ_strict : HasStrictFDerivAt ψ Dψ θ₀ :=
    hdf.hasStrictFDerivAt_implicitFunctionOfProdDomain hif₂
  have hψ₀ : ψ θ₀ = (z₀, (lam₀, mu₀)) :=
    (hdf.eventually_apply_eq_iff_implicitFunctionOfProdDomain hif₂).self_of_nhds.mp rfl
  have hfu₀ : mixedQPKKTMap P q A b C d (θ₀, (z₀, (lam₀, mu₀))) = (0, (0, 0)) :=
    Prod.ext (by
      have hs := hnd.isMixedQPKKT.stationarity
      ext i; have hi := congr_fun hs i; simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
      simp only [mixedQPKKTMap, Pi.add_apply]; linarith)
      (Prod.ext (sub_eq_zero.mpr hnd.isMixedQPKKT.feasible.eq_feasible)
        (funext hnd.isMixedQPKKT.comp_slack))
  have heq_zero : ∀ᶠ θ in 𝓝 θ₀, mixedQPKKTMap P q A b C d (θ, ψ θ) = (0, (0, 0)) :=
    (hdf.eventually_apply_implicitFunctionOfProdDomain hif₂).mono fun _ hθ ↦ hθ.trans hfu₀
  let zStar : Θ → (ι → ℝ) := fun θ ↦ (ψ θ).1
  let lamStar : Θ → (ιEq → ℝ) := fun θ ↦ (ψ θ).2.1
  let muStar : Θ → (ιIneq → ℝ) := fun θ ↦ (ψ θ).2.2
  let dz : Θ →L[ℝ] (ι → ℝ) :=
    (ContinuousLinearMap.fst ℝ (ι → ℝ) ((ιEq → ℝ) × (ιIneq → ℝ))).comp Dψ
  let ddual : Θ →L[ℝ] (ιEq → ℝ) × (ιIneq → ℝ) :=
    (ContinuousLinearMap.snd ℝ (ι → ℝ) ((ιEq → ℝ) × (ιIneq → ℝ))).comp Dψ
  let dlam : Θ →L[ℝ] (ιEq → ℝ) := (ContinuousLinearMap.fst ℝ (ιEq → ℝ) (ιIneq → ℝ)).comp ddual
  let dmu : Θ →L[ℝ] (ιIneq → ℝ) := (ContinuousLinearMap.snd ℝ (ιEq → ℝ) (ιIneq → ℝ)).comp ddual
  have hz₀ : zStar θ₀ = z₀ := congrArg Prod.fst hψ₀
  have hlam₀ : lamStar θ₀ = lam₀ := congrArg (fun x ↦ x.2.1) hψ₀
  have hmu₀ : muStar θ₀ = mu₀ := congrArg (fun x ↦ x.2.2) hψ₀
  have hdz : HasStrictFDerivAt zStar dz θ₀ := hψ_strict.fst
  have hdlam : HasStrictFDerivAt lamStar dlam θ₀ := hψ_strict.snd.fst
  have hdmu : HasStrictFDerivAt muStar dmu θ₀ := hψ_strict.snd.snd
  have hpos_mu : ∀ᶠ θ in 𝓝 θ₀, ∀ j ∈ mixedQPActiveSet (C θ₀) (d θ₀) z₀, 0 < muStar θ j :=
    Filter.eventually_all.mpr fun j ↦ by
      by_cases hj : j ∈ mixedQPActiveSet (C θ₀) (d θ₀) z₀
      · have hc : ContinuousAt (fun θ ↦ muStar θ j) θ₀ :=
          (continuous_apply j).continuousAt.comp hdmu.continuousAt
        have hpos₀ : 0 < muStar θ₀ j := by
          rw [hmu₀]
          exact hasMixedQPStrictComplementarity_iff.mp hnd.hasStrictComplementarity j hj
        filter_upwards [hc.eventually (Ioi_mem_nhds hpos₀)] with θ hθ _ using hθ
      · exact Eventually.of_forall fun _ hmem ↦ absurd hmem hj
  have hneg_slack : ∀ᶠ θ in 𝓝 θ₀, ∀ j : ιIneq, j ∉ mixedQPActiveSet (C θ₀) (d θ₀) z₀ →
      (C θ *ᵥ zStar θ) j < d θ j :=
    Filter.eventually_all.mpr fun j ↦ by
      by_cases hj : j ∈ mixedQPActiveSet (C θ₀) (d θ₀) z₀
      · exact Eventually.of_forall fun _ hnot ↦ absurd hj hnot
      · have hdC : DifferentiableAt ℝ (fun θ ↦ (C θ *ᵥ zStar θ) j) θ₀ := by
          have h1 : ∀ k : ι, HasFDerivAt (fun θ ↦ C θ j k) ((matrixEntryCLM j k).comp dC) θ₀ :=
            fun k ↦ (matrixEntryCLM j k).hasFDerivAt.comp θ₀ hC.hasFDerivAt
          have h2 : ∀ k : ι, HasFDerivAt (fun θ ↦ zStar θ k)
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k).comp dz) θ₀ :=
            fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k).hasFDerivAt.comp
              θ₀ hdz.hasFDerivAt
          exact ((HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
            (h1 k).mul (h2 k)).congr_of_eventuallyEq
            (Eventually.of_forall fun θ ↦ rfl)).differentiableAt
        have hc : ContinuousAt (fun θ ↦ (C θ *ᵥ zStar θ) j - d θ j) θ₀ :=
          hdC.continuousAt.sub ((continuous_apply j).continuousAt.comp hd.continuousAt)
        have hlt₀ : (C θ₀ *ᵥ zStar θ₀) j - d θ₀ j < 0 := by
          rw [hz₀]
          exact sub_neg.mpr (lt_of_isMixedQPFeasible_of_notMem_active hnd.isMixedQPKKT.feasible hj)
        filter_upwards [hc.eventually (Iio_mem_nhds hlt₀)] with θ hθ _
        exact sub_neg.mp hθ
  have hposDef_ev := Optimization.eventually_posDef_of_isSymm hnd.posDef hP.continuousAt hsym
  let J₀ := mixedQPActiveFinset (C θ₀) (d θ₀) z₀
  have hli_ev : ∀ᶠ θ in 𝓝 θ₀, HasMixedQPSubsetLICQ (A θ) (C θ) (J₀ : Set ιIneq) := by
    let M : Θ → Matrix (ιEq ⊕ ↥(J₀ : Set ιIneq)) ι ℝ := fun θ ↦
      Matrix.of (Sum.elim (fun i ↦ A θ i) (fun j ↦ C θ j.1))
    have hstacked_li :
        LinearIndependent ℝ (fun s : (Set.univ : Set (ιEq ⊕ ↥(J₀ : Set ιIneq))) ↦ M θ₀ s.1) := by
      have h0 := hnd.hasLICQ
      rw [hasMixedQPActiveLICQ_iff, ← coe_mixedQPActiveFinset (C θ₀) (d θ₀) z₀,
        hasMixedQPSubsetLICQ_iff] at h0
      exact h0.comp Subtype.val Subtype.val_injective
    have hcont_M : ContinuousAt M θ₀ := by
      refine continuousAt_pi.mpr fun s ↦ ?_
      rcases s with i | j
      · exact (continuous_apply i).continuousAt.comp hA.continuousAt
      · exact (continuous_apply j.1).continuousAt.comp hC.continuousAt
    filter_upwards [Optimization.eventually_linearIndependent_rows hstacked_li hcont_M] with θ hθ
    rw [hasMixedQPSubsetLICQ_iff]
    exact hθ.comp (Equiv.Set.univ _).symm (Equiv.Set.univ _).symm.injective
  have hloc : ∀ᶠ θ in 𝓝 θ₀,
      mixedQPActiveSet (C θ) (d θ) (zStar θ) = mixedQPActiveSet (C θ₀) (d θ₀) z₀ ∧
      IsNondegenerateMixedQPKKT (P θ) (q θ) (A θ) (b θ) (C θ) (d θ)
        (zStar θ) (lamStar θ) (muStar θ) ∧
      zStar θ = mixedQPMinimizer (P θ) (q θ) (A θ) (b θ) (C θ) (d θ) := by
    filter_upwards [heq_zero, hpos_mu, hneg_slack, hposDef_ev, hli_ev] with
      θ hzero hpm hns hpd hli
    have hstat : P θ *ᵥ zStar θ + q θ + (A θ)ᵀ *ᵥ lamStar θ + (C θ)ᵀ *ᵥ muStar θ = 0 := by
      have hs := congrArg Prod.fst hzero
      ext i
      have hi := congr_fun hs i
      simp only [mixedQPKKTMap, Pi.add_apply, Pi.zero_apply] at hi ⊢
      linarith
    have hEq : A θ *ᵥ zStar θ = b θ := sub_eq_zero.mp (congrArg (fun x ↦ x.2.1) hzero)
    have hcomp : ∀ j : ιIneq, muStar θ j * ((C θ *ᵥ zStar θ) j - d θ j) = 0 :=
      fun j ↦ congr_fun (congrArg (fun x ↦ x.2.2) hzero) j
    have hact_eq : mixedQPActiveSet (C θ) (d θ) (zStar θ) =
        mixedQPActiveSet (C θ₀) (d θ₀) z₀ := by
      ext j
      refine ⟨fun hj ↦ by_contra fun hj₀ ↦ (hns j hj₀).ne (mem_mixedQPActiveSet_iff.mp hj),
        fun hj₀ ↦ mem_mixedQPActiveSet_iff.mpr ?_⟩
      exact sub_eq_zero.mp ((mul_eq_zero.mp (hcomp j)).resolve_left (hpm j hj₀).ne')
    have hfeas : IsMixedQPFeasible (A θ) (b θ) (C θ) (d θ) (zStar θ) := by
      rw [isMixedQPFeasible_iff, Optimization.isQPFeasible_iff]
      refine ⟨hEq, fun j ↦ ?_⟩
      by_cases hj₀ : j ∈ mixedQPActiveSet (C θ₀) (d θ₀) z₀
      · have hj : j ∈ mixedQPActiveSet (C θ) (d θ) (zStar θ) := by rwa [hact_eq]
        exact le_of_eq (mem_mixedQPActiveSet_iff.mp hj)
      · exact (hns j hj₀).le
    have hmu_nn : ∀ j : ιIneq, 0 ≤ muStar θ j := fun j ↦ by
      by_cases hj₀ : j ∈ mixedQPActiveSet (C θ₀) (d θ₀) z₀
      · exact (hpm j hj₀).le
      · exact le_of_eq ((mul_eq_zero.mp (hcomp j)).resolve_right
          (sub_ne_zero.mpr (hns j hj₀).ne)).symm
    have hkkt : IsMixedQPKKT (P θ) (q θ) (A θ) (b θ) (C θ) (d θ)
        (zStar θ) (lamStar θ) (muStar θ) :=
      isMixedQPKKT_iff.mpr ⟨hfeas, hmu_nn, hcomp, hstat⟩
    have hlicqθ : HasMixedQPActiveLICQ (A θ) (C θ) (d θ) (zStar θ) := by
      rwa [hasMixedQPActiveLICQ_iff, hact_eq, ← coe_mixedQPActiveFinset (C θ₀) (d θ₀) z₀]
    have hscθ : HasMixedQPStrictComplementarity (C θ) (d θ) (zStar θ) (muStar θ) := by
      rwa [hasMixedQPStrictComplementarity_iff, hact_eq]
    have hndθ : IsNondegenerateMixedQPKKT (P θ) (q θ) (A θ) (b θ) (C θ) (d θ)
        (zStar θ) (lamStar θ) (muStar θ) :=
      isNondegenerateMixedQPKKT_iff.mpr ⟨hpd, hkkt, hlicqθ, hscθ⟩
    exact ⟨hact_eq, hndθ, eq_mixedQPMinimizer_of_isMixedQPKKT hpd hkkt⟩
  refine ⟨zStar, lamStar, muStar, dz, dlam, dmu, hz₀, hlam₀, hmu₀, hdz, hdlam, hdmu, hloc,
    fun v ↦ ?_⟩
  have hlin : L₂ (Dψ v) = -(L₁ v) := by
    have hd : Dψ v = -(L₂.inverse (L₁ v)) := rfl
    rw [hd, map_neg]
    exact neg_inj.mpr ((hif₂.inverse_apply_eq).mp rfl).symm
  have hL₂_v : L₂ (Dψ v) = mixedQPKKTMapDeriv (P θ₀) (A θ₀) (C θ₀) (d θ₀) z₀ lam₀ mu₀
      dP dq dA db dC dd (0, (dz v, (dlam v, dmu v))) := rfl
  have hL₁_v : L₁ v = mixedQPKKTMapDeriv (P θ₀) (A θ₀) (C θ₀) (d θ₀) z₀ lam₀ mu₀
      dP dq dA db dC dd (v, (0, (0, 0))) := rfl
  rw [hL₂_v, hL₁_v, mixedQPKKTMapDeriv_apply, mixedQPKKTMapDeriv_apply] at hlin
  ext (i | l | j)
  · have hi := congr_fun (congrArg Prod.fst hlin) i
    change (dq 0 + dP 0 *ᵥ z₀ + P θ₀ *ᵥ dz v + (dA 0)ᵀ *ᵥ lam₀ + (A θ₀)ᵀ *ᵥ dlam v +
        (dC 0)ᵀ *ᵥ mu₀ + (C θ₀)ᵀ *ᵥ dmu v) i =
      -((dq v + dP v *ᵥ z₀ + P θ₀ *ᵥ 0 + (dA v)ᵀ *ᵥ lam₀ + (A θ₀)ᵀ *ᵥ 0 +
        (dC v)ᵀ *ᵥ mu₀ + (C θ₀)ᵀ *ᵥ 0) i) at hi
    simp only [map_zero, zero_mulVec, mulVec_zero, transpose_zero, add_zero, zero_add,
      Pi.add_apply, Pi.zero_apply] at hi
    rw [mulVec_fullKKTMatrix_inl, fullKKTRhs_inl]
    simp only [Pi.add_apply] at hi ⊢
    linarith
  · have hl := congr_fun (congrArg (fun x ↦ x.2.1) hlin) l
    change (dA 0 *ᵥ z₀ + A θ₀ *ᵥ dz v - db 0) l = -((dA v *ᵥ z₀ + A θ₀ *ᵥ 0 - db v) l) at hl
    simp only [map_zero, zero_mulVec, mulVec_zero, zero_add, add_zero, Pi.zero_apply, sub_zero,
      Pi.sub_apply] at hl
    rw [mulVec_fullKKTMatrix_inr_inl, fullKKTRhs_inr_inl]
    linarith
  · have hj := congr_fun (congrArg (fun x ↦ x.2.2) hlin) j
    change ((C θ₀ *ᵥ z₀) j - d θ₀ j) * dmu v j +
        mu₀ j * ((dC 0 *ᵥ z₀) j + (C θ₀ *ᵥ dz v) j - dd 0 j) =
      -(((C θ₀ *ᵥ z₀) j - d θ₀ j) * (0 : ιIneq → ℝ) j +
        mu₀ j * ((dC v *ᵥ z₀) j + (C θ₀ *ᵥ 0) j - dd v j)) at hj
    simp only [map_zero, zero_mulVec, mulVec_zero, Pi.zero_apply, mul_zero, zero_add, add_zero,
      sub_zero] at hj
    rw [mulVec_fullKKTMatrix_inr_inr, fullKKTRhs_inr_inr]
    linarith

end MixedKKTImplicit

/-! ### 4. Theorem 1 (`thm:explicit_diff`): Local Equivalence, Explicit Form, and Derivatives -/

section Theorem1ExplicitDiff

variable {Θ ι ιEq ιIneq : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [CompleteSpace Θ]
  [Fintype ι] [Fintype ιEq] [Fintype ιIneq]

/-- **Theorem 1 (`thm:explicit_diff`, `sections/method.tex:30-74`,
`sections/appendix.tex:107-154`)**: around any nondegenerate strictly convex mixed QP KKT point
`(z₀, lam₀, mu₀)` at `θ₀` with active set `J₀ = mixedQPActiveFinset (C θ₀) (d θ₀) z₀`, there exist
primal-dual solution maps `(zStar, lamStar, muStar)` such that near `θ₀`:
1. the active set is constant (`mixedQPActiveFinset (C θ) (d θ) (zStar θ) = J₀`);
2. `eqn:QP` and `eqn:rQP` are locally equivalent (`IsMixedQPPrimalOpt ↔ IsReducedEqQPPrimalOpt`);
3. the reduced KKT matrix `K_{J₀}(θ)` is invertible (`IsUnit`) and
   `(zStar θ, lamStar θ, muStar|_{J₀} θ)` admits the explicit closed form `eqn:explicit_soln`:
   `ζ_{J₀}(θ) = K_{J₀}(θ)⁻¹ v_{J₀}(θ)`;
4. explicitly differentiating `K_{J₀}(θ)⁻¹ v_{J₀}(θ)` (`eqn:explicit_diff_derivation`) yields
   strict Fréchet differentiability with exact derivative `mixedQPReducedFDeriv`
   (`eqn:explicit_diff`). -/
theorem exists_eventually_reducedEq_equiv_and_explicit_soln [DecidableEq ι] [DecidableEq ιEq]
    [DecidableEq ιIneq]
    {P : Θ → Matrix ι ι ℝ} {q : Θ → (ι → ℝ)} {A : Θ → Matrix ιEq ι ℝ} {b : Θ → (ιEq → ℝ)}
    {C : Θ → Matrix ιIneq ι ℝ} {d : Θ → (ιIneq → ℝ)}
    {θ₀ : Θ} {z₀ : ι → ℝ} {lam₀ : ιEq → ℝ} {mu₀ : ιIneq → ℝ}
    {dP : Θ →L[ℝ] Matrix ι ι ℝ} {dq : Θ →L[ℝ] (ι → ℝ)} {dA : Θ →L[ℝ] Matrix ιEq ι ℝ}
    {db : Θ →L[ℝ] (ιEq → ℝ)} {dC : Θ →L[ℝ] Matrix ιIneq ι ℝ} {dd : Θ →L[ℝ] (ιIneq → ℝ)}
    (hnd : IsNondegenerateMixedQPKKT (P θ₀) (q θ₀) (A θ₀) (b θ₀) (C θ₀) (d θ₀) z₀ lam₀ mu₀)
    (hsym : ∀ᶠ θ in 𝓝 θ₀, (P θ).IsSymm)
    (hP : HasStrictFDerivAt P dP θ₀) (hq : HasStrictFDerivAt q dq θ₀)
    (hA : HasStrictFDerivAt A dA θ₀) (hb : HasStrictFDerivAt b db θ₀)
    (hC : HasStrictFDerivAt C dC θ₀) (hd : HasStrictFDerivAt d dd θ₀) :
    let J₀ := mixedQPActiveFinset (C θ₀) (d θ₀) z₀
    let muJ₀ := restrictActiveDual J₀ mu₀
    ∃ (zStar : Θ → (ι → ℝ)) (lamStar : Θ → (ιEq → ℝ)) (muStar : Θ → (ιIneq → ℝ)),
      zStar θ₀ = z₀ ∧ lamStar θ₀ = lam₀ ∧ muStar θ₀ = mu₀ ∧
      (∀ᶠ θ in 𝓝 θ₀,
        mixedQPActiveFinset (C θ) (d θ) (zStar θ) = J₀ ∧
        IsNondegenerateMixedQPKKT (P θ) (q θ) (A θ) (b θ) (C θ) (d θ)
          (zStar θ) (lamStar θ) (muStar θ) ∧
        zStar θ = mixedQPMinimizer (P θ) (q θ) (A θ) (b θ) (C θ) (d θ) ∧
        (∀ z : ι → ℝ,
          IsMixedQPPrimalOpt (P θ) (q θ) (A θ) (b θ) (C θ) (d θ) z ↔
            IsReducedEqQPPrimalOpt (P θ) (q θ) (A θ) (b θ) (C θ) (d θ) J₀ z) ∧
        IsUnit (reducedKKTMatrix (P θ) (A θ) (C θ) J₀) ∧
        Sum.elim (zStar θ) (Sum.elim (lamStar θ) (restrictActiveDual J₀ (muStar θ))) =
          (reducedKKTMatrix (P θ) (A θ) (C θ) J₀)⁻¹ *ᵥ
            reducedKKTRhs (q θ) (b θ) (d θ) J₀) ∧
      HasStrictFDerivAt
        (fun θ ↦ Sum.elim (zStar θ) (Sum.elim (lamStar θ) (restrictActiveDual J₀ (muStar θ))))
        (mixedQPReducedFDeriv (P θ₀) (A θ₀) (C θ₀) J₀ z₀ lam₀ muJ₀ dP dq dA db dC dd) θ₀ ∧
      HasStrictFDerivAt zStar
        (mixedQPPrimalFDeriv (P θ₀) (A θ₀) (C θ₀) J₀ z₀ lam₀ muJ₀ dP dq dA db dC dd) θ₀ ∧
      HasStrictFDerivAt lamStar
        (mixedQPLamFDeriv (P θ₀) (A θ₀) (C θ₀) J₀ z₀ lam₀ muJ₀ dP dq dA db dC dd) θ₀ ∧
      HasStrictFDerivAt muStar
        (mixedQPMuFDeriv (P θ₀) (A θ₀) (C θ₀) J₀ z₀ lam₀ muJ₀ dP dq dA db dC dd) θ₀ := by
  intro J₀ muJ₀
  obtain ⟨zStar, lamStar, muStar, _, _, _, hz₀, hlam₀, hmu₀, _, _, _, hloc, _⟩ :=
    exists_eventually_isNondegenerateMixedQPKKT_and_hasStrictFDerivAt
      hnd hsym hP hq hA hb hC hd
  have hloc' : ∀ᶠ θ in 𝓝 θ₀,
      mixedQPActiveFinset (C θ) (d θ) (zStar θ) = J₀ ∧
      IsNondegenerateMixedQPKKT (P θ) (q θ) (A θ) (b θ) (C θ) (d θ)
        (zStar θ) (lamStar θ) (muStar θ) ∧
      zStar θ = mixedQPMinimizer (P θ) (q θ) (A θ) (b θ) (C θ) (d θ) ∧
      (∀ z : ι → ℝ,
        IsMixedQPPrimalOpt (P θ) (q θ) (A θ) (b θ) (C θ) (d θ) z ↔
          IsReducedEqQPPrimalOpt (P θ) (q θ) (A θ) (b θ) (C θ) (d θ) J₀ z) ∧
      IsUnit (reducedKKTMatrix (P θ) (A θ) (C θ) J₀) ∧
      Sum.elim (zStar θ) (Sum.elim (lamStar θ) (restrictActiveDual J₀ (muStar θ))) =
        (reducedKKTMatrix (P θ) (A θ) (C θ) J₀)⁻¹ *ᵥ
          reducedKKTRhs (q θ) (b θ) (d θ) J₀ := by
    filter_upwards [hloc] with θ ⟨hact, hndθ, hminθ⟩
    have hfin_eq : mixedQPActiveFinset (C θ) (d θ) (zStar θ) = J₀ := by
      apply Finset.coe_injective
      rw [coe_mixedQPActiveFinset, coe_mixedQPActiveFinset, hact]
    have hequiv : ∀ z : ι → ℝ,
        IsMixedQPPrimalOpt (P θ) (q θ) (A θ) (b θ) (C θ) (d θ) z ↔
          IsReducedEqQPPrimalOpt (P θ) (q θ) (A θ) (b θ) (C θ) (d θ) J₀ z := fun z ↦ by
      rw [← hfin_eq]
      exact isMixedQPPrimalOpt_iff_isReducedEqQPPrimalOpt hndθ.posDef hndθ.isMixedQPKKT z
    have hlicqθ : HasMixedQPSubsetLICQ (A θ) (C θ) (J₀ : Set ιIneq) := by
      have h0 := hndθ.hasLICQ
      rwa [hasMixedQPActiveLICQ_iff, ← coe_mixedQPActiveFinset (C θ) (d θ) (zStar θ),
        hfin_eq] at h0
    have hunitθ : IsUnit (reducedKKTMatrix (P θ) (A θ) (C θ) J₀) :=
      isUnit_reducedKKTMatrix hndθ.posDef (A θ) (C θ) J₀ hlicqθ
    have hred_kkt : IsReducedEqQPKKT (P θ) (q θ) (A θ) (b θ) (C θ) (d θ) J₀
        (zStar θ) (lamStar θ) (restrictActiveDual J₀ (muStar θ)) := by
      rw [← hfin_eq]
      exact hndθ.isMixedQPKKT.to_reducedEqQPKKT
    have hsolθ : Sum.elim (zStar θ) (Sum.elim (lamStar θ) (restrictActiveDual J₀ (muStar θ))) =
        (reducedKKTMatrix (P θ) (A θ) (C θ) J₀)⁻¹ *ᵥ
          reducedKKTRhs (q θ) (b θ) (d θ) J₀ :=
      (reducedEqQPKKT_iff_inv_mulVec hunitθ (zStar θ) (lamStar θ)
        (restrictActiveDual J₀ (muStar θ))).mp hred_kkt
    exact ⟨hfin_eq, hndθ, hminθ, hequiv, hunitθ, hsolθ⟩
  have hunit₀ : IsUnit (reducedKKTMatrix (P θ₀) (A θ₀) (C θ₀) J₀) :=
    isUnit_reducedKKTMatrix hnd.posDef (A θ₀) (C θ₀) J₀ (by
      simpa [J₀, coe_mixedQPActiveFinset] using hnd.hasLICQ)
  have hsol₀ : Sum.elim z₀ (Sum.elim lam₀ muJ₀) =
      (reducedKKTMatrix (P θ₀) (A θ₀) (C θ₀) J₀)⁻¹ *ᵥ
        reducedKKTRhs (q θ₀) (b θ₀) (d θ₀) J₀ :=
    (reducedEqQPKKT_iff_inv_mulVec hunit₀ z₀ lam₀ muJ₀).mp hnd.isMixedQPKKT.to_reducedEqQPKKT
  have hK_strict : HasStrictFDerivAt (fun θ ↦ reducedKKTMatrix (P θ) (A θ) (C θ) J₀)
      ((reducedKKTFromTupleCLM J₀).comp (dP.prod (dA.prod dC))) θ₀ := by
    have hfun : (fun θ ↦ reducedKKTMatrix (P θ) (A θ) (C θ) J₀) =
        fun θ ↦ (reducedKKTFromTupleCLM J₀) (P θ, (A θ, C θ)) :=
      funext fun θ ↦ (reducedKKTFromTupleCLM_apply J₀ (P θ) (A θ) (C θ)).symm
    rw [hfun]
    exact (reducedKKTFromTupleCLM J₀).hasStrictFDerivAt.comp θ₀ (hP.prodMk (hA.prodMk hC))
  have hv_strict : HasStrictFDerivAt (fun θ ↦ reducedKKTRhs (q θ) (b θ) (d θ) J₀)
      ((reducedKKTRhsFromTupleCLM J₀).comp (dq.prod (db.prod dd))) θ₀ := by
    have hfun : (fun θ ↦ reducedKKTRhs (q θ) (b θ) (d θ) J₀) =
        fun θ ↦ (reducedKKTRhsFromTupleCLM J₀) (q θ, (b θ, d θ)) :=
      funext fun θ ↦ (reducedKKTRhsFromTupleCLM_apply J₀ (q θ) (b θ) (d θ)).symm
    rw [hfun]
    exact (reducedKKTRhsFromTupleCLM J₀).hasStrictFDerivAt.comp θ₀ (hq.prodMk (hb.prodMk hd))
  have hinv_strict := hasStrictFDerivAt_matrix_inv_mulVec hunit₀ hK_strict hv_strict
  have hderiv_eq :
      (mulVecCLM (reducedKKTMatrix (P θ₀) (A θ₀) (C θ₀) J₀)⁻¹).comp
        ((reducedKKTRhsFromTupleCLM J₀).comp (dq.prod (db.prod dd)) -
          (mulVecAtCLM ((reducedKKTMatrix (P θ₀) (A θ₀) (C θ₀) J₀)⁻¹ *ᵥ
            reducedKKTRhs (q θ₀) (b θ₀) (d θ₀) J₀)).comp
            ((reducedKKTFromTupleCLM J₀).comp (dP.prod (dA.prod dC)))) =
        mixedQPReducedFDeriv (P θ₀) (A θ₀) (C θ₀) J₀ z₀ lam₀ muJ₀ dP dq dA db dC dd := by
    rw [← hsol₀]; rfl
  rw [hderiv_eq] at hinv_strict
  have hred_strict : HasStrictFDerivAt
      (fun θ ↦ Sum.elim (zStar θ) (Sum.elim (lamStar θ) (restrictActiveDual J₀ (muStar θ))))
      (mixedQPReducedFDeriv (P θ₀) (A θ₀) (C θ₀) J₀ z₀ lam₀ muJ₀ dP dq dA db dC dd) θ₀ :=
    hinv_strict.congr_of_eventuallyEq (hloc'.mono fun _ hθ ↦ hθ.2.2.2.2.2.symm)
  let πz : (ι ⊕ (ιEq ⊕ ↥J₀) → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i : ι ↦ ContinuousLinearMap.proj (Sum.inl i)
  let πlam : (ι ⊕ (ιEq ⊕ ↥J₀) → ℝ) →L[ℝ] (ιEq → ℝ) :=
    ContinuousLinearMap.pi fun i : ιEq ↦ ContinuousLinearMap.proj (Sum.inr (Sum.inl i))
  let πmuJ : (ι ⊕ (ιEq ⊕ ↥J₀) → ℝ) →L[ℝ] (↥J₀ → ℝ) :=
    ContinuousLinearMap.pi fun j : ↥J₀ ↦ ContinuousLinearMap.proj (Sum.inr (Sum.inr j))
  let extCLM : (↥J₀ → ℝ) →L[ℝ] (ιIneq → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := extendActiveDual J₀
        map_add' := fun u w ↦ by ext j; by_cases hj : j ∈ J₀ <;> simp [hj]
        map_smul' := fun c u ↦ by ext j; by_cases hj : j ∈ J₀ <;> simp [hj] }
  have hz_strict : HasStrictFDerivAt zStar
      (mixedQPPrimalFDeriv (P θ₀) (A θ₀) (C θ₀) J₀ z₀ lam₀ muJ₀ dP dq dA db dC dd) θ₀ :=
    πz.hasStrictFDerivAt.comp θ₀ hred_strict
  have hlam_strict : HasStrictFDerivAt lamStar
      (mixedQPLamFDeriv (P θ₀) (A θ₀) (C θ₀) J₀ z₀ lam₀ muJ₀ dP dq dA db dC dd) θ₀ :=
    πlam.hasStrictFDerivAt.comp θ₀ hred_strict
  have hmu_strict : HasStrictFDerivAt muStar
      (mixedQPMuFDeriv (P θ₀) (A θ₀) (C θ₀) J₀ z₀ lam₀ muJ₀ dP dq dA db dC dd) θ₀ := by
    have hmuJ_strict := πmuJ.hasStrictFDerivAt.comp θ₀ hred_strict
    have hext_strict := extCLM.hasStrictFDerivAt.comp θ₀ hmuJ_strict
    refine hext_strict.congr_of_eventuallyEq (hloc'.mono fun θ hθ ↦ ?_)
    ext j
    dsimp only
    have hval : extCLM (πmuJ (zStar θ ⊕ᵥ (lamStar θ ⊕ᵥ restrictActiveDual J₀ (muStar θ)))) j =
        extendActiveDual J₀ (restrictActiveDual J₀ (muStar θ)) j := by
      dsimp only [extCLM, πmuJ]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
    rw [hval]
    by_cases hj : j ∈ J₀
    · simp only [extendActiveDual_of_mem _ hj, restrictActiveDual_apply]
    · have hj_act : j ∉ mixedQPActiveSet (C θ) (d θ) (zStar θ) := by
        rw [← coe_mixedQPActiveFinset (C θ) (d θ) (zStar θ), Finset.mem_coe, hθ.1]
        exact hj
      simp only [extendActiveDual_of_notMem _ hj]
      exact (hθ.2.1.isMixedQPKKT.mu_eq_zero_of_notMem_active hj_act).symm
  exact ⟨zStar, lamStar, muStar, hz₀, hlam₀, hmu₀, hloc', hred_strict, hz_strict, hlam_strict,
    hmu_strict⟩

/-- **Strict Fréchet differentiability of `mixedQPMinimizer`** (`thm:explicit_diff`):
`θ ↦ mixedQPMinimizer (P θ) (q θ) (A θ) (b θ) (C θ) (d θ)` has strict Fréchet derivative
`mixedQPPrimalFDeriv` at any nondegenerate KKT parameter `θ₀`. -/
theorem hasStrictFDerivAt_mixedQPMinimizer [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]
    {P : Θ → Matrix ι ι ℝ} {q : Θ → (ι → ℝ)} {A : Θ → Matrix ιEq ι ℝ} {b : Θ → (ιEq → ℝ)}
    {C : Θ → Matrix ιIneq ι ℝ} {d : Θ → (ιIneq → ℝ)}
    {θ₀ : Θ} {z₀ : ι → ℝ} {lam₀ : ιEq → ℝ} {mu₀ : ιIneq → ℝ}
    {dP : Θ →L[ℝ] Matrix ι ι ℝ} {dq : Θ →L[ℝ] (ι → ℝ)} {dA : Θ →L[ℝ] Matrix ιEq ι ℝ}
    {db : Θ →L[ℝ] (ιEq → ℝ)} {dC : Θ →L[ℝ] Matrix ιIneq ι ℝ} {dd : Θ →L[ℝ] (ιIneq → ℝ)}
    (hnd : IsNondegenerateMixedQPKKT (P θ₀) (q θ₀) (A θ₀) (b θ₀) (C θ₀) (d θ₀) z₀ lam₀ mu₀)
    (hsym : ∀ᶠ θ in 𝓝 θ₀, (P θ).IsSymm)
    (hP : HasStrictFDerivAt P dP θ₀) (hq : HasStrictFDerivAt q dq θ₀)
    (hA : HasStrictFDerivAt A dA θ₀) (hb : HasStrictFDerivAt b db θ₀)
    (hC : HasStrictFDerivAt C dC θ₀) (hd : HasStrictFDerivAt d dd θ₀) :
    let J₀ := mixedQPActiveFinset (C θ₀) (d θ₀) z₀
    let muJ₀ := restrictActiveDual J₀ mu₀
    HasStrictFDerivAt (fun θ ↦ mixedQPMinimizer (P θ) (q θ) (A θ) (b θ) (C θ) (d θ))
      (mixedQPPrimalFDeriv (P θ₀) (A θ₀) (C θ₀) J₀ z₀ lam₀ muJ₀ dP dq dA db dC dd) θ₀ := by
  obtain ⟨zStar, _, _, _, _, _, hloc, _, hz_strict, _, _⟩ :=
    exists_eventually_reducedEq_equiv_and_explicit_soln hnd hsym hP hq hA hb hC hd
  exact hz_strict.congr_of_eventuallyEq (hloc.mono fun _ hθ ↦ hθ.2.2.1)

/-- **Fréchet differentiability of `mixedQPMinimizer`** (`thm:explicit_diff`). -/
theorem hasFDerivAt_mixedQPMinimizer [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]
    {P : Θ → Matrix ι ι ℝ} {q : Θ → (ι → ℝ)} {A : Θ → Matrix ιEq ι ℝ} {b : Θ → (ιEq → ℝ)}
    {C : Θ → Matrix ιIneq ι ℝ} {d : Θ → (ιIneq → ℝ)}
    {θ₀ : Θ} {z₀ : ι → ℝ} {lam₀ : ιEq → ℝ} {mu₀ : ιIneq → ℝ}
    {dP : Θ →L[ℝ] Matrix ι ι ℝ} {dq : Θ →L[ℝ] (ι → ℝ)} {dA : Θ →L[ℝ] Matrix ιEq ι ℝ}
    {db : Θ →L[ℝ] (ιEq → ℝ)} {dC : Θ →L[ℝ] Matrix ιIneq ι ℝ} {dd : Θ →L[ℝ] (ιIneq → ℝ)}
    (hnd : IsNondegenerateMixedQPKKT (P θ₀) (q θ₀) (A θ₀) (b θ₀) (C θ₀) (d θ₀) z₀ lam₀ mu₀)
    (hsym : ∀ᶠ θ in 𝓝 θ₀, (P θ).IsSymm)
    (hP : HasStrictFDerivAt P dP θ₀) (hq : HasStrictFDerivAt q dq θ₀)
    (hA : HasStrictFDerivAt A dA θ₀) (hb : HasStrictFDerivAt b db θ₀)
    (hC : HasStrictFDerivAt C dC θ₀) (hd : HasStrictFDerivAt d dd θ₀) :
    let J₀ := mixedQPActiveFinset (C θ₀) (d θ₀) z₀
    let muJ₀ := restrictActiveDual J₀ mu₀
    HasFDerivAt (fun θ ↦ mixedQPMinimizer (P θ) (q θ) (A θ) (b θ) (C θ) (d θ))
      (mixedQPPrimalFDeriv (P θ₀) (A θ₀) (C θ₀) J₀ z₀ lam₀ muJ₀ dP dq dA db dC dd) θ₀ :=
  (hasStrictFDerivAt_mixedQPMinimizer hnd hsym hP hq hA hb hC hd).hasFDerivAt

/-- **$C^n$ regularity and explicit derivative of `mixedQPMinimizer`** (`thm:explicit_diff` for
$C^n$ ($n \ge 1$) smooth data): when `P, q, A, b, C, d` are `ContDiffAt ℝ 1`, `mixedQPMinimizer`
is `ContDiffAt ℝ 1` with strict Fréchet derivative `mixedQPPrimalFDeriv`. -/
theorem contDiffAt_one_mixedQPMinimizer [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]
    {P : Θ → Matrix ι ι ℝ} {q : Θ → (ι → ℝ)} {A : Θ → Matrix ιEq ι ℝ} {b : Θ → (ιEq → ℝ)}
    {C : Θ → Matrix ιIneq ι ℝ} {d : Θ → (ιIneq → ℝ)}
    {θ₀ : Θ} {z₀ : ι → ℝ} {lam₀ : ιEq → ℝ} {mu₀ : ιIneq → ℝ}
    (hnd : IsNondegenerateMixedQPKKT (P θ₀) (q θ₀) (A θ₀) (b θ₀) (C θ₀) (d θ₀) z₀ lam₀ mu₀)
    (hsym : ∀ᶠ θ in 𝓝 θ₀, (P θ).IsSymm)
    (hP : ContDiffAt ℝ 1 P θ₀) (hq : ContDiffAt ℝ 1 q θ₀)
    (hA : ContDiffAt ℝ 1 A θ₀) (hb : ContDiffAt ℝ 1 b θ₀)
    (hC : ContDiffAt ℝ 1 C θ₀) (hd : ContDiffAt ℝ 1 d θ₀) :
    let J₀ := mixedQPActiveFinset (C θ₀) (d θ₀) z₀
    let muJ₀ := restrictActiveDual J₀ mu₀
    ContDiffAt ℝ 1 (fun θ ↦ mixedQPMinimizer (P θ) (q θ) (A θ) (b θ) (C θ) (d θ)) θ₀ ∧
      HasStrictFDerivAt (fun θ ↦ mixedQPMinimizer (P θ) (q θ) (A θ) (b θ) (C θ) (d θ))
        (mixedQPPrimalFDeriv (P θ₀) (A θ₀) (C θ₀) J₀ z₀ lam₀ muJ₀
          (fderiv ℝ P θ₀) (fderiv ℝ q θ₀) (fderiv ℝ A θ₀) (fderiv ℝ b θ₀)
          (fderiv ℝ C θ₀) (fderiv ℝ d θ₀)) θ₀ := by
  have hsP := hP.hasStrictFDerivAt_fderiv one_ne_zero
  have hsq := hq.hasStrictFDerivAt_fderiv one_ne_zero
  have hsA := hA.hasStrictFDerivAt_fderiv one_ne_zero
  have hsb := hb.hasStrictFDerivAt_fderiv one_ne_zero
  have hsC := hC.hasStrictFDerivAt_fderiv one_ne_zero
  have hsd := hd.hasStrictFDerivAt_fderiv one_ne_zero
  have hstrict := hasStrictFDerivAt_mixedQPMinimizer hnd hsym hsP hsq hsA hsb hsC hsd
  have hcdf_map := contDiffAt_mixedQPKKTMap z₀ lam₀ mu₀ hP hq hA hb hC hd
  have hdf := hasStrictFDerivAt_mixedQPKKTMap (z₀ := z₀) (lam₀ := lam₀) (mu₀ := mu₀)
    hsP hsq hsA hsb hsC hsd
  have hif₂ : (fderiv ℝ (mixedQPKKTMap P q A b C d) (θ₀, (z₀, (lam₀, mu₀))) ∘L
      ContinuousLinearMap.inr ℝ Θ (MixedState ι ιEq ιIneq)).IsInvertible := by
    rw [hdf.hasFDerivAt.fderiv]
    exact isInvertible_mixedQPKKTMapDeriv_inr hnd (fderiv ℝ P θ₀) (fderiv ℝ q θ₀)
      (fderiv ℝ A θ₀) (fderiv ℝ b θ₀) (fderiv ℝ C θ₀) (fderiv ℝ d θ₀)
  have hcdf_imp : ContDiffAt ℝ 1 (hcdf_map.implicitFunction one_ne_zero hif₂) θ₀ :=
    hcdf_map.contDiffAt_implicitFunction one_ne_zero hif₂
  obtain ⟨zStar, lamStar, muStar, _, _, _, hz₀, hlam₀, hmu₀, hdz, hdlam, hdmu, hloc, _⟩ :=
    exists_eventually_isNondegenerateMixedQPKKT_and_hasStrictFDerivAt
      hnd hsym hsP hsq hsA hsb hsC hsd
  have hfu₀ : mixedQPKKTMap P q A b C d (θ₀, (z₀, (lam₀, mu₀))) = (0, (0, 0)) :=
    Prod.ext (by
      have hs := hnd.isMixedQPKKT.stationarity
      ext i; have hi := congr_fun hs i; simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
      simp only [mixedQPKKTMap, Pi.add_apply]; linarith)
      (Prod.ext (sub_eq_zero.mpr hnd.isMixedQPKKT.feasible.eq_feasible)
        (funext hnd.isMixedQPKKT.comp_slack))
  have htend : Tendsto (fun θ ↦ (θ, (zStar θ, (lamStar θ, muStar θ)))) (𝓝 θ₀)
      (𝓝 (θ₀, (z₀, (lam₀, mu₀)))) := by
    refine continuousAt_id.tendsto.prodMk_nhds ?_
    rw [← hz₀, ← hlam₀, ← hmu₀]
    exact hdz.continuousAt.tendsto.prodMk_nhds
      (hdlam.continuousAt.tendsto.prodMk_nhds hdmu.continuousAt.tendsto)
  have himp_eq : (fun θ ↦ mixedQPMinimizer (P θ) (q θ) (A θ) (b θ) (C θ) (d θ)) =ᶠ[𝓝 θ₀]
      fun θ ↦ (hcdf_map.implicitFunction one_ne_zero hif₂ θ).1 := by
    filter_upwards [htend.eventually
      (hcdf_map.eventually_apply_eq_iff_implicitFunction one_ne_zero hif₂), hloc] with
      θ hiff hθ
    have hzero : mixedQPKKTMap P q A b C d (θ, (zStar θ, (lamStar θ, muStar θ))) =
        mixedQPKKTMap P q A b C d (θ₀, (z₀, (lam₀, mu₀))) := by
      rw [hfu₀]
      exact Prod.ext (by
        have hs := hθ.2.1.isMixedQPKKT.stationarity
        ext i; have hi := congr_fun hs i; simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
        simp only [mixedQPKKTMap, Pi.add_apply]; linarith)
        (Prod.ext (sub_eq_zero.mpr hθ.2.1.isMixedQPKKT.feasible.eq_feasible)
          (funext hθ.2.1.isMixedQPKKT.comp_slack))
    exact ((congrArg Prod.fst (hiff.mp hzero)).trans hθ.2.2).symm
  exact ⟨hcdf_imp.fst.congr_of_eventuallyEq himp_eq, hstrict⟩

/-- Partial derivative along the `k`-th parameter coordinate in `Fin s → ℝ`
(`sections/method.tex:48`, `∂_{θ_k} z*`), matching Equation (`eqn:explicit_diff`) on basis
direction `Pi.single k 1`. -/
theorem hasDerivAt_mixedQPMinimizer_coord {s : ℕ} [DecidableEq ι] [DecidableEq ιEq]
    [DecidableEq ιIneq]
    {P : (Fin s → ℝ) → Matrix ι ι ℝ} {q : (Fin s → ℝ) → (ι → ℝ)}
    {A : (Fin s → ℝ) → Matrix ιEq ι ℝ} {b : (Fin s → ℝ) → (ιEq → ℝ)}
    {C : (Fin s → ℝ) → Matrix ιIneq ι ℝ} {d : (Fin s → ℝ) → (ιIneq → ℝ)}
    {θ₀ : Fin s → ℝ} {z₀ : ι → ℝ} {lam₀ : ιEq → ℝ} {mu₀ : ιIneq → ℝ}
    {dP : (Fin s → ℝ) →L[ℝ] Matrix ι ι ℝ} {dq : (Fin s → ℝ) →L[ℝ] (ι → ℝ)}
    {dA : (Fin s → ℝ) →L[ℝ] Matrix ιEq ι ℝ} {db : (Fin s → ℝ) →L[ℝ] (ιEq → ℝ)}
    {dC : (Fin s → ℝ) →L[ℝ] Matrix ιIneq ι ℝ} {dd : (Fin s → ℝ) →L[ℝ] (ιIneq → ℝ)}
    (hnd : IsNondegenerateMixedQPKKT (P θ₀) (q θ₀) (A θ₀) (b θ₀) (C θ₀) (d θ₀) z₀ lam₀ mu₀)
    (hsym : ∀ᶠ θ in 𝓝 θ₀, (P θ).IsSymm)
    (hP : HasStrictFDerivAt P dP θ₀) (hq : HasStrictFDerivAt q dq θ₀)
    (hA : HasStrictFDerivAt A dA θ₀) (hb : HasStrictFDerivAt b db θ₀)
    (hC : HasStrictFDerivAt C dC θ₀) (hd : HasStrictFDerivAt d dd θ₀) (k : Fin s) :
    let J₀ := mixedQPActiveFinset (C θ₀) (d θ₀) z₀
    let muJ₀ := restrictActiveDual J₀ mu₀
    let ek : Fin s → ℝ := Pi.single k 1
    HasDerivAt
      (fun t : ℝ ↦ mixedQPMinimizer (P (θ₀ + t • ek)) (q (θ₀ + t • ek)) (A (θ₀ + t • ek))
        (b (θ₀ + t • ek)) (C (θ₀ + t • ek)) (d (θ₀ + t • ek)))
      (mixedQPPrimalFDeriv (P θ₀) (A θ₀) (C θ₀) J₀ z₀ lam₀ muJ₀ dP dq dA db dC dd ek) 0 := by
  intro J₀ muJ₀ ek
  have hf := hasFDerivAt_mixedQPMinimizer hnd hsym hP hq hA hb hC hd
  have hline : HasDerivAt (fun t : ℝ ↦ θ₀ + t • ek) ek 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const ek |>.const_add θ₀
  have hf' : HasFDerivAt (fun θ ↦ mixedQPMinimizer (P θ) (q θ) (A θ) (b θ) (C θ) (d θ))
      (mixedQPPrimalFDeriv (P θ₀) (A θ₀) (C θ₀) J₀ z₀ lam₀ muJ₀ dP dq dA db dC dd)
      (θ₀ + (0 : ℝ) • ek) := by
    simpa using hf
  have hcomp := hf'.comp_hasDerivAt (0 : ℝ) hline
  exact hcomp

end Theorem1ExplicitDiff

end Papers.arxiv_2410_06324

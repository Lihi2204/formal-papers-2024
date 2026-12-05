module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2405_01441.CandidateField

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Scalar Basis Vector Fields and `arctan` Clamping $L^2(\mu)$ Upgrade

Symmetrized-gradient estimates for scalar-multiple basis fields $\varphi e_m$, Bessel projection
bounds, and the `arctan` clamping argument upgrading $\psi \in L^1(\mu)$ with
$\nabla \psi \in L^2(\mu)$ to $\psi \in L^2(\mu)$ when `MomentAssumption μ` and
`poincareKornConstant μ ≠ ⊤` hold ($n \ge 2$), formalized from Thomas A. Courtade and Max Fathi,
*Stability of the Poincaré--Korn inequality* (`arXiv:2405.01441v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01441.fderiv_apply_single_eq_gradient`,
  `Papers.arxiv_2405_01441.gradient_sub_const`: basic gradient coordinate identities.
- `Papers.arxiv_2405_01441.symGrad_smul_single_coord`,
  `Papers.arxiv_2405_01441.eucHsSq_symGrad_smul_single_le`,
  `Papers.arxiv_2405_01441.isAdmissiblePKField_smul_single`: symmetrized-gradient bounds and
  admissibility for $\varphi e_m$.
- `Papers.arxiv_2405_01441.memLp_two_of_integrable_of_memLp_gradient`: scalar $L^2(\mu)$
  upgrade for differentiable integrable functions with square-integrable gradient.

## Source correspondence

- Lemma 1 (`\label{lem:ApproxStein}`, `main.tex` lines 404--415): scalar $L^2(\mu)$ upgrade
  and basis vector field bounds.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory Topology
open scoped Gradient InnerProductSpace RealInnerProductSpace

/-! ### 1. Local $L^2(\mu)$ Helpers -/

private lemma integrable_sq_of_memLp_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) : Integrable (fun x ↦ f x ^ 2) μ := by
  simpa [Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma integrable_inner_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {μ : Measure E} {f g : E → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
  (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
    (by filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2; rw [hx1, hx2])

private lemma integrable_mul_of_memLp_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x ↦ f x * g x) μ := by
  refine (((integrable_sq_of_memLp_two hf).add (integrable_sq_of_memLp_two hg)).const_mul
    (1 / 2 : ℝ)).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

private lemma memLp_smul_vec {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} {f : X → ℝ} (hf : MemLp f 2 μ) (v : E) :
    MemLp (fun x ↦ f x • v) 2 μ :=
  hf.continuousLinearMap_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight v)

private lemma memLp_finset_sum' {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {ι : Type*} (s : Finset ι) {f : ι → X → E} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).ae_eq
      (ae_of_all _ fun x ↦ (Finset.sum_insert has).symm)

private lemma inner_toEuclideanCLM_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n) :
    ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M (EuclideanSpace.single l 1),
        EuclideanSpace.single k 1⟫_ℝ = M k l := by
  rw [EuclideanSpace.inner_single_right, one_mul, Matrix.toEuclideanCLM_apply_apply,
    Finset.sum_eq_single l (fun m _ hml ↦ by simp [hml])
      (fun hl ↦ absurd (Finset.mem_univ l) hl)]; simp

/-! ### 2. Scalar Basis Vector Fields and `arctan` Clamping $L^2(\mu)$ Upgrade -/

section ScalarUpgrade

/-- Evaluating `fderiv ℝ φ x` on the $l$-th standard basis vector equals the $l$-th coordinate of
`gradient φ x`. -/
theorem fderiv_apply_single_eq_gradient {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    fderiv ℝ φ x (EuclideanSpace.single l 1) = gradient φ x l := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

/-- Subtracting a constant preserves the gradient of a differentiable scalar function. -/
theorem gradient_sub_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} (hφ : Differentiable ℝ φ) (c : ℝ) (x : E) :
    gradient (fun y ↦ φ y - c) x = gradient φ x :=
  (InnerProductSpace.toDual ℝ E).injective <| by
    rw [toDual_gradient, toDual_gradient]; exact ((hφ x).hasFDerivAt.sub_const c).fderiv

/-- Coordinate entries of the symmetrized gradient of $\varphi e_m$:
$[\nabla_s(\varphi e_m)(x)]_{k\ell} = \frac{1}{2}(\delta_{mk} \partial_\ell \varphi(x) +
\delta_{m\ell} \partial_k \varphi(x))$. -/
theorem symGrad_smul_single_coord {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Differentiable ℝ φ) (m k l : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪symGrad (fun y ↦ φ y • EuclideanSpace.single m 1) x (EuclideanSpace.single l 1),
        EuclideanSpace.single k 1⟫_ℝ =
      (1 / 2 : ℝ) * ((if m = k then 1 else 0) * gradient φ x l +
        (if m = l then 1 else 0) * gradient φ x k) := by
  rw [symGrad_coord ((hφ x).smul_const _)]
  have hcoord (r : Fin n) :
      fderiv ℝ (fun y ↦ (φ y • EuclideanSpace.single (𝕜 := ℝ) m (1 : ℝ)) r) x =
        (if m = r then (1 : ℝ) else 0) • fderiv ℝ φ x := by
    rw [show (fun y ↦ (φ y • EuclideanSpace.single (𝕜 := ℝ) m (1 : ℝ)) r) =
      fun y ↦ (if m = r then (1 : ℝ) else 0) * φ y by
        ext y; simp [PiLp.smul_apply, eq_comm, mul_comm]]
    exact (((hφ x).hasFDerivAt.const_mul (if m = r then (1 : ℝ) else 0)).congr_fderiv
      (by ext w; simp)).fderiv
  rw [hcoord k, hcoord l]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, fderiv_apply_single_eq_gradient]

/-- Pointwise bound $\|\nabla_s(\varphi e_m)(x)\|_{\mathrm{HS}}^2 \le \|\nabla \varphi(x)\|^2$. -/
theorem eucHsSq_symGrad_smul_single_le {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Differentiable ℝ φ) (m : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.eucHsSq (symGrad (fun y ↦ φ y • EuclideanSpace.single m 1) x) ≤
      ‖gradient φ x‖ ^ 2 := by
  let em : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single m 1
  have hfderiv : fderiv ℝ (fun y ↦ φ y • em) x = (fderiv ℝ φ x).smulRight em :=
    ((hφ x).hasFDerivAt.smul_const em).fderiv
  calc TauCeti.PDE.eucHsSq (symGrad (fun y ↦ φ y • em) x)
      ≤ TauCeti.PDE.eucHsSq (fderiv ℝ (fun y ↦ φ y • em) x) := eucHsSq_symGrad_le _ x
    _ = ∑ k : Fin n, ∑ l : Fin n,
          (⟪(fderiv ℝ φ x).smulRight em (EuclideanSpace.single l (1 : ℝ)),
              EuclideanSpace.single k (1 : ℝ)⟫_ℝ) ^ 2 := by
        rw [hfderiv, ← eucHsInner_self_eq_eucHsSq, eucHsInner_euclideanSpace]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    _ = ∑ l : Fin n, gradient φ x l ^ 2 := by
        have hterm (k l : Fin n) :
            (⟪(fderiv ℝ φ x).smulRight em (EuclideanSpace.single l (1 : ℝ)),
                EuclideanSpace.single k (1 : ℝ)⟫_ℝ) ^ 2 =
              if k = m then gradient φ x l ^ 2 else 0 := by
          simp only [em, ContinuousLinearMap.smulRight_apply, inner_smul_left,
            RCLike.conj_to_real, fderiv_apply_single_eq_gradient,
            EuclideanSpace.inner_single_right, PiLp.single_apply, one_mul]
          by_cases hkm : k = m <;> simp [hkm, eq_comm]
        simp_rw [hterm]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    _ = ‖gradient φ x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq (gradient φ x)).symm

/-- If $\varphi \in L^2(\mu)$ is differentiable with mean zero and $\nabla \varphi \in L^2(\mu)$,
then $\varphi e_m \in \mathcal{C}(\mu)$. -/
theorem isAdmissiblePKField_smul_single {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_diff : Differentiable ℝ φ) (hφ_lp : MemLp φ 2 μ)
    (hφ_mean : ∫ x, φ x ∂μ = 0) (hφ_grad : MemLp (gradient φ) 2 μ) (m : Fin n) :
    IsAdmissiblePKField μ (fun x ↦ φ x • EuclideanSpace.single m 1) := by
  rw [isAdmissiblePKField_iff]
  refine ⟨hφ_diff.smul_const _, memLp_smul_vec hφ_lp _,
    by simp [integral_smul_const, hφ_mean], ?_⟩
  rw [memLp_symGrad_two_iff_integrable_eucHsSq]
  refine ((memLp_two_iff_integrable_sq_norm hφ_grad.aestronglyMeasurable).mp hφ_grad).mono'
    (TauCeti.PDE.continuous_eucHsSq.measurable.comp (measurable_symGrad _)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (TauCeti.PDE.eucHsSq_nonneg _)]
  exact eucHsSq_symGrad_smul_single_le hφ_diff m x

private lemma bessel_coord_sum_sq_le {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : MomentAssumption μ) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : MemLp φ 2 μ) :
    (∑ l : Fin n, (∫ x, φ x * x l ∂μ) ^ 2) ≤ ∫ x, φ x ^ 2 ∂μ := by
  let β : Fin n → ℝ := fun l ↦ ∫ x, φ x * x l ∂μ
  have hφ_sq := integrable_sq_of_memLp_two hφ
  have hid_lp (l : Fin n) : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x l) 2 μ :=
    hμ.memLp_id_two.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) l)
  have hφx_int (l : Fin n) := integrable_mul_of_memLp_two hφ (hid_lp l)
  have hlin_lp : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ l : Fin n, β l * x l) 2 μ :=
    memLp_finset_sum' Finset.univ fun l _ ↦ (hid_lp l).const_mul (β l)
  have hlin_sq := integrable_sq_of_memLp_two hlin_lp
  have hcross_int := (integrable_mul_of_memLp_two hφ hlin_lp).const_mul 2
  have h12_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      φ x ^ 2 - 2 * (φ x * ∑ l : Fin n, β l * x l)) μ := hφ_sq.sub hcross_int
  have hnonneg : 0 ≤ ∫ x, (φ x - ∑ l : Fin n, β l * x l) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ (φ x - ∑ l : Fin n, β l * x l) ^ 2) =
    fun x ↦ (φ x ^ 2 - 2 * (φ x * ∑ l : Fin n, β l * x l)) + (∑ l : Fin n, β l * x l) ^ 2 by
      ext x; ring,
    integral_add h12_int hlin_sq, integral_sub hφ_sq hcross_int, integral_const_mul] at hnonneg
  have hcross_val : ∫ x, φ x * (∑ l : Fin n, β l * x l) ∂μ = ∑ l : Fin n, β l ^ 2 := by
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ φ x * ∑ l : Fin n, β l * x l) =
      fun x ↦ ∑ l : Fin n, β l * (φ x * x l) by
        ext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finsetSum Finset.univ fun l _ ↦ (hφx_int l).const_mul (β l)]
    exact Finset.sum_congr rfl fun l _ ↦ (integral_const_mul _ _).trans (sq (β l)).symm
  have hlin_val : ∫ x, (∑ l : Fin n, β l * x l) ^ 2 ∂μ = ∑ l : Fin n, β l ^ 2 := by
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ (∑ l : Fin n, β l * x l) ^ 2) =
      fun x ↦ ∑ l : Fin n, ∑ r : Fin n, (β l * β r) * (x l * x r) by
        ext x; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finsetSum Finset.univ fun l _ ↦
        integrable_finsetSum Finset.univ fun r _ ↦ (hμ.integrable_mul_eval l r).const_mul _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun r _ ↦ (hμ.integrable_mul_eval l r).const_mul _]
    refine (Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _).trans ?_
    simp [hμ.integral_mul_eval, sq]
  linarith

private lemma half_integral_sq_le_sub_antisymProj_smul_single {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : MemLp φ 2 μ) (m : Fin n) :
    (1 / 2 : ℝ) * ∫ x, φ x ^ 2 ∂μ ≤ ∫ x, ‖φ x • EuclideanSpace.single m 1 -
      antisymProj μ (fun y ↦ φ y • EuclideanSpace.single m 1) x‖ ^ 2 ∂μ := by
  let v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ φ x • EuclideanSpace.single m 1
  let P := antisymProj μ v
  have hv_lp : MemLp v 2 μ := memLp_smul_vec hφ _
  have hP_lp : MemLp (fun x ↦ P x) 2 μ := hμ.memLp_id_two.continuousLinearMap_comp P
  have hrem_lp : MemLp (fun x ↦ v x - P x) 2 μ := hv_lp.sub hP_lp
  have hrem_sq := (memLp_two_iff_integrable_sq_norm hrem_lp.aestronglyMeasurable).mp hrem_lp
  have hP_sq := (memLp_two_iff_integrable_sq_norm hP_lp.aestronglyMeasurable).mp hP_lp
  have hcross_int := (integrable_inner_of_memLp_two hrem_lp hP_lp).const_mul 2
  have h12_int : Integrable (fun x ↦ ‖v x - P x‖ ^ 2 + 2 * ⟪v x - P x, P x⟫_ℝ) μ :=
    hrem_sq.add hcross_int
  have hpyth : ∫ x, φ x ^ 2 ∂μ = (∫ x, ‖v x - P x‖ ^ 2 ∂μ) + ∫ x, ‖P x‖ ^ 2 ∂μ := by
    have hpt : (fun x ↦ φ x ^ 2) =
        fun x ↦ (‖v x - P x‖ ^ 2 + 2 * ⟪v x - P x, P x⟫_ℝ) + ‖P x‖ ^ 2 := by
      ext x
      have hv_norm : ‖v x‖ ^ 2 = φ x ^ 2 := by simp [v, norm_smul, Real.norm_eq_abs, sq_abs]
      rw [← hv_norm, show ‖v x‖ ^ 2 = ‖(v x - P x) + P x‖ ^ 2 by congr 1; simp, norm_add_sq_real]
    rw [hpt, integral_add h12_int hP_sq, integral_add hrem_sq hcross_int, integral_const_mul,
      antisymProj_orthogonal hμ.memLp_id_two hv_lp P (antisymProj_mem μ v), mul_zero, add_zero]
  have hP_le : ∫ x, ‖P x‖ ^ 2 ∂μ ≤ (1 / 2 : ℝ) * ∫ x, φ x ^ 2 ∂μ := by
    let β : Fin n → ℝ := fun l ↦ ∫ x, φ x * x l ∂μ
    let b : Fin n → ℝ := fun l ↦ if l = m then 0 else β l
    rw [show P = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (momentAntisymMatrix μ v) from
      antisymProj_eq_momentAntisymMatrix hμ hv_lp,
      integral_norm_sq_clm_eq_eucHsSq hμ.isProbIsotropicMeasure,
      ← eucHsInner_self_eq_eucHsSq, eucHsInner_euclideanSpace]
    have hentry (r l : Fin n) : momentAntisymMatrix μ v r l ^ 2 =
        (if r = m then (1 / 4 : ℝ) * b l ^ 2 else 0) +
          (if l = m then (1 / 4 : ℝ) * b r ^ 2 else 0) := by
      rw [momentAntisymMatrix_apply]; by_cases hrm : r = m <;> by_cases hlm : l = m
      · subst r; subst l
        rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ v x m * x m - x m * v x m) =
          fun _ ↦ (0 : ℝ) by ext x; ring, integral_zero]; simp [b]
      · subst r; rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ v x m * x l - x m * v x l) =
          fun x ↦ φ x * x l by ext x; simp [v, PiLp.smul_apply, hlm]]
        simp only [↓reduceIte, hlm, add_zero, b, β]; ring
      · subst l; rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ v x r * x m - x r * v x m) =
          fun x ↦ -(φ x * x r) by ext x; simp [v, PiLp.smul_apply, hrm, mul_comm], integral_neg]
        simp only [hrm, ↓reduceIte, zero_add, b, β]; ring
      · rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ v x r * x l - x r * v x l) =
          fun _ ↦ (0 : ℝ) by ext x; simp [v, PiLp.smul_apply, hrm, hlm], integral_zero]
        simp [hrm, hlm]
    simp_rw [inner_toEuclideanCLM_single, ← sq, hentry, Finset.sum_add_distrib]
    have hs1 : (∑ x : Fin n, ∑ y : Fin n, if x = m then (1 / 4 : ℝ) * b y ^ 2 else 0) =
        (1 / 4 : ℝ) * ∑ l : Fin n, b l ^ 2 := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
    have hs2 : (∑ x : Fin n, ∑ y : Fin n, if y = m then (1 / 4 : ℝ) * b x ^ 2 else 0) =
        (1 / 4 : ℝ) * ∑ l : Fin n, b l ^ 2 := by simp [Finset.mul_sum]
    have hb_le : ∑ l : Fin n, b l ^ 2 ≤ ∑ l : Fin n, β l ^ 2 :=
      Finset.sum_le_sum fun l _ ↦ by by_cases hlm : l = m <;> simp [b, hlm, sq_nonneg]
    rw [hs1, hs2]; linarith [bessel_coord_sum_sq_le hμ hφ]
  linarith

private lemma abs_arctan_le_abs (x : ℝ) : |Real.arctan x| ≤ |x| := by
  have hmono : Monotone (fun s : ℝ ↦ s - Real.arctan s) := by
    refine monotone_of_deriv_nonneg (differentiable_id.sub Real.differentiable_arctan) fun s ↦ ?_
    have hd : HasDerivAt (fun t : ℝ ↦ t - Real.arctan t) (1 - 1 / (1 + s ^ 2)) s :=
      (hasDerivAt_id s).sub (Real.hasDerivAt_arctan s)
    rw [hd.deriv]
    linarith [div_le_one_of_le₀ (by nlinarith [sq_nonneg s] : (1 : ℝ) ≤ 1 + s ^ 2)
      (by positivity)]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (Real.arctan_nonneg.mpr hx), abs_of_nonneg hx]
    have h0 := hmono hx; simp only [Real.arctan_zero, sub_zero] at h0; linarith
  · rw [abs_of_nonpos (Real.arctan_le_zero.mpr hx), abs_of_nonpos hx]
    have h0 := hmono (neg_nonneg.mpr hx)
    simp only [Real.arctan_zero, sub_zero, Real.arctan_neg] at h0; linarith

private lemma abs_sub_arctan_le_cube (x : ℝ) : |x - Real.arctan x| ≤ |x| ^ 3 / 3 := by
  have hmono : Monotone (fun s : ℝ ↦ s ^ 3 / 3 - (s - Real.arctan s)) := by
    refine monotone_of_deriv_nonneg (((differentiable_id.pow 3).div_const 3).sub
      (differentiable_id.sub Real.differentiable_arctan)) fun s ↦ ?_
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3 - (t - Real.arctan t))
        ((3 * s ^ 2) / 3 - (1 - 1 / (1 + s ^ 2))) s :=
      (hp.div_const 3).sub ((hasDerivAt_id s).sub (Real.hasDerivAt_arctan s))
    rw [hd.deriv, show (3 * s ^ 2) / 3 - (1 - 1 / (1 + s ^ 2)) = s ^ 4 / (1 + s ^ 2) by
      field_simp; ring]; positivity
  have hsub_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ s - Real.arctan s := by
    have h := abs_arctan_le_abs s
    rw [abs_of_nonneg (Real.arctan_nonneg.mpr hs), abs_of_nonneg hs] at h; linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (hsub_nonneg hx), abs_of_nonneg hx]; have h0 := hmono hx
    simp only [Real.arctan_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at h0; linarith
  · rw [show x - Real.arctan x = -((-x) - Real.arctan (-x)) by rw [Real.arctan_neg]; ring,
      abs_neg, abs_of_nonneg (hsub_nonneg (neg_nonneg.mpr hx)), abs_of_nonpos hx]
    have h0 := hmono (neg_nonneg.mpr hx)
    simp only [Real.arctan_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at h0; linarith

/-- **Scalar $L^2(\mu)$ upgrade**: for $n \ge 2$, if `MomentAssumption μ` and
`poincareKornConstant μ ≠ ⊤` hold, every differentiable integrable
$\psi \colon \mathbb{R}^n \to \mathbb{R}$ with $\nabla \psi \in L^2(\mu)$ lies in $L^2(\mu)$. -/
theorem memLp_two_of_integrable_of_memLp_gradient {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ)
    (hfin : poincareKornConstant μ ≠ ⊤) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_int : Integrable ψ μ) (hψ_diff : Differentiable ℝ ψ)
    (hψ_grad : MemLp (gradient ψ) 2 μ) : MemLp ψ 2 μ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let c : ℝ := ∫ y, ψ y ∂μ
  let ψ₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ψ x - c
  have hψ₀_int : Integrable ψ₀ μ := hψ_int.sub (integrable_const c)
  have hψ₀_mean : ∫ x, ψ₀ x ∂μ = 0 := by
    rw [integral_sub hψ_int (integrable_const c), integral_const]; simp [c]
  have hψ₀_diff : Differentiable ℝ ψ₀ := hψ_diff.sub (differentiable_const c)
  let M : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hM_pos (k : ℕ) : 0 < M k := by dsimp [M]; positivity
  let g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ M k * Real.arctan (ψ₀ x / M k)
  have hfg (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
      HasFDerivAt (g k) ((1 / (1 + (ψ₀ x / M k) ^ 2)) • fderiv ℝ ψ x) x := by
    have hf₀ : HasFDerivAt (fun y ↦ ψ₀ y / M k) ((M k)⁻¹ • fderiv ℝ ψ x) x := by
      simpa only [div_eq_inv_mul] using ((hψ_diff x).hasFDerivAt.sub_const c).const_mul (M k)⁻¹
    refine ((HasFDerivAt.arctan hf₀).const_mul (M k)).congr_fderiv ?_
    ext w; have hM0 : M k ≠ 0 := (hM_pos k).ne'
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; field_simp
  have hg_diff (k : ℕ) : Differentiable ℝ (g k) := fun x ↦ (hfg k x).differentiableAt
  have hg_bdd (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ‖g k x‖ ≤ M k * (Real.pi / 2) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hM_pos k)]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
      (hM_pos k).le
  have hg_le_ψ₀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ‖g k x‖ ≤ ‖ψ₀ x‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (hM_pos k)]
    exact (mul_le_mul_of_nonneg_left (abs_arctan_le_abs _) (hM_pos k).le).trans_eq
      (by rw [abs_div, abs_of_pos (hM_pos k), mul_div_cancel₀ _ (hM_pos k).ne'])
  have hg_tendsto (x : EuclideanSpace ℝ (Fin n)) :
      Tendsto (fun k : ℕ ↦ g k x) atTop (𝓝 (ψ₀ x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun k : ℕ ↦ |ψ₀ x| ^ 3 / (3 * M k ^ 2))
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs]; have hM0 : M k ≠ 0 := (hM_pos k).ne'
      rw [show g k x - ψ₀ x = -(M k * (ψ₀ x / M k - Real.arctan (ψ₀ x / M k))) by
        dsimp [g]; field_simp; ring, abs_neg, abs_mul, abs_of_pos (hM_pos k)]
      exact (mul_le_mul_of_nonneg_left (abs_sub_arctan_le_cube _) (hM_pos k).le).trans_eq
        (by rw [abs_div, abs_of_pos (hM_pos k)]; field_simp)
    · have h1 : Tendsto M atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
        ((h1.atTop_mul_atTop₀ h1).congr fun k ↦ (sq (M k)).symm))
  have hg_int_tendsto : Tendsto (fun k : ℕ ↦ ∫ y, g k y ∂μ) atTop (𝓝 0) := by
    rw [← hψ₀_mean]
    exact tendsto_integral_of_dominated_convergence (fun x ↦ ‖ψ₀ x‖)
      (fun k ↦ (hg_diff k).continuous.aestronglyMeasurable) hψ₀_int.norm
      (fun k ↦ ae_of_all _ (hg_le_ψ₀ k)) (ae_of_all _ hg_tendsto)
  let φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ g k x - ∫ y, g k y ∂μ
  have hφ_tendsto (x : EuclideanSpace ℝ (Fin n)) :
      Tendsto (fun k : ℕ ↦ φ k x) atTop (𝓝 (ψ₀ x)) := by
    simpa [φ] using (hg_tendsto x).sub hg_int_tendsto
  have hφ_diff (k : ℕ) : Differentiable ℝ (φ k) := (hg_diff k).sub (differentiable_const _)
  have hφ_lp (k : ℕ) : MemLp (φ k) 2 μ :=
    (MemLp.of_bound (hg_diff k).continuous.aestronglyMeasurable (M k * (Real.pi / 2))
      (ae_of_all _ (hg_bdd k))).sub (memLp_const _)
  have hφ_mean (k : ℕ) : ∫ x, φ k x ∂μ = 0 := by
    have hg_int : Integrable (g k) μ :=
      (MemLp.of_bound (hg_diff k).continuous.aestronglyMeasurable
        (M k * (Real.pi / 2)) (ae_of_all _ (hg_bdd k))).integrable one_le_two
    rw [integral_sub hg_int (integrable_const _), integral_const]; simp
  have hφ_grad_eq (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
      gradient (φ k) x = (1 / (1 + (ψ₀ x / M k) ^ 2)) • gradient ψ x := by
    rw [gradient_sub_const (hg_diff k)]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [toDual_gradient, map_smul, toDual_gradient]; exact (hfg k x).fderiv
  have hφ_grad_le (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
      ‖gradient (φ k) x‖ ≤ ‖gradient ψ x‖ := by
    rw [hφ_grad_eq k x, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (div_le_one_of_le₀ (by nlinarith [sq_nonneg (ψ₀ x / M k)]) (by positivity))
  have hφ_grad_lp (k : ℕ) : MemLp (gradient (φ k)) 2 μ := by
    have hcont : Continuous (fun x ↦ 1 / (1 + (ψ₀ x / M k) ^ 2)) :=
      continuous_const.div (continuous_const.add
        ((hψ₀_diff.continuous.div_const (M k)).pow 2)) fun _ ↦ ne_of_gt (by positivity)
    have hm : AEStronglyMeasurable (gradient (φ k)) μ :=
      (hcont.aestronglyMeasurable.smul hψ_grad.aestronglyMeasurable).congr
        (ae_of_all _ fun x ↦ (hφ_grad_eq k x).symm)
    exact hψ_grad.mono hm (ae_of_all _ (hφ_grad_le k))
  let i₀ : Fin n := ⟨0, by omega⟩
  let C : ℝ := (poincareKornConstant μ).toReal
  have hC_nonneg : 0 ≤ C := zero_le_one.trans (one_le_toReal_poincareKornConstant hn hμ hfin)
  have hgrad_sq_int := (memLp_two_iff_integrable_sq_norm hψ_grad.aestronglyMeasurable).mp hψ_grad
  let Bnd : ℝ := 4 * C * ∫ x, ‖gradient ψ x‖ ^ 2 ∂μ
  have hφ_sq_bound (k : ℕ) : ∫ x, φ k x ^ 2 ∂μ ≤ Bnd := by
    let vk := fun x ↦ φ k x • EuclideanSpace.single i₀ (1 : ℝ)
    have hvk_adm := isAdmissiblePKField_smul_single (hφ_diff k) (hφ_lp k) (hφ_mean k)
      (hφ_grad_lp k) i₀
    have hpk := (poincareKornInequality_iff_of_memLp_id hμ.memLp_id_two).mp
      (poincareKornInequality_toReal_poincareKornConstant hfin) vk hvk_adm
    rw [← integral_norm_sub_antisymProj_sq_eq_iInf hμ.memLp_id_two hvk_adm.memLp] at hpk
    have hbessel := half_integral_sq_le_sub_antisymProj_smul_single hμ (hφ_lp k) i₀
    have hsym_le : ∫ x, TauCeti.PDE.eucHsSq (symGrad vk x) ∂μ ≤ ∫ x, ‖gradient ψ x‖ ^ 2 ∂μ :=
      integral_mono ((memLp_symGrad_two_iff_integrable_eucHsSq vk).mp hvk_adm.memLp_symGrad)
        hgrad_sq_int fun x ↦ (eucHsSq_symGrad_smul_single_le (hφ_diff k) i₀ x).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hφ_grad_le k x) 2)
    dsimp only [Bnd]; linarith [mul_le_mul_of_nonneg_left hsym_le (by positivity : 0 ≤ 2 * C)]
  have hlintegral_le : ∫⁻ x, ENNReal.ofReal (ψ₀ x ^ 2) ∂μ ≤ ENNReal.ofReal Bnd := by
    have hliminf (x : EuclideanSpace ℝ (Fin n)) :
        ENNReal.ofReal (ψ₀ x ^ 2) = liminf (fun k : ℕ ↦ ENNReal.ofReal (φ k x ^ 2)) atTop :=
      ((ENNReal.continuous_ofReal.tendsto _).comp ((hφ_tendsto x).pow 2)).liminf_eq.symm
    simp_rw [hliminf]
    refine (lintegral_liminf_le fun k ↦
      ENNReal.measurable_ofReal.comp (((hφ_diff k).continuous.measurable).pow_const 2)).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun k ↦ ?_))
    change ∫⁻ x, ENNReal.ofReal (φ k x ^ 2) ∂μ ≤ ENNReal.ofReal Bnd
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq_of_memLp_two (hφ_lp k))
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hφ_sq_bound k)
  have hψ₀_lp : MemLp ψ₀ 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm hψ₀_diff.continuous.aestronglyMeasurable).mpr
      ⟨(hψ₀_diff.continuous.aestronglyMeasurable.norm).pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _),
      show (fun x ↦ ENNReal.ofReal (‖ψ₀ x‖ ^ 2)) = fun x ↦ ENNReal.ofReal (ψ₀ x ^ 2) by
        ext x; simp [Real.norm_eq_abs, sq_abs]]
    exact hlintegral_le.trans_lt ENNReal.ofReal_lt_top
  exact (hψ₀_lp.add (memLp_const c)).ae_eq (ae_of_all _ fun x ↦ by simp [ψ₀])

end ScalarUpgrade

end Papers.arxiv_2405_01441

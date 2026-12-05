module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Dong-Hyun Jung,
   Jeonghun Park, Wonjae Shin, "Rate-Splitting for Joint Unicast and Multicast Transmission in
   LEO Satellite Networks with Non-Uniform Traffic Demand", arXiv:2408.02872 (v1),
   https://arxiv.org/abs/2408.02872v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2408_02872.LogSumExpPortion
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# First-Order KKT Condition for Common-Rate Portion Allocation (Lemma 2)

Formalization of Section III-B Step II (Lemma 2 and equations (46)–(48)) together with its full
proof in Appendix B (equations (64)–(67)) of Jaehyup Seong, Juha Park, Dong-Hyun Jung,
Jeonghun Park, and Wonjae Shin, *Rate-Splitting for Joint Unicast and Multicast Transmission in
LEO Satellite Networks with Non-Uniform Traffic Demand* (`arXiv:2408.02872v1`).

All results in this module hold unconditionally under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* **Real inner-product continuous linear functional**:
  * `Papers.arxiv_2408_02872.noumRealInnerCLM`,
    `Papers.arxiv_2408_02872.noumRealInnerCLM_apply`,
    `Papers.arxiv_2408_02872.noumRealInnerCLM_eq_zero_iff`.
* **Fréchet derivative of fractional common-rate portion ratios (Appendix B, Eq. (64))**:
  * `Papers.arxiv_2408_02872.dotProduct_self_pos_of_ne_zero`,
    `Papers.arxiv_2408_02872.noumMatrixE_quadForm_div_sq`,
    `Papers.arxiv_2408_02872.hasFDerivAt_noumPortionRatio`,
    `Papers.arxiv_2408_02872.hasFDerivAt_noumPortionRatio_portionRatio`.
* **Portion KKT matrices $\mathbf{D}(\bar{\mathbf{f}}, \mathbf{v})$ and
  $\mathbf{E}(\bar{\mathbf{f}}, \mathbf{v})$ (Section III-B, Eqs. (47)–(48))**:
  * `Papers.arxiv_2408_02872.noumMatrixDKkt`,
    `Papers.arxiv_2408_02872.noumMatrixEKkt`,
    `Papers.arxiv_2408_02872.noumDiagDKkt`,
    `Papers.arxiv_2408_02872.noumDiagEKkt`,
    `Papers.arxiv_2408_02872.noumMatrixDKkt_eq_diagonal`,
    `Papers.arxiv_2408_02872.noumMatrixEKkt_eq_diagonal`,
    `Papers.arxiv_2408_02872.noumDiagDKkt_pos`,
    `Papers.arxiv_2408_02872.noumDiagEKkt_pos`,
    `Papers.arxiv_2408_02872.posDef_noumMatrixDKkt`,
    `Papers.arxiv_2408_02872.posDef_noumMatrixEKkt`,
    `Papers.arxiv_2408_02872.isUnit_noumMatrixDKkt`,
    `Papers.arxiv_2408_02872.isUnit_noumMatrixEKkt`.
* **First-order KKT condition with respect to $\mathbf{v}$ (Lemma 2 & Appendix B,
  Eqs. (46), (65)–(67))**:
  * `Papers.arxiv_2408_02872.hasFDerivAt_noumP5Objective_portion`,
    `Papers.arxiv_2408_02872.fderiv_noumP5Objective_portion`,
    `Papers.arxiv_2408_02872.noumKktPortion_of_eigenvector`,
    `Papers.arxiv_2408_02872.noumKktPortion_iff`.

## Source correspondence

In `arXiv.tex` (Section III-B Step II, lines 1258–1398, and
Appendix B, lines 2121–2204):
*  (Eq. (64)): `dotProduct_self_pos_of_ne_zero`,
  `noumMatrixE_quadForm_div_sq`, `hasFDerivAt_noumPortionRatio`,
  `hasFDerivAt_noumPortionRatio_portionRatio`.
* ,  (Eqs. (47)–(48)) and lines 2196–2197:
  `noumMatrixDKkt`, `noumMatrixEKkt`, `noumDiagDKkt`, `noumDiagEKkt`,
  `noumMatrixDKkt_eq_diagonal`, `noumMatrixEKkt_eq_diagonal`, `noumDiagDKkt_pos`,
  `noumDiagEKkt_pos`, `posDef_noumMatrixDKkt`, `posDef_noumMatrixEKkt`,
  `isUnit_noumMatrixDKkt`, `isUnit_noumMatrixEKkt`.
* ,  (Eqs. (65)–(66)):
  `hasFDerivAt_noumP5Objective_portion`, `fderiv_noumP5Objective_portion`,
  `noumKktPortion_linearized_iff`.
* , ,  (Lemma 2, Eqs. (46) and (67)):
  `noumMatrixEKkt_inv_mul_mulVec_eq_iff`, `noumKktPortion_of_eigenvector`, `noumKktPortion_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02872

open scoped BigOperators

/-! ### Real Inner-Product Linear Functional on $\mathbb{R}^\iota$ -/

section RealInnerCLM

variable {ι : Type*} [Fintype ι]

/-- Continuous $\mathbb{R}$-linear functional $h \mapsto \mathbf{g}^{\sf T} h = \mathbf{g} \cdot h$
representing a gradient vector $\mathbf{g} \in \mathbb{R}^\iota$ as a Fréchet derivative in
`(ι → ℝ) →L[ℝ] ℝ`. -/
noncomputable def noumRealInnerCLM (g : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  (∑ i : ι, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).copy
    (fun h ↦ g ⬝ᵥ h) (by ext h; simp [dotProduct])

@[simp, grind =]
theorem noumRealInnerCLM_apply (g h : ι → ℝ) :
    noumRealInnerCLM g h = g ⬝ᵥ h := by rfl

@[simp]
theorem noumRealInnerCLM_zero :
    noumRealInnerCLM (0 : ι → ℝ) = 0 := by
  ext h
  simp

/-- Additivity of `noumRealInnerCLM` in the gradient vector. -/
theorem noumRealInnerCLM_add (g₁ g₂ : ι → ℝ) :
    noumRealInnerCLM (g₁ + g₂) = noumRealInnerCLM g₁ + noumRealInnerCLM g₂ := by
  ext h
  simp [add_dotProduct]

/-- Subtraction linearity of `noumRealInnerCLM` in the gradient vector. -/
theorem noumRealInnerCLM_sub (g₁ g₂ : ι → ℝ) :
    noumRealInnerCLM (g₁ - g₂) = noumRealInnerCLM g₁ - noumRealInnerCLM g₂ := by
  ext h
  simp [sub_dotProduct]

/-- Negation linearity of `noumRealInnerCLM` in the gradient vector. -/
theorem noumRealInnerCLM_neg (g : ι → ℝ) :
    noumRealInnerCLM (-g) = -noumRealInnerCLM g := by
  ext h
  simp

/-- Real scalar homogeneity of `noumRealInnerCLM` in the gradient vector. -/
theorem noumRealInnerCLM_smul (c : ℝ) (g : ι → ℝ) :
    noumRealInnerCLM (c • g) = c • noumRealInnerCLM g := by
  ext h
  simp [smul_dotProduct]

/-- Finite-sum linearity of `noumRealInnerCLM` in the gradient vector. -/
theorem noumRealInnerCLM_sum {α : Type*} (s : Finset α) (f : α → ι → ℝ) :
    noumRealInnerCLM (∑ a ∈ s, f a) = ∑ a ∈ s, noumRealInnerCLM (f a) := by
  ext h
  simp only [noumRealInnerCLM_apply, FunLike.coe_sum, Finset.sum_apply, dotProduct, Finset.sum_mul]
  exact Finset.sum_comm

/-- Riesz faithfulness of `noumRealInnerCLM`: the linear functional `h ↦ g ⬝ᵥ h` vanishes
identically if and only if the gradient vector `g` is zero. -/
@[simp]
theorem noumRealInnerCLM_eq_zero_iff {g : ι → ℝ} :
    noumRealInnerCLM g = 0 ↔ g = 0 := by
  constructor
  · intro hg
    have hself : g ⬝ᵥ g = 0 := by
      simpa using ContinuousLinearMap.ext_iff.mp hg g
    rw [dotProduct] at hself
    have hall : ∀ i ∈ Finset.univ, g i * g i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (g i)).mp hself
    ext i
    exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))
  · rintro rfl
    exact noumRealInnerCLM_zero

end RealInnerCLM

/-! ### Fréchet Derivative of Fractional Portion Ratios -/

section PortionRatioDerivative

variable {K : ℕ}

/-- Strict positivity of the Euclidean self-dot-product $\mathbf{v}^{\sf T} \mathbf{v} > 0$ for any
nonzero real vector $\mathbf{v} \in \mathbb{R}^{K+1} \setminus \{0\}$. -/
theorem dotProduct_self_pos_of_ne_zero {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hv
  rw [dotProduct]
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
    ⟨m, Finset.mem_univ m, mul_self_pos.mpr hm⟩

/-- Equivalence rewriting the quadratic-form ratio
$(\mathbf{v}^{\sf T} \mathbf{E}_m \mathbf{v}) / (\mathbf{v}^{\sf T} \mathbf{v})^2$ as
$\mathrm{noumPortionRatio}(\mathbf{v}, m) / (\mathbf{v}^{\sf T} \mathbf{v})$. -/
theorem noumMatrixE_quadForm_div_sq (v : Fin (K + 1) → ℝ) (m : Fin (K + 1)) :
    (v ⬝ᵥ (noumMatrixE m).mulVec v) / (v ⬝ᵥ v) ^ 2 =
      noumPortionRatio v m / (v ⬝ᵥ v) := by
  rw [← noumPortionRatio_eq_quadForm, div_div, ← sq]

private theorem noumMatrixE_mulVec_apply (m i : Fin (K + 1)) (v : Fin (K + 1) → ℝ) :
    (noumMatrixE m).mulVec v i = if m = i then v m else 0 := by
  rw [noumMatrixE_def, Matrix.single_mulVec]
  by_cases hmi : m = i
  · subst hmi; simp
  · rw [Function.update_of_ne (Ne.symm hmi)]; simp [hmi]

private theorem hasFDerivAt_sum_sq (v : Fin (K + 1) → ℝ) :
    HasFDerivAt (fun y : Fin (K + 1) → ℝ ↦ ∑ j : Fin (K + 1), (y j) ^ 2)
      (noumRealInnerCLM ((2 : ℝ) • v)) v := by
  have hfn :
      (fun y : Fin (K + 1) → ℝ ↦ ∑ j : Fin (K + 1), (y j) ^ 2) =
        ∑ j : Fin (K + 1), fun y : Fin (K + 1) → ℝ ↦ (y j) ^ 2 := by
    ext y; simp
  rw [hfn]
  convert (HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
    (hasFDerivAt_apply (𝕜 := ℝ) j v).pow 2) using 1
  ext h
  simp [dotProduct]

private theorem hasFDerivAt_coord_sq (v : Fin (K + 1) → ℝ) (m : Fin (K + 1)) :
    HasFDerivAt (fun y : Fin (K + 1) → ℝ ↦ (y m) ^ 2)
      (noumRealInnerCLM ((2 : ℝ) • (noumMatrixE m).mulVec v)) v := by
  convert (hasFDerivAt_apply (𝕜 := ℝ) m v).pow 2 using 1
  ext h
  simp only [noumRealInnerCLM_apply, smul_apply, ContinuousLinearMap.proj_apply, dotProduct,
    Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
  rw [Finset.sum_eq_single m]
  · simp [noumMatrixE_mulVec_apply]
  · intro i _ him
    simp [noumMatrixE_mulVec_apply, Ne.symm him]
  · intro hm_mem
    exact (hm_mem (Finset.mem_univ m)).elim

/-- Fréchet derivative of the fractional portion ratio
$\mathbf{y} \mapsto (\mathbf{y}^{\sf T} \mathbf{E}_m \mathbf{y}) / (\mathbf{y}^{\sf T} \mathbf{y})$
at any nonzero $\mathbf{v} \in \mathbb{R}^{K+1} \setminus \{0\}$. -/
theorem hasFDerivAt_noumPortionRatio {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) (m : Fin (K + 1)) :
    HasFDerivAt (fun y ↦ noumPortionRatio y m)
      (noumRealInnerCLM ((2 : ℝ) •
        (((v ⬝ᵥ v)⁻¹ • noumMatrixE m -
          ((v ⬝ᵥ (noumMatrixE m).mulVec v) / (v ⬝ᵥ v) ^ 2) •
            (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ)).mulVec v))) v := by
  have hv_pos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv
  have hsum_eq : (∑ j : Fin (K + 1), (v j) ^ 2) = v ⬝ᵥ v := by
    simp [dotProduct, sq]
  have hsum_ne : (∑ j : Fin (K + 1), (v j) ^ 2) ≠ 0 := by
    rw [hsum_eq]; exact hv_pos.ne'
  have hquad_eq : (v m) ^ 2 = v ⬝ᵥ (noumMatrixE m).mulVec v := by
    rw [dotProduct, Finset.sum_eq_single m]
    · simp [noumMatrixE_mulVec_apply, sq]
    · intro i _ him
      simp [noumMatrixE_mulVec_apply, Ne.symm him]
    · intro hm_mem
      exact (hm_mem (Finset.mem_univ m)).elim
  have hinv :
      HasFDerivAt (fun y : Fin (K + 1) → ℝ ↦ (∑ j : Fin (K + 1), (y j) ^ 2)⁻¹)
        ((-((∑ j : Fin (K + 1), (v j) ^ 2) ^ 2)⁻¹) • noumRealInnerCLM ((2 : ℝ) • v)) v :=
    (hasDerivAt_inv hsum_ne).comp_hasFDerivAt v (hasFDerivAt_sum_sq v)
  have hprod :
      HasFDerivAt (fun y : Fin (K + 1) → ℝ ↦ (y m) ^ 2 * (∑ j : Fin (K + 1), (y j) ^ 2)⁻¹)
        ((v m) ^ 2 • ((-((∑ j : Fin (K + 1), (v j) ^ 2) ^ 2)⁻¹) •
            noumRealInnerCLM ((2 : ℝ) • v)) +
          (∑ j : Fin (K + 1), (v j) ^ 2)⁻¹ •
            noumRealInnerCLM ((2 : ℝ) • (noumMatrixE m).mulVec v)) v :=
    (hasFDerivAt_coord_sq v m).mul hinv
  have hfun :
      (fun y : Fin (K + 1) → ℝ ↦ noumPortionRatio y m) =
        fun y ↦ (y m) ^ 2 * (∑ j : Fin (K + 1), (y j) ^ 2)⁻¹ := by
    ext y
    rw [noumPortionRatio_def, div_eq_mul_inv]
  rw [hfun]
  convert hprod using 1
  ext h
  rw [hsum_eq, hquad_eq]
  simp only [noumRealInnerCLM_apply, add_apply, smul_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_sub, smul_dotProduct, sub_dotProduct, smul_eq_mul]
  ring

/-- Rewritten form of `hasFDerivAt_noumPortionRatio` expressing the identity-matrix coefficient via
`noumPortionRatio v m / (v ⬝ᵥ v)`. -/
theorem hasFDerivAt_noumPortionRatio_portionRatio {v : Fin (K + 1) → ℝ} (hv : v ≠ 0)
    (m : Fin (K + 1)) :
    HasFDerivAt (fun y ↦ noumPortionRatio y m)
      (noumRealInnerCLM ((2 : ℝ) •
        (((v ⬝ᵥ v)⁻¹ • noumMatrixE m -
          (noumPortionRatio v m / (v ⬝ᵥ v)) •
            (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ)).mulVec v))) v := by
  rw [← noumMatrixE_quadForm_div_sq]
  exact hasFDerivAt_noumPortionRatio hv m

end PortionRatioDerivative

/-! ### Portion KKT Matrices $\mathbf{D}$ and $\mathbf{E}$ -/

section PortionKktMatrices

variable {K Nt : ℕ}

/-- First-order KKT numerator matrix $\mathbf{D}(\bar{\mathbf{f}}, \mathbf{v}) \in
\mathbb{R}^{(K+1) \times (K+1)}$ for the common-rate portion vector $\mathbf{v}$. -/
noncomputable def noumMatrixDKkt (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  noumLambdaNum a γ σnSq P α rTarget fBar v •
    ((∑ j : Fin K,
        ((rTarget j / (v ⬝ᵥ v)) • noumMatrixE (Fin.castSucc j) +
          (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
            ((v ⬝ᵥ (noumMatrixE (Fin.castSucc j)).mulVec v) / (v ⬝ᵥ v)) *
            ((v ⬝ᵥ (noumMatrixE (Fin.castSucc j)).mulVec v) / (v ⬝ᵥ v) ^ 2)) •
            (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ) +
          (noumRayleighPrivateRate a γ σnSq P fBar j *
            ((v ⬝ᵥ (noumMatrixE (Fin.castSucc j)).mulVec v) / (v ⬝ᵥ v) ^ 2)) •
            (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ))) +
      ηMc •
        ((rTargetMc / (v ⬝ᵥ v)) • noumMatrixE (Fin.last K) +
          (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
            ((v ⬝ᵥ (noumMatrixE (Fin.last K)).mulVec v) / (v ⬝ᵥ v)) *
            ((v ⬝ᵥ (noumMatrixE (Fin.last K)).mulVec v) / (v ⬝ᵥ v) ^ 2)) •
            (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ)))

theorem noumMatrixDKkt_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v =
      noumLambdaNum a γ σnSq P α rTarget fBar v •
        ((∑ j : Fin K,
            ((rTarget j / (v ⬝ᵥ v)) • noumMatrixE (Fin.castSucc j) +
              (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
                ((v ⬝ᵥ (noumMatrixE (Fin.castSucc j)).mulVec v) / (v ⬝ᵥ v)) *
                ((v ⬝ᵥ (noumMatrixE (Fin.castSucc j)).mulVec v) / (v ⬝ᵥ v) ^ 2)) •
                (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ) +
              (noumRayleighPrivateRate a γ σnSq P fBar j *
                ((v ⬝ᵥ (noumMatrixE (Fin.castSucc j)).mulVec v) / (v ⬝ᵥ v) ^ 2)) •
                (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ))) +
          ηMc •
            ((rTargetMc / (v ⬝ᵥ v)) • noumMatrixE (Fin.last K) +
              (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
                ((v ⬝ᵥ (noumMatrixE (Fin.last K)).mulVec v) / (v ⬝ᵥ v)) *
                ((v ⬝ᵥ (noumMatrixE (Fin.last K)).mulVec v) / (v ⬝ᵥ v) ^ 2)) •
                (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ))) := by rfl

/-- First-order KKT denominator matrix $\mathbf{E}(\bar{\mathbf{f}}, \mathbf{v}) \in
\mathbb{R}^{(K+1) \times (K+1)}$ for the common-rate portion vector $\mathbf{v}$. -/
noncomputable def noumMatrixEKkt (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  noumLambdaDen a γ σnSq P α rTargetMc ηMc fBar v •
    ((∑ j : Fin K,
        ((rTarget j *
            ((v ⬝ᵥ (noumMatrixE (Fin.castSucc j)).mulVec v) / (v ⬝ᵥ v) ^ 2)) •
            (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ) +
          (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
            ((v ⬝ᵥ (noumMatrixE (Fin.castSucc j)).mulVec v) / (v ⬝ᵥ v)) / (v ⬝ᵥ v)) •
            noumMatrixE (Fin.castSucc j) +
          (noumRayleighPrivateRate a γ σnSq P fBar j / (v ⬝ᵥ v)) •
            noumMatrixE (Fin.castSucc j))) +
      ηMc •
        ((rTargetMc *
            ((v ⬝ᵥ (noumMatrixE (Fin.last K)).mulVec v) / (v ⬝ᵥ v) ^ 2)) •
            (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ) +
          (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
            ((v ⬝ᵥ (noumMatrixE (Fin.last K)).mulVec v) / (v ⬝ᵥ v)) / (v ⬝ᵥ v)) •
            noumMatrixE (Fin.last K)))

theorem noumMatrixEKkt_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v =
      noumLambdaDen a γ σnSq P α rTargetMc ηMc fBar v •
        ((∑ j : Fin K,
            ((rTarget j *
                ((v ⬝ᵥ (noumMatrixE (Fin.castSucc j)).mulVec v) / (v ⬝ᵥ v) ^ 2)) •
                (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ) +
              (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
                ((v ⬝ᵥ (noumMatrixE (Fin.castSucc j)).mulVec v) / (v ⬝ᵥ v)) / (v ⬝ᵥ v)) •
                noumMatrixE (Fin.castSucc j) +
              (noumRayleighPrivateRate a γ σnSq P fBar j / (v ⬝ᵥ v)) •
                noumMatrixE (Fin.castSucc j))) +
          ηMc •
            ((rTargetMc *
                ((v ⬝ᵥ (noumMatrixE (Fin.last K)).mulVec v) / (v ⬝ᵥ v) ^ 2)) •
                (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ) +
              (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
                ((v ⬝ᵥ (noumMatrixE (Fin.last K)).mulVec v) / (v ⬝ᵥ v)) / (v ⬝ᵥ v)) •
                noumMatrixE (Fin.last K))) := by rfl

/-- Diagonal entry vector of the portion KKT matrix $\mathbf{D}(\bar{\mathbf{f}}, \mathbf{v})$. -/
noncomputable def noumDiagDKkt (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) : Fin (K + 1) → ℝ :=
  fun m ↦
    noumLambdaNum a γ σnSq P α rTarget fBar v *
      (Fin.lastCases (ηMc * (rTargetMc / (v ⬝ᵥ v))) (fun j ↦ rTarget j / (v ⬝ᵥ v)) m +
        (∑ j : Fin K,
          (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
              noumPortionRatio v (Fin.castSucc j) *
              (noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v)) +
            noumRayleighPrivateRate a γ σnSq P fBar j *
              (noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v)))) +
        ηMc *
          (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
            noumPortionRatio v (Fin.last K) *
            (noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v))))

theorem noumDiagDKkt_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumDiagDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v =
      fun m ↦
        noumLambdaNum a γ σnSq P α rTarget fBar v *
          (Fin.lastCases (ηMc * (rTargetMc / (v ⬝ᵥ v))) (fun j ↦ rTarget j / (v ⬝ᵥ v)) m +
            (∑ j : Fin K,
              (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
                  noumPortionRatio v (Fin.castSucc j) *
                  (noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v)) +
                noumRayleighPrivateRate a γ σnSq P fBar j *
                  (noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v)))) +
            ηMc *
              (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
                noumPortionRatio v (Fin.last K) *
                (noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v)))) := by rfl

@[simp, grind =]
theorem noumDiagDKkt_apply (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) (m : Fin (K + 1)) :
    noumDiagDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v m =
      noumLambdaNum a γ σnSq P α rTarget fBar v *
        (Fin.lastCases (ηMc * (rTargetMc / (v ⬝ᵥ v))) (fun j ↦ rTarget j / (v ⬝ᵥ v)) m +
          (∑ j : Fin K,
            (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
                noumPortionRatio v (Fin.castSucc j) *
                (noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v)) +
              noumRayleighPrivateRate a γ σnSq P fBar j *
                (noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v)))) +
          ηMc *
            (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
              noumPortionRatio v (Fin.last K) *
              (noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v)))) := by rfl

/-- Diagonal entry vector of the portion KKT matrix $\mathbf{E}(\bar{\mathbf{f}}, \mathbf{v})$. -/
noncomputable def noumDiagEKkt (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) : Fin (K + 1) → ℝ :=
  fun m ↦
    noumLambdaDen a γ σnSq P α rTargetMc ηMc fBar v *
      (Fin.lastCases
          (ηMc * (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
            noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v)))
          (fun j ↦
            noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
              noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v) +
            noumRayleighPrivateRate a γ σnSq P fBar j / (v ⬝ᵥ v)) m +
        (∑ j : Fin K,
          rTarget j * (noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v))) +
        ηMc * (rTargetMc * (noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v))))

theorem noumDiagEKkt_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumDiagEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v =
      fun m ↦
        noumLambdaDen a γ σnSq P α rTargetMc ηMc fBar v *
          (Fin.lastCases
              (ηMc * (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
                noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v)))
              (fun j ↦
                noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
                  noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v) +
                noumRayleighPrivateRate a γ σnSq P fBar j / (v ⬝ᵥ v)) m +
            (∑ j : Fin K,
              rTarget j * (noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v))) +
            ηMc * (rTargetMc * (noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v)))) := by rfl

@[simp, grind =]
theorem noumDiagEKkt_apply (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) (m : Fin (K + 1)) :
    noumDiagEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v m =
      noumLambdaDen a γ σnSq P α rTargetMc ηMc fBar v *
        (Fin.lastCases
            (ηMc * (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
              noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v)))
            (fun j ↦
              noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
                noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v) +
              noumRayleighPrivateRate a γ σnSq P fBar j / (v ⬝ᵥ v)) m +
          (∑ j : Fin K,
            rTarget j * (noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v))) +
          ηMc * (rTargetMc * (noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v)))) := by rfl

/-- Exact diagonal-matrix representation of $\mathbf{D}(\bar{\mathbf{f}}, \mathbf{v})$. -/
theorem noumMatrixDKkt_eq_diagonal (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v =
      Matrix.diagonal (noumDiagDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) := by
  ext p q
  rw [noumMatrixDKkt_def]
  simp_rw [noumMatrixE_quadForm_div_sq, noumPortionRatio_eq_quadForm]
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.diagonal_apply_eq, noumDiagDKkt_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sum_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rcases Fin.eq_castSucc_or_eq_last p with ⟨k, rfl⟩ | rfl
    · have hne : Fin.last K ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
      simp only [Fin.lastCases_castSucc, noumMatrixE_apply, and_self, Fin.castSucc_inj, hne,
        ↓reduceIte, mul_zero, mul_ite, mul_one, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ]
      ring
    · simp only [Fin.lastCases_last, noumMatrixE_apply, and_self, ↓reduceIte,
        Fin.castSucc_ne_last, mul_zero, zero_add, mul_one]
      ring
  · have hnot : ∀ r : Fin (K + 1), ¬(r = p ∧ r = q) := fun _ ⟨h1, h2⟩ ↦ hpq (h1.symm.trans h2)
    simp [Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq, Matrix.sum_apply, hnot]

/-- Exact diagonal-matrix representation of $\mathbf{E}(\bar{\mathbf{f}}, \mathbf{v})$. -/
theorem noumMatrixEKkt_eq_diagonal (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v =
      Matrix.diagonal (noumDiagEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) := by
  ext p q
  rw [noumMatrixEKkt_def]
  simp_rw [noumMatrixE_quadForm_div_sq, noumPortionRatio_eq_quadForm]
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.diagonal_apply_eq, noumDiagEKkt_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sum_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rcases Fin.eq_castSucc_or_eq_last p with ⟨k, rfl⟩ | rfl
    · have hne : Fin.last K ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
      simp only [Fin.lastCases_castSucc, noumMatrixE_apply, and_self, Fin.castSucc_inj, hne,
        ↓reduceIte, mul_zero, mul_ite, mul_one, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ]
      ring
    · simp only [Fin.lastCases_last, noumMatrixE_apply, and_self, ↓reduceIte,
        Fin.castSucc_ne_last, mul_zero, add_zero, mul_one]
      ring
  · have hnot : ∀ r : Fin (K + 1), ¬(r = p ∧ r = q) := fun _ ⟨h1, h2⟩ ↦ hpq (h1.symm.trans h2)
    simp [Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq, Matrix.sum_apply, hnot]

/-- Every diagonal entry of $\mathbf{D}(\bar{\mathbf{f}}, \mathbf{v})$ is strictly positive when
$K \geq 1$, $\alpha > 0$, $\gamma_k \geq 0$, $\sigma_n^2 > 0$, $P > 0$, $\mathbf{v} \neq 0$,
$R_{{\sf target}, j} > 0$, $R_{\sf target, mc} > 0$, and $\eta_{\sf mc} > 0$. -/
theorem noumDiagDKkt_pos [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) (m : Fin (K + 1)) :
    0 < noumDiagDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v m := by
  rw [noumDiagDKkt_apply]
  have hv_pos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv
  have hLSE : 0 ≤ noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) :=
    noumLogSumExp_nonneg hα fun k ↦ noumRayleighCommonRate_nonneg a γ σnSq P fBar k (hγ k) hσ hP
  have hlead :
      0 < Fin.lastCases (motive := fun _ ↦ ℝ)
        (ηMc * (rTargetMc / (v ⬝ᵥ v))) (fun j ↦ rTarget j / (v ⬝ᵥ v)) m := by
    rcases Fin.eq_castSucc_or_eq_last m with ⟨j, rfl⟩ | rfl
    · rw [Fin.lastCases_castSucc]
      exact div_pos (hrTarget j) hv_pos
    · rw [Fin.lastCases_last]
      exact mul_pos hηMc (div_pos hrTargetMc hv_pos)
  have hsum_nonneg :
      0 ≤ ∑ j : Fin K,
        (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
            noumPortionRatio v (Fin.castSucc j) *
            (noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v)) +
          noumRayleighPrivateRate a γ σnSq P fBar j *
            (noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v))) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hq : 0 ≤ noumPortionRatio v (Fin.castSucc j) := noumPortionRatio_nonneg v _
    have hpriv : 0 ≤ noumRayleighPrivateRate a γ σnSq P fBar j :=
      noumRayleighPrivateRate_nonneg a γ σnSq P fBar j (hγ j) hσ hP
    positivity
  have hmc_nonneg :
      0 ≤ ηMc *
        (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
          noumPortionRatio v (Fin.last K) *
          (noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v))) := by
    have hq : 0 ≤ noumPortionRatio v (Fin.last K) := noumPortionRatio_nonneg v _
    positivity
  exact mul_pos (noumLambdaNum_pos a γ σnSq P α rTarget fBar v) (by linarith)

/-- Every diagonal entry of $\mathbf{E}(\bar{\mathbf{f}}, \mathbf{v})$ is strictly positive when
$K \geq 1$, $\alpha > 0$, $\gamma_k \geq 0$, $\sigma_n^2 > 0$, $P > 0$, $\mathbf{v} \neq 0$,
$R_{{\sf target}, j} > 0$, $R_{\sf target, mc} > 0$, and $\eta_{\sf mc} > 0$. -/
theorem noumDiagEKkt_pos [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) (m : Fin (K + 1)) :
    0 < noumDiagEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v m := by
  rw [noumDiagEKkt_apply]
  have hv_pos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv
  have hLSE : 0 ≤ noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) :=
    noumLogSumExp_nonneg hα fun k ↦ noumRayleighCommonRate_nonneg a γ σnSq P fBar k (hγ k) hσ hP
  have hdiag_nonneg :
      0 ≤ Fin.lastCases (motive := fun _ ↦ ℝ)
        (ηMc * (noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
          noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v)))
        (fun j ↦
          noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) *
            noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v) +
          noumRayleighPrivateRate a γ σnSq P fBar j / (v ⬝ᵥ v)) m := by
    rcases Fin.eq_castSucc_or_eq_last m with ⟨j, rfl⟩ | rfl
    · rw [Fin.lastCases_castSucc]
      have hq : 0 ≤ noumPortionRatio v (Fin.castSucc j) := noumPortionRatio_nonneg v _
      have hpriv : 0 ≤ noumRayleighPrivateRate a γ σnSq P fBar j :=
        noumRayleighPrivateRate_nonneg a γ σnSq P fBar j (hγ j) hσ hP
      positivity
    · rw [Fin.lastCases_last]
      have hq : 0 ≤ noumPortionRatio v (Fin.last K) := noumPortionRatio_nonneg v _
      positivity
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hv
  have hsum_sq_pos : 0 < ∑ j : Fin (K + 1), (v j) ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨m₀, Finset.mem_univ m₀, sq_pos_of_ne_zero hm₀⟩
  have hq₀_pos : 0 < noumPortionRatio v m₀ := by
    rw [noumPortionRatio_def]
    exact div_pos (sq_pos_of_ne_zero hm₀) hsum_sq_pos
  have hshift_pos :
      0 < (∑ j : Fin K, rTarget j * (noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v))) +
        ηMc * (rTargetMc * (noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v))) := by
    rcases Fin.eq_castSucc_or_eq_last m₀ with ⟨j₀, rfl⟩ | rfl
    · have hsum_pos :
          0 < ∑ j : Fin K, rTarget j * (noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v)) :=
        Finset.sum_pos'
          (fun j _ ↦
            mul_nonneg (hrTarget j).le (div_nonneg (noumPortionRatio_nonneg v _) hv_pos.le))
          ⟨j₀, Finset.mem_univ j₀, mul_pos (hrTarget j₀) (div_pos hq₀_pos hv_pos)⟩
      have hmc_nonneg : 0 ≤ ηMc * (rTargetMc * (noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v))) :=
        mul_nonneg hηMc.le
          (mul_nonneg hrTargetMc.le (div_nonneg (noumPortionRatio_nonneg v _) hv_pos.le))
      linarith
    · have hsum_nonneg :
          0 ≤ ∑ j : Fin K, rTarget j * (noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v)) :=
        Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hrTarget j).le (div_nonneg (noumPortionRatio_nonneg v _) hv_pos.le)
      have hmc_pos : 0 < ηMc * (rTargetMc * (noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v))) :=
        mul_pos hηMc (mul_pos hrTargetMc (div_pos hq₀_pos hv_pos))
      linarith
  exact mul_pos (noumLambdaDen_pos a γ σnSq P α rTargetMc ηMc fBar v) (by linarith)

private theorem posDef_diagonal_of_pos {d : Fin (K + 1) → ℝ} (hd : ∀ m, 0 < d m) :
    (Matrix.diagonal d).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_diagonal d) fun x hx ↦ ?_
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hx
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, star_trivial]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨m, Finset.mem_univ m, ?_⟩
  · rw [show x i * (d i * x i) = d i * (x i * x i) by ring]
    exact mul_nonneg (hd i).le (mul_self_nonneg (x i))
  · rw [show x m * (d m * x m) = d m * (x m * x m) by ring]
    exact mul_pos (hd m) (mul_self_pos.mpr hm)

/-- Positive-definiteness of $\mathbf{D}(\bar{\mathbf{f}}, \mathbf{v})$ when $K \geq 1$,
$\alpha > 0$, $\gamma_k \geq 0$, $\sigma_n^2 > 0$, $P > 0$, $\mathbf{v} \neq 0$,
$R_{{\sf target}, j} > 0$, $R_{\sf target, mc} > 0$, and $\eta_{\sf mc} > 0$. -/
theorem posDef_noumMatrixDKkt [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    (noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).PosDef := by
  rw [noumMatrixDKkt_eq_diagonal]
  exact posDef_diagonal_of_pos
    (noumDiagDKkt_pos a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc fBar hv)

/-- Positive-definiteness of $\mathbf{E}(\bar{\mathbf{f}}, \mathbf{v})$ when $K \geq 1$,
$\alpha > 0$, $\gamma_k \geq 0$, $\sigma_n^2 > 0$, $P > 0$, $\mathbf{v} \neq 0$,
$R_{{\sf target}, j} > 0$, $R_{\sf target, mc} > 0$, and $\eta_{\sf mc} > 0$. -/
theorem posDef_noumMatrixEKkt [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).PosDef := by
  rw [noumMatrixEKkt_eq_diagonal]
  exact posDef_diagonal_of_pos
    (noumDiagEKkt_pos a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc fBar hv)

/-- Nonsingularity (`IsUnit`) of $\mathbf{D}(\bar{\mathbf{f}}, \mathbf{v})$ when $K \geq 1$,
$\alpha > 0$, $\gamma_k \geq 0$, $\sigma_n^2 > 0$, $P > 0$, $\mathbf{v} \neq 0$,
$R_{{\sf target}, j} > 0$, $R_{\sf target, mc} > 0$, and $\eta_{\sf mc} > 0$. -/
theorem isUnit_noumMatrixDKkt [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    IsUnit (noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) :=
  (posDef_noumMatrixDKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc fBar hv).isUnit

/-- Nonsingularity (`IsUnit`) of $\mathbf{E}(\bar{\mathbf{f}}, \mathbf{v})$ when $K \geq 1$,
$\alpha > 0$, $\gamma_k \geq 0$, $\sigma_n^2 > 0$, $P > 0$, $\mathbf{v} \neq 0$,
$R_{{\sf target}, j} > 0$, $R_{\sf target, mc} > 0$, and $\eta_{\sf mc} > 0$. -/
theorem isUnit_noumMatrixEKkt [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    IsUnit (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) :=
  (posDef_noumMatrixEKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc fBar hv).isUnit

end PortionKktMatrices

/-! ### First-Order KKT Condition with Respect to $\mathbf{v}$ -/

section KktPortionCondition

variable {K Nt : ℕ}

private theorem hasFDerivAt_sq_sub_portion
    {q : (Fin (K + 1) → ℝ) → ℝ} {g : Fin (K + 1) → ℝ} {v : Fin (K + 1) → ℝ}
    (c b L : ℝ) (hq : HasFDerivAt q (noumRealInnerCLM g) v) :
    HasFDerivAt (fun y ↦ (c - (b + q y * L)) ^ 2)
      (noumRealInnerCLM ((-2 * L * (c - (b + q v * L))) • g)) v := by
  have hlin :
      HasFDerivAt (fun y ↦ c - (b + q y * L))
        (0 - (0 + L • noumRealInnerCLM g)) v :=
    (hasFDerivAt_const c v).sub ((hasFDerivAt_const b v).add (hq.mul_const L))
  convert hlin.pow 2 using 1
  ext h
  simp only [noumRealInnerCLM_apply, smul_apply, zero_add, zero_sub, neg_apply, smul_dotProduct,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- Fréchet derivative of the unconstrained rate-matching objective
$\mathbf{y} \mapsto f(\bar{\mathbf{f}}, \mathbf{y})$ with respect to the common-rate portion
vector $\mathbf{v}$ at any $\mathbf{v} \neq 0$, factored into
$\mathbf{D}(\bar{\mathbf{f}}, \mathbf{v}) \mathbf{v} -
\lambda(\bar{\mathbf{f}}, \mathbf{v}) \mathbf{E}(\bar{\mathbf{f}}, \mathbf{v}) \mathbf{v}$. -/
theorem hasFDerivAt_noumP5Objective_portion (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P α : ℝ) (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    HasFDerivAt (fun y ↦ noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar y)
      (noumRealInnerCLM
        (-(4 * noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) /
            noumLambdaNum a γ σnSq P α rTarget fBar v) •
          ((noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v -
            noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v •
              (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v))) v := by
  set L := noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar)
  let gradRatio : Fin (K + 1) → Fin (K + 1) → ℝ := fun r ↦
    (2 : ℝ) • (((v ⬝ᵥ v)⁻¹ • noumMatrixE r -
      (noumPortionRatio v r / (v ⬝ᵥ v)) •
        (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ)).mulVec v)
  have huni :
      HasFDerivAt
        (fun y ↦ ∑ j : Fin K,
          (rTarget j - (noumRayleighPrivateRate a γ σnSq P fBar j +
            noumCommonPortionUnicast a γ σnSq P α fBar y j)) ^ 2)
        (noumRealInnerCLM (∑ j : Fin K,
          (-2 * L * (rTarget j - (noumRayleighPrivateRate a γ σnSq P fBar j +
            noumPortionRatio v (Fin.castSucc j) * L))) • gradRatio (Fin.castSucc j))) v := by
    have hfn :
        (fun y ↦ ∑ j : Fin K,
          (rTarget j - (noumRayleighPrivateRate a γ σnSq P fBar j +
            noumCommonPortionUnicast a γ σnSq P α fBar y j)) ^ 2) =
        ∑ j : Fin K, fun y ↦
          (rTarget j - (noumRayleighPrivateRate a γ σnSq P fBar j +
            noumPortionRatio y (Fin.castSucc j) * L)) ^ 2 := by
      ext y; simp [noumCommonPortionUnicast_def, L]
    rw [hfn, noumRealInnerCLM_sum]
    exact HasFDerivAt.sum fun j _ ↦
      hasFDerivAt_sq_sub_portion (rTarget j) (noumRayleighPrivateRate a γ σnSq P fBar j) L
        (hasFDerivAt_noumPortionRatio_portionRatio hv (Fin.castSucc j))
  have hmc :
      HasFDerivAt
        (fun y ↦ ηMc * (rTargetMc - noumCommonPortionMulticast a γ σnSq P α fBar y) ^ 2)
        (noumRealInnerCLM (ηMc •
          ((-2 * L * (rTargetMc - (0 + noumPortionRatio v (Fin.last K) * L))) •
            gradRatio (Fin.last K)))) v := by
    rw [noumRealInnerCLM_smul]
    simpa only [zero_add, noumCommonPortionMulticast_def] using
      (hasFDerivAt_sq_sub_portion rTargetMc 0 L
        (hasFDerivAt_noumPortionRatio_portionRatio hv (Fin.last K))).const_mul ηMc
  have htot := huni.add hmc
  rw [← noumRealInnerCLM_add] at htot
  have hobj :
      (fun y ↦ noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar y) =
        fun y ↦
          (∑ j : Fin K,
            (rTarget j - (noumRayleighPrivateRate a γ σnSq P fBar j +
              noumCommonPortionUnicast a γ σnSq P α fBar y j)) ^ 2) +
          ηMc * (rTargetMc - noumCommonPortionMulticast a γ σnSq P α fBar y) ^ 2 := by
    ext y; exact noumP5Objective_def a γ σnSq P α rTarget rTargetMc ηMc fBar y
  rw [hobj]
  convert htot using 2
  have hnum_ne : (noumLambdaNum a γ σnSq P α rTarget fBar v) ≠ 0 :=
    (noumLambdaNum_pos a γ σnSq P α rTarget fBar v).ne'
  have hcancel := noumLambda_mul_noumLambdaDen a γ σnSq P α rTarget rTargetMc ηMc fBar v
  have hsum_tail (c : ℝ) :
      (∑ x : Fin K,
        -2 * L * (rTarget x - (noumRayleighPrivateRate a γ σnSq P fBar x +
          noumPortionRatio v (Fin.castSucc x) * L)) *
          (2 * -(noumPortionRatio v (Fin.castSucc x) / (v ⬝ᵥ v) * c))) =
      4 * L * ((∑ x : Fin K, rTarget x * (noumPortionRatio v (Fin.castSucc x) / (v ⬝ᵥ v))) -
        ∑ x : Fin K,
          (L * noumPortionRatio v (Fin.castSucc x) *
              (noumPortionRatio v (Fin.castSucc x) / (v ⬝ᵥ v)) +
            noumRayleighPrivateRate a γ σnSq P fBar x *
              (noumPortionRatio v (Fin.castSucc x) / (v ⬝ᵥ v)))) * c := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  ext m
  rw [noumMatrixDKkt_eq_diagonal, noumMatrixEKkt_eq_diagonal]
  simp only [gradRatio, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    Matrix.mulVec_diagonal, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    noumMatrixE_mulVec_apply, noumDiagDKkt_apply, noumDiagEKkt_apply, smul_eq_mul]
  set dInner := Fin.lastCases (ηMc * (rTargetMc / (v ⬝ᵥ v))) (fun j ↦ rTarget j / (v ⬝ᵥ v)) m +
    (∑ j : Fin K,
      (L * noumPortionRatio v (Fin.castSucc j) *
          (noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v)) +
        noumRayleighPrivateRate a γ σnSq P fBar j *
          (noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v)))) +
    ηMc * (L * noumPortionRatio v (Fin.last K) * (noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v)))
  set eInner := Fin.lastCases
      (ηMc * (L * noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v)))
      (fun j ↦ L * noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v) +
        noumRayleighPrivateRate a γ σnSq P fBar j / (v ⬝ᵥ v)) m +
    (∑ j : Fin K, rTarget j * (noumPortionRatio v (Fin.castSucc j) / (v ⬝ᵥ v))) +
    ηMc * (rTargetMc * (noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v)))
  have hRHS :
      -(4 * L / noumLambdaNum a γ σnSq P α rTarget fBar v) *
        (noumLambdaNum a γ σnSq P α rTarget fBar v * dInner * v m -
          noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v *
            (noumLambdaDen a γ σnSq P α rTargetMc ηMc fBar v * eInner * v m)) =
      -4 * L * (dInner - eInner) * v m := by
    rw [← mul_assoc (noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v),
      ← mul_assoc (noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v), hcancel]
    field_simp [hnum_ne]
  rw [hRHS]
  dsimp only [dInner, eInner]
  rcases Fin.eq_castSucc_or_eq_last m with ⟨k, rfl⟩ | rfl
  · have hne : Fin.last K ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
    simp only [Fin.lastCases_castSucc, Fin.castSucc_inj, hne, ↓reduceIte, mul_zero, zero_sub,
      zero_add]
    have hite :
        (∑ x : Fin K,
          -2 * L * (rTarget x - (noumRayleighPrivateRate a γ σnSq P fBar x +
            noumPortionRatio v (Fin.castSucc x) * L)) *
            (2 * ((v ⬝ᵥ v)⁻¹ * (if x = k then v (Fin.castSucc x) else 0) -
              noumPortionRatio v (Fin.castSucc x) / (v ⬝ᵥ v) * v (Fin.castSucc k)))) =
        (∑ x : Fin K,
          if x = k then
            -2 * L * (rTarget x - (noumRayleighPrivateRate a γ σnSq P fBar x +
              noumPortionRatio v (Fin.castSucc x) * L)) *
              (2 * ((v ⬝ᵥ v)⁻¹ * v (Fin.castSucc x)))
          else 0) +
        (∑ x : Fin K,
          -2 * L * (rTarget x - (noumRayleighPrivateRate a γ σnSq P fBar x +
            noumPortionRatio v (Fin.castSucc x) * L)) *
            (2 * -(noumPortionRatio v (Fin.castSucc x) / (v ⬝ᵥ v) * v (Fin.castSucc k)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with hxk <;> ring
    rw [hite, Finset.sum_ite_eq' Finset.univ k, hsum_tail (v k.castSucc)]
    simp only [Finset.mem_univ, ↓reduceIte, div_eq_mul_inv (rTarget k),
      div_eq_mul_inv (L * noumPortionRatio v (Fin.castSucc k)),
      div_eq_mul_inv (noumRayleighPrivateRate a γ σnSq P fBar k)]
    ring
  · simp only [Fin.lastCases_last, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, zero_sub, zero_add]
    rw [hsum_tail (v (Fin.last K)), div_eq_mul_inv rTargetMc,
      div_eq_mul_inv (L * noumPortionRatio v (Fin.last K))]
    ring

/-- Explicit `fderiv` formula for the unconstrained rate-matching objective with respect to
$\mathbf{v}$ at any $\mathbf{v} \neq 0$. -/
theorem fderiv_noumP5Objective_portion (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P α : ℝ) (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    fderiv ℝ (fun y ↦ noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar y) v =
      noumRealInnerCLM
        (-(4 * noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) /
            noumLambdaNum a γ σnSq P α rTarget fBar v) •
          ((noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v -
            noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v •
              (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v)) :=
  (hasFDerivAt_noumP5Objective_portion a γ σnSq P α rTarget rTargetMc ηMc fBar hv).fderiv

/-- Linearized KKT equivalence before left-multiplying by $\mathbf{E}^{-1}$: when
$\mathbf{v} \neq 0$ and the LogSumExp common rate is nonzero, stationarity of the objective with
respect to $\mathbf{v}$ is equivalent to
$\mathbf{D}(\bar{\mathbf{f}}, \mathbf{v}) \mathbf{v} =
\lambda(\bar{\mathbf{f}}, \mathbf{v}) \mathbf{E}(\bar{\mathbf{f}}, \mathbf{v}) \mathbf{v}$. -/
theorem noumKktPortion_linearized_iff (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P α : ℝ) (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0)
    (hLSE : noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) ≠ 0) :
    fderiv ℝ (fun y ↦ noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar y) v = 0 ↔
      (noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v =
        noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v •
          (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v := by
  rw [fderiv_noumP5Objective_portion a γ σnSq P α rTarget rTargetMc ηMc fBar hv,
    noumRealInnerCLM_eq_zero_iff, smul_eq_zero]
  have hscalar_ne :
      -(4 * noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) /
          noumLambdaNum a γ σnSq P α rTarget fBar v) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) hLSE)
      (noumLambdaNum_pos a γ σnSq P α rTarget fBar v).ne')
  simp [hscalar_ne, sub_eq_zero]

/-- Equivalence between the generalized eigenvector form
$\mathbf{D}(\bar{\mathbf{f}}, \mathbf{v}) \mathbf{v} =
\lambda(\bar{\mathbf{f}}, \mathbf{v}) \mathbf{E}(\bar{\mathbf{f}}, \mathbf{v}) \mathbf{v}$
and the standard nonlinear eigenvalue form
$\mathbf{E}(\bar{\mathbf{f}}, \mathbf{v})^{-1}
\mathbf{D}(\bar{\mathbf{f}}, \mathbf{v}) \mathbf{v} =
\lambda(\bar{\mathbf{f}}, \mathbf{v}) \mathbf{v}$ when $K \geq 1$, $\alpha > 0$, $\gamma_k \geq 0$,
$\sigma_n^2 > 0$, $P > 0$, $\mathbf{v} \neq 0$, $R_{{\sf target}, j} > 0$,
$R_{\sf target, mc} > 0$, and $\eta_{\sf mc} > 0$. -/
theorem noumMatrixEKkt_inv_mul_mulVec_eq_iff [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    ((noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
        noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v =
      noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v • v ↔
    (noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v =
      noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v •
        (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v := by
  set D := noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v
  set E := noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v
  set lam := noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v
  have hdet : IsUnit E.det :=
    (Matrix.isUnit_iff_isUnit_det E).mp
      (isUnit_noumMatrixEKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc fBar hv)
  constructor
  · intro heig
    have hmul := congrArg E.mulVec heig
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mul, Matrix.mulVec_smul] at hmul
  · intro hlin
    rw [← Matrix.mulVec_mulVec, hlin, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Sufficiency of the nonlinear eigenvalue equation for first-order KKT stationarity with respect
to $\mathbf{v}$: when $K \geq 1$, $\alpha > 0$, $\gamma_k \geq 0$, $\sigma_n^2 > 0$, $P > 0$,
$\mathbf{v} \neq 0$, $R_{{\sf target}, j} > 0$, $R_{\sf target, mc} > 0$, and $\eta_{\sf mc} > 0$,
satisfying
$\mathbf{E}(\bar{\mathbf{f}}, \mathbf{v})^{-1} \mathbf{D}(\bar{\mathbf{f}}, \mathbf{v}) \mathbf{v}
= \lambda(\bar{\mathbf{f}}, \mathbf{v}) \mathbf{v}$ implies
$\mathrm{fderiv}\ \mathbb{R}\ (f(\bar{\mathbf{f}}, \cdot))\ \mathbf{v} = 0$. -/
theorem noumKktPortion_of_eigenvector [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0)
    (heig :
      ((noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
          noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v =
        noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v • v) :
    fderiv ℝ (fun y ↦ noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar y) v = 0 := by
  have hlin :
      (noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v =
        noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v •
          (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v :=
    (noumMatrixEKkt_inv_mul_mulVec_eq_iff a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc
      fBar hv).mp heig
  rw [fderiv_noumP5Objective_portion a γ σnSq P α rTarget rTargetMc ηMc fBar hv, hlin, sub_self,
    smul_zero, noumRealInnerCLM_zero]

/-- Necessary and sufficient first-order KKT stationarity condition with respect to $\mathbf{v}$:
when $K \geq 1$, $\alpha > 0$, $\gamma_k \geq 0$, $\sigma_n^2 > 0$, $P > 0$, $\mathbf{v} \neq 0$,
$R_{{\sf target}, j} > 0$, $R_{\sf target, mc} > 0$, $\eta_{\sf mc} > 0$, and the LogSumExp common
rate is nonzero, $\mathrm{fderiv}\ \mathbb{R}\ (f(\bar{\mathbf{f}}, \cdot))\ \mathbf{v} = 0$ holds
if and only if
$\mathbf{E}(\bar{\mathbf{f}}, \mathbf{v})^{-1}
\mathbf{D}(\bar{\mathbf{f}}, \mathbf{v}) \mathbf{v} =
\lambda(\bar{\mathbf{f}}, \mathbf{v}) \mathbf{v}$. -/
theorem noumKktPortion_iff [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0)
    (hLSE : noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) ≠ 0) :
    fderiv ℝ (fun y ↦ noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar y) v = 0 ↔
      ((noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
          noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v =
        noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v • v := by
  rw [noumKktPortion_linearized_iff a γ σnSq P α rTarget rTargetMc ηMc fBar hv hLSE,
    ← noumMatrixEKkt_inv_mul_mulVec_eq_iff a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc
      fBar hv]

end KktPortionCondition

end Papers.arxiv_2408_02872

end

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

public import Papers.arxiv_2405_01441.ApproxEulerLagrange
public import Papers.arxiv_2405_01441.ScalarLpUpgrade

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Matrix Stein Operator and Approximate Stein Identity

Matrix Frobenius scalar product, the Stein differential operator $(x\nabla^T) \cdot V$, the
approximate Stein identity with prefactor $1 + \frac{10}{\sqrt{3}}$, and the discrete
three-point product counterexample forcing $C_{PK}(\mu) = \infty$, formalized from Thomas A.
Courtade and Max Fathi, *Stability of the Poincaré--Korn inequality* (`arXiv:2405.01441v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- `matrixFrobInner`, `steinMatrixOp`, `approxSteinConst`, `approxSteinConst_lt_seven`.
- `integrable_xxSubId_mul_of_memLp_gradient`, `integrable_steinMatrixOp`,
  `approx_stein_identity`, `exact_stein_identity_of_poincareKornConstant_eq_one`.
- `poincareKornConstant_threePointProductMeasure_eq_top`, `exists_counterexample_approxStein_top`.

## Source correspondence

- Lemma 1 (`\label{lem:ApproxStein}`, `main.tex` lines 191, 206--219, 389--460).

## Formalization Notes

In `main.tex:212--219`, $C_{PK}(\mu) < \infty$ is left implicit since
the informal RHS is $+\infty$ when $C_{PK}(\mu) = +\infty$, whereas `ENNReal.toReal ⊤ = 0`;
`exists_counterexample_approxStein_top` exhibits `threePointProductMeasure` forcing
`poincareKornConstant = ⊤`, so `approx_stein_identity` requires `poincareKornConstant μ ≠ ⊤`.
-/

public section
noncomputable section

namespace Papers.arxiv_2405_01441

open MeasureTheory
open scoped ENNReal Gradient InnerProductSpace RealInnerProductSpace

/-! ### 1. Local $L^2(\mu)$ and Sum Helpers -/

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

private lemma abs_integral_mul_le_sqrt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hinner : ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm (h : X → ℝ) (hh : MemLp h 2 μ) : ‖hh.toLp h‖ = Real.sqrt (∫ x, h x ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with x hx; rw [hx, RCLike.inner_apply, conj_trivial, sq]
  simpa only [hinner, hnorm f hf, hnorm g hg] using
    abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)

private lemma abs_double_sum_le {n : ℕ} (f g : Fin n → Fin n → ℝ) (hfg : ∀ i j, |f i j| ≤ g i j) :
    |∑ i : Fin n, ∑ j : Fin n, f i j| ≤ ∑ i : Fin n, ∑ j : Fin n, g i j :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ hfg i j

/-! ### 2. Matrix Inner Product, Stein Operator, and Approximate Stein Identity -/

section ApproxSteinIdentity

/-- Frobenius scalar product $A \cdot B = \sum_{i,j} A_{ij} B_{ij}$ of real matrices. -/
def matrixFrobInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j
/-- Definitional unfolding of `matrixFrobInner`. -/
theorem matrixFrobInner_def {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by rfl
/-- Symmetry of `matrixFrobInner`. -/
theorem matrixFrobInner_comm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobInner A B = matrixFrobInner B A :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Transpose invariance of `matrixFrobInner`: $A^T \cdot B^T = A \cdot B$. -/
theorem matrixFrobInner_transpose {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobInner A.transpose B.transpose = matrixFrobInner A B := by
  rw [matrixFrobInner_def, matrixFrobInner_def, Finset.sum_comm]; rfl
/-- Coordinate expansion of $(x x^T - I_n) \cdot V(x)$ via `matrixFrobInner`. -/
theorem matrixFrobInner_xxSubOne {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixFrobInner (Matrix.of (fun i j : Fin n ↦ x i * x j) - 1) M =
      ∑ i : Fin n, ∑ j : Fin n, (x i * x j - if i = j then 1 else 0) * M i j := by
  rw [matrixFrobInner_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.one_apply]

/-- First-order matrix Stein differential operator
$(x \nabla^T) \cdot V(x) = \sum_{i,j=1}^n x_i \partial_j [V(x)]_{ij}$. -/
def steinMatrixOp {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * fderiv ℝ (fun y ↦ V y i j) x (EuclideanSpace.single j 1)
/-- Definitional unfolding of `steinMatrixOp`. -/
theorem steinMatrixOp_def {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    steinMatrixOp V x = ∑ i : Fin n, ∑ j : Fin n,
      x i * fderiv ℝ (fun y ↦ V y i j) x (EuclideanSpace.single j 1) := by rfl
/-- Gradient form: $(x \nabla^T) \cdot V(x) = \sum_{i,j=1}^n x_i (\nabla [V]_{ij}(x))_j$. -/
theorem steinMatrixOp_eq_sum_gradient {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    steinMatrixOp V x = ∑ i : Fin n, ∑ j : Fin n, x i * gradient (fun y ↦ V y i j) x j := by
  rw [steinMatrixOp_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    congrArg (x i * ·) (fderiv_apply_single_eq_gradient _ _ _)

/-- Universal prefactor $K = 1 + \frac{10}{\sqrt{3}}$ in the approximate Stein identity. -/
def approxSteinConst : ℝ := 1 + 10 / Real.sqrt 3
/-- Definitional unfolding of `approxSteinConst`. -/
theorem approxSteinConst_def : approxSteinConst = 1 + 10 / Real.sqrt 3 := by rfl
/-- Numerical upper bound $1 + \frac{10}{\sqrt{3}} < 7$. -/
theorem approxSteinConst_lt_seven : approxSteinConst < 7 := by
  rw [approxSteinConst_def]
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linarith [(div_lt_iff₀ hpos).mpr (by nlinarith [sq_nonneg (6 * Real.sqrt 3 - 10)] :
    10 < 6 * Real.sqrt 3)]

private lemma memLp_xxSubDelta {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : MomentAssumption μ) (i j : Fin n) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j - if i = j then 1 else 0) 2 μ := by
  have := hμ.isProbabilityMeasure
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x i * x j - if i = j then 1 else 0‖ ^ 2) =
    fun x ↦ (x i ^ 2 * x j ^ 2 - 2 * (if i = j then (1 : ℝ) else 0) * (x i * x j)) +
      (if i = j then (1 : ℝ) else 0) ^ 2 by ext x; rw [Real.norm_eq_abs, sq_abs]; ring]
  exact ((hμ.integrable_sq_mul_sq_eval i j).sub
    ((hμ.integrable_mul_eval i j).const_mul _)).add (integrable_const _)

/-- Under `MomentAssumption μ` and `poincareKornConstant μ ≠ ⊤` ($n \ge 2$), if every $[V]_{ij}$
is integrable and differentiable with $\nabla [V]_{ij} \in L^2(\mu)$, then
$(x x^T - I_n) \cdot V(x)$ is $\mu$-integrable. -/
theorem integrable_xxSubId_mul_of_memLp_gradient {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ)
    (hfin : poincareKornConstant μ ≠ ⊤) {V : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hV_int : ∀ i j, Integrable (fun x ↦ V x i j) μ)
    (hV_diff : ∀ i j, Differentiable ℝ (fun x ↦ V x i j))
    (hV_grad : ∀ i j, MemLp (gradient (fun y ↦ V y i j)) 2 μ) :
    Integrable
      (fun x ↦ ∑ i : Fin n, ∑ j : Fin n, (x i * x j - if i = j then 1 else 0) * V x i j) μ :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    integrable_mul_of_memLp_two (memLp_xxSubDelta hμ i j)
      (memLp_two_of_integrable_of_memLp_gradient hn hμ hfin
        (hV_int i j) (hV_diff i j) (hV_grad i j))

/-- Under `MomentAssumption μ`, if every $[V]_{ij}$ has $\nabla [V]_{ij} \in L^2(\mu)$, then
`steinMatrixOp V` is $\mu$-integrable. -/
theorem integrable_steinMatrixOp {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : MomentAssumption μ) {V : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hV_grad : ∀ i j, MemLp (gradient (fun y ↦ V y i j)) 2 μ) :
    Integrable (steinMatrixOp V) μ := by
  rw [show steinMatrixOp V =
    fun x ↦ ∑ i : Fin n, ∑ j : Fin n, x i * gradient (fun y ↦ V y i j) x j from
      funext (steinMatrixOp_eq_sum_gradient V)]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    integrable_mul_of_memLp_two
      (hμ.memLp_id_two.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i))
      ((hV_grad i j).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j))

private lemma entry_approx_stein_step {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ)
    (hfin : poincareKornConstant μ ≠ ⊤) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_lp : MemLp ψ 2 μ) (hψ_mean : ∫ x, ψ x ∂μ = 0)
    (hψ_diff : Differentiable ℝ ψ) (hψ_grad : MemLp (gradient ψ) 2 μ) (i j : Fin n) :
    |∫ x, (x i * x j - if i = j then 1 else 0) * ψ x ∂μ -
        2 * (poincareKornConstant μ).toReal *
          ∫ x, (x i * gradient ψ x j - (1 / 2 : ℝ) * x j * gradient ψ x i) ∂μ| ≤
      2 * Real.sqrt 3 *
        Real.sqrt ((poincareKornConstant μ).toReal * ((poincareKornConstant μ).toReal - 1)) *
        Real.sqrt (∫ x, ‖gradient ψ x‖ ^ 2 ∂μ) := by
  let C : ℝ := (poincareKornConstant μ).toReal
  have hC1 : 1 ≤ C := one_le_toReal_poincareKornConstant hn hμ hfin
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  have h1_sub_nonneg : 0 ≤ 1 - 1 / C := sub_nonneg.mpr (div_le_one_of_le₀ hC1 hC_pos.le)
  have hscalar {p q : Fin n} (hpq : p ≠ q) (m : Fin n) :
      |∫ x, (((if p = m then 1 else 0) * (1 - x q ^ 2) +
            (if q = m then 1 else 0) * (x p * x q)) * ψ x) ∂μ -
          2 * C * ∫ x, (x p * ((if m = q then 1 else 0) * gradient ψ x q) -
            (1 / 2 : ℝ) * x q * ((if m = q then 1 else 0) * gradient ψ x p +
              (if m = p then 1 else 0) * gradient ψ x q)) ∂μ| ≤
        2 * Real.sqrt 3 * Real.sqrt (C * (C - 1)) * Real.sqrt (∫ x, ‖gradient ψ x‖ ^ 2 ∂μ) := by
    let ε : ℝ := 2 * Real.sqrt 2 * Real.sqrt (1 - 1 / C)
    let u := candidateField p q
    let v := fun x ↦ ψ x • EuclideanSpace.single m (1 : ℝ)
    have hu_adm := isAdmissiblePKField_candidateField hμ hpq
    have hv_adm := isAdmissiblePKField_smul_single hψ_diff hψ_lp hψ_mean hψ_grad m
    have hu_hs : ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂μ = 3 / 2 := by
      linarith [two_mul_integral_eucHsSq_symGrad_candidateField hμ hpq]
    have hext : (2 - (ε / 2) ^ 2) * C * ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂μ ≤
        ⨅ A : antisymCLMSubmodule (EuclideanSpace ℝ (Fin n)), ∫ x, ‖u x - A.1 x‖ ^ 2 ∂μ := by
      have hε_sq : (ε / 2) ^ 2 = 2 * (1 - 1 / C) := by
        rw [show ε / 2 = Real.sqrt 2 * Real.sqrt (1 - 1 / C) by dsimp [ε]; ring,
          mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h1_sub_nonneg]
      rw [show (2 - (ε / 2) ^ 2) * C = 2 by rw [hε_sq]; field_simp; ring,
        two_mul_integral_eucHsSq_symGrad_candidateField hμ hpq,
        ← integral_norm_sub_antisymProj_sq_eq_iInf hμ.memLp_id_two hu_adm.memLp,
        antisymProj_candidateField hμ p q]
      simp only [zero_apply, sub_zero]; exact (integral_norm_candidateField_sq hμ hpq).ge
    have hel := approx_euler_lagrange hμ.isCenteredMeasure hμ.memLp_id_two hfin (by positivity)
      hu_adm hext hv_adm
    have hlhs1 : ∫ x, ⟪u x - antisymProj μ u x, v x - antisymProj μ v x⟫_ℝ ∂μ =
        ∫ x, (((if p = m then 1 else 0) * (1 - x q ^ 2) +
          (if q = m then 1 else 0) * (x p * x q)) * ψ x) ∂μ := by
      have hu_perp_lp : MemLp (fun x ↦ u x - antisymProj μ u x) 2 μ :=
        hu_adm.memLp.sub (hμ.memLp_id_two.continuousLinearMap_comp (antisymProj μ u))
      have hvP_lp : MemLp (fun x ↦ antisymProj μ v x) 2 μ :=
        hμ.memLp_id_two.continuousLinearMap_comp (antisymProj μ v)
      rw [show (fun x ↦ ⟪u x - antisymProj μ u x, v x - antisymProj μ v x⟫_ℝ) =
        fun x ↦ ⟪u x - antisymProj μ u x, v x⟫_ℝ - ⟪u x - antisymProj μ u x, antisymProj μ v x⟫_ℝ
          from funext fun _ ↦ inner_sub_right _ _ _,
        integral_sub (integrable_inner_of_memLp_two hu_perp_lp hv_adm.memLp)
          (integrable_inner_of_memLp_two hu_perp_lp hvP_lp),
        antisymProj_orthogonal hμ.memLp_id_two hu_adm.memLp (antisymProj μ v)
          (antisymProj_mem μ v), sub_zero, antisymProj_candidateField hμ p q]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [u, inner_smul_right, EuclideanSpace.inner_single_right, candidateField_apply,
        mul_comm]
    have hlhs2 : ∫ x, eucHsInner (symGrad u x) (symGrad v x) ∂μ =
        ∫ x, (x p * ((if m = q then 1 else 0) * gradient ψ x q) -
          (1 / 2 : ℝ) * x q * ((if m = q then 1 else 0) * gradient ψ x p +
            (if m = p then 1 else 0) * gradient ψ x q)) ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [u, v]
      rw [eucHsInner_symGrad_candidateField, symGrad_smul_single_coord hψ_diff,
        symGrad_smul_single_coord hψ_diff, symGrad_smul_single_coord hψ_diff]; ring
    have hpref : ε * C * Real.sqrt (∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂μ) =
        2 * Real.sqrt 3 * Real.sqrt (C * (C - 1)) := by
      rw [hu_hs, ← Real.sqrt_sq (by positivity : 0 ≤ ε * C * Real.sqrt (3 / 2)),
        ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt 3 * Real.sqrt (C * (C - 1)))]
      congr 1
      rw [show (ε * C * Real.sqrt (3 / 2)) ^ 2 =
          4 * Real.sqrt 2 ^ 2 * Real.sqrt (1 - 1 / C) ^ 2 * C ^ 2 * Real.sqrt (3 / 2) ^ 2 by
            dsimp [ε]; ring,
        show (2 * Real.sqrt 3 * Real.sqrt (C * (C - 1))) ^ 2 =
          4 * Real.sqrt 3 ^ 2 * Real.sqrt (C * (C - 1)) ^ 2 by ring,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt h1_sub_nonneg,
        Real.sq_sqrt (mul_nonneg hC_pos.le (sub_nonneg.mpr hC1))]; field_simp
    have hv_le : Real.sqrt (∫ x, TauCeti.PDE.eucHsSq (symGrad v x) ∂μ) ≤
        Real.sqrt (∫ x, ‖gradient ψ x‖ ^ 2 ∂μ) :=
      Real.sqrt_le_sqrt (integral_mono
        ((memLp_symGrad_two_iff_integrable_eucHsSq v).mp hv_adm.memLp_symGrad)
        ((memLp_two_iff_integrable_sq_norm hψ_grad.aestronglyMeasurable).mp hψ_grad)
        fun x ↦ eucHsSq_symGrad_smul_single_le hψ_diff m x)
    rw [hlhs1, hlhs2, hpref] at hel
    exact hel.trans (mul_le_mul_of_nonneg_left hv_le (by positivity))
  by_cases hij : i = j
  · subst hij
    obtain ⟨i', hi'i⟩ : ∃ i' : Fin n, i' ≠ i :=
      if hi0 : i.1 = 0 then ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi0] at h⟩
      else ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h).symm⟩
    have hstep := hscalar hi'i i'
    have h1 : (∫ x, (((if i' = i' then 1 else 0) * (1 - x i ^ 2) +
          (if i = i' then 1 else 0) * (x i' * x i)) * ψ x) ∂μ) =
        -∫ x, (x i * x i - if i = i then 1 else 0) * ψ x ∂μ := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [↓reduceIte, hi'i.symm]; ring)
    have h2 : (∫ x, (x i' * ((if i' = i then 1 else 0) * gradient ψ x i) -
          (1 / 2 : ℝ) * x i * ((if i' = i then 1 else 0) * gradient ψ x i' +
            (if i' = i' then 1 else 0) * gradient ψ x i)) ∂μ) =
        -∫ x, (x i * gradient ψ x i - (1 / 2 : ℝ) * x i * gradient ψ x i) ∂μ := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [hi'i, ↓reduceIte]; ring)
    rw [h1, h2] at hstep
    exact (le_of_eq (by rw [← abs_neg]; congr 1; dsimp [C]; ring)).trans hstep
  · have hstep := hscalar hij j
    have h1 : (∫ x, (((if i = j then 1 else 0) * (1 - x j ^ 2) +
          (if j = j then 1 else 0) * (x i * x j)) * ψ x) ∂μ) =
        ∫ x, (x i * x j - if i = j then 1 else 0) * ψ x ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp only [hij, ↓reduceIte]; ring)
    have h2 : (∫ x, (x i * ((if j = j then 1 else 0) * gradient ψ x j) -
          (1 / 2 : ℝ) * x j * ((if j = j then 1 else 0) * gradient ψ x i +
            (if j = i then 1 else 0) * gradient ψ x j)) ∂μ) =
        ∫ x, (x i * gradient ψ x j - (1 / 2 : ℝ) * x j * gradient ψ x i) ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp only [↓reduceIte, Ne.symm hij]; ring)
    rwa [h1, h2] at hstep

/-- **Approximate Stein identity**: in dimension $n \ge 2$, if $\mu$ satisfies
`MomentAssumption μ` with `poincareKornConstant μ ≠ ⊤` and
$V \colon \mathbb{R}^n \to M_n(\mathbb{R})$ has integrable differentiable entries $[V]_{ij}$ with
$\nabla [V]_{ij} \in L^2(\mu)$, then
$\left|\int (x x^T - I_n) \cdot V\,d\mu - \int (x \nabla^T) \cdot V\,d\mu\right| \le
\left(1 + \frac{10}{\sqrt{3}}\right) \sqrt{C_{PK}(\mu)(C_{PK}(\mu) - 1)}
\sum_{i,j=1}^n \|\nabla [V]_{ij}\|_{L^2(\mu)}$. -/
theorem approx_stein_identity {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ)
    (hfin : poincareKornConstant μ ≠ ⊤) {V : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hV_int : ∀ i j, Integrable (fun x ↦ V x i j) μ)
    (hV_diff : ∀ i j, Differentiable ℝ (fun x ↦ V x i j))
    (hV_grad : ∀ i j, MemLp (gradient (fun y ↦ V y i j)) 2 μ) :
    |∫ x, (∑ i : Fin n, ∑ j : Fin n, (x i * x j - if i = j then 1 else 0) * V x i j) ∂μ -
        ∫ x, steinMatrixOp V x ∂μ| ≤
      approxSteinConst *
        Real.sqrt ((poincareKornConstant μ).toReal * ((poincareKornConstant μ).toReal - 1)) *
        ∑ i : Fin n, ∑ j : Fin n, Real.sqrt (∫ x, ‖gradient (fun y ↦ V y i j) x‖ ^ 2 ∂μ) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let C : ℝ := (poincareKornConstant μ).toReal
  have hC1 : 1 ≤ C := one_le_toReal_poincareKornConstant hn hμ hfin
  let W : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ V x i j - ∫ y, V y i j ∂μ
  have hW_grad_eq (i j : Fin n) : gradient (fun y ↦ W y i j) = gradient (fun y ↦ V y i j) := by
    ext x k; exact congrArg (fun v ↦ v k) (gradient_sub_const (hV_diff i j) (∫ y, V y i j ∂μ) x)
  have hW_lp (i j : Fin n) : MemLp (fun x ↦ W x i j) 2 μ :=
    (memLp_two_of_integrable_of_memLp_gradient hn hμ hfin
      (hV_int i j) (hV_diff i j) (hV_grad i j)).sub (memLp_const _)
  have hW_mean (i j : Fin n) : ∫ x, W x i j ∂μ = 0 := by
    dsimp [W]; rw [integral_sub (hV_int i j) (integrable_const _), integral_const]; simp
  have hW_diff (i j : Fin n) : Differentiable ℝ (fun x ↦ W x i j) :=
    (hV_diff i j).sub (differentiable_const _)
  have hW_grad (i j : Fin n) : MemLp (gradient (fun y ↦ W y i j)) 2 μ :=
    (hW_grad_eq i j).symm ▸ hV_grad i j
  have hA_eq :
      ∫ x, (∑ i : Fin n, ∑ j : Fin n, (x i * x j - if i = j then 1 else 0) * V x i j) ∂μ =
        ∑ i : Fin n, ∑ j : Fin n, ∫ x, (x i * x j - if i = j then 1 else 0) * W x i j ∂μ := by
    have hintV (i j : Fin n) := integrable_mul_of_memLp_two (memLp_xxSubDelta hμ i j)
      (memLp_two_of_integrable_of_memLp_gradient hn hμ hfin
        (hV_int i j) (hV_diff i j) (hV_grad i j))
    have hintW (i j : Fin n) := integrable_mul_of_memLp_two (memLp_xxSubDelta hμ i j) (hW_lp i j)
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hintV i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hintV i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (x i * x j - if i = j then 1 else 0) * ∫ y, V y i j ∂μ) μ :=
      ((hμ.integrable_mul_eval i j).sub (integrable_const _)).mul_const _
    have hc_zero : ∫ x : EuclideanSpace ℝ (Fin n),
        (x i * x j - if i = j then 1 else 0) * (∫ y, V y i j ∂μ) ∂μ = 0 := by
      rw [integral_mul_const, integral_sub (hμ.integrable_mul_eval i j) (integrable_const _),
        hμ.integral_mul_eval i j, integral_const]; simp
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦
        (x i * x j - if i = j then 1 else 0) * V x i j) =
      fun x ↦ (x i * x j - if i = j then 1 else 0) * W x i j +
        (x i * x j - if i = j then 1 else 0) * ∫ y, V y i j ∂μ by ext x; dsimp [W]; ring,
      integral_add (hintW i j) hc_int, hc_zero, add_zero]
  have hint_xg (i j r s : Fin n) :
      Integrable (fun x ↦ x r * gradient (fun y ↦ V y i j) x s) μ :=
    integrable_mul_of_memLp_two
      (hμ.memLp_id_two.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) r))
      ((hV_grad i j).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) s))
  have hB1_eq : ∫ x, steinMatrixOp V x ∂μ =
      ∑ i : Fin n, ∑ j : Fin n, ∫ x, x i * gradient (fun y ↦ V y i j) x j ∂μ := by
    simp_rw [steinMatrixOp_eq_sum_gradient]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_xg i j i j]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hint_xg i j i j
  let A : ℝ := ∑ i : Fin n, ∑ j : Fin n, ∫ x, (x i * x j - if i = j then 1 else 0) * W x i j ∂μ
  let B₁ : ℝ := ∑ i : Fin n, ∑ j : Fin n, ∫ x, x i * gradient (fun y ↦ V y i j) x j ∂μ
  let B₂ : ℝ := ∑ i : Fin n, ∑ j : Fin n, ∫ x, x j * gradient (fun y ↦ V y i j) x i ∂μ
  let S : ℝ := ∑ i : Fin n, ∑ j : Fin n, Real.sqrt (∫ x, ‖gradient (fun y ↦ V y i j) x‖ ^ 2 ∂μ)
  let E : ℝ := 2 * Real.sqrt 3 * Real.sqrt (C * (C - 1)) * S
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hentry (r s i j : Fin n) :
      |(∫ x, (x i * x j - if i = j then 1 else 0) * W x r s ∂μ) -
          (2 * C * (∫ x, x i * gradient (fun y ↦ V y r s) x j ∂μ) -
            C * (∫ x, x j * gradient (fun y ↦ V y r s) x i ∂μ))| ≤
        2 * Real.sqrt 3 * Real.sqrt (C * (C - 1)) *
          Real.sqrt (∫ x, ‖gradient (fun y ↦ V y r s) x‖ ^ 2 ∂μ) := by
    have hstep := entry_approx_stein_step hn hμ hfin (hW_lp r s) (hW_mean r s)
      (hW_diff r s) (hW_grad r s) i j
    simp only [hW_grad_eq] at hstep
    rw [show (fun x ↦ x i * gradient (fun y ↦ V y r s) x j -
          (1 / 2 : ℝ) * x j * gradient (fun y ↦ V y r s) x i) =
        fun x ↦ x i * gradient (fun y ↦ V y r s) x j -
          (1 / 2 : ℝ) * (x j * gradient (fun y ↦ V y r s) x i) by ext x; ring,
      integral_sub (hint_xg r s i j) ((hint_xg r s j i).const_mul (1 / 2 : ℝ)),
      integral_const_mul] at hstep
    exact (le_of_eq (by congr 1; dsimp [C]; ring)).trans hstep
  have hsum1 : |A - (2 * C * B₁ - C * B₂)| ≤ E := by
    rw [show A - (2 * C * B₁ - C * B₂) =
        ∑ i : Fin n, ∑ j : Fin n, ((∫ x, (x i * x j - if i = j then 1 else 0) * W x i j ∂μ) -
          (2 * C * (∫ x, x i * gradient (fun y ↦ V y i j) x j ∂μ) -
            C * (∫ x, x j * gradient (fun y ↦ V y i j) x i ∂μ))) by
      dsimp [A, B₁, B₂]; simp_rw [Finset.sum_sub_distrib, Finset.mul_sum]]
    refine (abs_double_sum_le _ _ fun i j ↦ hentry i j i j).trans_eq ?_
    dsimp [E, S]; simp_rw [Finset.mul_sum]
  have hA_symm : A =
      ∑ i : Fin n, ∑ j : Fin n, ∫ x, (x i * x j - if i = j then 1 else 0) * W x j i ∂μ := by
    dsimp [A]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp [W]
    by_cases hij : i = j
    · subst hij; ring
    · simp [hij, Ne.symm hij, mul_comm]
  have hsum2 : |A - (2 * C * B₂ - C * B₁)| ≤ E := by
    rw [show A - (2 * C * B₂ - C * B₁) =
        ∑ i : Fin n, ∑ j : Fin n, ((∫ x, (x i * x j - if i = j then 1 else 0) * W x j i ∂μ) -
          (2 * C * (∫ x, x i * gradient (fun y ↦ V y j i) x j ∂μ) -
            C * (∫ x, x j * gradient (fun y ↦ V y j i) x i ∂μ))) by
      rw [hA_symm, show B₂ = ∑ i : Fin n, ∑ j : Fin n,
          ∫ x, x i * gradient (fun y ↦ V y j i) x j ∂μ from Finset.sum_comm,
        show B₁ = ∑ i : Fin n, ∑ j : Fin n,
          ∫ x, x j * gradient (fun y ↦ V y j i) x i ∂μ from Finset.sum_comm]
      simp_rw [Finset.sum_sub_distrib, Finset.mul_sum]]
    refine (abs_double_sum_le _ _ fun i j ↦ hentry j i i j).trans_eq ?_
    dsimp [E, S]; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
  have hAC : |A - C * B₁| ≤ (5 / 3 : ℝ) * E := by
    rcases abs_le.mp hsum1 with ⟨h1l, h1u⟩; rcases abs_le.mp hsum2 with ⟨h2l, h2u⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hB1_le : |B₁| ≤ S := by
    refine abs_double_sum_le _ _ fun i j ↦ ?_
    have hxi_lp : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) 2 μ :=
      hμ.memLp_id_two.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hgj_lp : MemLp (fun x ↦ gradient (fun y ↦ V y i j) x j) 2 μ :=
      (hV_grad i j).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)
    have hcs := abs_integral_mul_le_sqrt hxi_lp hgj_lp
    rw [hμ.integral_eval_sq i, Real.sqrt_one, one_mul] at hcs
    refine hcs.trans (Real.sqrt_le_sqrt (integral_mono (integrable_sq_of_memLp_two hgj_lp)
      ((memLp_two_iff_integrable_sq_norm (hV_grad i j).aestronglyMeasurable).mp (hV_grad i j))
      (fun x ↦ ?_)))
    simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _)
      (PiLp.norm_apply_le (gradient (fun y ↦ V y i j) x) j) 2
  have hC_sub_le : C - 1 ≤ Real.sqrt (C * (C - 1)) := by
    conv_lhs => rw [← Real.sqrt_sq (sub_nonneg.mpr hC1)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hcoeff_eq : (5 / 3 : ℝ) * (2 * Real.sqrt 3) = 10 / Real.sqrt 3 := by
    have hpos : (Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hpos]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hA_eq, hB1_eq]; change |A - B₁| ≤ approxSteinConst * Real.sqrt (C * (C - 1)) * S
  have htri := abs_add_le (A - C * B₁) ((C - 1) * B₁)
  rw [show (A - C * B₁) + (C - 1) * B₁ = A - B₁ by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr hC1)] at htri
  have hrhs_eq : (5 / 3 : ℝ) * E + Real.sqrt (C * (C - 1)) * S =
      approxSteinConst * Real.sqrt (C * (C - 1)) * S := by
    rw [approxSteinConst_def, ← hcoeff_eq]; dsimp [E]; ring
  linarith [mul_le_mul_of_nonneg_left hB1_le (sub_nonneg.mpr hC1),
    mul_le_mul_of_nonneg_right hC_sub_le hS_nonneg]

/-- Exact Stein identity when $C_{PK}(\mu) = 1$ under `MomentAssumption μ` ($n \ge 2$). -/
theorem exact_stein_identity_of_poincareKornConstant_eq_one {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ)
    (hpk1 : poincareKornConstant μ = 1)
    {V : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hV_int : ∀ i j, Integrable (fun x ↦ V x i j) μ)
    (hV_diff : ∀ i j, Differentiable ℝ (fun x ↦ V x i j))
    (hV_grad : ∀ i j, MemLp (gradient (fun y ↦ V y i j)) 2 μ) :
    ∫ x, (∑ i : Fin n, ∑ j : Fin n, (x i * x j - if i = j then 1 else 0) * V x i j) ∂μ =
      ∫ x, steinMatrixOp V x ∂μ := by
  have h := approx_stein_identity hn hμ (by simp [hpk1]) hV_int hV_diff hV_grad
  simp only [hpk1, ENNReal.toReal_one, sub_self, mul_zero, Real.sqrt_zero, zero_mul] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

end ApproxSteinIdentity

/-! ### 3. Discrete Product Counterexample for Infinite Poincaré--Korn Constant -/

private def erratumQuarticMatrix {n : ℕ} (hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  let i₀ : Fin n := ⟨0, by omega⟩
  Matrix.of fun i j ↦
    if i = i₀ ∧ j = i₀ then (1 / 4 : ℝ) * x i₀ ^ 4 - (3 / 2 : ℝ) * x i₀ ^ 2 else 0

private lemma erratumQuarticMatrix_properties {n : ℕ} (hn : 2 ≤ n) :
    let μ := threePointProductMeasure n
    let V := erratumQuarticMatrix hn
    MomentAssumption μ ∧
    (∀ i j, Integrable (fun x ↦ V x i j) μ ∧ Differentiable ℝ (fun x ↦ V x i j) ∧
      MemLp (gradient (fun y ↦ V y i j)) 2 μ) ∧
    (∑ i : Fin n, ∑ j : Fin n, Real.sqrt (∫ x, ‖gradient (fun y ↦ V y i j) x‖ ^ 2 ∂μ)) = 0 ∧
    |∫ x, (∑ i : Fin n, ∑ j : Fin n, (x i * x j - if i = j then 1 else 0) * V x i j) ∂μ -
      ∫ x, steinMatrixOp V x ∂μ| = 3 / 2 := by
  let μ := threePointProductMeasure n
  let V := erratumQuarticMatrix hn
  let i₀ : Fin n := ⟨0, by omega⟩
  have hμ : MomentAssumption μ := momentAssumption_threePointProductMeasure n
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 / 4 : ℝ) * y i₀ ^ 4 - (3 / 2 : ℝ) * y i₀ ^ 2
  have hq_fderiv (x : EuclideanSpace ℝ (Fin n)) :
      HasFDerivAt q ((x i₀ * (x i₀ ^ 2 - 3)) • EuclideanSpace.proj (𝕜 := ℝ) i₀) x := by
    have hp₀ := (EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt (x := x)
    have hp₀_apply (w : EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace.proj (𝕜 := ℝ) i₀ w = w i₀ := rfl
    refine (((hp₀.pow 4).const_mul (1 / 4 : ℝ)).sub
      ((hp₀.pow 2).const_mul (3 / 2 : ℝ))).congr_fderiv ?_
    ext v; simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, hp₀_apply]
    rw [show (4 - 1 : ℕ) = 3 from rfl, show (2 - 1 : ℕ) = 1 from rfl, pow_one]; ring
  have hV_all (i j : Fin n) : Integrable (fun x ↦ V x i j) μ ∧
      Differentiable ℝ (fun x ↦ V x i j) ∧ gradient (fun y ↦ V y i j) =ᵐ[μ] 0 := by
    by_cases h00 : i = i₀ ∧ j = i₀
    · rcases h00 with ⟨rfl, rfl⟩
      have hVq : (fun y ↦ V y i₀ i₀) = q := by ext y; simp [V, erratumQuarticMatrix, q, i₀]
      refine ⟨?_, hVq ▸ fun x ↦ (hq_fderiv x).differentiableAt, ?_⟩
      · rw [show (fun x ↦ V x i₀ i₀) =
          fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 4 : ℝ) * x i₀ ^ 4 - (3 / 2 : ℝ) * (x i₀ * x i₀)
            by ext x; simp [V, erratumQuarticMatrix, i₀, sq]]
        exact ((hμ.integrable_pow_four_eval i₀).const_mul _).sub
          ((hμ.integrable_mul_eval i₀ i₀).const_mul _)
      · rw [hVq]
        filter_upwards [ae_eval_mul_sq_sub_three_eq_zero_threePointProductMeasure n] with x hx
        ext k; rw [← fderiv_apply_single_eq_gradient, (hq_fderiv x).fderiv, hx i₀, zero_smul,
          zero_apply, Pi.zero_apply, PiLp.zero_apply]
    · have hV0 : (fun y ↦ V y i j) = fun _ ↦ (0 : ℝ) := by
        ext y; simp [V, erratumQuarticMatrix, i₀, h00]
      rw [hV0]; exact ⟨integrable_zero _ _ _, differentiable_const 0, ae_of_all _ fun _ ↦ by simp⟩
  have hgrad_sum :
      (∑ i : Fin n, ∑ j : Fin n, Real.sqrt (∫ x, ‖gradient (fun y ↦ V y i j) x‖ ^ 2 ∂μ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_eq_zero_of_ae (((hV_all i j).2.2).mono fun _ hx ↦ by simp [hx]), Real.sqrt_zero]
  have hstein_zero : ∫ x, steinMatrixOp V x ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hae_all : ∀ᵐ x ∂μ, ∀ i j : Fin n, gradient (fun y ↦ V y i j) x = 0 := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact fun j ↦ (hV_all i j).2.2
    filter_upwards [hae_all] with x hx; rw [steinMatrixOp_eq_sum_gradient]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hx i j]
  have hlhs_val :
      ∫ x, (∑ i : Fin n, ∑ j : Fin n, (x i * x j - if i = j then 1 else 0) * V x i j) ∂μ =
        -(3 / 2 : ℝ) := by
    have hpt (x : EuclideanSpace ℝ (Fin n)) :
        (∑ i : Fin n, ∑ j : Fin n, (x i * x j - if i = j then 1 else 0) * V x i j) =
          (x i₀ ^ 2 - 1) * ((1 / 4 : ℝ) * x i₀ ^ 4 - (3 / 2 : ℝ) * x i₀ ^ 2) := by
      rw [Finset.sum_eq_single i₀
        (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [V, erratumQuarticMatrix, i₀, hi])
        (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
      rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [V, erratumQuarticMatrix, i₀, hj])
        (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]; simp [V, erratumQuarticMatrix, i₀, sq]
    simp_rw [hpt]
    let e : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
    have hm_toLp : Measurable e := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable
    let g : ℝ → ℝ := fun t ↦ (t ^ 2 - 1) * ((1 / 4 : ℝ) * t ^ 4 - (3 / 2 : ℝ) * t ^ 2)
    have hg_meas : Measurable g := by fun_prop
    change ∫ x, g (x i₀) ∂threePointProductMeasure n = -(3 / 2 : ℝ)
    rw [threePointProductMeasure_def, integral_map hm_toLp.aemeasurable (by fun_prop)]; dsimp [e]
    have heval : ∫ y : Fin n → ℝ, g (y i₀) ∂Measure.pi (fun _ : Fin n ↦ threePointMeasure1D) =
        ∫ t, g t ∂threePointMeasure1D := by
      conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin n ↦ threePointMeasure1D) i₀).map_eq]
      rw [integral_map (measurable_pi_apply i₀).aemeasurable hg_meas.aestronglyMeasurable]
    rw [heval, integral_threePointMeasure1D]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    dsimp [g]; rw [neg_sq, show Real.sqrt 3 ^ 4 = 9 by nlinarith [hsq],
      show (-Real.sqrt 3) ^ 4 = 9 by nlinarith [neg_sq (Real.sqrt 3), hsq], hsq]; norm_num
  refine ⟨hμ, fun i j ↦ ⟨(hV_all i j).1, (hV_all i j).2.1, MemLp.zero.ae_eq
    ((hV_all i j).2.2).symm⟩, hgrad_sum, ?_⟩
  rw [hlhs_val, hstein_zero]; norm_num

/-- For $n \ge 2$, `threePointProductMeasure n` has `poincareKornConstant = ⊤`, even though it
satisfies `MomentAssumption`. -/
theorem poincareKornConstant_threePointProductMeasure_eq_top {n : ℕ} (hn : 2 ≤ n) :
    poincareKornConstant (threePointProductMeasure n) = ⊤ := by
  by_contra hfin
  obtain ⟨hμ, hV_reg, hgrad_sum, hdefect⟩ := erratumQuarticMatrix_properties hn
  have hstein := approx_stein_identity hn hμ hfin
    (fun i j ↦ (hV_reg i j).1) (fun i j ↦ (hV_reg i j).2.1) (fun i j ↦ (hV_reg i j).2.2)
  rw [hdefect, hgrad_sum, mul_zero] at hstein; linarith

/-- **Counterexample to omitting `poincareKornConstant μ ≠ ⊤` in the approximate Stein identity**:
for $n \ge 2$, `μ = threePointProductMeasure n` satisfies `MomentAssumption μ` and admits an
integrable smooth matrix field $V$ with $\sum_{i,j} \|\nabla [V]_{ij}\|_{L^2(\mu)} = 0$ whose
Stein defect equals $\frac{3}{2} > 0$, forcing `poincareKornConstant μ = ⊤`. -/
theorem exists_counterexample_approxStein_top {n : ℕ} (hn : 2 ≤ n) :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin n)))
      (V : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ),
      MomentAssumption μ ∧ poincareKornConstant μ = ⊤ ∧
      (∀ i j, Integrable (fun x ↦ V x i j) μ ∧ Differentiable ℝ (fun x ↦ V x i j) ∧
        MemLp (gradient (fun y ↦ V y i j)) 2 μ) ∧
      (∑ i : Fin n, ∑ j : Fin n, Real.sqrt (∫ x, ‖gradient (fun y ↦ V y i j) x‖ ^ 2 ∂μ)) = 0 ∧
      |∫ x, (∑ i : Fin n, ∑ j : Fin n, (x i * x j - if i = j then 1 else 0) * V x i j) ∂μ -
        ∫ x, steinMatrixOp V x ∂μ| = 3 / 2 := by
  obtain ⟨hμ, hV_reg, hgrad_sum, hdefect⟩ := erratumQuarticMatrix_properties hn
  exact ⟨threePointProductMeasure n, erratumQuarticMatrix hn, hμ,
    poincareKornConstant_threePointProductMeasure_eq_top hn, hV_reg, hgrad_sum, hdefect⟩

end Papers.arxiv_2405_01441

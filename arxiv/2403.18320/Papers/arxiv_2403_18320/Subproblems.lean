/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenting Luan, Defeng Sun, Haoning Wang,
   Liping Zhang, "Efficient Online Prediction for High-Dimensional Time Series via Joint Tensor
   Tucker Decomposition", arXiv:2403.18320, https://arxiv.org/abs/2403.18320. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18320.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# TOPA AR($p$) and Stiefel Projection Subproblems (`arXiv:2403.18320`)

This module formalizes the autoregressive parameter subproblem and Stiefel projection subproblem
from Section 3.1 (`\label{subsection_starting}`, eqs. `(10)–(13)` and `(17)`) of Zhenting Luan,
Defeng Sun, Haoning Wang, and Liping Zhang, *Efficient Online Prediction for High-Dimensional Time
Series via Joint Tensor Tucker Decomposition* (`arXiv:2403.18320`):

* **AR($p$) parameter subproblem `(10)–(13)`**: Gram matrix `arGramMatrix` ($\bm{R}$),
  cross-correlation vector `arCrossVec` ($\bm{r}$), positive semidefiniteness
  `arGramMatrix_posSemidef`, strict positive definiteness and invertibility of
  $\bm{R} + \frac{\lambda}{2}\bm{I}_p$ for $\lambda > 0$, closed-form update
  `arSubproblemUpdate`, exact quadratic expansion `stageOneObj_ar_subproblem_eq`, global
  optimality `arSubproblemUpdate_isGlobalMin`, and Remark 2 Yule–Walker optimality
  `yuleWalker_isGlobalMin` ($\lambda = 0$).
* **Joint projection $U_m$-subproblem `(11)–(13)`, `(17)`**: leave-one-out tensor
  `leaveOneOutStepTensor` ($\mathcal{H}_t$), Procrustes surrogate `procrustesSurrogateMatrix`
  ($W^{(T_0)}$), exact Frobenius expansion on `semiUnitarySet`, equivalence and thin-SVD
  optimality in the square case (`update_u_square_case_optimal`), general existence of an
  exact minimizer (`exists_exact_update_u_minimizer`), and an explicit rectangular counterexample
  (`erratum_update_u_rectangular_counterexample`) when $I_m > R_m$.
-/

open scoped Matrix.Norms.Frobenius ComplexConjugate
open Matrix

public section

namespace Papers.arxiv_2403_18320

open scoped ComplexOrder

/-! ### 1. Autoregressive Parameter Subproblem `(10)` and Closed-Form Solution `(11)–(13)` -/

/-- Autoregressive Gram matrix $\bm{R} \in \mathbb{C}^{p \times p}$ (eq. `(12)`):
$\bm{R}_{i,j} = \sum_{t=p+1}^{T_0} \langle \mathcal{G}_{t-i}, \mathcal{G}_{t-j} \rangle$. -/
def arGramMatrix {T₀ p M : ℕ} {R : Fin M → ℕ}
    (G : TensorSeries T₀ M R) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j ↦ ∑ t ∈ Finset.Ico p T₀,
    tensorInner (extendSeries G (t - (i.1 + 1))) (extendSeries G (t - (j.1 + 1)))

/-- Definitional expansion of `arGramMatrix`. -/
theorem arGramMatrix_def {T₀ p M : ℕ} {R : Fin M → ℕ}
    (G : TensorSeries T₀ M R) :
    arGramMatrix (p := p) G = Matrix.of fun i j ↦ ∑ t ∈ Finset.Ico p T₀,
      tensorInner (extendSeries G (t - (i.1 + 1))) (extendSeries G (t - (j.1 + 1))) := by
  unfold arGramMatrix; rfl

@[simp]
theorem arGramMatrix_apply {T₀ p M : ℕ} {R : Fin M → ℕ}
    (G : TensorSeries T₀ M R) (i j : Fin p) :
    arGramMatrix G i j = ∑ t ∈ Finset.Ico p T₀,
      tensorInner (extendSeries G (t - (i.1 + 1))) (extendSeries G (t - (j.1 + 1))) := by
  rw [arGramMatrix_def]; rfl

/-- Autoregressive cross-correlation vector $\bm{r} \in \mathbb{C}^p$ (eq. `(13)`):
$\bm{r}_i = \sum_{t=p+1}^{T_0} \langle \mathcal{G}_{t-i}, \mathcal{G}_t \rangle$. -/
def arCrossVec {T₀ p M : ℕ} {R : Fin M → ℕ}
    (G : TensorSeries T₀ M R) : Fin p → ℂ :=
  fun i ↦ ∑ t ∈ Finset.Ico p T₀,
    tensorInner (extendSeries G (t - (i.1 + 1))) (extendSeries G t)

/-- Definitional expansion of `arCrossVec`. -/
theorem arCrossVec_def {T₀ p M : ℕ} {R : Fin M → ℕ}
    (G : TensorSeries T₀ M R) :
    arCrossVec (p := p) G = fun i ↦ ∑ t ∈ Finset.Ico p T₀,
      tensorInner (extendSeries G (t - (i.1 + 1))) (extendSeries G t) := by
  unfold arCrossVec; rfl

@[simp]
theorem arCrossVec_apply {T₀ p M : ℕ} {R : Fin M → ℕ}
    (G : TensorSeries T₀ M R) (i : Fin p) :
    arCrossVec G i = ∑ t ∈ Finset.Ico p T₀,
      tensorInner (extendSeries G (t - (i.1 + 1))) (extendSeries G t) := by
  rw [arCrossVec_def]

private lemma tensorInner_sum_left {ι : Type*} (s : Finset ι) {M : ℕ} {I : Fin M → ℕ}
    (A : ι → Tensor M I) (B : Tensor M I) :
    tensorInner (∑ i ∈ s, A i) B = ∑ i ∈ s, tensorInner (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorInner_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorInner_add_left, ih]

private lemma tensorInner_sum_right {ι : Type*} (s : Finset ι) {M : ℕ} {I : Fin M → ℕ}
    (A : Tensor M I) (B : ι → Tensor M I) :
    tensorInner A (∑ i ∈ s, B i) = ∑ i ∈ s, tensorInner A (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorInner_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorInner_add_right, ih]

/-- The autoregressive Gram matrix $\bm{R}$ is Hermitian. -/
theorem arGramMatrix_isHermitian {T₀ p M : ℕ} {R : Fin M → ℕ}
    (G : TensorSeries T₀ M R) : (arGramMatrix (p := p) G).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, arGramMatrix_apply, RCLike.star_def,
    map_sum, tensorInner_conj_symm]

/-- Quadratic form identity for the AR Gram matrix:
$\bm{v}^H \bm{R} \bm{v} = \sum_{t=p+1}^{T_0} \|\sum_{i=1}^p v_i \mathcal{G}_{t-i}\|_F^2$. -/
theorem dotProduct_arGramMatrix_mulVec {T₀ p M : ℕ} {R : Fin M → ℕ}
    (G : TensorSeries T₀ M R) (v : Fin p → ℂ) :
    star v ⬝ᵥ (arGramMatrix G *ᵥ v) =
      ((∑ t ∈ Finset.Ico p T₀,
        tensorNormSq (∑ i : Fin p, v i • extendSeries G (t - (i.1 + 1))) : ℝ) : ℂ) := by
  have h1 : star v ⬝ᵥ (arGramMatrix G *ᵥ v) =
      ∑ t ∈ Finset.Ico p T₀, ∑ i : Fin p, ∑ j : Fin p,
        star (v i) * (v j * tensorInner (extendSeries G (t - (i.1 + 1)))
          (extendSeries G (t - (j.1 + 1)))) := by
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, arGramMatrix_apply,
      Finset.mul_sum, Finset.sum_mul]
    have hswap : ∀ i : Fin p,
        (∑ j : Fin p, ∑ t ∈ Finset.Ico p T₀,
          star (v i) * (tensorInner (extendSeries G (t - (i.1 + 1)))
            (extendSeries G (t - (j.1 + 1))) * v j)) =
        ∑ t ∈ Finset.Ico p T₀, ∑ j : Fin p,
          star (v i) * (v j * tensorInner (extendSeries G (t - (i.1 + 1)))
            (extendSeries G (t - (j.1 + 1)))) := fun i ↦ by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Ico p T₀)]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl fun i _ ↦ hswap i]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Ico p T₀)]
  rw [h1, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← tensorInner_self_eq_tensorNormSq, tensorInner_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tensorInner_sum_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tensorInner_smul_left, tensorInner_smul_right, RCLike.star_def]

/-- The autoregressive Gram matrix $\bm{R}$ is Hermitian positive semidefinite. -/
theorem arGramMatrix_posSemidef {T₀ p M : ℕ} {R : Fin M → ℕ}
    (G : TensorSeries T₀ M R) : (arGramMatrix (p := p) G).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨arGramMatrix_isHermitian G, fun v ↦ ?_⟩
  rw [dotProduct_arGramMatrix_mulVec]
  exact_mod_cast Finset.sum_nonneg fun _ _ ↦ tensorNormSq_nonneg _

/-- For $\lambda > 0$, $\bm{R} + \frac{\lambda}{2}\bm{I}_p$ is Hermitian positive definite. -/
theorem arGramMatrix_add_smul_one_posDef {T₀ p M : ℕ} {R : Fin M → ℕ}
    (G : TensorSeries T₀ M R) {lam : ℝ} (hlam : 0 < lam) :
    (arGramMatrix G + ((lam / 2 : ℝ) : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(arGramMatrix_isHermitian G).add
      ((Matrix.isHermitian_one).smul (Complex.conj_ofReal (lam / 2))), fun v hv ↦ ?_⟩
  have hquad : star v ⬝ᵥ
      ((arGramMatrix G + ((lam / 2 : ℝ) : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)) *ᵥ v) =
      (((∑ t ∈ Finset.Ico p T₀,
          tensorNormSq (∑ i : Fin p, v i • extendSeries G (t - (i.1 + 1)))) +
        (lam / 2) * ∑ i : Fin p, Complex.normSq (v i) : ℝ) : ℂ) := by
    rw [Matrix.add_mulVec, dotProduct_add, dotProduct_arGramMatrix_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_mul]
    refine congrArg (_ + ((lam / 2 : ℝ) : ℂ) * ·) ?_
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, Complex.mul_conj]
  rw [hquad]
  have hnonneg : 0 ≤ ∑ t ∈ Finset.Ico p T₀,
      tensorNormSq (∑ i : Fin p, v i • extendSeries G (t - (i.1 + 1))) :=
    Finset.sum_nonneg fun _ _ ↦ tensorNormSq_nonneg _
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin p, v i₀ ≠ 0 := Function.ne_iff.mp hv
  have hsum_pos : 0 < ∑ i : Fin p, Complex.normSq (v i) :=
    Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _) ⟨i₀, Finset.mem_univ i₀,
      Complex.normSq_pos.mpr hi₀⟩
  have hpos_real : 0 < (∑ t ∈ Finset.Ico p T₀,
      tensorNormSq (∑ i : Fin p, v i • extendSeries G (t - (i.1 + 1)))) +
      (lam / 2) * ∑ i : Fin p, Complex.normSq (v i) := by
    linarith [mul_pos (half_pos hlam) hsum_pos]
  exact_mod_cast hpos_real

/-- For $\lambda > 0$, $\bm{R} + \frac{\lambda}{2}\bm{I}_p$ is invertible. -/
theorem isUnit_arGramMatrix_add_smul_one {T₀ p M : ℕ} {R : Fin M → ℕ}
    (G : TensorSeries T₀ M R) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (arGramMatrix G + ((lam / 2 : ℝ) : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)) :=
  (arGramMatrix_add_smul_one_posDef G hlam).isUnit

/-- Closed-form AR($p$) parameter update $\bm{\alpha}_{k+1}^{(0)} =
(\bm{R} + \frac{\lambda}{2}\bm{I}_p)^{-1}(\bm{r} + \frac{\lambda}{2}\bm{\alpha}_k^{(0)})$
(eq. `(11)`). -/
noncomputable def arSubproblemUpdate {T₀ p M : ℕ} {R : Fin M → ℕ}
    (G : TensorSeries T₀ M R) (lam : ℝ) (alpha_k : Fin p → ℂ) : Fin p → ℂ :=
  (arGramMatrix G + ((lam / 2 : ℝ) : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹ *ᵥ
    (arCrossVec G + ((lam / 2 : ℝ) : ℂ) • alpha_k)

/-- Definitional expansion of `arSubproblemUpdate`. -/
theorem arSubproblemUpdate_def {T₀ p M : ℕ} {R : Fin M → ℕ}
    (G : TensorSeries T₀ M R) (lam : ℝ) (alpha_k : Fin p → ℂ) :
    arSubproblemUpdate G lam alpha_k =
      (arGramMatrix G + ((lam / 2 : ℝ) : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹ *ᵥ
        (arCrossVec G + ((lam / 2 : ℝ) : ℂ) • alpha_k) := by
  unfold arSubproblemUpdate; rfl

private lemma arSubproblemUpdate_mulVec {T₀ p M : ℕ} {R : Fin M → ℕ}
    (G : TensorSeries T₀ M R) {lam : ℝ} (hlam : 0 < lam) (alpha_k : Fin p → ℂ) :
    (arGramMatrix G + ((lam / 2 : ℝ) : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)) *ᵥ
      arSubproblemUpdate G lam alpha_k =
      arCrossVec G + ((lam / 2 : ℝ) : ℂ) • alpha_k := by
  let M_ar := arGramMatrix G + ((lam / 2 : ℝ) : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)
  have hdet : IsUnit M_ar.det :=
    (Matrix.isUnit_iff_isUnit_det M_ar).mp (isUnit_arGramMatrix_add_smul_one G hlam)
  rw [arSubproblemUpdate_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M_ar hdet,
    Matrix.one_mulVec]

/-- Exact quadratic expansion of the AR($p$) subproblem objective `(10)` in terms of
`arGramMatrix` and `arCrossVec`. -/
theorem stageOneObj_ar_subproblem_eq {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ) (lam : ℝ)
    (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (alpha alpha_k : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    stageOneObj phi X G alpha U + (lam / 2) * ∑ i : Fin p, Complex.normSq (alpha i - alpha_k i) =
      (∑ t ∈ Finset.Ico p T₀, tensorNormSq (extendSeries G t)) +
      (lam / 2) * (∑ i : Fin p, Complex.normSq (alpha_k i)) +
      phi * (∑ t : Fin T₀, tensorNormSq (G t - tuckerContract (fun m ↦ (U m)ᴴ) (X t))) +
      RCLike.re (star alpha ⬝ᵥ
        ((arGramMatrix G + ((lam / 2 : ℝ) : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)) *ᵥ alpha)) -
      2 * RCLike.re (star alpha ⬝ᵥ (arCrossVec G + ((lam / 2 : ℝ) : ℂ) • alpha_k)) := by
  have hsum_ar : (Finset.sum (Finset.Ico p T₀).attach fun t ↦
      tensorNormSq (G ⟨t.1, (Finset.mem_Ico.mp t.2).2⟩ -
        arPredict alpha (extendSeries G) t.1)) =
      (∑ t ∈ Finset.Ico p T₀, tensorNormSq (extendSeries G t)) -
      2 * RCLike.re (star alpha ⬝ᵥ arCrossVec G) +
      RCLike.re (star alpha ⬝ᵥ (arGramMatrix G *ᵥ alpha)) := by
    have hsplit : (∑ x ∈ (Finset.Ico p T₀).attach,
        tensorNormSq (G ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ -
          arPredict alpha (extendSeries G) x.1)) =
        ∑ t ∈ Finset.Ico p T₀,
          (tensorNormSq (extendSeries G t) -
            2 * RCLike.re (tensorInner (extendSeries G t) (arPredict alpha (extendSeries G) t)) +
            tensorNormSq (arPredict alpha (extendSeries G) t)) := by
      rw [← Finset.sum_attach (Finset.Ico p T₀)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← extendSeries_of_lt G (Finset.mem_Ico.mp x.2).2, tensorNormSq_sub]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      dotProduct_arGramMatrix_mulVec]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    congr 2; congr 1
    have hcross : star alpha ⬝ᵥ arCrossVec G =
        ∑ t ∈ Finset.Ico p T₀,
          tensorInner (arPredict alpha (extendSeries G) t) (extendSeries G t) := by
      simp only [dotProduct, arCrossVec_apply, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Ico p T₀)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [arPredict_def, tensorInner_sum_left]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [RCLike.star_def, ← tensorInner_smul_left]
    rw [hcross, Complex.re_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hconj := Complex.conj_re
      (tensorInner (arPredict alpha (extendSeries G) t) (extendSeries G t))
    rwa [tensorInner_conj_symm] at hconj
  have hprox : (∑ i : Fin p, Complex.normSq (alpha i - alpha_k i)) =
      (∑ i : Fin p, Complex.normSq (alpha i)) -
      2 * RCLike.re (star alpha ⬝ᵥ alpha_k) +
      ∑ i : Fin p, Complex.normSq (alpha_k i) := by
    have hterm : ∀ i : Fin p, Complex.normSq (alpha i - alpha_k i) =
        Complex.normSq (alpha i) - 2 * RCLike.re (star (alpha i) * alpha_k i) +
          Complex.normSq (alpha_k i) := fun i ↦ by
      rw [Complex.normSq_sub]
      simp only [RCLike.star_def, RCLike.re_to_complex, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 2; congr 1; simp only [dotProduct, Pi.star_apply, map_sum]
  have hquad_add : RCLike.re (star alpha ⬝ᵥ
      ((arGramMatrix G + ((lam / 2 : ℝ) : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)) *ᵥ alpha)) =
      RCLike.re (star alpha ⬝ᵥ (arGramMatrix G *ᵥ alpha)) +
      (lam / 2) * ∑ i : Fin p, Complex.normSq (alpha i) := by
    rw [Matrix.add_mulVec, dotProduct_add, map_add, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.one_mulVec, smul_eq_mul]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    congr 2; simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hlin_add : RCLike.re (star alpha ⬝ᵥ (arCrossVec G + ((lam / 2 : ℝ) : ℂ) • alpha_k)) =
      RCLike.re (star alpha ⬝ᵥ arCrossVec G) + (lam / 2) * RCLike.re (star alpha ⬝ᵥ alpha_k) := by
    rw [dotProduct_add, map_add, dotProduct_smul, smul_eq_mul]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  rw [stageOneObj_def, hsum_ar, hprox, hquad_add, hlin_add]; ring

/-- Global optimality and strict uniqueness of `arSubproblemUpdate` for the $\bm{\alpha}$-subproblem
`(10)` whenever $\lambda > 0$. -/
theorem arSubproblemUpdate_isGlobalMin {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (alpha_k : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    let alpha_star := arSubproblemUpdate G lam alpha_k
    (∀ alpha : Fin p → ℂ,
      stageOneObj phi X G alpha_star U +
        (lam / 2) * ∑ i : Fin p, Complex.normSq (alpha_star i - alpha_k i) ≤
      stageOneObj phi X G alpha U +
        (lam / 2) * ∑ i : Fin p, Complex.normSq (alpha i - alpha_k i)) ∧
    (∀ alpha : Fin p → ℂ, alpha ≠ alpha_star →
      stageOneObj phi X G alpha_star U +
        (lam / 2) * ∑ i : Fin p, Complex.normSq (alpha_star i - alpha_k i) <
      stageOneObj phi X G alpha U +
        (lam / 2) * ∑ i : Fin p, Complex.normSq (alpha i - alpha_k i)) := by
  intro alpha_star
  let M_ar := arGramMatrix G + ((lam / 2 : ℝ) : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)
  have hM_pos : M_ar.PosDef := arGramMatrix_add_smul_one_posDef G hlam
  have hM_sol : M_ar *ᵥ alpha_star = arCrossVec G + ((lam / 2 : ℝ) : ℂ) • alpha_k :=
    arSubproblemUpdate_mulVec G hlam alpha_k
  have hdiff : ∀ alpha : Fin p → ℂ,
      (stageOneObj phi X G alpha U +
        (lam / 2) * ∑ i : Fin p, Complex.normSq (alpha i - alpha_k i)) -
      (stageOneObj phi X G alpha_star U +
        (lam / 2) * ∑ i : Fin p, Complex.normSq (alpha_star i - alpha_k i)) =
      RCLike.re (star (alpha - alpha_star) ⬝ᵥ (M_ar *ᵥ (alpha - alpha_star))) := by
    intro alpha; rw [stageOneObj_ar_subproblem_eq, stageOneObj_ar_subproblem_eq]
    have hsym : RCLike.re (star alpha_star ⬝ᵥ (M_ar *ᵥ alpha)) =
        RCLike.re (star alpha ⬝ᵥ (M_ar *ᵥ alpha_star)) := by
      have hconj := Complex.conj_re (star alpha_star ⬝ᵥ (M_ar *ᵥ alpha))
      have hstar : star (star alpha_star ⬝ᵥ (M_ar *ᵥ alpha)) =
          star alpha ⬝ᵥ (M_ar *ᵥ alpha_star) := by
        calc star (star alpha_star ⬝ᵥ (M_ar *ᵥ alpha))
            = star (M_ar *ᵥ alpha) ⬝ᵥ alpha_star := by simp [dotProduct, mul_comm]
          _ = (star alpha ᵥ* M_arᴴ) ⬝ᵥ alpha_star := by rw [Matrix.star_mulVec]
          _ = star alpha ⬝ᵥ (M_ar *ᵥ alpha_star) := by rw [hM_pos.1, Matrix.dotProduct_mulVec]
      rw [← RCLike.star_def, hstar] at hconj; exact hconj.symm
    have hq : star (alpha - alpha_star) ⬝ᵥ (M_ar *ᵥ (alpha - alpha_star)) =
        star alpha ⬝ᵥ (M_ar *ᵥ alpha) - star alpha ⬝ᵥ (M_ar *ᵥ alpha_star) -
        star alpha_star ⬝ᵥ (M_ar *ᵥ alpha) + star alpha_star ⬝ᵥ (M_ar *ᵥ alpha_star) := by
      simp only [sub_eq_add_neg, star_add, star_neg, Matrix.mulVec_add, Matrix.mulVec_neg,
        dotProduct_add, dotProduct_neg, add_dotProduct, neg_dotProduct]; ring
    rw [hq, map_add, map_sub, map_sub, hsym, ← hM_sol]; ring
  refine ⟨fun alpha ↦ ?_, fun alpha hne ↦ ?_⟩
  · have hpos := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM_pos.posSemidef).2
      (alpha - alpha_star)
    have hre : 0 ≤ RCLike.re (star (alpha - alpha_star) ⬝ᵥ (M_ar *ᵥ (alpha - alpha_star))) :=
      (RCLike.le_iff_re_im.mp hpos).1
    linarith [hdiff alpha, hre]
  · have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM_pos).2
      (x := alpha - alpha_star) (sub_ne_zero.mpr hne)
    have hre : 0 < RCLike.re (star (alpha - alpha_star) ⬝ᵥ (M_ar *ᵥ (alpha - alpha_star))) :=
      (RCLike.lt_iff_re_im.mp hpos).1
    linarith [hdiff alpha, hre]

/-- Remark 2: when $\lambda = 0$, any solution $\bm{\alpha}^*$ to
the Yule–Walker normal equations $\bm{R}\bm{\alpha}^* = \bm{r}$ globally minimizes the
AR($p$) objective `stageOneObj phi X G · U`. -/
theorem yuleWalker_isGlobalMin {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    {alpha_star : Fin p → ℂ} (hYW : (arGramMatrix G) *ᵥ alpha_star = arCrossVec G)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) (alpha : Fin p → ℂ) :
    stageOneObj phi X G alpha_star U ≤ stageOneObj phi X G alpha U := by
  have h1 := stageOneObj_ar_subproblem_eq phi 0 X G alpha 0 U
  have h2 := stageOneObj_ar_subproblem_eq phi 0 X G alpha_star 0 U
  simp only [zero_div, zero_mul, add_zero, Complex.ofReal_zero, zero_smul] at h1 h2
  have hsym : RCLike.re (star alpha_star ⬝ᵥ (arGramMatrix G *ᵥ alpha)) =
      RCLike.re (star alpha ⬝ᵥ (arGramMatrix G *ᵥ alpha_star)) := by
    have hconj := Complex.conj_re (star alpha_star ⬝ᵥ (arGramMatrix G *ᵥ alpha))
    have hstar : star (star alpha_star ⬝ᵥ (arGramMatrix G *ᵥ alpha)) =
        star alpha ⬝ᵥ (arGramMatrix G *ᵥ alpha_star) := by
      calc star (star alpha_star ⬝ᵥ (arGramMatrix G *ᵥ alpha))
          = star (arGramMatrix G *ᵥ alpha) ⬝ᵥ alpha_star := by simp [dotProduct, mul_comm]
        _ = (star alpha ᵥ* (arGramMatrix G)ᴴ) ⬝ᵥ alpha_star := by rw [Matrix.star_mulVec]
        _ = star alpha ⬝ᵥ (arGramMatrix G *ᵥ alpha_star) := by
            rw [arGramMatrix_isHermitian G, Matrix.dotProduct_mulVec]
    rw [← RCLike.star_def, hstar] at hconj; exact hconj.symm
  have hq : star (alpha - alpha_star) ⬝ᵥ (arGramMatrix G *ᵥ (alpha - alpha_star)) =
      star alpha ⬝ᵥ (arGramMatrix G *ᵥ alpha) -
      star alpha ⬝ᵥ (arGramMatrix G *ᵥ alpha_star) -
      star alpha_star ⬝ᵥ (arGramMatrix G *ᵥ alpha) +
      star alpha_star ⬝ᵥ (arGramMatrix G *ᵥ alpha_star) := by
    simp only [sub_eq_add_neg, star_add, star_neg, Matrix.mulVec_add, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_neg, add_dotProduct, neg_dotProduct]; ring
  have hpos := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (arGramMatrix_posSemidef G)).2 (alpha - alpha_star)
  have hre : 0 ≤ RCLike.re (star (alpha - alpha_star) ⬝ᵥ
      (arGramMatrix G *ᵥ (alpha - alpha_star))) := (RCLike.le_iff_re_im.mp hpos).1
  rw [hq, map_add, map_sub, map_sub, hsym, hYW] at hre
  rw [hYW] at h2
  linarith

/-! ### 2. Joint Projection $U_m$-Subproblem `(11)`, Surrogate `(17)`, and Procrustes Update -/

/-- Factor family combining updated factors $U_{i,\mathrm{next}}$ ($i < m$) and previous
factors $U_{j,\mathrm{curr}}$ ($j \ge m$) during the cyclic mode-$m$ sweep. -/
def stageFactorsAtMode {M : ℕ} {I R : Fin M → ℕ}
    (U_next U_curr : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (m : Fin M) (j : Fin M) : Matrix (Fin (I j)) (Fin (R j)) ℂ :=
  if j.1 < m.1 then U_next j else U_curr j

/-- Definitional expansion of `stageFactorsAtMode`. -/
theorem stageFactorsAtMode_def {M : ℕ} {I R : Fin M → ℕ}
    (U_next U_curr : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (m : Fin M) (j : Fin M) :
    stageFactorsAtMode U_next U_curr m j = if j.1 < m.1 then U_next j else U_curr j := by
  unfold stageFactorsAtMode; rfl

/-- Leave-one-out contracted tensor
$\mathcal{H}_t = \mathcal{X}_t \prod_{i < m} \times_i U_{i,k+1}^H \prod_{j > m} \times_j U_{j,k}^H$
(eq. `(12)` / `\label{HM}`). -/
def leaveOneOutStepTensor {M : ℕ} {I R : Fin M → ℕ}
    (U_next U_curr : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (m : Fin M) (X_t : Tensor M I) : Tensor M (Function.update R m (I m)) :=
  tuckerContract (I := Function.update R m (I m))
    (leaveOneOutConjFactors (stageFactorsAtMode U_next U_curr m) m) X_t

private lemma leaveOneOutConjFactors_self {M : ℕ} {I R : Fin M → ℕ}
    (U : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) (m : Fin M) :
    leaveOneOutConjFactors U m m = Matrix.of fun a b ↦ if a.1 = b.1 then 1 else 0 :=
  dite_eq_left rfl

private lemma leaveOneOutConjFactors_ne {M : ℕ} {I R : Fin M → ℕ}
    (U : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) {m j : Fin M} (h : j ≠ m) :
    leaveOneOutConjFactors U m j =
      (U j)ᴴ.submatrix (Fin.cast (Function.update_of_ne h (I m) R)) id :=
  dite_eq_right h

/-- Leave-one-out Tucker factorization at mode $m$ for `stageFactorsAtMode` (eq. `(11)`). -/
theorem tuckerContract_update_eq_modeProdCast_leaveOneOut {M : ℕ} {I R : Fin M → ℕ}
    (U_next U_curr : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (m : Fin M) (U : Matrix (Fin (I m)) (Fin (R m)) ℂ) (X_t : Tensor M I) :
    tuckerContract (fun j ↦ (Function.update (stageFactorsAtMode U_next U_curr m) m U j)ᴴ) X_t =
      modeProdCast (n₁ := Function.update R m (I m)) (n₂ := R) m
        (fun _ hj ↦ Function.update_of_ne hj (I m) R)
        (Uᴴ.submatrix id (Fin.cast (Function.update_self m (I m) R)))
        (leaveOneOutStepTensor U_next U_curr m X_t) := by
  have h1 := tuckerContract_leaveOneOut
    (Function.update (stageFactorsAtMode U_next U_curr m) m U) m X_t
  rw [h1]
  have hupd : Function.update (stageFactorsAtMode U_next U_curr m) m U m = U :=
    Function.update_self _ _ _
  have hmat : (Function.update (stageFactorsAtMode U_next U_curr m) m U m)ᴴ.submatrix
      id (Fin.cast (Function.update_self m (I m) R)) =
      Uᴴ.submatrix id (Fin.cast (Function.update_self m (I m) R)) := by
    rw [hupd]
  have hfac : leaveOneOutConjFactors (Function.update (stageFactorsAtMode U_next U_curr m) m U) m =
      leaveOneOutConjFactors (stageFactorsAtMode U_next U_curr m) m := by
    ext j a b
    by_cases hjm : j = m
    · subst hjm; simp [leaveOneOutConjFactors_self]
    · simp [leaveOneOutConjFactors_ne _ hjm, Function.update_of_ne hjm]
  rw [hmat, hfac, leaveOneOutStepTensor]

/-- Reindexed mode-$m$ unfolding of a leave-one-out tensor $\mathcal{H}_t$ into
`Matrix (Fin (I m)) ((j : {j : Fin M // j ≠ m}) → Fin (R j)) ℂ`. -/
def modeUnfoldLeaveOneOut {M : ℕ} {I R : Fin M → ℕ} (m : Fin M)
    (H : Tensor M (Function.update R m (I m))) :
    Matrix (Fin (I m)) ((j : {j : Fin M // j ≠ m}) → Fin (R j)) ℂ :=
  (modeUnfold m H).submatrix
    (Fin.cast (Function.update_self m (I m) R).symm)
    (fun rest j ↦ Fin.cast (Function.update_of_ne j.2 (I m) R).symm (rest j))

/-- Procrustes surrogate matrix
$\bm{W}^{(T_0)} = \sum_{t=1}^{T_0} (\mathcal{H}_t)_{(m)}(\mathcal{G}_t)_{(m)}^H +
\frac{\lambda}{2\varphi}\bm{U}_{m,k}^{(0)}$ (eq. `(17)` / `\label{xmk}`). -/
noncomputable def procrustesSurrogateMatrix {T₀ M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (U_next U_curr : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (m : Fin M) (U_k : Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    Matrix (Fin (I m)) (Fin (R m)) ℂ :=
  (∑ t : Fin T₀, modeUnfoldLeaveOneOut m (leaveOneOutStepTensor U_next U_curr m (X t)) *
    (modeUnfold m (G t))ᴴ) + ((lam / (2 * phi) : ℝ) : ℂ) • U_k

/-- Local proximal objective for the $U_m$-subproblem (lines 1–2 of eq. `(11)`). -/
noncomputable def updateUSubproblemObj {T₀ M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (U_next U_curr : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (m : Fin M) (U_k : Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (U : Matrix (Fin (I m)) (Fin (R m)) ℂ) : ℝ :=
  phi * ∑ t : Fin T₀,
    tensorNormSq (G t - modeProdCast (n₁ := Function.update R m (I m)) (n₂ := R) m
      (fun _ hj ↦ Function.update_of_ne hj (I m) R)
      (Uᴴ.submatrix id (Fin.cast (Function.update_self m (I m) R)))
      (leaveOneOutStepTensor U_next U_curr m (X t))) +
    (lam / 2) * ‖U - U_k‖ ^ 2

/-- Definitional expansion of `updateUSubproblemObj`. -/
theorem updateUSubproblemObj_def {T₀ M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (U_next U_curr : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (m : Fin M) (U_k : Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (U : Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    updateUSubproblemObj phi lam X G U_next U_curr m U_k U =
      phi * ∑ t : Fin T₀,
        tensorNormSq (G t - modeProdCast (n₁ := Function.update R m (I m)) (n₂ := R) m
          (fun _ hj ↦ Function.update_of_ne hj (I m) R)
          (Uᴴ.submatrix id (Fin.cast (Function.update_self m (I m) R)))
          (leaveOneOutStepTensor U_next U_curr m (X t))) +
        (lam / 2) * ‖U - U_k‖ ^ 2 := by
  unfold updateUSubproblemObj; rfl

private lemma frobenius_norm_sq_mul_modeUnfoldLeaveOneOut {M : ℕ} {I R : Fin M → ℕ} (m : Fin M)
    (U : Matrix (Fin (I m)) (Fin (R m)) ℂ) (H : Tensor M (Function.update R m (I m))) :
    ‖(Uᴴ.submatrix id (Fin.cast (Function.update_self m (I m) R)) * modeUnfold m H).submatrix
      id (fun (rest : (j : {j : Fin M // j ≠ m}) → Fin (R j)) j ↦
        Fin.cast (Function.update_of_ne j.2 (I m) R).symm (rest j))‖ ^ 2 =
      ‖Uᴴ * modeUnfoldLeaveOneOut m H‖ ^ 2 := by
  congr 2; ext r rest
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, modeUnfoldLeaveOneOut]
  let e_row : Fin (I m) ≃ Fin (Function.update R m (I m) m) :=
    finCongr (Function.update_self m (I m) R).symm
  exact (Equiv.sum_comp e_row fun s' : Fin (Function.update R m (I m) m) ↦
    Uᴴ r (e_row.symm s') * modeUnfold m H s'
      (fun j ↦ Fin.cast (Function.update_of_ne j.2 (I m) R).symm (rest j))).symm

private lemma re_tensorInner_modeProdCast_eq_re_trace {M : ℕ} {I R : Fin M → ℕ} (m : Fin M)
    (U : Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G : Tensor M R) (H : Tensor M (Function.update R m (I m))) :
    RCLike.re (tensorInner G (modeProdCast (n₁ := Function.update R m (I m)) (n₂ := R) m
      (fun _ hj ↦ Function.update_of_ne hj (I m) R)
      (Uᴴ.submatrix id (Fin.cast (Function.update_self m (I m) R))) H)) =
      RCLike.re (Uᴴ * (modeUnfoldLeaveOneOut m H * (modeUnfold m G)ᴴ)).trace := by
  rw [tensorInner_eq_frobenius_inner_modeUnfold m, modeUnfold_modeProdCast_self m,
    frobenius_inner_eq_trace_conjTranspose_mul]
  have htr : ((modeUnfold m G)ᴴ * ((Uᴴ.submatrix id (Fin.cast (Function.update_self m (I m) R)) *
      modeUnfold m H).submatrix id
      fun (rest : (j : {j : Fin M // j ≠ m}) → Fin (R j)) j ↦
        Fin.cast (Function.update_of_ne j.2 (I m) R).symm (rest j))).trace =
      ((modeUnfold m G)ᴴ * (Uᴴ * modeUnfoldLeaveOneOut m H)).trace := by
    congr 2; ext r rest
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, modeUnfoldLeaveOneOut]
    let e_row : Fin (I m) ≃ Fin (Function.update R m (I m) m) :=
      finCongr (Function.update_self m (I m) R).symm
    exact (Equiv.sum_comp e_row fun s' : Fin (Function.update R m (I m) m) ↦
      Uᴴ r (e_row.symm s') * modeUnfold m H s'
        (fun j ↦ Fin.cast (Function.update_of_ne j.2 (I m) R).symm (rest j))).symm
  rw [htr, Matrix.trace_mul_comm (modeUnfold m G)ᴴ, Matrix.mul_assoc]

/-- Exact Frobenius expansion of the $U_m$-subproblem objective `(11)` on `semiUnitarySet`. -/
theorem updateUSubproblemObj_eq_of_mem_semiUnitarySet {T₀ M : ℕ} {I R : Fin M → ℕ}
    {phi : ℝ} (hphi : phi ≠ 0) (lam : ℝ)
    (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (U_next U_curr : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (m : Fin M) {U_k : Matrix (Fin (I m)) (Fin (R m)) ℂ}
    (hUk : U_k ∈ semiUnitarySet (Fin (I m)) (Fin (R m)))
    {U : Matrix (Fin (I m)) (Fin (R m)) ℂ}
    (hU : U ∈ semiUnitarySet (Fin (I m)) (Fin (R m))) :
    updateUSubproblemObj phi lam X G U_next U_curr m U_k U =
      phi * ∑ t : Fin T₀, tensorNormSq (G t) +
      phi * ∑ t : Fin T₀,
        ‖Uᴴ * modeUnfoldLeaveOneOut m (leaveOneOutStepTensor U_next U_curr m (X t))‖ ^ 2 +
      lam * (R m : ℝ) -
      2 * phi * RCLike.re
        (Uᴴ * procrustesSurrogateMatrix phi lam X G U_next U_curr m U_k).trace := by
  rw [updateUSubproblemObj]
  have hsum : (∑ t : Fin T₀,
      tensorNormSq (G t - modeProdCast (n₁ := Function.update R m (I m)) (n₂ := R) m
        (fun _ hj ↦ Function.update_of_ne hj (I m) R)
        (Uᴴ.submatrix id (Fin.cast (Function.update_self m (I m) R)))
        (leaveOneOutStepTensor U_next U_curr m (X t)))) =
      (∑ t : Fin T₀, tensorNormSq (G t)) +
      (∑ t : Fin T₀,
        ‖Uᴴ * modeUnfoldLeaveOneOut m (leaveOneOutStepTensor U_next U_curr m (X t))‖ ^ 2) -
      2 * RCLike.re (Uᴴ * (∑ t : Fin T₀,
        modeUnfoldLeaveOneOut m (leaveOneOutStepTensor U_next U_curr m (X t)) *
          (modeUnfold m (G t))ᴴ)).trace := by
    have hpt : ∀ t : Fin T₀,
        tensorNormSq (G t - modeProdCast (n₁ := Function.update R m (I m)) (n₂ := R) m
          (fun _ hj ↦ Function.update_of_ne hj (I m) R)
          (Uᴴ.submatrix id (Fin.cast (Function.update_self m (I m) R)))
          (leaveOneOutStepTensor U_next U_curr m (X t))) =
        tensorNormSq (G t) +
        ‖Uᴴ * modeUnfoldLeaveOneOut m (leaveOneOutStepTensor U_next U_curr m (X t))‖ ^ 2 -
        2 * RCLike.re (Uᴴ * (modeUnfoldLeaveOneOut m (leaveOneOutStepTensor U_next U_curr m (X t)) *
          (modeUnfold m (G t))ᴴ)).trace := fun t ↦ by
      rw [tensorNormSq_sub, re_tensorInner_modeProdCast_eq_re_trace,
        tensorNormSq_eq_frobenius_norm_sq_modeUnfold m (modeProdCast _ _ _ _),
        modeUnfold_modeProdCast_self m, frobenius_norm_sq_mul_modeUnfoldLeaveOneOut m]; ring
    have hlin_sum : (∑ t : Fin T₀,
        2 * RCLike.re (Uᴴ * (modeUnfoldLeaveOneOut m (leaveOneOutStepTensor U_next U_curr m (X t)) *
          (modeUnfold m (G t))ᴴ)).trace) =
        2 * RCLike.re (Uᴴ * (∑ t : Fin T₀,
          modeUnfoldLeaveOneOut m (leaveOneOutStepTensor U_next U_curr m (X t)) *
            (modeUnfold m (G t))ᴴ)).trace := by
      rw [← Finset.mul_sum, ← map_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hlin_sum]
  have hdist : ‖U - U_k‖ ^ 2 = 2 * (R m : ℝ) - 2 * RCLike.re (Uᴴ * U_k).trace := by
    rw [norm_sub_rev, Matrix.frobenius_dist_sq_eq_of_semiUnitarySet U_k hU,
      Matrix.frobenius_norm_sq_of_mem_semiUnitarySet hUk]; simp only [Fintype.card_fin]; ring
  have hW : RCLike.re
      (Uᴴ * procrustesSurrogateMatrix phi lam X G U_next U_curr m U_k).trace =
      RCLike.re (Uᴴ * (∑ t : Fin T₀,
        modeUnfoldLeaveOneOut m (leaveOneOutStepTensor U_next U_curr m (X t)) *
          (modeUnfold m (G t))ᴴ)).trace +
      (lam / (2 * phi)) * RCLike.re (Uᴴ * U_k).trace := by
    rw [procrustesSurrogateMatrix, Matrix.mul_add, Matrix.trace_add, map_add,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  rw [hsum, hdist, hW]
  have hcancel : 2 * phi * ((lam / (2 * phi)) * RCLike.re (Uᴴ * U_k).trace) =
      lam * RCLike.re (Uᴴ * U_k).trace := by field_simp [hphi]
  linarith

private lemma conjTranspose_mem_semiUnitarySet_of_eq {m r : ℕ}
    (hmr : m = r) {U : Matrix (Fin m) (Fin r) ℂ}
    (hU : U ∈ semiUnitarySet (Fin m) (Fin r)) :
    Uᴴ ∈ semiUnitarySet (Fin r) (Fin m) := by
  subst hmr; rw [Matrix.mem_semiUnitarySet_iff] at hU ⊢
  rw [Matrix.conjTranspose_conjTranspose]
  have hdet : IsUnit U.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 := congr_arg Matrix.det hU
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  calc U * Uᴴ = U * Uᴴ * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv U hdet, Matrix.mul_one]
    _ = U * ((Uᴴ * U) * U⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hU, Matrix.one_mul, Matrix.mul_nonsing_inv U hdet]

/-- In the square case $I_m = R_m$, lines 1–2 and line 3 of `(11)` are equivalent on
`semiUnitarySet` and any thin-SVD Procrustes solution $\bm{L}\bm{R}^H$ of $\bm{W}^{(T_0)}$
is an exact global minimizer. -/
theorem update_u_square_case_optimal {T₀ M : ℕ} {I R : Fin M → ℕ}
    {phi : ℝ} (hphi : 0 < phi) (lam : ℝ)
    (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (U_next U_curr : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (m : Fin M) {U_k : Matrix (Fin (I m)) (Fin (R m)) ℂ}
    (hUk : U_k ∈ semiUnitarySet (Fin (I m)) (Fin (R m))) (hIR : I m = R m) :
    let W := procrustesSurrogateMatrix phi lam X G U_next U_curr m U_k
    (∀ U ∈ semiUnitarySet (Fin (I m)) (Fin (R m)),
      updateUSubproblemObj phi lam X G U_next U_curr m U_k U =
        phi * ∑ t : Fin T₀, tensorNormSq (G t) +
        phi * ∑ t : Fin T₀,
          ‖modeUnfoldLeaveOneOut m (leaveOneOutStepTensor U_next U_curr m (X t))‖ ^ 2 +
        lam * (R m : ℝ) - 2 * phi * RCLike.re (Uᴴ * W).trace) ∧
    (∃ (L : Matrix (Fin (I m)) (Fin (R m)) ℂ) (V : Matrix (Fin (R m)) (Fin (R m)) ℂ),
      L ∈ semiUnitarySet (Fin (I m)) (Fin (R m)) ∧
      V ∈ semiUnitarySet (Fin (R m)) (Fin (R m)) ∧ V * Vᴴ = 1 ∧
      W = L * Matrix.diagonal (fun k : Fin (R m) ↦
        (W.toEuclideanLin.singularValues k : ℂ)) * Vᴴ ∧
      L * Vᴴ ∈ semiUnitarySet (Fin (I m)) (Fin (R m)) ∧
      ∀ U ∈ semiUnitarySet (Fin (I m)) (Fin (R m)),
        updateUSubproblemObj phi lam X G U_next U_curr m U_k (L * Vᴴ) ≤
          updateUSubproblemObj phi lam X G U_next U_curr m U_k U) := by
  intro W
  have heq : ∀ U ∈ semiUnitarySet (Fin (I m)) (Fin (R m)),
      updateUSubproblemObj phi lam X G U_next U_curr m U_k U =
        phi * ∑ t : Fin T₀, tensorNormSq (G t) +
        phi * ∑ t : Fin T₀,
          ‖modeUnfoldLeaveOneOut m (leaveOneOutStepTensor U_next U_curr m (X t))‖ ^ 2 +
        lam * (R m : ℝ) - 2 * phi * RCLike.re (Uᴴ * W).trace := by
    intro U hU
    rw [updateUSubproblemObj_eq_of_mem_semiUnitarySet hphi.ne' lam X G U_next U_curr m hUk hU]
    refine congrArg (fun s ↦ phi * ∑ t : Fin T₀, tensorNormSq (G t) + phi * s +
      lam * (R m : ℝ) - 2 * phi * RCLike.re (Uᴴ * W).trace) (Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [Matrix.norm_mul_eq_of_mem_semiUnitarySet
      (conjTranspose_mem_semiUnitarySet_of_eq hIR hU)]
  have hcard : Fintype.card (Fin (R m)) ≤ Fintype.card (Fin (I m)) := by simp [hIR]
  obtain ⟨L, V, hL, hV, hVVh, hW_svd⟩ := Matrix.exists_complex_thinSVD_of_card_le hcard W
  generalize hcard_eq : Fintype.card (Fin (R m)) = c at L V hL hV hVVh hW_svd
  have hc : c = R m := hcard_eq.symm.trans (Fintype.card_fin (R m))
  subst hc
  have hLV_mem : L * Vᴴ ∈ semiUnitarySet (Fin (I m)) (Fin (R m)) := by
    rw [Matrix.mem_semiUnitarySet_iff, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ, Matrix.mem_semiUnitarySet_iff.mp hL,
      Matrix.one_mul, hVVh]
  have hLV_tr : RCLike.re ((L * Vᴴ)ᴴ * W).trace =
      ∑ k : Fin (R m), W.toEuclideanLin.singularValues k := by
    have hprod : (L * Vᴴ)ᴴ * W = V * Matrix.diagonal (fun k : Fin (R m) ↦
        (W.toEuclideanLin.singularValues k : ℂ)) * Vᴴ := by
      conv_lhs => rw [hW_svd]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Lᴴ, ← Matrix.mul_assoc Lᴴ, Matrix.mem_semiUnitarySet_iff.mp hL,
        Matrix.one_mul, Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc Vᴴ,
      Matrix.mem_semiUnitarySet_iff.mp hV, Matrix.one_mul, Matrix.trace_diagonal, map_sum]; simp
  refine ⟨heq, L, V, hL, hV, hVVh, hW_svd, hLV_mem, fun U hU ↦ ?_⟩
  rw [heq (L * Vᴴ) hLV_mem, heq U hU, hLV_tr]
  have hle : RCLike.re (Uᴴ * W).trace ≤ ∑ k : Fin (R m), W.toEuclideanLin.singularValues k :=
    Matrix.re_trace_conjTranspose_mul_le_sum_of_thinSVD hL hV
      (fun k ↦ LinearMap.singularValues_nonneg _ k) hW_svd hU
  nlinarith

/-- Existence of an exact global minimizer for the true proximal $U_m$-subproblem (lines 1–2 of
`(11)`) on `semiUnitarySet (Fin (I m)) (Fin (R m))` whenever $R_m \le I_m$. -/
theorem exists_exact_update_u_minimizer {T₀ M : ℕ} {I R : Fin M → ℕ}
    (phi lam : ℝ) (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (U_next U_curr : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (m : Fin M) (U_k : Matrix (Fin (I m)) (Fin (R m)) ℂ) (hRI : R m ≤ I m) :
    ∃ U_min ∈ semiUnitarySet (Fin (I m)) (Fin (R m)),
      ∀ U ∈ semiUnitarySet (Fin (I m)) (Fin (R m)),
        updateUSubproblemObj phi lam X G U_next U_curr m U_k U_min ≤
          updateUSubproblemObj phi lam X G U_next U_curr m U_k U := by
  have hcomp : IsCompact (semiUnitarySet (Fin (I m)) (Fin (R m))) :=
    Matrix.isCompact_semiUnitarySet _ _
  have hne : (semiUnitarySet (Fin (I m)) (Fin (R m))).Nonempty :=
    (Matrix.semiUnitarySet_nonempty_iff _ _).mpr (by simpa using hRI)
  have hcont : Continuous (updateUSubproblemObj phi lam X G U_next U_curr m U_k) := by
    unfold updateUSubproblemObj
    simp only [tensorNormSq_def, Pi.sub_apply, modeProdCast_apply]
    fun_prop
  obtain ⟨U_min, hU_mem, hU_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  exact ⟨U_min, hU_mem, fun U hU ↦ hU_min hU⟩

/-- Rectangular $U_m$-subproblem counterexample ($I_m = 2 > R_m = 1$): dropping
$\|U^H (\mathcal{H}_t)_{(m)}\|_F^2$ in line 3 of `(11)` produces the thin-SVD
trace maximizer $U_{\mathrm{svd}} = [0, 1]^T$, which has strictly larger true proximal
subproblem objective than $U_{\mathrm{opt}} = [1, 0]^T$ ($1 > 1/2$). -/
theorem erratum_update_u_rectangular_counterexample :
    let I : Fin 1 → ℕ := fun _ ↦ 2
    let R : Fin 1 → ℕ := fun _ ↦ 1
    let phi : ℝ := 1
    let lam : ℝ := 1 / 2
    let X : TensorSeries 1 1 I := fun _ idx ↦ if idx 0 = 1 then (1 : ℂ) else 0
    let G : TensorSeries 1 1 R := 0
    let U_k : (j : Fin 1) → Matrix (Fin (I j)) (Fin (R j)) ℂ := fun _ ↦ !![(0 : ℂ); 1]
    let U_svd : Matrix (Fin 1) (Fin 1) ℂ := !![(1 : ℂ)]
    let L_svd : Matrix (Fin 2) (Fin 1) ℂ := !![(0 : ℂ); 1]
    let U_opt : Matrix (Fin 2) (Fin 1) ℂ := !![(1 : ℂ); 0]
    let W := procrustesSurrogateMatrix phi lam X G U_k U_k 0 (U_k 0)
    L_svd * U_svdᴴ ∈ semiUnitarySet (Fin 2) (Fin 1) ∧
    U_opt ∈ semiUnitarySet (Fin 2) (Fin 1) ∧
    W = L_svd * Matrix.diagonal (fun _ : Fin 1 ↦ ((1 / 4 : ℝ) : ℂ)) * U_svdᴴ ∧
    RCLike.re (U_optᴴ * W).trace < RCLike.re ((L_svd * U_svdᴴ)ᴴ * W).trace ∧
    updateUSubproblemObj phi lam X G U_k U_k 0 (U_k 0) U_opt <
      updateUSubproblemObj phi lam X G U_k U_k 0 (U_k 0) (L_svd * U_svdᴴ) := by
  intro I R phi lam X G U_k U_svd L_svd U_opt W
  have hLU_eq : L_svd * U_svdᴴ = !![(0 : ℂ); 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L_svd, U_svd, Matrix.mul_apply]
  have hLU_mem : L_svd * U_svdᴴ ∈ semiUnitarySet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_semiUnitarySet_iff, hLU_eq]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hopt_mem : U_opt ∈ semiUnitarySet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_semiUnitarySet_iff]
    ext i j; fin_cases i; fin_cases j; simp [U_opt, Matrix.mul_apply]
  have hH0 : leaveOneOutStepTensor U_k U_k 0 (X 0) =
      fun idx : (j : Fin 1) → Fin (Function.update R 0 (I 0) j) ↦
        if (idx 0).1 = 1 then (1 : ℂ) else 0 := by
    ext idx
    have huniv : (Finset.univ : Finset (Fin 1 → Fin 2)) = {fun _ ↦ 0, fun _ ↦ 1} := by decide
    simp only [leaveOneOutStepTensor, tuckerContract_apply, leaveOneOutConjFactors_self, X,
      Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
    rw [huniv]; simp [I]
  have hW_val : W = !![(0 : ℂ); ((1 / 4 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, procrustesSurrogateMatrix, G, U_k, lam, phi, Matrix.mul_apply]; norm_num
  have hW_svd : W = L_svd * Matrix.diagonal (fun _ : Fin 1 ↦ ((1 / 4 : ℝ) : ℂ)) * U_svdᴴ := by
    rw [hW_val]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [L_svd, U_svd, Matrix.mul_apply]
  have htr_lt : RCLike.re (U_optᴴ * W).trace < RCLike.re ((L_svd * U_svdᴴ)ᴴ * W).trace := by
    rw [hLU_eq, hW_val]; simp [U_opt, Matrix.trace, Matrix.mul_apply]
  have hsum_cast : ∀ g : Fin (Function.update R 0 (I 0) 0) → ℂ,
      (∑ s, g s) = ∑ i : Fin 2, g (Fin.cast (by simp [I, R]) i) := fun g ↦
    (Equiv.sum_comp (finCongr (by simp [I, R])) g).symm
  have hobj_opt : updateUSubproblemObj phi lam X G U_k U_k 0 (U_k 0) U_opt = 1 / 2 := by
    rw [updateUSubproblemObj]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rw [hH0, tensorNormSq_def, Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.univ_unique,
      Finset.sum_singleton]
    simp only [G, Pi.zero_apply, Pi.sub_apply, zero_sub, modeProdCast_apply,
      Matrix.submatrix_apply, Matrix.conjTranspose_apply, id_eq, Complex.normSq_neg]
    rw [hsum_cast]
    simp [phi, lam, U_opt, U_k, I, Fin.sum_univ_two]; norm_num
  have hobj_svd : updateUSubproblemObj phi lam X G U_k U_k 0 (U_k 0) (L_svd * U_svdᴴ) = 1 := by
    rw [updateUSubproblemObj, hLU_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rw [hH0, tensorNormSq_def, Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.univ_unique,
      Finset.sum_singleton]
    simp only [G, Pi.zero_apply, Pi.sub_apply, zero_sub, modeProdCast_apply,
      Matrix.submatrix_apply, Matrix.conjTranspose_apply, id_eq, Complex.normSq_neg]
    rw [hsum_cast]
    simp [phi, lam, U_k, Fin.sum_univ_two]
  refine ⟨hLU_mem, hopt_mem, hW_svd, htr_lt, ?_⟩
  rw [hobj_opt, hobj_svd]; norm_num

end Papers.arxiv_2403_18320

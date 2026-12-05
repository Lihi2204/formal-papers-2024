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
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Gradients, Fréchet Derivatives, and Subproblem Objectives for TOPA (`arXiv:2403.18320`)

This module formalizes the partial gradient formulas `(19)–(20)` and `(30)–(34)` and the
proximal subproblem objectives `(10)`, `(12)`, and `(15)` for Stage I of TOPA from Zhenting Luan,
Defeng Sun, Haoning Wang, and Liping Zhang, *Efficient Online Prediction for High-Dimensional
Time Series via Joint Tensor Tucker Decomposition* (`arXiv:2403.18320`):

1. **Leave-one-out unfolding & closed-form partial gradients (`(19)–(20)`, `(30)–(34)`)**:
   `leaveOneOutTensor`, `leaveOneOutUnfold`, `modeUnfold_tuckerContract_conjTranspose_update`,
   `gradAlphaStageOne`, `gradCoreStageOne`, and `gradFactorStageOne`.
2. **Fréchet differentiability and joint continuity**:
   `stageOneFactorFDeriv`, `hasFDerivAt_stageOneObj_factor`, `stageOneAlphaFDeriv`,
   `hasFDerivAt_stageOneObj_alpha`, `stageOneCoreFDeriv`, `hasFDerivAt_stageOneObj_core`, and
   joint continuity of all three partial gradients.
3. **Proximal subproblem objectives and partial-sweep updates (`(10)`, `(12)`, `(15)`)**:
   `alphaSubproblemObj`, `partialFactors`, `partialFactorsPred`, `factorSubproblemObj`,
   `partialCore`, `partialCorePred`, and `coreSubproblemObj`.
-/

open scoped Matrix.Norms.Frobenius ComplexConjugate InnerProductSpace
open Filter Matrix Topology

public section

namespace Papers.arxiv_2403_18320

/-! ### 1. Leave-One-Out Unfolding and Partial Gradients of $F_{T_0}$ -/

/-- Leave-one-out contracted tensor
$\mathcal{X} \prod_{j \ne m} \times_j U_j^H \in
\mathbb{C}^{R_1 \times \cdots \times I_m \times \cdots \times R_M}$
for eqs. `(11)` and `(17)`. -/
@[expose] def leaveOneOutTensor {M : ℕ} {I R : Fin M → ℕ}
    (U : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) (m : Fin M) (X : Tensor M I) :
    Tensor M (Function.update R m (I m)) :=
  tuckerContract (I := Function.update R m (I m)) (leaveOneOutConjFactors U m) X

/-- Mode-$m$ unfolding of `leaveOneOutTensor U m X` reindexed to `Fin (I m)` rows and
`((j : {j : Fin M // j ≠ m}) → Fin (R j))` columns so it multiplies directly against `(U m)ᴴ`
and `modeUnfold m (G t)`. -/
@[expose] def leaveOneOutUnfold {M : ℕ} {I R : Fin M → ℕ}
    (U : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) (m : Fin M) (X : Tensor M I) :
    Matrix (Fin (I m)) ((j : {j : Fin M // j ≠ m}) → Fin (R j)) ℂ :=
  (modeUnfold m (leaveOneOutTensor U m X)).submatrix
    (Fin.cast (Function.update_self m (I m) R).symm)
    (fun rest j ↦ Fin.cast (Function.update_of_ne j.2 (I m) R).symm (rest j))

private lemma leaveOneOutConjFactors_self {M : ℕ} {I R : Fin M → ℕ}
    (U : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) (m : Fin M) :
    leaveOneOutConjFactors U m m = Matrix.of fun a b ↦ if a.1 = b.1 then 1 else 0 := by
  change (if h : m = m then _ else _) = _
  exact dite_eq_left rfl

private lemma leaveOneOutConjFactors_ne {M : ℕ} {I R : Fin M → ℕ}
    (U : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) {m j : Fin M} (hjm : j ≠ m) :
    leaveOneOutConjFactors U m j =
      (U j)ᴴ.submatrix (Fin.cast (Function.update_of_ne hjm (I m) R)) id := by
  change (if h : j = m then _ else _) = _
  exact dite_eq_right hjm

private lemma extendSeries_of_not_lt {L M : ℕ} {R : Fin M → ℕ} (G : TensorSeries L M R) {s : ℕ}
    (hs : ¬s < L) : extendSeries G s = 0 :=
  dite_eq_right_iff.mpr fun h ↦ False.elim (hs h)

private lemma leaveOneOutConjFactors_update_self {M : ℕ} {I R : Fin M → ℕ}
    (U : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) (m : Fin M)
    (U_m : Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    leaveOneOutConjFactors (Function.update U m U_m) m = leaveOneOutConjFactors U m := by
  ext j a b
  by_cases hjm : j = m
  · subst hjm; rw [leaveOneOutConjFactors_self, leaveOneOutConjFactors_self]
  · rw [leaveOneOutConjFactors_ne _ hjm, leaveOneOutConjFactors_ne _ hjm,
      Matrix.submatrix_apply, Matrix.submatrix_apply, Function.update_of_ne hjm]

/-- Mode-$m$ unfolding of all-mode conjugate-transpose Tucker contraction after updating mode `m`
to `U_m`: $(\mathcal{X} \prod_{j=1}^M \times_j \tilde{U}_j^H)_{(m)} = U_m^H \mathbf{H}_{(m)}$. -/
theorem modeUnfold_tuckerContract_conjTranspose_update {M : ℕ} {I R : Fin M → ℕ}
    (U : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) (m : Fin M)
    (U_m : Matrix (Fin (I m)) (Fin (R m)) ℂ) (X : Tensor M I) :
    modeUnfold m (tuckerContract (fun j ↦ (Function.update U m U_m j)ᴴ) X) =
      U_mᴴ * leaveOneOutUnfold U m X := by
  rw [tuckerContract_leaveOneOut (Function.update U m U_m) m X, modeUnfold_modeProdCast_self]
  have hup : Function.update U m U_m m = U_m := Function.update_self m U_m U
  have hlo : tuckerContract (I := Function.update R m (I m))
      (leaveOneOutConjFactors (Function.update U m U_m) m) X = leaveOneOutTensor U m X := by
    rw [leaveOneOutConjFactors_update_self]; rfl
  rw [hup, hlo]
  ext r rest
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, leaveOneOutUnfold]
  let e : Fin (Function.update R m (I m) m) ≃ Fin (I m) :=
    finCongr (Function.update_self m (I m) R)
  refine (Equiv.sum_comp e.symm fun j ↦ U_mᴴ r (e j) *
    modeUnfold m (leaveOneOutTensor U m X) j
      (fun k ↦ Fin.cast (Function.update_of_ne k.2 (I m) R).symm (rest k))).symm.trans ?_
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [e.apply_symm_apply s]; rfl

/-- Closed-form partial gradient $\frac{\partial F_{T_0}}{\partial \bm{\alpha}}$ of `stageOneObj`
with respect to the AR parameter vector $\bm{\alpha} \in \mathbb{C}^p$ (eqs. `(19)` and `(33)`). -/
@[expose] def gradAlphaStageOne {T₀ p M : ℕ} {I R : Fin M → ℕ} (_phi : ℝ)
    (_X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R) (alpha : Fin p → ℂ)
    (_U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) : Fin p → ℂ :=
  fun i ↦ (-2 : ℂ) * ∑ t ∈ Finset.Ico p T₀,
    tensorInner (extendSeries G (t - (i.1 + 1)))
      (extendSeries G t - arPredict alpha (extendSeries G) t)

/-- Definitional expansion of `gradAlphaStageOne`. -/
theorem gradAlphaStageOne_def {T₀ p M : ℕ} {I R : Fin M → ℕ} (_phi : ℝ)
    (_X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R) (alpha : Fin p → ℂ)
    (_U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    gradAlphaStageOne _phi _X G alpha _U =
      fun i ↦ (-2 : ℂ) * ∑ t ∈ Finset.Ico p T₀,
        tensorInner (extendSeries G (t - (i.1 + 1)))
          (extendSeries G t - arPredict alpha (extendSeries G) t) := rfl

@[simp]
theorem gradAlphaStageOne_apply {T₀ p M : ℕ} {I R : Fin M → ℕ} (_phi : ℝ)
    (_X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R) (alpha : Fin p → ℂ)
    (_U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) (i : Fin p) :
    gradAlphaStageOne _phi _X G alpha _U i =
      (-2 : ℂ) * ∑ t ∈ Finset.Ico p T₀,
        tensorInner (extendSeries G (t - (i.1 + 1)))
          (extendSeries G t - arPredict alpha (extendSeries G) t) := rfl

/-- Closed-form partial gradient $\frac{\partial F_{T_0}}{\partial \mathscr{G}_{[T_0]}}$ of
`stageOneObj` with respect to the core tensor series $\mathscr{G}_{[T_0]}$
(eqs. `(19)` and `(30)`). -/
@[expose] def gradCoreStageOne {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ) (X : TensorSeries T₀ M I)
    (G : TensorSeries T₀ M R) (alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) : TensorSeries T₀ M R :=
  fun t ↦ (2 : ℂ) •
    ((if p ≤ t.1 then G t - arPredict alpha (extendSeries G) t.1 else 0) -
      ∑ i : Fin p,
        (if hti : t.1 + (i.1 + 1) < T₀ ∧ p ≤ t.1 + (i.1 + 1) then
          starRingEnd ℂ (alpha i) •
            (G ⟨t.1 + (i.1 + 1), hti.1⟩ - arPredict alpha (extendSeries G) (t.1 + (i.1 + 1)))
        else 0) +
      (phi : ℂ) • (G t - tuckerContract (fun m ↦ (U m)ᴴ) (X t)))

/-- Definitional expansion of `gradCoreStageOne`. -/
theorem gradCoreStageOne_def {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ) (X : TensorSeries T₀ M I)
    (G : TensorSeries T₀ M R) (alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    gradCoreStageOne phi X G alpha U =
      fun t ↦ (2 : ℂ) •
        ((if p ≤ t.1 then G t - arPredict alpha (extendSeries G) t.1 else 0) -
          ∑ i : Fin p,
            (if hti : t.1 + (i.1 + 1) < T₀ ∧ p ≤ t.1 + (i.1 + 1) then
              starRingEnd ℂ (alpha i) •
                (G ⟨t.1 + (i.1 + 1), hti.1⟩ -
                  arPredict alpha (extendSeries G) (t.1 + (i.1 + 1)))
            else 0) +
          (phi : ℂ) • (G t - tuckerContract (fun m ↦ (U m)ᴴ) (X t))) := rfl

@[simp]
theorem gradCoreStageOne_apply {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ) (X : TensorSeries T₀ M I)
    (G : TensorSeries T₀ M R) (alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) (t : Fin T₀) :
    gradCoreStageOne phi X G alpha U t =
      (2 : ℂ) •
        ((if p ≤ t.1 then G t - arPredict alpha (extendSeries G) t.1 else 0) -
          ∑ i : Fin p,
            (if hti : t.1 + (i.1 + 1) < T₀ ∧ p ≤ t.1 + (i.1 + 1) then
              starRingEnd ℂ (alpha i) •
                (G ⟨t.1 + (i.1 + 1), hti.1⟩ -
                  arPredict alpha (extendSeries G) (t.1 + (i.1 + 1)))
            else 0) +
          (phi : ℂ) • (G t - tuckerContract (fun m ↦ (U m)ᴴ) (X t))) := rfl

/-- Closed-form partial gradient $\frac{\partial F_{T_0}}{\partial U_m}$ of `stageOneObj` with
respect to factor matrix $U_m \in \mathbb{C}^{I_m \times R_m}$ (eqs. `(20)` and `(32)`). -/
@[expose] def gradFactorStageOne {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ) (X : TensorSeries T₀ M I)
    (G : TensorSeries T₀ M R) (_alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) (m : Fin M) :
    Matrix (Fin (I m)) (Fin (R m)) ℂ :=
  (-2 * phi : ℂ) • ∑ t : Fin T₀,
    leaveOneOutUnfold U m (X t) * (modeUnfold m (G t) - (U m)ᴴ * leaveOneOutUnfold U m (X t))ᴴ

/-- Definitional expansion of `gradFactorStageOne`. -/
theorem gradFactorStageOne_def {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ) (X : TensorSeries T₀ M I)
    (G : TensorSeries T₀ M R) (_alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) (m : Fin M) :
    gradFactorStageOne phi X G _alpha U m =
      (-2 * phi : ℂ) • ∑ t : Fin T₀,
        leaveOneOutUnfold U m (X t) *
          (modeUnfold m (G t) - (U m)ᴴ * leaveOneOutUnfold U m (X t))ᴴ := rfl

@[simp]
theorem gradFactorStageOne_apply {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ) (X : TensorSeries T₀ M I)
    (G : TensorSeries T₀ M R) (_alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) (m : Fin M) :
    gradFactorStageOne phi X G _alpha U m =
      (-2 * phi : ℂ) • ∑ t : Fin T₀,
        leaveOneOutUnfold U m (X t) *
          (modeUnfold m (G t) - (U m)ᴴ * leaveOneOutUnfold U m (X t))ᴴ := rfl

/-! ### 2. Fréchet Differentiability of `stageOneObj` with Respect to Each Block -/

private lemma re_ofReal_mul (r : ℝ) (z : ℂ) : RCLike.re ((r : ℂ) * z) = r * RCLike.re z :=
  Complex.re_ofReal_mul r z

private lemma continuous_finset_sum' {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod' {α β : Type*} [TopologicalSpace α] [CommMonoid β]
    [TopologicalSpace β] [ContinuousMul β] {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Quadratic remainder criterion for Fréchet differentiability. -/
theorem hasFDerivAt_of_norm_sub_le_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ v : E, |f (x + v) - f x - f' v| ≤ C * ‖v‖ ^ 2) :
    HasFDerivAt f f' x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hC1 : 0 < C + 1 := by linarith
  filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hc hC1)] with h hh
  rw [mem_ball_zero_iff] at hh
  rw [Real.norm_eq_abs]
  have hdiv : C * (c / (C + 1)) ≤ c := by
    rw [mul_div_assoc', div_le_iff₀ hC1]
    nlinarith
  calc |f (x + h) - f x - f' h| ≤ C * ‖h‖ ^ 2 := hbound h
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hh.le hC).trans hdiv) (norm_nonneg h)

/-- Continuous real-linear functional $v \mapsto \mathrm{Re}\langle g, v \rangle$ on `ι → ℂ`. -/
noncomputable def piComplexInnerFDeriv {ι : Type*} [Fintype ι] (g : ι → ℂ) :
    (ι → ℂ) →L[ℝ] ℝ where
  toFun v := ∑ i : ι, RCLike.re (starRingEnd ℂ (g i) * v i)
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show starRingEnd ℂ (g i) * ((c : ℂ) * v i) =
      (c : ℂ) * (starRingEnd ℂ (g i) * v i) by ring, re_ofReal_mul]
  cont := continuous_finset_sum' Finset.univ fun i _ ↦
    Complex.continuous_re.comp (continuous_const.mul (continuous_apply i))

/-- Evaluation of `piComplexInnerFDeriv g` on real basis vector `Pi.single i 1`. -/
theorem piComplexInnerFDeriv_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℂ) (i : ι) :
    piComplexInnerFDeriv g (Pi.single i 1) = (g i).re := by
  dsimp only [piComplexInnerFDeriv, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
    (fun hi ↦ False.elim (hi (Finset.mem_univ _)))]; simp

/-- Evaluation of `piComplexInnerFDeriv g` on imaginary basis vector `Complex.I • Pi.single i 1`. -/
theorem piComplexInnerFDeriv_apply_I_smul_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℂ) (i : ι) :
    piComplexInnerFDeriv g (Complex.I • Pi.single i 1) = (g i).im := by
  dsimp only [piComplexInnerFDeriv, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
    (fun hi ↦ False.elim (hi (Finset.mem_univ _)))]; simp

/-- Fréchet derivative of $y \mapsto \frac{\lambda}{2} \sum_i |y_i - x_{0,i}|^2$ on `ι → ℂ`. -/
theorem hasFDerivAt_pi_complex_normSq_sub {ι : Type*} [Fintype ι]
    (lam : ℝ) (x₀ x : ι → ℂ) :
    HasFDerivAt (fun y : ι → ℂ ↦ (lam / 2) * ∑ i : ι, Complex.normSq (y i - x₀ i))
      (piComplexInnerFDeriv ((lam : ℂ) • (x - x₀))) x := by
  refine hasFDerivAt_of_norm_sub_le_sq (C := |lam / 2| * Fintype.card ι) (by positivity) fun v ↦ ?_
  have hdiff : (lam / 2) * ∑ i : ι, Complex.normSq ((x + v) i - x₀ i) -
      (lam / 2) * ∑ i : ι, Complex.normSq (x i - x₀ i) -
      piComplexInnerFDeriv ((lam : ℂ) • (x - x₀)) v =
      (lam / 2) * ∑ i : ι, Complex.normSq (v i) := by
    have hexp : ∀ i : ι, Complex.normSq ((x + v) i - x₀ i) - Complex.normSq (x i - x₀ i) =
        2 * RCLike.re (starRingEnd ℂ (x i - x₀ i) * v i) + Complex.normSq (v i) := fun i ↦ by
      simp only [Pi.add_apply]
      rw [show x i + v i - x₀ i = (x i - x₀ i) + v i by ring]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, RCLike.re_to_complex]
      ring
    dsimp only [piComplexInnerFDeriv, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [← mul_sub, ← Finset.sum_sub_distrib]; simp_rw [hexp, Finset.sum_add_distrib, mul_add]
    have hre_lam : ∀ i : ι,
        (lam / 2) * (2 * RCLike.re (starRingEnd ℂ (x i - x₀ i) * v i)) =
        RCLike.re (starRingEnd ℂ (((lam : ℂ) • (x - x₀)) i) * v i) := fun i ↦ by
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
      rw [show (lam : ℂ) * starRingEnd ℂ (x i - x₀ i) * v i =
        (lam : ℂ) * (starRingEnd ℂ (x i - x₀ i) * v i) by ring, re_ofReal_mul]; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hre_lam i]; ring
  rw [hdiff, abs_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∑ i : ι, Complex.normSq (v i)
      ≤ ∑ _i : ι, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Complex.normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = Fintype.card ι * ‖v‖ ^ 2 := by simp

/-- Continuous real-linear functional $V \mapsto \mathrm{Re}\langle G, V \rangle_{\mathbb{C}}$
on complex matrices with Frobenius norm. -/
noncomputable def matrixComplexInnerFDeriv {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℂ) :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix m n ℂ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid ℝ _ _
      Matrix.frobeniusNormedSpace.toModule _ :=
  LinearMap.mkContinuous
    { toFun := fun V ↦ RCLike.re ⟪G, V⟫_ℂ
      map_add' := fun V W ↦ by rw [inner_add_right, map_add]
      map_smul' := fun c V ↦ by
        simp only [frobenius_inner_def, Matrix.smul_apply, Complex.real_smul,
          RCLike.inner_apply, RingHom.id_apply, smul_eq_mul, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, re_ofReal_mul] }
    ‖G‖
    (fun V ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs, RCLike.re_to_complex]
      exact (Complex.abs_re_le_norm ⟪G, V⟫_ℂ).trans (norm_inner_le_norm G V))

@[simp]
theorem matrixComplexInnerFDeriv_apply {m n : Type*} [Fintype m] [Fintype n]
    (G V : Matrix m n ℂ) :
    matrixComplexInnerFDeriv G V = RCLike.re ⟪G, V⟫_ℂ := by
  simp [matrixComplexInnerFDeriv]

private lemma re_tensorInner_neg_right {M : ℕ} {R : Fin M → ℕ} (A B : Tensor M R) :
    RCLike.re (tensorInner A (-B)) = -RCLike.re (tensorInner A B) := by
  rw [show -B = (-1 : ℂ) • B by simp, tensorInner_smul_right,
    show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, re_ofReal_mul]; ring

private lemma frobenius_norm_mul_sq_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    ‖A * B‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
    Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_mul]
  refine Finset.sum_le_sum (ι := m) (N := ℝ) (s := Finset.univ) fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum (ι := p) (N := ℝ) (s := Finset.univ) fun j _ ↦ ?_
  rw [Matrix.mul_apply, Complex.normSq_eq_norm_sq]
  calc ‖∑ k : n, A i k * B k j‖ ^ 2
      ≤ (∑ k : n, ‖A i k‖ * ‖B k j‖) ^ 2 := by
        have htri : ‖∑ k : n, A i k * B k j‖ ≤ ∑ k : n, ‖A i k‖ * ‖B k j‖ := by
          simpa [norm_mul] using norm_sum_le Finset.univ (fun k ↦ A i k * B k j)
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ k : n, Complex.normSq (A i k)) * (∑ k : n, Complex.normSq (B k j)) := by
        simpa [Complex.normSq_eq_norm_sq] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖A i k‖) (fun k ↦ ‖B k j‖)

private lemma re_frobenius_inner_conjTranspose_mul_left {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p]
    (E : Matrix n p ℂ) (V : Matrix m n ℂ) (H : Matrix m p ℂ) :
    RCLike.re ⟪E, Vᴴ * H⟫_ℂ = RCLike.re ⟪H * Eᴴ, V⟫_ℂ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul]
  have htr : ((H * Eᴴ)ᴴ * V).trace = star (Eᴴ * (Vᴴ * H)).trace := by
    calc ((H * Eᴴ)ᴴ * V).trace
        = ((Eᴴᴴ * Hᴴ) * V).trace := by rw [Matrix.conjTranspose_mul]
      _ = ((E * Hᴴ) * V).trace := by rw [Matrix.conjTranspose_conjTranspose]
      _ = (E * (Hᴴ * V)).trace := by rw [Matrix.mul_assoc]
      _ = ((Hᴴ * V) * E).trace := Matrix.trace_mul_comm _ _
      _ = ((Hᴴ * Vᴴᴴ) * Eᴴᴴ).trace := by
          conv_rhs => rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
      _ = ((Vᴴ * H)ᴴ * Eᴴᴴ).trace := by
          conv_rhs => rw [Matrix.conjTranspose_mul]
      _ = ((Eᴴ * (Vᴴ * H))ᴴ).trace := by
          conv_rhs => rw [Matrix.conjTranspose_mul]
      _ = star (Eᴴ * (Vᴴ * H)).trace := Matrix.trace_conjTranspose _
  rw [htr, RCLike.star_def, RCLike.re_to_complex, RCLike.re_to_complex, Complex.conj_re]

private lemma frobenius_inner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℂ) (A B : Matrix m n ℂ) :
    ⟪c • A, B⟫_ℂ = starRingEnd ℂ c * ⟪A, B⟫_ℂ := by
  simp only [frobenius_inner_def, Matrix.smul_apply, smul_eq_mul, RCLike.inner_apply,
    map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma frobenius_inner_sum_left {m n ι : Type*} [Fintype m] [Fintype n]
    (s : Finset ι) (f : ι → Matrix m n ℂ) (B : Matrix m n ℂ) :
    ⟪∑ t ∈ s, f t, B⟫_ℂ = ∑ t ∈ s, ⟪f t, B⟫_ℂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobenius_inner_def]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, frobenius_inner_def, inner_add_left] at ih ⊢
    rw [ih]

private lemma tensorNormSq_arPredict_le {p M : ℕ} {R : Fin M → ℕ}
    (a : Fin p → ℂ) (S : ℕ → Tensor M R) (t : ℕ) :
    tensorNormSq (arPredict a S t) ≤
      (p : ℝ) * ∑ i : Fin p, Complex.normSq (a i) * tensorNormSq (S (t - (i.1 + 1))) := by
  rw [tensorNormSq_def, arPredict_def]
  calc ∑ idx, Complex.normSq ((∑ i : Fin p, a i • S (t - (i.1 + 1))) idx)
      ≤ ∑ idx, (p : ℝ) * ∑ i : Fin p, Complex.normSq (a i * S (t - (i.1 + 1)) idx) := by
        refine Finset.sum_le_sum fun idx _ ↦ ?_
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.normSq_eq_norm_sq]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : Fin p ↦ (1 : ℝ)) (fun i : Fin p ↦ ‖a i * S (t - (i.1 + 1)) idx‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at hcs
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs
    _ = (p : ℝ) * ∑ i : Fin p, Complex.normSq (a i) * tensorNormSq (S (t - (i.1 + 1))) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        refine congrArg ((p : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [tensorNormSq_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun idx _ ↦ Complex.normSq_mul _ _

/-- Continuous real-linear Fréchet derivative map
$V \mapsto \mathrm{Re}\langle \nabla_{U_m} F_{T_0}, V \rangle$
for `stageOneObj` in factor matrix $U_m$. -/
noncomputable def stageOneFactorFDeriv {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (_alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (m : Fin M) :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix (Fin (I m)) (Fin (R m)) ℂ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid ℝ _ _
      Matrix.frobeniusNormedSpace.toModule _ :=
  matrixComplexInnerFDeriv (gradFactorStageOne phi X G _alpha U m)

@[simp]
theorem stageOneFactorFDeriv_apply {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (_alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (m : Fin M) (V : Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    stageOneFactorFDeriv phi X G _alpha U m V =
      RCLike.re ⟪gradFactorStageOne phi X G _alpha U m, V⟫_ℂ := by
  simp [stageOneFactorFDeriv]

/-- Fréchet differentiability of
$U_m \mapsto F_{T_0}(\mathscr{G}, \bm{\alpha}, \mathrm{update}\,\mathscr{U}\,m\,U_m)$
with gradient `gradFactorStageOne` (eqs. `(20)` and `(32)`). -/
theorem hasFDerivAt_stageOneObj_factor {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (alpha : Fin p → ℂ) (U₀ : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (m : Fin M) (U_m : Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    HasFDerivAt (fun W ↦ stageOneObj phi X G alpha (Function.update U₀ m W))
      (stageOneFactorFDeriv phi X G alpha (Function.update U₀ m U_m) m) U_m := by
  let U := Function.update U₀ m U_m
  refine hasFDerivAt_of_norm_sub_le_sq
    (C := |phi| * ∑ t : Fin T₀, ‖leaveOneOutUnfold U m (X t)‖ ^ 2) (by positivity) fun V ↦ ?_
  have hupV : Function.update U₀ m (U_m + V) = Function.update U m (U_m + V) := by
    ext j; by_cases hjm : j = m <;> simp [U, hjm]
  have hupU : Function.update U m U_m = U := by
    ext j; by_cases hjm : j = m <;> simp [U, hjm]
  have hunf_sub : ∀ A B : Tensor M R,
      modeUnfold m (A - B) = modeUnfold m A - modeUnfold m B :=
    fun A B ↦ by ext i rest; simp [modeUnfold_apply]
  have hterm : ∀ t : Fin T₀,
      tensorNormSq (G t - tuckerContract (fun j ↦ (Function.update U m (U_m + V) j)ᴴ) (X t)) -
        tensorNormSq (G t - tuckerContract (fun j ↦ (U j)ᴴ) (X t)) =
      -2 * RCLike.re ⟪leaveOneOutUnfold U m (X t) *
        (modeUnfold m (G t) - U_mᴴ * leaveOneOutUnfold U m (X t))ᴴ, V⟫_ℂ +
        ‖Vᴴ * leaveOneOutUnfold U m (X t)‖ ^ 2 := by
    intro t
    have hU_unf : modeUnfold m (tuckerContract (fun j ↦ (U j)ᴴ) (X t)) =
        U_mᴴ * leaveOneOutUnfold U m (X t) := by
      conv_lhs => rw [← hupU]
      exact modeUnfold_tuckerContract_conjTranspose_update U m U_m (X t)
    rw [tensorNormSq_eq_frobenius_norm_sq_modeUnfold m,
      tensorNormSq_eq_frobenius_norm_sq_modeUnfold m, hunf_sub, hunf_sub,
      modeUnfold_tuckerContract_conjTranspose_update U m (U_m + V) (X t), hU_unf]
    set G_t := modeUnfold m (G t); set H_t := leaveOneOutUnfold U m (X t)
    set E_t := G_t - U_mᴴ * H_t
    rw [show G_t - (U_m + V)ᴴ * H_t = E_t - Vᴴ * H_t by
      simp only [E_t, Matrix.conjTranspose_add, Matrix.add_mul]; abel, norm_sub_sq_real]
    have hre : ⟪E_t, Vᴴ * H_t⟫_ℝ = RCLike.re ⟪H_t * E_tᴴ, V⟫_ℂ := by
      rw [← re_frobenius_inner_conjTranspose_mul_left E_t V H_t,
        frobenius_inner_def, frobenius_inner_def, map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [map_sum]; rfl
    rw [hre]; ring
  have hdiff : stageOneObj phi X G alpha (Function.update U₀ m (U_m + V)) -
      stageOneObj phi X G alpha U - stageOneFactorFDeriv phi X G alpha U m V =
      phi * ∑ t : Fin T₀, ‖Vᴴ * leaveOneOutUnfold U m (X t)‖ ^ 2 := by
    rw [hupV, stageOneObj_def, stageOneObj_def, stageOneFactorFDeriv_apply, gradFactorStageOne_def,
      show U m = U_m from Function.update_self m U_m U₀]
    have hconj2 : starRingEnd ℂ (-2 * (phi : ℂ)) = ((-2 * phi : ℝ) : ℂ) := by
      rw [map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    have hlin : RCLike.re ⟪(-2 * phi : ℂ) • ∑ t : Fin T₀,
        leaveOneOutUnfold U m (X t) *
          (modeUnfold m (G t) - U_mᴴ * leaveOneOutUnfold U m (X t))ᴴ, V⟫_ℂ =
        phi * ∑ t : Fin T₀, (-2 * RCLike.re ⟪leaveOneOutUnfold U m (X t) *
          (modeUnfold m (G t) - U_mᴴ * leaveOneOutUnfold U m (X t))ᴴ, V⟫_ℂ) := by
      rw [frobenius_inner_smul_left, frobenius_inner_sum_left, hconj2,
        re_ofReal_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hlin, show ∀ a b c : ℝ, (a + b) - (a + c) = b - c from fun _ _ _ ↦ by ring,
      ← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (phi * ·) (Finset.sum_congr rfl fun t _ ↦ by rw [hterm t]; ring)
  have hsum_nonneg : 0 ≤ ∑ t : Fin T₀, ‖Vᴴ * leaveOneOutUnfold U m (X t)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hdiff, abs_mul, abs_of_nonneg hsum_nonneg]
  calc |phi| * ∑ t : Fin T₀, ‖Vᴴ * leaveOneOutUnfold U m (X t)‖ ^ 2
      ≤ |phi| * ∑ t : Fin T₀, ‖V‖ ^ 2 * ‖leaveOneOutUnfold U m (X t)‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (abs_nonneg _)
        rw [← Matrix.frobenius_norm_conjTranspose V]; exact frobenius_norm_mul_sq_le _ _
    _ = (|phi| * ∑ t : Fin T₀, ‖leaveOneOutUnfold U m (X t)‖ ^ 2) * ‖V‖ ^ 2 := by
        rw [← Finset.mul_sum]; ring

private lemma tensorNormSq_add_sub_of_linear {M : ℕ} {R : Fin M → ℕ}
    (a b : Tensor M R) :
    tensorNormSq (a + b) - tensorNormSq a - 2 * RCLike.re (tensorInner a b) = tensorNormSq b := by
  rw [show a + b = a - (-b) by abel, tensorNormSq_sub, re_tensorInner_neg_right,
    show tensorNormSq (-b) = tensorNormSq b by simp [tensorNormSq_def]]; ring

private lemma re_tensorInner_neg_left {M : ℕ} {R : Fin M → ℕ} (A B : Tensor M R) :
    RCLike.re (tensorInner (-A) B) = -RCLike.re (tensorInner A B) := by
  rw [show -A = (-1 : ℂ) • A by simp, tensorInner_smul_left, starRingEnd_apply, star_neg,
    star_one, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, re_ofReal_mul]; ring

private lemma tensorInner_sum_left {M : ℕ} {R : Fin M → ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Tensor M R) (B : Tensor M R) :
    tensorInner (∑ i ∈ s, f i) B = ∑ i ∈ s, tensorInner (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorInner_def]
  | @insert a s ha ih => simp [Finset.sum_insert ha, tensorInner_add_left, ih]

private lemma tensorInner_sum_right {M : ℕ} {R : Fin M → ℕ} {ι : Type*} (s : Finset ι)
    (A : Tensor M R) (f : ι → Tensor M R) :
    tensorInner A (∑ i ∈ s, f i) = ∑ i ∈ s, tensorInner A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorInner_def]
  | @insert a s ha ih => simp [Finset.sum_insert ha, tensorInner_add_right, ih]

/-- Continuous real-linear Fréchet derivative map for `stageOneObj` in AR parameters `alpha`. -/
noncomputable def stageOneAlphaFDeriv {T₀ p M : ℕ} {I R : Fin M → ℕ} (_phi : ℝ)
    (_X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (alpha : Fin p → ℂ) (_U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    (Fin p → ℂ) →L[ℝ] ℝ :=
  piComplexInnerFDeriv (gradAlphaStageOne _phi _X G alpha _U)

@[simp]
theorem stageOneAlphaFDeriv_apply {T₀ p M : ℕ} {I R : Fin M → ℕ} (_phi : ℝ)
    (_X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (alpha : Fin p → ℂ) (_U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (v : Fin p → ℂ) :
    stageOneAlphaFDeriv _phi _X G alpha _U v =
      piComplexInnerFDeriv (gradAlphaStageOne _phi _X G alpha _U) v := by
  simp [stageOneAlphaFDeriv]

/-- Fréchet differentiability of
$\bm{\alpha} \mapsto F_{T_0}(\mathscr{G}, \bm{\alpha}, \mathscr{U})$
with gradient `gradAlphaStageOne` (eqs. `(19)` and `(33)`). -/
theorem hasFDerivAt_stageOneObj_alpha {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    HasFDerivAt (fun a ↦ stageOneObj phi X G a U)
      (stageOneAlphaFDeriv phi X G alpha U) alpha := by
  refine hasFDerivAt_of_norm_sub_le_sq
    (C := ∑ t ∈ Finset.Ico p T₀,
      (p : ℝ) * ∑ i : Fin p, tensorNormSq (extendSeries G (t - (i.1 + 1))))
    (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ tensorNormSq_nonneg _))
    fun v ↦ ?_
  have hsum : ∀ a : Fin p → ℂ, Finset.sum (Finset.Ico p T₀).attach (fun t ↦
      tensorNormSq (G ⟨t.1, (Finset.mem_Ico.mp t.2).2⟩ - arPredict a (extendSeries G) t.1)) =
      ∑ t ∈ Finset.Ico p T₀,
        tensorNormSq (extendSeries G t - arPredict a (extendSeries G) t) := fun a ↦ by
    rw [← Finset.sum_attach (Finset.Ico p T₀)]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [extendSeries_of_lt G (Finset.mem_Ico.mp t.2).2]
  have hf : stageOneAlphaFDeriv phi X G alpha U v =
      ∑ t ∈ Finset.Ico p T₀, 2 * RCLike.re (tensorInner
        (extendSeries G t - arPredict alpha (extendSeries G) t)
        (-arPredict v (extendSeries G) t)) := by
    dsimp only [stageOneAlphaFDeriv, piComplexInnerFDeriv, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk]
    simp only [gradAlphaStageOne_apply, map_mul, map_sum, Finset.sum_mul, Finset.mul_sum,
      re_tensorInner_neg_right, arPredict_def, tensorInner_sum_right, tensorInner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    conv_rhs => rw [neg_eq_neg_one_mul, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hneg2 : starRingEnd ℂ (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by
      rw [map_neg, map_ofNat, Complex.ofReal_neg, Complex.ofReal_ofNat]
    rw [hneg2, mul_assoc, re_ofReal_mul, tensorInner_conj_symm, mul_comm (v i)]; ring
  have hdiff : stageOneObj phi X G (alpha + v) U - stageOneObj phi X G alpha U -
      stageOneAlphaFDeriv phi X G alpha U v =
      ∑ t ∈ Finset.Ico p T₀, tensorNormSq (-arPredict v (extendSeries G) t) := by
    rw [stageOneObj_def, stageOneObj_def, hsum, hsum, hf,
      show ∀ a b c : ℝ, (a + c) - (b + c) = a - b from fun _ _ _ ↦ by ring,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show extendSeries G t - arPredict (alpha + v) (extendSeries G) t =
      (extendSeries G t - arPredict alpha (extendSeries G) t) + (-arPredict v (extendSeries G) t) by
      simp only [arPredict_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel,
      tensorNormSq_add_sub_of_linear]
  rw [hdiff, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ tensorNormSq_nonneg _), Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [show tensorNormSq (-arPredict v (extendSeries G) t) =
    tensorNormSq (arPredict v (extendSeries G) t) by simp [tensorNormSq_def]]
  refine (tensorNormSq_arPredict_le v (extendSeries G) t).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg p)
  rw [Complex.normSq_eq_norm_sq, mul_comm (tensorNormSq _)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2) (tensorNormSq_nonneg _)

/-- Continuous real-linear Fréchet derivative map for `stageOneObj` in core tensor `G t`. -/
noncomputable def stageOneCoreFDeriv {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (t : Fin T₀) : Tensor M R →L[ℝ] ℝ :=
  piComplexInnerFDeriv (gradCoreStageOne phi X G alpha U t)

@[simp]
theorem stageOneCoreFDeriv_apply {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (t : Fin T₀) (H_t : Tensor M R) :
    stageOneCoreFDeriv phi X G alpha U t H_t =
      piComplexInnerFDeriv (gradCoreStageOne phi X G alpha U t) H_t := by
  simp [stageOneCoreFDeriv]

/-- Fréchet differentiability of
$G_t \mapsto F_{T_0}(\mathrm{update}\,\mathscr{G}\,t\,G_t, \bm{\alpha}, \mathscr{U})$
with gradient `gradCoreStageOne` (eqs. `(19)` and `(30)`). -/
theorem hasFDerivAt_stageOneObj_core {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) (G₀ : TensorSeries T₀ M R)
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (t : Fin T₀) (G_t : Tensor M R) :
    HasFDerivAt (fun W ↦ stageOneObj phi X (Function.update G₀ t W) alpha U)
      (stageOneCoreFDeriv phi X (Function.update G₀ t G_t) alpha U t) G_t := by
  classical
  let G := Function.update G₀ t G_t
  let C_ar : ℝ := ∑ _s ∈ Finset.Ico p T₀,
    (2 : ℝ) * (1 + (p : ℝ) * ∑ i : Fin p, Complex.normSq (alpha i))
  have hCar : 0 ≤ C_ar := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg zero_le_two (add_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)))
  refine hasFDerivAt_of_norm_sub_le_sq
    (C := (C_ar + |phi|) * Fintype.card ((m : Fin M) → Fin (R m))) (by positivity) fun H_t ↦ ?_
  let H : TensorSeries T₀ M R := Pi.single t H_t
  have hupH : Function.update G₀ t (G_t + H_t) = G + H := by
    ext s idx; by_cases hst : s = t <;> simp [G, H, hst]
  have hext_add : ∀ k : ℕ, extendSeries (G + H) k = extendSeries G k + extendSeries H k :=
    fun k ↦ by
      by_cases hk : k < T₀
      · rw [extendSeries_of_lt _ hk, extendSeries_of_lt _ hk, extendSeries_of_lt _ hk]; rfl
      · rw [extendSeries_of_not_lt _ hk, extendSeries_of_not_lt _ hk, extendSeries_of_not_lt _ hk]
        simp
  have har_add : ∀ k : ℕ, arPredict alpha (extendSeries (G + H)) k =
      arPredict alpha (extendSeries G) k + arPredict alpha (extendSeries H) k := fun k ↦ by
    simp [arPredict_def, hext_add, smul_add, Finset.sum_add_distrib]
  have hgrad_eq : stageOneCoreFDeriv phi X G alpha U t H_t =
      (∑ s ∈ Finset.Ico p T₀,
        2 * RCLike.re (tensorInner (extendSeries G s - arPredict alpha (extendSeries G) s)
          (extendSeries H s - arPredict alpha (extendSeries H) s))) +
      2 * phi * RCLike.re (tensorInner (G t - tuckerContract (fun m ↦ (U m)ᴴ) (X t)) H_t) := by
    have hpi : ∀ g : Tensor M R, piComplexInnerFDeriv g H_t = RCLike.re (tensorInner g H_t) :=
      fun g ↦ by
        dsimp only [piComplexInnerFDeriv, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk]; rw [tensorInner_def, map_sum]
    rw [stageOneCoreFDeriv, hpi, gradCoreStageOne_apply, tensorInner_smul_left, starRingEnd_apply,
      star_ofNat, show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp, re_ofReal_mul, sub_eq_add_neg,
      tensorInner_add_left, tensorInner_add_left, map_add, map_add, re_tensorInner_neg_left]
    have hterm1 : 2 * RCLike.re (tensorInner
        (if p ≤ t.1 then G t - arPredict alpha (extendSeries G) t.1 else 0) H_t) =
        ∑ s ∈ Finset.Ico p T₀,
          2 * RCLike.re (tensorInner (extendSeries G s - arPredict alpha (extendSeries G) s)
            (extendSeries H s)) := by
      have hH_s : ∀ s ∈ Finset.Ico p T₀,
          2 * RCLike.re (tensorInner (extendSeries G s - arPredict alpha (extendSeries G) s)
            (extendSeries H s)) =
            if s = t.1 then 2 * RCLike.re (tensorInner
              (G t - arPredict alpha (extendSeries G) t.1) H_t) else 0 := by
        intro s hs
        rw [extendSeries_of_lt H (Finset.mem_Ico.mp hs).2,
          extendSeries_of_lt G (Finset.mem_Ico.mp hs).2]
        by_cases hst : s = t.1
        · have hst' : (⟨s, (Finset.mem_Ico.mp hs).2⟩ : Fin T₀) = t := Fin.ext hst
          simp [hst, H]
        · have hst' : (⟨s, (Finset.mem_Ico.mp hs).2⟩ : Fin T₀) ≠ t :=
            fun h ↦ hst (congrArg Fin.val h)
          simp [hst, hst', H, tensorInner_def]
      rw [Finset.sum_congr rfl hH_s]
      by_cases hpt : p ≤ t.1
      · simp only [hpt, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_Ico, t.2, and_true]
      · simp only [hpt, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_Ico, false_and,
          tensorInner_def, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, mul_zero]
    have hterm2 : 2 * RCLike.re (tensorInner
        (∑ i : Fin p, if hti : t.1 + (i.1 + 1) < T₀ ∧ p ≤ t.1 + (i.1 + 1) then
          starRingEnd ℂ (alpha i) •
            (G ⟨t.1 + (i.1 + 1), hti.1⟩ - arPredict alpha (extendSeries G) (t.1 + (i.1 + 1)))
        else 0) H_t) =
        ∑ s ∈ Finset.Ico p T₀,
          2 * RCLike.re (tensorInner (extendSeries G s - arPredict alpha (extendSeries G) s)
            (arPredict alpha (extendSeries H) s)) := by
      simp only [arPredict_def, tensorInner_sum_left, tensorInner_sum_right,
        tensorInner_smul_right, map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner_i : ∀ s ∈ Finset.Ico p T₀,
          2 * RCLike.re (alpha i * tensorInner
            (extendSeries G s - ∑ j : Fin p, alpha j • extendSeries G (s - (j.1 + 1)))
            (extendSeries H (s - (i.1 + 1)))) =
          if s = t.1 + (i.1 + 1) then
            2 * RCLike.re (tensorInner (starRingEnd ℂ (alpha i) •
              (extendSeries G (t.1 + (i.1 + 1)) -
                ∑ j : Fin p, alpha j • extendSeries G (t.1 + (i.1 + 1) - (j.1 + 1)))) H_t)
          else 0 := by
        intro s hs
        have hsp := (Finset.mem_Ico.mp hs).1; have hsT := (Finset.mem_Ico.mp hs).2
        have hsub_lt : s - (i.1 + 1) < T₀ := by omega
        rw [extendSeries_of_lt H hsub_lt]
        by_cases hst : s = t.1 + (i.1 + 1)
        · subst hst
          have hidx_eq : (⟨t.1 + (i.1 + 1) - (i.1 + 1), hsub_lt⟩ : Fin T₀) = t :=
            Fin.ext (by simp)
          simp only [↓reduceIte, hidx_eq, tensorInner_smul_left, starRingEnd_self_apply,
            H, Pi.single_eq_same]
        · have hidx_ne : (⟨s - (i.1 + 1), hsub_lt⟩ : Fin T₀) ≠ t := fun h ↦ hst (by
            have hv := congrArg Fin.val h; dsimp at hv; omega)
          simp only [hst, ↓reduceIte, H, Pi.single_eq_of_ne hidx_ne, tensorInner_def,
            Pi.zero_apply, mul_zero, Finset.sum_const_zero, map_zero]
      rw [Finset.sum_congr rfl hinner_i]
      by_cases hti : t.1 + (i.1 + 1) < T₀ ∧ p ≤ t.1 + (i.1 + 1)
      · simp only [hti, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_Ico,
          and_self, ↓reduceIte, extendSeries_of_lt G hti.1]
      · have hnot : ¬(p ≤ t.1 + (i.1 + 1) ∧ t.1 + (i.1 + 1) < T₀) := fun h ↦ hti ⟨h.2, h.1⟩
        simp only [hti, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_Ico, hnot, ↓reduceIte,
          tensorInner_def, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, mul_zero]
    have hterm3 : 2 * RCLike.re (tensorInner
        ((phi : ℂ) • (G t - tuckerContract (fun m ↦ (U m)ᴴ) (X t))) H_t) =
        2 * phi * RCLike.re (tensorInner (G t - tuckerContract (fun m ↦ (U m)ᴴ) (X t)) H_t) := by
      rw [tensorInner_smul_left, Complex.conj_ofReal, re_ofReal_mul]; ring
    have hsub_sum : ∑ s ∈ Finset.Ico p T₀,
        (2 * RCLike.re (tensorInner (extendSeries G s - arPredict alpha (extendSeries G) s)
          (extendSeries H s)) -
        2 * RCLike.re (tensorInner (extendSeries G s - arPredict alpha (extendSeries G) s)
          (arPredict alpha (extendSeries H) s))) =
        ∑ s ∈ Finset.Ico p T₀,
          2 * RCLike.re (tensorInner (extendSeries G s - arPredict alpha (extendSeries G) s)
            (extendSeries H s - arPredict alpha (extendSeries H) s)) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hlin_sub : tensorInner (extendSeries G s - arPredict alpha (extendSeries G) s)
          (extendSeries H s - arPredict alpha (extendSeries H) s) =
          tensorInner (extendSeries G s - arPredict alpha (extendSeries G) s) (extendSeries H s) -
            tensorInner (extendSeries G s - arPredict alpha (extendSeries G) s)
              (arPredict alpha (extendSeries H) s) := by
        simp only [tensorInner_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hlin_sub, map_sub, sub_eq_add_neg]; ring
    rw [Finset.sum_sub_distrib] at hsub_sum
    linarith [hterm1, hterm2, hterm3, hsub_sum]
  have hsum : ∀ F : TensorSeries T₀ M R, Finset.sum (Finset.Ico p T₀).attach (fun s ↦
      tensorNormSq (F ⟨s.1, (Finset.mem_Ico.mp s.2).2⟩ - arPredict alpha (extendSeries F) s.1)) =
      ∑ s ∈ Finset.Ico p T₀,
        tensorNormSq (extendSeries F s - arPredict alpha (extendSeries F) s) := fun F ↦ by
    rw [← Finset.sum_attach (Finset.Ico p T₀)]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [extendSeries_of_lt F (Finset.mem_Ico.mp s.2).2]
  have hdiff : stageOneObj phi X (Function.update G₀ t (G_t + H_t)) alpha U -
      stageOneObj phi X G alpha U - stageOneCoreFDeriv phi X G alpha U t H_t =
      (∑ s ∈ Finset.Ico p T₀,
        tensorNormSq (extendSeries H s - arPredict alpha (extendSeries H) s)) +
      phi * tensorNormSq H_t := by
    rw [hupH, stageOneObj_def, stageOneObj_def, hsum, hsum, hgrad_eq,
      show ∀ a1 b1 a2 b2 c1 c2 : ℝ, (a1 + b1) - (a2 + b2) - (c1 + c2) =
        (a1 - a2 - c1) + (b1 - b2 - c2) from fun _ _ _ _ _ _ ↦ by ring]
    congr 1
    · rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show extendSeries (G + H) s - arPredict alpha (extendSeries (G + H)) s =
          (extendSeries G s - arPredict alpha (extendSeries G) s) +
            (extendSeries H s - arPredict alpha (extendSeries H) s) by
          rw [hext_add, har_add]; abel, tensorNormSq_add_sub_of_linear]
    · rw [← mul_sub, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single t (fun s _ hst ↦ by simp [H, hst])
          (fun ht ↦ False.elim (ht (Finset.mem_univ _))),
        show (G + H) t - tuckerContract (fun m ↦ (U m)ᴴ) (X t) =
          (G t - tuckerContract (fun m ↦ (U m)ᴴ) (X t)) + H_t by simp [H]; abel]
      have hquad := tensorNormSq_add_sub_of_linear
        (G t - tuckerContract (fun m ↦ (U m)ᴴ) (X t)) H_t
      linear_combination phi * hquad
  have hH_ext : ∀ k : ℕ, tensorNormSq (extendSeries H k) ≤ tensorNormSq H_t := fun k ↦ by
    by_cases hk : k < T₀
    · rw [extendSeries_of_lt H hk]; by_cases hkt : (⟨k, hk⟩ : Fin T₀) = t <;> simp [H, hkt]
    · rw [extendSeries_of_not_lt H hk, tensorNormSq_zero]; exact tensorNormSq_nonneg _
  have hH_norm : tensorNormSq H_t ≤ Fintype.card ((m : Fin M) → Fin (R m)) * ‖H_t‖ ^ 2 := by
    rw [tensorNormSq_def]
    calc ∑ idx : (m : Fin M) → Fin (R m), Complex.normSq (H_t idx)
        ≤ ∑ _idx : (m : Fin M) → Fin (R m), ‖H_t‖ ^ 2 := Finset.sum_le_sum fun idx _ ↦ by
          rw [Complex.normSq_eq_norm_sq]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm H_t idx) 2
      _ = Fintype.card ((m : Fin M) → Fin (R m)) * ‖H_t‖ ^ 2 := by simp
  rw [hdiff]
  calc |(∑ s ∈ Finset.Ico p T₀,
        tensorNormSq (extendSeries H s - arPredict alpha (extendSeries H) s)) +
        phi * tensorNormSq H_t|
      ≤ (∑ s ∈ Finset.Ico p T₀,
          tensorNormSq (extendSeries H s - arPredict alpha (extendSeries H) s)) +
          |phi| * tensorNormSq H_t :=
        (abs_add_le _ _).trans (add_le_add
          (by rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ tensorNormSq_nonneg _)])
          (by rw [abs_mul, abs_of_nonneg (tensorNormSq_nonneg _)]))
    _ ≤ (C_ar + |phi|) * tensorNormSq H_t := by
        dsimp only [C_ar]; rw [add_mul, Finset.sum_mul]
        refine add_le_add (Finset.sum_le_sum fun s _ ↦ ?_) le_rfl
        have hsub_le : tensorNormSq (extendSeries H s - arPredict alpha (extendSeries H) s) ≤
            2 * tensorNormSq (extendSeries H s) +
              2 * tensorNormSq (arPredict alpha (extendSeries H) s) := by
          rw [sub_eq_add_neg]; refine (tensorNormSq_add_le_two_mul _ _).trans ?_
          rw [show tensorNormSq (-arPredict alpha (extendSeries H) s) =
            tensorNormSq (arPredict alpha (extendSeries H) s) by simp [tensorNormSq_def]]
        have har_le : tensorNormSq (arPredict alpha (extendSeries H) s) ≤
            ((p : ℝ) * ∑ i : Fin p, Complex.normSq (alpha i)) * tensorNormSq H_t := by
          refine (tensorNormSq_arPredict_le alpha (extendSeries H) s).trans ?_
          rw [mul_assoc, Finset.sum_mul]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg p)
          exact mul_le_mul_of_nonneg_left (hH_ext _) (Complex.normSq_nonneg _)
        have h1 := hH_ext s; nlinarith [tensorNormSq_nonneg H_t]
    _ ≤ ((C_ar + |phi|) * Fintype.card ((m : Fin M) → Fin (R m))) * ‖H_t‖ ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hH_norm (add_nonneg hCar (abs_nonneg _))

/-! ### 3. Continuity of the Partial Gradients -/

private lemma continuous_extendSeries {T₀ M : ℕ} {R : Fin M → ℕ} (k : ℕ) :
    Continuous (fun G : TensorSeries T₀ M R ↦ extendSeries G k) := by
  by_cases hk : k < T₀
  · simp_rw [extendSeries_of_lt _ hk]; exact continuous_apply (⟨k, hk⟩ : Fin T₀)
  · simp_rw [extendSeries_of_not_lt _ hk]; exact continuous_const

private lemma continuous_arPredict_extendSeries {T₀ p M : ℕ} {R : Fin M → ℕ} (k : ℕ) :
    Continuous (fun ga : TensorSeries T₀ M R × (Fin p → ℂ) ↦
      arPredict ga.2 (extendSeries ga.1) k) := by
  simp only [arPredict_def]
  exact continuous_finset_sum' Finset.univ fun i _ ↦
    ((continuous_apply i).comp continuous_snd).smul
      ((continuous_extendSeries _).comp continuous_fst)

private lemma continuous_tuckerContract_conjTranspose {M : ℕ} {I R : Fin M → ℕ}
    (X : Tensor M I) :
    Continuous (fun U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ ↦
      tuckerContract (fun m ↦ (U m)ᴴ) X) := by
  refine continuous_pi fun r ↦ ?_; simp only [tuckerContract_apply, Matrix.conjTranspose_apply]
  exact continuous_finset_sum' Finset.univ fun idx _ ↦ Continuous.mul
    (continuous_finset_prod' Finset.univ fun m _ ↦ Complex.continuous_conj.comp
      ((continuous_apply (r m)).comp ((continuous_apply (idx m)).comp (continuous_apply m))))
    continuous_const

private lemma continuous_matrix_conjTranspose {α m n : Type*} [TopologicalSpace α]
    {f : α → Matrix m n ℂ} (hf : Continuous f) : Continuous (fun x ↦ (f x)ᴴ) :=
  continuous_pi fun j ↦ continuous_pi fun i ↦
    Complex.continuous_conj.comp ((continuous_apply j).comp ((continuous_apply i).comp hf))

private lemma continuous_matrix_mul {α m n k : Type*} [TopologicalSpace α] [Fintype n]
    {f : α → Matrix m n ℂ} {g : α → Matrix n k ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x * g x) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_finset_sum' Finset.univ fun l _ ↦
      ((continuous_apply l).comp ((continuous_apply i).comp hf)).mul
        ((continuous_apply j).comp ((continuous_apply l).comp hg))

/-- Joint continuity of `gradAlphaStageOne` in `(G, alpha, U)`. -/
theorem continuous_gradAlphaStageOne {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) :
    Continuous (fun w : TensorSeries T₀ M R × (Fin p → ℂ) ×
      ((m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) ↦
      gradAlphaStageOne phi X w.1 w.2.1 w.2.2) := by
  refine continuous_pi fun i ↦ ?_; simp only [gradAlphaStageOne_apply, tensorInner_def]
  exact continuous_const.mul (continuous_finset_sum' (Finset.Ico p T₀) fun t _ ↦
    continuous_finset_sum' Finset.univ fun idx _ ↦ Continuous.mul
      (Complex.continuous_conj.comp
        ((continuous_apply idx).comp ((continuous_extendSeries _).comp continuous_fst)))
      ((continuous_apply idx).comp (((continuous_extendSeries t).comp continuous_fst).sub
        ((continuous_arPredict_extendSeries t).comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))))

/-- Joint continuity of `gradCoreStageOne` in `(G, alpha, U)`. -/
theorem continuous_gradCoreStageOne {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) :
    Continuous (fun w : TensorSeries T₀ M R × (Fin p → ℂ) ×
      ((m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) ↦
      gradCoreStageOne phi X w.1 w.2.1 w.2.2) := by
  refine continuous_pi fun t ↦ ?_; simp only [gradCoreStageOne_apply]
  have h1 : Continuous (fun w : TensorSeries T₀ M R × (Fin p → ℂ) ×
      ((m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) ↦
      if p ≤ t.1 then w.1 t - arPredict w.2.1 (extendSeries w.1) t.1 else 0) := by
    by_cases ht : p ≤ t.1 <;> simp only [ht, ↓reduceIte]
    · exact ((continuous_apply t).comp continuous_fst).sub
        ((continuous_arPredict_extendSeries t.1).comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    · exact continuous_const
  have h2 : Continuous (fun w : TensorSeries T₀ M R × (Fin p → ℂ) ×
      ((m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) ↦
      ∑ i : Fin p, if hti : t.1 + (i.1 + 1) < T₀ ∧ p ≤ t.1 + (i.1 + 1) then
        starRingEnd ℂ (w.2.1 i) •
          (w.1 ⟨t.1 + (i.1 + 1), hti.1⟩ -
            arPredict w.2.1 (extendSeries w.1) (t.1 + (i.1 + 1)))
      else 0) := by
    refine continuous_finset_sum' Finset.univ fun i _ ↦ ?_
    by_cases hti : t.1 + (i.1 + 1) < T₀ ∧ p ≤ t.1 + (i.1 + 1) <;> simp only [hti, ↓reduceDIte]
    · exact (Complex.continuous_conj.comp
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).smul
        (((continuous_apply (Fin.mk (t.1 + (i.1 + 1)) hti.1)).comp continuous_fst).sub
          ((continuous_arPredict_extendSeries (t.1 + (i.1 + 1))).comp
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
    · exact continuous_const
  exact ((h1.sub h2).add
    ((((continuous_apply t).comp continuous_fst).sub
      ((continuous_tuckerContract_conjTranspose (X t)).comp
        (continuous_snd.comp continuous_snd))).const_smul (phi : ℂ))).const_smul (2 : ℂ)

/-- Joint continuity of `gradFactorStageOne` in `(G, alpha, U)` for every mode `m : Fin M`. -/
theorem continuous_gradFactorStageOne {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) (m : Fin M) :
    Continuous (fun w : TensorSeries T₀ M R × (Fin p → ℂ) ×
      ((j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) ↦
      gradFactorStageOne phi X w.1 w.2.1 w.2.2 m) := by
  have hloo_cont : ∀ t : Fin T₀, Continuous
      (fun U : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ ↦ leaveOneOutUnfold U m (X t)) := by
    intro t; refine continuous_pi fun i ↦ continuous_pi fun rest ↦ ?_
    simp only [leaveOneOutUnfold, modeUnfold_apply, leaveOneOutTensor,
      tuckerContract_apply, Matrix.submatrix_apply]
    refine continuous_finset_sum' (Finset.univ : Finset ((j : Fin M) → Fin (I j)))
      fun idx _ ↦ Continuous.mul
      (continuous_finset_prod' (Finset.univ : Finset (Fin M)) fun j _ ↦ ?_) continuous_const
    by_cases hjm : j = m
    · subst hjm; simp_rw [leaveOneOutConjFactors_self]; exact continuous_const
    · simp_rw [leaveOneOutConjFactors_ne _ hjm, Matrix.submatrix_apply,
        Matrix.conjTranspose_apply, id_eq]
      exact Complex.continuous_conj.comp ((continuous_apply _).comp ((continuous_apply _).comp
        (continuous_apply j)))
  simp only [gradFactorStageOne_def]
  refine (continuous_finset_sum' (Finset.univ : Finset (Fin T₀)) fun t _ ↦ ?_).const_smul
    (-2 * phi : ℂ)
  have h1 : Continuous (fun w : TensorSeries T₀ M R × (Fin p → ℂ) ×
      ((j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) ↦ leaveOneOutUnfold w.2.2 m (X t)) :=
    (hloo_cont t).comp (continuous_snd.comp continuous_snd)
  have hG_cont : Continuous (fun G : TensorSeries T₀ M R ↦ modeUnfold m (G t)) :=
    continuous_pi fun _ ↦ continuous_pi fun _ ↦ by
      simp only [modeUnfold_apply]; exact (continuous_apply _).comp (continuous_apply t)
  have hG_w : Continuous (fun w : TensorSeries T₀ M R × (Fin p → ℂ) ×
      ((j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) ↦ modeUnfold m (w.1 t)) :=
    hG_cont.comp continuous_fst
  exact continuous_matrix_mul h1
    (continuous_matrix_conjTranspose (hG_w.sub
      (continuous_matrix_mul
        (continuous_matrix_conjTranspose
          ((continuous_apply m).comp (continuous_snd.comp continuous_snd)))
        h1)))

/-! ### 4. Proximal Subproblem Objectives and Partial-Sweep Updates (`(10)`, `(12)`, `(15)`) -/

/-- Proximal subproblem objective for the $\bm{\alpha}$-block update at iteration `k`
(eq. `(10)`). -/
noncomputable def alphaSubproblemObj {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (alpha_prev : Fin p → ℂ) (lam : ℝ) (alpha : Fin p → ℂ) : ℝ :=
  stageOneObj phi X G alpha U + (lam / 2) * ∑ i : Fin p, Complex.normSq (alpha i - alpha_prev i)

/-- Definitional expansion of `alphaSubproblemObj`. -/
theorem alphaSubproblemObj_def {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (alpha_prev : Fin p → ℂ) (lam : ℝ) (alpha : Fin p → ℂ) :
    alphaSubproblemObj phi X G U alpha_prev lam alpha =
      stageOneObj phi X G alpha U +
        (lam / 2) * ∑ i : Fin p, Complex.normSq (alpha i - alpha_prev i) := by
  simp [alphaSubproblemObj]

/-- Partial factor tuple after updating modes $0, \dots, m$ to `U_next` while keeping modes
$> m$ at `U_prev` (eqs. `(12)` and `(32)`). -/
def partialFactors {M : ℕ} {I R : Fin M → ℕ}
    (U_prev U_next : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) (m : Fin M) :
    (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ :=
  fun j ↦ if j.1 ≤ m.1 then U_next j else U_prev j

/-- Definitional expansion of `partialFactors`. -/
theorem partialFactors_def {M : ℕ} {I R : Fin M → ℕ}
    (U_prev U_next : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) (m : Fin M) :
    partialFactors U_prev U_next m =
      fun j ↦ if j.1 ≤ m.1 then U_next j else U_prev j := by
  ext j; rfl

/-- Partial factor tuple immediately before updating mode $m$ (modes $< m$ at `U_next`, modes
$\ge m$ at `U_prev`). -/
def partialFactorsPred {M : ℕ} {I R : Fin M → ℕ}
    (U_prev U_next : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) (m : Fin M) :
    (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ :=
  fun j ↦ if j.1 < m.1 then U_next j else U_prev j

/-- Definitional expansion of `partialFactorsPred`. -/
theorem partialFactorsPred_def {M : ℕ} {I R : Fin M → ℕ}
    (U_prev U_next : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) (m : Fin M) :
    partialFactorsPred U_prev U_next m =
      fun j ↦ if j.1 < m.1 then U_next j else U_prev j := by
  ext j; rfl

/-- Updating mode `m` of `partialFactors U_prev U_next m` to `U_next m` is idempotent. -/
theorem update_partialFactors_self {M : ℕ} {I R : Fin M → ℕ}
    (U_prev U_next : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) (m : Fin M) :
    Function.update (partialFactors U_prev U_next m) m (U_next m) =
      partialFactors U_prev U_next m := by
  ext j; by_cases hjm : j = m
  · subst hjm; simp [partialFactors]
  · rw [Function.update_of_ne hjm]

/-- Updating mode `m` of `partialFactors U_prev U_next m` back to `U_prev m` yields
`partialFactorsPred U_prev U_next m`. -/
theorem update_partialFactors_prev {M : ℕ} {I R : Fin M → ℕ}
    (U_prev U_next : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) (m : Fin M) :
    Function.update (partialFactors U_prev U_next m) m (U_prev m) =
      partialFactorsPred U_prev U_next m := by
  ext j; by_cases hjm : j = m
  · subst hjm; simp [partialFactorsPred]
  · rw [Function.update_of_ne hjm]
    dsimp only [partialFactors, partialFactorsPred]
    by_cases hlt : j.1 < m.1
    · have hle : j.1 ≤ m.1 := le_of_lt hlt
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
    · have hnle : ¬(j.1 ≤ m.1) := fun h ↦ hlt (lt_of_le_of_ne h (fun heq ↦ hjm (Fin.ext heq)))
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnle h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h))]

/-- Proximal subproblem objective for the $m$-th factor matrix $U_m$ at iteration `k`
(eq. `(12)`). -/
noncomputable def factorSubproblemObj {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R) (alpha : Fin p → ℂ)
    (U_prev U_next : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (lam : ℝ) (m : Fin M) (U_m : Matrix (Fin (I m)) (Fin (R m)) ℂ) : ℝ :=
  stageOneObj phi X G alpha (Function.update (partialFactors U_prev U_next m) m U_m) +
    (lam / 2) * ‖U_m - U_prev m‖ ^ 2

/-- Definitional expansion of `factorSubproblemObj`. -/
theorem factorSubproblemObj_def {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R) (alpha : Fin p → ℂ)
    (U_prev U_next : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (lam : ℝ) (m : Fin M) (U_m : Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    factorSubproblemObj phi X G alpha U_prev U_next lam m U_m =
      stageOneObj phi X G alpha (Function.update (partialFactors U_prev U_next m) m U_m) +
        (lam / 2) * ‖U_m - U_prev m‖ ^ 2 := by
  simp [factorSubproblemObj]

/-- Partial core tensor series after updating indices $0, \dots, t$ to `G_next` while keeping
indices $> t$ at `G_prev` (eqs. `(15)` and `(30)`). -/
def partialCore {T₀ M : ℕ} {R : Fin M → ℕ}
    (G_prev G_next : TensorSeries T₀ M R) (t : Fin T₀) : TensorSeries T₀ M R :=
  fun s ↦ if s.1 ≤ t.1 then G_next s else G_prev s

/-- Definitional expansion of `partialCore`. -/
theorem partialCore_def {T₀ M : ℕ} {R : Fin M → ℕ}
    (G_prev G_next : TensorSeries T₀ M R) (t : Fin T₀) :
    partialCore G_prev G_next t =
      fun s ↦ if s.1 ≤ t.1 then G_next s else G_prev s := by
  ext s; rfl

/-- Partial core tensor series immediately before updating index $t$ (indices $< t$ at `G_next`,
indices $\ge t$ at `G_prev`). -/
def partialCorePred {T₀ M : ℕ} {R : Fin M → ℕ}
    (G_prev G_next : TensorSeries T₀ M R) (t : Fin T₀) : TensorSeries T₀ M R :=
  fun s ↦ if s.1 < t.1 then G_next s else G_prev s

/-- Definitional expansion of `partialCorePred`. -/
theorem partialCorePred_def {T₀ M : ℕ} {R : Fin M → ℕ}
    (G_prev G_next : TensorSeries T₀ M R) (t : Fin T₀) :
    partialCorePred G_prev G_next t =
      fun s ↦ if s.1 < t.1 then G_next s else G_prev s := by
  ext s; rfl

/-- Updating index `t` of `partialCore G_prev G_next t` to `G_next t` is idempotent. -/
theorem update_partialCore_self {T₀ M : ℕ} {R : Fin M → ℕ}
    (G_prev G_next : TensorSeries T₀ M R) (t : Fin T₀) :
    Function.update (partialCore G_prev G_next t) t (G_next t) =
      partialCore G_prev G_next t := by
  ext s; by_cases hst : s = t
  · subst hst; simp [partialCore]
  · rw [Function.update_of_ne hst]

/-- Updating index `t` of `partialCore G_prev G_next t` back to `G_prev t` yields
`partialCorePred G_prev G_next t`. -/
theorem update_partialCore_prev {T₀ M : ℕ} {R : Fin M → ℕ}
    (G_prev G_next : TensorSeries T₀ M R) (t : Fin T₀) :
    Function.update (partialCore G_prev G_next t) t (G_prev t) =
      partialCorePred G_prev G_next t := by
  ext s; by_cases hst : s = t
  · subst hst; simp [partialCorePred]
  · rw [Function.update_of_ne hst]
    dsimp only [partialCore, partialCorePred]
    by_cases hlt : s.1 < t.1
    · have hle : s.1 ≤ t.1 := le_of_lt hlt
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
    · have hnle : ¬(s.1 ≤ t.1) := fun h ↦ hlt (lt_of_le_of_ne h (fun heq ↦ hst (Fin.ext heq)))
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnle h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h))]

/-- Proximal subproblem objective for the $t$-th core tensor $\mathcal{G}_t$ at iteration `k`
(eq. `(15)`). -/
noncomputable def coreSubproblemObj {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) (alpha : Fin p → ℂ)
    (U : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (G_prev G_next : TensorSeries T₀ M R) (lam : ℝ) (t : Fin T₀) (G_t : Tensor M R) : ℝ :=
  stageOneObj phi X (Function.update (partialCore G_prev G_next t) t G_t) alpha U +
    (lam / 2) * tensorNormSq (G_t - G_prev t)

/-- Definitional expansion of `coreSubproblemObj`. -/
theorem coreSubproblemObj_def {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) (alpha : Fin p → ℂ)
    (U : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (G_prev G_next : TensorSeries T₀ M R) (lam : ℝ) (t : Fin T₀) (G_t : Tensor M R) :
    coreSubproblemObj phi X alpha U G_prev G_next lam t G_t =
      stageOneObj phi X (Function.update (partialCore G_prev G_next t) t G_t) alpha U +
        (lam / 2) * tensorNormSq (G_t - G_prev t) := by
  simp [coreSubproblemObj]

end Papers.arxiv_2403_18320

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2403_16328.HoeffdingRemainder
public import Papers.arxiv_2403_16328.QuadraticEigenDecomp
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Moments.Covariance

/-!
# Multi-Sample Hájek Covariance Structure and Spectral Trace Bounds

Formalizes the conditional-expectation covariance blocks `C_p(i, j, k)`, the `K × K` block
asymptotic covariance matrix `Σ_p` (`\boldsymbol{\sigma}_{p, k₁, k₂}`), the stacked Hájek summand
representation, exact finite-sample and asymptotic covariance identities, positive
semidefiniteness, covariance convergence, and the eigenvalue-trace bound on off-diagonal
conditional kernel `L²` norms under standard Lean axioms (`\eqref{thm1:eq7}`–`\eqref{thm1:eq8}` in
`\label{thm:1}` of `arXiv:2403.16328`).

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped Topology ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2403_16328

local notation:max "E[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Block-Stacking Equivalence and Block Covariance Matrices -/

section BlockCovariance

private lemma piLp_sum_apply {α : Type*} {m : ℕ} (s : Finset α) (f : α → E[m]) (u : Fin m) :
    (∑ a ∈ s, f a) u = ∑ a ∈ s, f a u := map_sum (EuclideanSpace.proj (𝕜 := ℝ) u) f s
private lemma piLp_ite_zero_apply {m : ℕ} (P : Prop) [Decidable P] (v : E[m]) (u : Fin m) :
    (if P then v else 0) u = if P then v u else 0 := by split_ifs <;> rfl

private def stackLinearEquiv (K p : ℕ) : (Fin K → E[p]) ≃ₗ[ℝ] E[K * p] where
  toFun v := toLp 2 fun idx ↦ v (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  map_add' _ _ := by ext idx; rfl
  map_smul' _ _ := by ext idx; rfl
  invFun w k := toLp 2 fun u ↦ w (finProdFinEquiv (k, u))
  left_inv v := by ext k u; simp
  right_inv w := by
    ext idx; exact congrArg w.ofLp (by rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply])

/-- Continuous linear equivalence stacking `K` vectors in `EuclideanSpace ℝ (Fin p)` into
`EuclideanSpace ℝ (Fin (K * p))` along `finProdFinEquiv`. -/
def stackEquiv (K p : ℕ) : (Fin K → E[p]) ≃L[ℝ] E[K * p] :=
  (stackLinearEquiv K p).toContinuousLinearEquiv
@[simp] theorem stackEquiv_apply_finProdFinEquiv (K p : ℕ) (v : Fin K → E[p])
    (k : Fin K) (u : Fin p) : stackEquiv K p v (finProdFinEquiv (k, u)) = v k u :=
  congrArg (fun q : Fin K × Fin p ↦ v q.1 q.2) (finProdFinEquiv.symm_apply_apply (k, u))
@[simp] theorem stackEquiv_symm_apply (K p : ℕ) (w : E[K * p]) (k : Fin K) (u : Fin p) :
    (stackEquiv K p).symm w k u = w (finProdFinEquiv (k, u)) := by rfl
theorem inner_stackEquiv (K p : ℕ) (v₁ v₂ : Fin K → E[p]) :
    ⟪stackEquiv K p v₁, stackEquiv K p v₂⟫ = ∑ k : Fin K, ⟪v₁ k, v₂ k⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [stackEquiv_apply_finProdFinEquiv]
theorem norm_stackEquiv_sq (K p : ℕ) (v : Fin K → E[p]) :
    ‖stackEquiv K p v‖ ^ 2 = ∑ k : Fin K, ‖v k‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, inner_stackEquiv]

/-- Conditional-kernel covariance block `C_p(i, j, k)` under `ν k`. -/
def kernelCovBlock {p K : ℕ} (ν : Fin K → Measure E[p]) (h : E[p] → E[p] → E[p])
    (i j k : Fin K) : Matrix (Fin p) (Fin p) ℝ :=
  fun u v ↦ ∫ z, condKernelRight ν h i k z u * condKernelRight ν h j k z v ∂(ν k)
theorem kernelCovBlock_def {p K : ℕ} (ν : Fin K → Measure E[p]) (h : E[p] → E[p] → E[p])
    (i j k : Fin K) : kernelCovBlock ν h i j k =
      fun u v ↦ ∫ z, condKernelRight ν h i k z u * condKernelRight ν h j k z v ∂(ν k) := by rfl
@[simp] theorem kernelCovBlock_apply {p K : ℕ} (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (i j k : Fin K) (u v : Fin p) : kernelCovBlock ν h i j k u v =
      ∫ z, condKernelRight ν h i k z u * condKernelRight ν h j k z v ∂(ν k) := by rfl
theorem transpose_kernelCovBlock {p K : ℕ} (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (i j k : Fin K) :
    (kernelCovBlock ν h i j k)ᵀ = kernelCovBlock ν h j i k := by
  ext u v; simp only [Matrix.transpose_apply, kernelCovBlock_apply, mul_comm]

theorem kernelCovBlock_apply_eq_cov {p K : ℕ} {ν : Fin K → Measure E[p]}
    [∀ r, IsProbabilityMeasure (ν r)] {h : E[p] → E[p] → E[p]}
    (hh_mem : ∀ a b, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 2 ((ν a).prod (ν b)))
    (i j k : Fin K) (u v : Fin p) : kernelCovBlock ν h i j k u v =
      cov[fun z ↦ (∫ x, h x z ∂(ν i)) u, fun z ↦ (∫ y, h y z ∂(ν j)) v; ν k] := by
  have hh_int := fun a b ↦ (hh_mem a b).integrable one_le_two
  have hshift : ∀ (a : Fin K) (w : Fin p), (fun z ↦ (∫ x, h x z ∂(ν a)) w) =ᵐ[ν k]
      fun z ↦ condKernelRight ν h a k z w + pairKernelMean ν h a k w := fun a w ↦ by
    filter_upwards [(hh_int a k).prod_left_ae] with z hz
    have hsub : condKernelRight ν h a k z = (∫ x, h x z ∂(ν a)) - pairKernelMean ν h a k := by
      rw [condKernelRight_def]; simp_rw [centeredKernel_def]
      rw [integral_sub hz (integrable_const _), integral_const, probReal_univ, one_smul]
    have hc := congrArg (fun q : E[p] ↦ q w) hsub; simp only [PiLp.sub_apply] at hc; linarith
  have hm := fun a (w : Fin p) ↦ (memLp_condKernelRight hh_mem a k).eval_piLp w
  have hm0 : ∀ (a : Fin K) (w : Fin p), ∫ z, condKernelRight ν h a k z w ∂(ν k) = 0 := fun a w ↦ by
    have hint_a := (memLp_condKernelRight hh_mem a k).integrable one_le_two
    rw [← eval_integral_piLp (fun r ↦ hint_a.eval_piLp r) w,
      integral_condKernelRight_eq_zero hh_int a k, PiLp.zero_apply]
  rw [TauCeti.covariance_congr_ae (hshift i u) (hshift j v),
    covariance_add_const_left ((hm i u).integrable one_le_two),
    covariance_add_const_right ((hm j v).integrable one_le_two),
    covariance_eq_sub (hm i u) (hm j v), hm0 i u, hm0 j v, mul_zero, sub_zero]; rfl

/-- Asymptotic `(k₁, k₂)` covariance block `σ_{p, k₁, k₂}` for group weights `lam : Fin K → ℝ`. -/
def multiSampleCovBlock {p K : ℕ} (lam : Fin K → ℝ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (k₁ k₂ : Fin K) : Matrix (Fin p) (Fin p) ℝ :=
  √(lam k₁ * lam k₂) • ∑ l : Fin K, lam l •
      (kernelCovBlock ν h k₁ k₂ l - kernelCovBlock ν h l k₂ k₁ - kernelCovBlock ν h k₁ l k₂) +
    if k₁ = k₂ then ∑ l₁ : Fin K, ∑ l₂ : Fin K, (lam l₁ * lam l₂) • kernelCovBlock ν h l₁ l₂ k₁
    else 0
theorem multiSampleCovBlock_def {p K : ℕ} (lam : Fin K → ℝ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (k₁ k₂ : Fin K) : multiSampleCovBlock lam ν h k₁ k₂ =
      √(lam k₁ * lam k₂) • ∑ l : Fin K, lam l •
          (kernelCovBlock ν h k₁ k₂ l - kernelCovBlock ν h l k₂ k₁ - kernelCovBlock ν h k₁ l k₂) +
        if k₁ = k₂ then ∑ l₁ : Fin K, ∑ l₂ : Fin K, (lam l₁ * lam l₂) • kernelCovBlock ν h l₁ l₂ k₁
        else 0 := by rfl
theorem transpose_multiSampleCovBlock {p K : ℕ} (lam : Fin K → ℝ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (k₁ k₂ : Fin K) :
    (multiSampleCovBlock lam ν h k₁ k₂)ᵀ = multiSampleCovBlock lam ν h k₂ k₁ := by
  rw [multiSampleCovBlock_def, multiSampleCovBlock_def, Matrix.transpose_add,
    Matrix.transpose_smul, mul_comm (lam k₁) (lam k₂), Matrix.transpose_sum]; congr 1
  · congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_sub,
      transpose_kernelCovBlock, transpose_kernelCovBlock, transpose_kernelCovBlock, sub_right_comm]
  · by_cases h₁₂ : k₁ = k₂
    · subst h₁₂
      simp only [↓reduceIte, Matrix.transpose_sum, Matrix.transpose_smul, transpose_kernelCovBlock]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
    · simp only [h₁₂, Ne.symm h₁₂, ↓reduceIte, Matrix.transpose_zero]

/-- Flattened `(K * p) × (K * p)` multi-sample covariance matrix `Σ_p` via `finProdFinEquiv`. -/
def multiSampleCovMatrix {p K : ℕ} (lam : Fin K → ℝ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) : Matrix (Fin (K * p)) (Fin (K * p)) ℝ := fun idx₁ idx₂ ↦
  multiSampleCovBlock lam ν h (finProdFinEquiv.symm idx₁).1 (finProdFinEquiv.symm idx₂).1
    (finProdFinEquiv.symm idx₁).2 (finProdFinEquiv.symm idx₂).2
theorem multiSampleCovMatrix_def {p K : ℕ} (lam : Fin K → ℝ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) : multiSampleCovMatrix lam ν h = fun idx₁ idx₂ ↦
      multiSampleCovBlock lam ν h (finProdFinEquiv.symm idx₁).1 (finProdFinEquiv.symm idx₂).1
        (finProdFinEquiv.symm idx₁).2 (finProdFinEquiv.symm idx₂).2 := by rfl
@[simp] theorem multiSampleCovMatrix_finProdFinEquiv {p K : ℕ} (lam : Fin K → ℝ)
    (ν : Fin K → Measure E[p]) (h : E[p] → E[p] → E[p]) (k₁ k₂ : Fin K) (u v : Fin p) :
    multiSampleCovMatrix lam ν h (finProdFinEquiv (k₁, u)) (finProdFinEquiv (k₂, v)) =
      multiSampleCovBlock lam ν h k₁ k₂ u v := by
  simp only [multiSampleCovMatrix_def, finProdFinEquiv.symm_apply_apply]
theorem isHermitian_multiSampleCovMatrix {p K : ℕ} (lam : Fin K → ℝ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) : (multiSampleCovMatrix lam ν h).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]; intro idx₁ idx₂
  rw [← finProdFinEquiv.apply_symm_apply idx₁, ← finProdFinEquiv.apply_symm_apply idx₂]
  rcases finProdFinEquiv.symm idx₁ with ⟨k₁, u⟩; rcases finProdFinEquiv.symm idx₂ with ⟨k₂, v⟩
  rw [multiSampleCovMatrix_finProdFinEquiv, multiSampleCovMatrix_finProdFinEquiv,
    ← transpose_multiSampleCovBlock lam ν h k₁ k₂, Matrix.transpose_apply]
@[fun_prop] theorem continuous_multiSampleCovBlock {p K : ℕ} (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (k₁ k₂ : Fin K) :
    Continuous (fun lam : Fin K → ℝ ↦ multiSampleCovBlock lam ν h k₁ k₂) := by
  apply continuous_pi; intro u; apply continuous_pi; intro v
  simp only [multiSampleCovBlock_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]; split_ifs <;> fun_prop
@[fun_prop] theorem continuous_multiSampleCovMatrix {p K : ℕ} (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) : Continuous (fun lam : Fin K → ℝ ↦ multiSampleCovMatrix lam ν h) := by
  apply continuous_pi; intro idx₁; apply continuous_pi; intro idx₂
  simp only [multiSampleCovMatrix_def]
  exact ((continuous_apply (finProdFinEquiv.symm idx₂).2).comp
    (continuous_apply (finProdFinEquiv.symm idx₁).2)).comp (continuous_multiSampleCovBlock ν h _ _)
theorem tendsto_multiSampleCovMatrix {p K : ℕ} {α : Type*} {l : Filter α}
    {r : α → Fin K → ℝ} {lam : Fin K → ℝ} (hr : ∀ m : Fin K, Tendsto (fun n ↦ r n m) l (𝓝 (lam m)))
    (ν : Fin K → Measure E[p]) (h : E[p] → E[p] → E[p]) :
    Tendsto (fun n ↦ multiSampleCovMatrix (r n) ν h) l (𝓝 (multiSampleCovMatrix lam ν h)) :=
  (continuous_multiSampleCovMatrix ν h).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hr)

end BlockCovariance

/-! ### 2. Hájek Summands, Group-Sum Covariance Identity, and Finite-Sample Covariance -/

section HajekCovariance

/-- Single-observation Hájek summand in block `k` from an observation `z` in group `m`. -/
def hajekSummandBlock {p K : ℕ} (r : Fin K → ℝ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (m : Fin K) (z : E[p]) (k : Fin K) : E[p] :=
  √(r k * r m) • condKernelRight ν h k m z -
    if k = m then ∑ l : Fin K, r l • condKernelRight ν h l m z else 0
theorem hajekSummandBlock_def {p K : ℕ} (r : Fin K → ℝ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (m : Fin K) (z : E[p]) (k : Fin K) :
    hajekSummandBlock r ν h m z k = √(r k * r m) • condKernelRight ν h k m z -
      if k = m then ∑ l : Fin K, r l • condKernelRight ν h l m z else 0 := by rfl
theorem hajekSummandBlock_of_ne {p K : ℕ} (r : Fin K → ℝ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) {m k : Fin K} (hkm : k ≠ m) (z : E[p]) :
    hajekSummandBlock r ν h m z k = √(r k * r m) • condKernelRight ν h k m z := by
  rw [hajekSummandBlock_def]; split_ifs with hEq <;> [exact absurd hEq hkm; exact sub_zero _]
theorem hajekSummandBlock_self_eq {p K : ℕ} {r : Fin K → ℝ} (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) {m : Fin K} (hrm : 0 ≤ r m) (z : E[p]) :
    hajekSummandBlock r ν h m z m =
      -∑ l ∈ Finset.univ.erase m, r l • condKernelRight ν h l m z := by
  rw [hajekSummandBlock_def]; split_ifs with hEq <;> [skip; exact absurd rfl hEq]
  rw [Real.sqrt_mul_self hrm, ← Finset.add_sum_erase Finset.univ
    (fun l ↦ r l • condKernelRight ν h l m z) (Finset.mem_univ m)]; abel
/-- Stacked `K * p`-dimensional Hájek summand contributed by an observation `z` from group `m`. -/
def hajekSummandVec {p K : ℕ} (r : Fin K → ℝ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (m : Fin K) (z : E[p]) : E[K * p] :=
  stackEquiv K p (hajekSummandBlock r ν h m z)
theorem hajekSummandVec_def {p K : ℕ} (r : Fin K → ℝ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (m : Fin K) (z : E[p]) :
    hajekSummandVec r ν h m z = stackEquiv K p (hajekSummandBlock r ν h m z) := by rfl
theorem memLp_condKernelRight_of_memLp {p K : ℕ} {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤)
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)] {h : E[p] → E[p] → E[p]}
    (hh_mem : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) q ((ν k).prod (ν l)))
    (k l : Fin K) : MemLp (condKernelRight ν h k l) q (ν l) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hqr_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hqr_ge1 : 1 ≤ q.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hq_top).2 hq1
  have hc_mem : MemLp (fun z : E[p] × E[p] ↦ centeredKernel ν h k l z.1 z.2) q
      ((ν k).prod (ν l)) := by simp_rw [centeredKernel_def]; exact (hh_mem k l).sub (memLp_const _)
  have hc_int := hc_mem.integrable hq1
  have hc_rpow : Integrable (fun z : E[p] × E[p] ↦ ‖centeredKernel ν h k l z.1 z.2‖ ^ q.toReal)
      ((ν k).prod (ν l)) := memLp_one_iff_integrable.mp (hc_mem.norm_rpow hq0 hq_top)
  have hmeas : AEStronglyMeasurable (condKernelRight ν h k l) (ν l) := by
    rw [show condKernelRight ν h k l = fun y ↦ ∫ x, centeredKernel ν h k l x y ∂(ν k) from
      funext (condKernelRight_def ν h k l)]
    exact hc_int.swap.aestronglyMeasurable.integral_prod_right'
  rw [← memLp_norm_rpow_iff (p := q) hmeas hq0 hq_top,
    show q / q = 1 from ENNReal.div_self hq0 hq_top, memLp_one_iff_integrable]
  refine hc_rpow.integral_prod_right.mono'
    (hmeas.norm.aemeasurable.pow_const q.toReal).aestronglyMeasurable ?_
  filter_upwards [hc_rpow.prod_left_ae, hc_int.prod_left_ae] with y hy_rpow hy_int
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), condKernelRight_def]
  refine (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _) hqr_pos.le).trans ?_
  simpa only [Function.comp_def] using (convexOn_rpow hqr_ge1).map_integral_le
    (fun t _ ↦ (Real.continuousAt_rpow_const t q.toReal (Or.inr hqr_pos.le)).continuousWithinAt)
    isClosed_Ici (Eventually.of_forall fun _ ↦ norm_nonneg _) hy_int.norm hy_rpow
private lemma memLp_hajekSummandBlock {p K : ℕ} {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤)
    (r : Fin K → ℝ) {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)]
    {h : E[p] → E[p] → E[p]}
    (hh_mem : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) q ((ν k).prod (ν l)))
    (m k : Fin K) : MemLp (fun z ↦ hajekSummandBlock r ν h m z k) q (ν m) := by
  refine MemLp.of_eval_piLp fun u ↦ ?_
  have hm_c := fun l ↦ (memLp_condKernelRight_of_memLp hq1 hq_top hh_mem l m).eval_piLp u
  by_cases hkm : k = m
  · subst hkm
    have hsum : MemLp (fun z ↦ ∑ l : Fin K, r l * condKernelRight ν h l k z u) q (ν k) :=
      (memLp_finsetSum' Finset.univ fun l _ ↦ (hm_c l).const_mul (r l)).ae_eq
        (Eventually.of_forall fun z ↦ Finset.sum_apply z Finset.univ _)
    refine (((hm_c k).const_mul (√(r k * r k))).sub hsum).ae_eq (Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.sub_apply, hajekSummandBlock_def, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply,
      piLp_sum_apply, smul_eq_mul]
  · refine ((hm_c k).const_mul (√(r k * r m))).ae_eq (Eventually.of_forall fun z ↦ ?_)
    simp only [hajekSummandBlock_of_ne r ν h hkm z, PiLp.smul_apply, smul_eq_mul]
theorem memLp_hajekSummandVec {p K : ℕ} {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) (r : Fin K → ℝ)
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)] {h : E[p] → E[p] → E[p]}
    (hh_mem : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) q ((ν k).prod (ν l)))
    (m : Fin K) : MemLp (hajekSummandVec r ν h m) q (ν m) := by
  refine MemLp.of_eval_piLp fun idx ↦ ?_
  rw [← finProdFinEquiv.apply_symm_apply idx]; rcases finProdFinEquiv.symm idx with ⟨k, u⟩
  exact ((memLp_hajekSummandBlock hq1 hq_top r hh_mem m k).eval_piLp u).ae_eq
    (Eventually.of_forall fun z ↦ by
      simp only [hajekSummandVec_def, stackEquiv_apply_finProdFinEquiv])
theorem integral_hajekSummandBlock_eq_zero {p K : ℕ} (r : Fin K → ℝ) {ν : Fin K → Measure E[p]}
    [∀ k, IsProbabilityMeasure (ν k)] {h : E[p] → E[p] → E[p]}
    (hh_int : ∀ k l, Integrable (fun z : E[p] × E[p] ↦ h z.1 z.2) ((ν k).prod (ν l)))
    (m k : Fin K) : ∫ z, hajekSummandBlock r ν h m z k ∂(ν m) = 0 := by
  have hint_r := fun a ↦ (memLp_condKernelRight_of_memLp le_rfl ENNReal.one_ne_top
    (fun x y ↦ memLp_one_iff_integrable.mpr (hh_int x y)) a m).integrable le_rfl
  by_cases hkm : k = m
  · subst hkm; simp only [hajekSummandBlock_def, ↓reduceIte]
    have h1 : Integrable (fun z ↦ √(r k * r k) • condKernelRight ν h k k z) (ν k) :=
      (hint_r k).smul (√(r k * r k))
    have h2 : Integrable (fun z ↦ ∑ l : Fin K, r l • condKernelRight ν h l k z) (ν k) :=
      integrable_finsetSum Finset.univ fun l _ ↦ (hint_r l).smul (r l)
    rw [integral_sub h1 h2, integral_smul, integral_condKernelRight_eq_zero hh_int k k, smul_zero,
      zero_sub, neg_eq_zero, integral_finsetSum (f := fun l z ↦ r l • condKernelRight ν h l k z)
        Finset.univ fun l _ ↦ (hint_r l).smul (r l)]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [integral_smul, integral_condKernelRight_eq_zero hh_int l k, smul_zero]
  · simp_rw [fun z ↦ hajekSummandBlock_of_ne r ν h hkm z, integral_smul,
      integral_condKernelRight_eq_zero hh_int k m, smul_zero]
theorem integral_hajekSummandVec_eq_zero {p K : ℕ} (r : Fin K → ℝ) {ν : Fin K → Measure E[p]}
    [∀ k, IsProbabilityMeasure (ν k)] {h : E[p] → E[p] → E[p]}
    (hh_int : ∀ k l, Integrable (fun z : E[p] × E[p] ↦ h z.1 z.2) ((ν k).prod (ν l)))
    (m : Fin K) : ∫ z, hajekSummandVec r ν h m z ∂(ν m) = 0 := by
  have hmem1 := fun a b ↦ memLp_one_iff_integrable.mpr (hh_int a b)
  have hint_vec := memLp_one_iff_integrable.mp
    (memLp_hajekSummandVec le_rfl ENNReal.one_ne_top r hmem1 m)
  apply PiLp.ext; intro idx
  rw [PiLp.zero_apply, eval_integral_piLp (fun j ↦ hint_vec.eval_piLp j) idx,
    ← finProdFinEquiv.apply_symm_apply idx]
  rcases finProdFinEquiv.symm idx with ⟨k, u⟩
  simp_rw [hajekSummandVec_def, stackEquiv_apply_finProdFinEquiv]
  have hblk := memLp_one_iff_integrable.mp
    (memLp_hajekSummandBlock le_rfl ENNReal.one_ne_top r hmem1 m k)
  rw [← eval_integral_piLp (fun w ↦ hblk.eval_piLp w) u,
    integral_hajekSummandBlock_eq_zero r hh_int m k, PiLp.zero_apply]

/-- Exact group-sum covariance identity: the sum over `m : Fin K` of the covariance matrices of
`hajekSummandVec lam ν h m` under `ν m` equals `multiSampleCovMatrix lam ν h`. -/
theorem sum_covMatrix_hajekSummandVec {p K : ℕ} {lam : Fin K → ℝ} (hlam : ∀ m, 0 ≤ lam m)
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)] {h : E[p] → E[p] → E[p]}
    (hh_mem : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 2 ((ν k).prod (ν l))) :
    ∑ m : Fin K, TauCeti.covMatrix ((ν m).map (hajekSummandVec lam ν h m)) =
      multiSampleCovMatrix lam ν h := by
  have hh_int := fun a b ↦ (hh_mem a b).integrable one_le_two; ext idx₁ idx₂
  rw [Matrix.sum_apply, ← finProdFinEquiv.apply_symm_apply idx₁,
    ← finProdFinEquiv.apply_symm_apply idx₂]
  rcases finProdFinEquiv.symm idx₁ with ⟨k₁, u⟩; rcases finProdFinEquiv.symm idx₂ with ⟨k₂, v⟩
  rw [multiSampleCovMatrix_finProdFinEquiv]
  have hterm : ∀ m : Fin K, TauCeti.covMatrix ((ν m).map (hajekSummandVec lam ν h m))
      (finProdFinEquiv (k₁, u)) (finProdFinEquiv (k₂, v)) =
      ∫ z, hajekSummandBlock lam ν h m z k₁ u * hajekSummandBlock lam ν h m z k₂ v ∂(ν m) := by
    intro m; have hm_vec := memLp_hajekSummandVec one_le_two ENNReal.ofNat_ne_top lam hh_mem m
    have hp : ∀ idx, AEStronglyMeasurable (fun w : E[K * p] ↦ w idx)
        ((ν m).map (hajekSummandVec lam ν h m)) := fun idx ↦
      (EuclideanSpace.proj (𝕜 := ℝ) idx).continuous.measurable.aestronglyMeasurable
    have hc := fun k (w : Fin p) ↦
      (memLp_hajekSummandBlock one_le_two ENNReal.ofNat_ne_top lam hh_mem m k).eval_piLp w
    have hm0 : ∀ (k : Fin K) (w : Fin p), ∫ z, hajekSummandBlock lam ν h m z k w ∂(ν m) = 0 := by
      intro k w; have hb := (memLp_hajekSummandBlock one_le_two ENNReal.ofNat_ne_top lam
        hh_mem m k).integrable one_le_two
      rw [← eval_integral_piLp (fun r ↦ hb.eval_piLp r) w,
        integral_hajekSummandBlock_eq_zero lam hh_int m k, PiLp.zero_apply]
    rw [TauCeti.covMatrix_apply, covariance_map_fun (hp _) (hp _) hm_vec.aemeasurable]
    simp only [hajekSummandVec_def, stackEquiv_apply_finProdFinEquiv]
    rw [covariance_eq_sub (hc k₁ u) (hc k₂ v), hm0 k₁ u, hm0 k₂ v, mul_zero, sub_zero]; rfl
  simp_rw [hterm]
  let Cval : Fin K → Fin K → Fin K → ℝ := fun a b c ↦ kernelCovBlock ν h a b c u v
  let g : Fin K → Fin K → Fin p → E[p] → ℝ := fun a m w z ↦ condKernelRight ν h a m z w
  let B : Fin K → Fin K → Fin p → E[p] → ℝ :=
    fun k m w z ↦ if k = m then ∑ l : Fin K, lam l * g l m w z else 0
  have hm_g := fun a m w ↦ (memLp_condKernelRight hh_mem a m).eval_piLp w
  have hm_B : ∀ k m w, MemLp (B k m w) 2 (ν m) := fun k m w ↦ by
    dsimp [B]; split_ifs
    · exact (memLp_finsetSum' Finset.univ fun l _ ↦ (hm_g l m w).const_mul (lam l)).ae_eq
        (Eventually.of_forall fun z ↦ Finset.sum_apply z Finset.univ _)
    · exact memLp_const 0
  have hip : ∀ c a b : Fin K, Integrable (fun z ↦ g a c u z * g b c v z) (ν c) :=
    fun c a b ↦ (hm_g a c u).integrable_mul (hm_g b c v)
  have hexp_m : ∀ m : Fin K,
      ∫ z, hajekSummandBlock lam ν h m z k₁ u * hajekSummandBlock lam ν h m z k₂ v ∂(ν m) =
        √(lam k₁ * lam k₂) * (lam m * Cval k₁ k₂ m) -
        (if k₁ = m then √(lam k₁ * lam k₂) * ∑ l : Fin K, lam l * Cval l k₂ k₁ else 0) -
        (if k₂ = m then √(lam k₁ * lam k₂) * ∑ l : Fin K, lam l * Cval k₁ l k₂ else 0) +
        (if k₁ = m ∧ k₂ = m then ∑ l₁ : Fin K, ∑ l₂ : Fin K, (lam l₁ * lam l₂) * Cval l₁ l₂ k₁
          else 0) := fun m ↦ by
    let A₁ : E[p] → ℝ := fun z ↦ √(lam k₁ * lam m) * g k₁ m u z
    let A₂ : E[p] → ℝ := fun z ↦ √(lam k₂ * lam m) * g k₂ m v z
    have hiAA : Integrable (A₁ * A₂) (ν m) :=
      ((hm_g k₁ m u).const_mul _).integrable_mul ((hm_g k₂ m v).const_mul _)
    have hiBA : Integrable (B k₁ m u * A₂) (ν m) :=
      (hm_B k₁ m u).integrable_mul ((hm_g k₂ m v).const_mul _)
    have hiAB : Integrable (A₁ * B k₂ m v) (ν m) :=
      ((hm_g k₁ m u).const_mul _).integrable_mul (hm_B k₂ m v)
    have hiBB : Integrable (B k₁ m u * B k₂ m v) (ν m) := (hm_B k₁ m u).integrable_mul (hm_B k₂ m v)
    rw [show (fun z ↦ hajekSummandBlock lam ν h m z k₁ u * hajekSummandBlock lam ν h m z k₂ v) =
      ((A₁ * A₂ - B k₁ m u * A₂) - A₁ * B k₂ m v) + B k₁ m u * B k₂ m v from funext fun z ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, hajekSummandBlock_def, PiLp.sub_apply,
          PiLp.smul_apply, piLp_ite_zero_apply, piLp_sum_apply, smul_eq_mul, A₁, A₂, B, g]; ring,
      integral_add' ((hiAA.sub hiBA).sub hiAB) hiBB,
      integral_sub' (hiAA.sub hiBA) hiAB, integral_sub' hiAA hiBA]
    have hsqrt : √(lam k₁ * lam m) * √(lam k₂ * lam m) = √(lam k₁ * lam k₂) * lam m := by
      rw [Real.sqrt_mul (hlam k₁), Real.sqrt_mul (hlam k₂),
        show √(lam k₁) * √(lam m) * (√(lam k₂) * √(lam m)) =
          (√(lam k₁) * √(lam k₂)) * (√(lam m) * √(lam m)) by ring,
        ← Real.sqrt_mul (hlam k₁), Real.mul_self_sqrt (hlam m)]
    have h1 : ∫ z, (A₁ * A₂) z ∂(ν m) = √(lam k₁ * lam k₂) * (lam m * Cval k₁ k₂ m) := by
      rw [show (fun z ↦ (A₁ * A₂) z) =
        fun z ↦ (√(lam k₁ * lam k₂) * lam m) * (g k₁ m u z * g k₂ m v z) from
        funext fun z ↦ by dsimp [Pi.mul_apply, A₁, A₂]; rw [← hsqrt]; ring, integral_const_mul]
      dsimp [Cval, g]; rw [kernelCovBlock_apply]; ring
    have h2 : ∫ z, (B k₁ m u * A₂) z ∂(ν m) =
        if k₁ = m then √(lam k₁ * lam k₂) * ∑ l : Fin K, lam l * Cval l k₂ k₁ else 0 := by
      by_cases hk₁ : k₁ = m
      · subst hk₁; simp only [↓reduceIte]; rw [show (fun z ↦ (B k₁ k₁ u * A₂) z) =
          fun z ↦ ∑ l : Fin K, (√(lam k₁ * lam k₂) * lam l) * (g l k₁ u z * g k₂ k₁ v z) from
          funext fun z ↦ by
            simp only [Pi.mul_apply, B, ↓reduceIte, A₂, Finset.sum_mul, mul_comm (lam k₂) (lam k₁)]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          integral_finsetSum Finset.univ fun l _ ↦ (hip k₁ l k₂).const_mul _, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [integral_const_mul]; dsimp [Cval, g]; rw [kernelCovBlock_apply]; ring
      · simp [Pi.mul_apply, B, hk₁]
    have h3 : ∫ z, (A₁ * B k₂ m v) z ∂(ν m) =
        if k₂ = m then √(lam k₁ * lam k₂) * ∑ l : Fin K, lam l * Cval k₁ l k₂ else 0 := by
      by_cases hk₂ : k₂ = m
      · subst hk₂; simp only [↓reduceIte]; rw [show (fun z ↦ (A₁ * B k₂ k₂ v) z) =
          fun z ↦ ∑ l : Fin K, (√(lam k₁ * lam k₂) * lam l) * (g k₁ k₂ u z * g l k₂ v z) from
          funext fun z ↦ by
            simp only [Pi.mul_apply, B, ↓reduceIte, A₁, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          integral_finsetSum Finset.univ fun l _ ↦ (hip k₂ k₁ l).const_mul _, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [integral_const_mul]; dsimp [Cval, g]; rw [kernelCovBlock_apply]; ring
      · simp [Pi.mul_apply, B, hk₂]
    have h4 : ∫ z, (B k₁ m u * B k₂ m v) z ∂(ν m) =
        if k₁ = m ∧ k₂ = m then ∑ l₁ : Fin K, ∑ l₂ : Fin K, (lam l₁ * lam l₂) * Cval l₁ l₂ k₁
        else 0 := by
      by_cases h12 : k₁ = m ∧ k₂ = m
      · rcases h12 with ⟨hk₁, hk₂⟩; simp only [hk₁, hk₂, and_self, ↓reduceIte]
        rw [show (fun z ↦ (B m m u * B m m v) z) = fun z ↦
          ∑ l₁ : Fin K, ∑ l₂ : Fin K, (lam l₁ * lam l₂) * (g l₁ m u z * g l₂ m v z) from
          funext fun z ↦ by
            simp only [Pi.mul_apply, B, ↓reduceIte, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          integral_finsetSum Finset.univ fun l₁ _ ↦ integrable_finsetSum Finset.univ fun l₂ _ ↦
            (hip m l₁ l₂).const_mul _]
        refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun l₂ _ ↦ (hip m l₁ l₂).const_mul _]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [integral_const_mul]; dsimp [Cval, g]; rw [kernelCovBlock_apply]
      · simp only [h12, ↓reduceIte]
        rcases not_and_or.mp h12 with hk₁ | hk₂ <;>
          [simp [Pi.mul_apply, B, hk₁]; simp [Pi.mul_apply, B, hk₂]]
    rw [h1, h2, h3, h4]
  simp_rw [hexp_m, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [← Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hdiag : (∑ m : Fin K, if k₁ = m ∧ k₂ = m then
      ∑ l₁ : Fin K, ∑ l₂ : Fin K, (lam l₁ * lam l₂) * Cval l₁ l₂ k₁ else 0) =
      if k₁ = k₂ then ∑ l₁ : Fin K, ∑ l₂ : Fin K, (lam l₁ * lam l₂) * Cval l₁ l₂ k₁ else 0 := by
    by_cases h₁₂ : k₁ = k₂
    · subst h₁₂; simp only [and_self, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp only [h₁₂, ↓reduceIte]; refine Finset.sum_eq_zero fun m _ ↦ ?_
      split_ifs with hm <;> [exact absurd (hm.1.trans hm.2.symm) h₁₂; rfl]
  rw [hdiag, multiSampleCovBlock_def]
  have hmat : (√(lam k₁ * lam k₂) • ∑ l : Fin K, lam l •
        (kernelCovBlock ν h k₁ k₂ l - kernelCovBlock ν h l k₂ k₁ - kernelCovBlock ν h k₁ l k₂) +
      if k₁ = k₂ then ∑ l₁ : Fin K, ∑ l₂ : Fin K, (lam l₁ * lam l₂) • kernelCovBlock ν h l₁ l₂ k₁
      else 0) u v =
      √(lam k₁ * lam k₂) * ∑ l : Fin K, lam l * (Cval k₁ k₂ l - Cval l k₂ k₁ - Cval k₁ l k₂) +
        if k₁ = k₂ then ∑ l₁ : Fin K, ∑ l₂ : Fin K, (lam l₁ * lam l₂) * Cval l₁ l₂ k₁ else 0 := by
    by_cases h₁₂ : k₁ = k₂ <;>
      simp [h₁₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, Cval]
  rw [hmat]; simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]; ring

theorem posSemidef_multiSampleCovMatrix {p K : ℕ} {lam : Fin K → ℝ} (hlam : ∀ m, 0 ≤ lam m)
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)] {h : E[p] → E[p] → E[p]}
    (hh_mem : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 2 ((ν k).prod (ν l))) :
    (multiSampleCovMatrix lam ν h).PosSemidef := by
  rw [← sum_covMatrix_hajekSummandVec hlam hh_mem]; refine Matrix.posSemidef_sum Finset.univ ?_
  intro m _; have hm := memLp_hajekSummandVec one_le_two ENNReal.ofNat_ne_top lam hh_mem m
  have _ : IsProbabilityMeasure ((ν m).map (hajekSummandVec lam ν h m)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  exact TauCeti.posSemidef_covMatrix _
    ((memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).2 hm)

/-- Stacked scaled Hájek vector `(√(nk 1) H_{p,1}, ..., √(nk K) H_{p,K})`. -/
def stackedHajekVec {p K : ℕ} (nk : Fin K → ℕ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (Y : MultiSampleSpace p K nk) : E[K * p] :=
  stackEquiv K p (fun k ↦ √(nk k : ℝ) • hajekTerm nk ν h Y k)
theorem stackedHajekVec_def {p K : ℕ} (nk : Fin K → ℕ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (Y : MultiSampleSpace p K nk) : stackedHajekVec nk ν h Y =
      stackEquiv K p (fun k ↦ √(nk k : ℝ) • hajekTerm nk ν h Y k) := by rfl
theorem norm_stackedHajekVec_sq {p K : ℕ} (nk : Fin K → ℕ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (Y : MultiSampleSpace p K nk) :
    ‖stackedHajekVec nk ν h Y‖ ^ 2 = ∑ k : Fin K, (nk k : ℝ) * ‖hajekTerm nk ν h Y k‖ ^ 2 := by
  rw [stackedHajekVec_def, norm_stackEquiv_sq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]

theorem sqrt_nk_smul_hajekTerm_eq {p K : ℕ} {nk : Fin K → ℕ} (hnk : ∀ k, 0 < nk k)
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)]
    {h : E[p] → E[p] → E[p]} (hh_anti : IsAntisymmetricKernel h)
    (Y : MultiSampleSpace p K nk) (k : Fin K) :
    √(nk k : ℝ) • hajekTerm nk ν h Y k = ∑ m : Fin K, (√(nk m : ℝ))⁻¹ • ∑ j : Fin (nk m),
      hajekSummandBlock (fun s ↦ (nk s : ℝ) / ((∑ r : Fin K, nk r : ℕ) : ℝ)) ν h m (Y m j) k := by
  set N : ℝ := ((∑ r : Fin K, nk r : ℕ) : ℝ); set r : Fin K → ℝ := fun s ↦ (nk s : ℝ) / N
  have hnk_pos : ∀ s, (0 : ℝ) < nk s := fun s ↦ Nat.cast_pos.mpr (hnk s)
  have hN_pos : 0 < N :=
    Nat.cast_pos.mpr (Finset.sum_pos (fun s _ ↦ hnk s) ⟨k, Finset.mem_univ k⟩)
  have hswap : ∀ (l : Fin K) (x : E[p]), condKernelLeft ν h k l x = -condKernelRight ν h l k x :=
    fun l x ↦ by rw [condKernelRight_eq_neg_condKernelLeft ν hh_anti l k x, neg_neg]
  apply PiLp.ext; intro u
  simp only [hajekTerm_def, hajekSummandBlock_def, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
    piLp_ite_zero_apply, piLp_sum_apply, smul_eq_mul, hswap, PiLp.neg_apply,
    Finset.sum_neg_distrib, mul_neg]
  have ha : √(nk k : ℝ) * (N⁻¹ * ∑ l : Fin K, ((nk l : ℝ) / (nk k : ℝ)) *
        ∑ i : Fin (nk k), condKernelRight ν h l k (Y k i) u) =
      (√(nk k : ℝ))⁻¹ * ∑ i : Fin (nk k), ∑ l : Fin K, r l * condKernelRight ν h l k (Y k i) u := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [r]; field_simp [(hnk_pos k).ne', hN_pos.ne', (Real.sqrt_pos.mpr (hnk_pos k)).ne']
    rw [Real.sq_sqrt (hnk_pos k).le]; ring
  have hb : √(nk k : ℝ) * (N⁻¹ * ∑ m : Fin K, ∑ j : Fin (nk m), condKernelRight ν h k m (Y m j) u) =
      ∑ m : Fin K, (√(nk m : ℝ))⁻¹ * ∑ j : Fin (nk m),
        √(r k * r m) * condKernelRight ν h k m (Y m j) u := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show r k * r m = ((nk k : ℝ) * (nk m : ℝ)) / N ^ 2 by dsimp only [r]; ring,
      Real.sqrt_div (mul_nonneg (hnk_pos k).le (hnk_pos m).le), Real.sqrt_sq hN_pos.le,
      Real.sqrt_mul (hnk_pos k).le]
    field_simp [hN_pos.ne', (Real.sqrt_pos.mpr (hnk_pos m)).ne']
  have hc : (∑ m : Fin K, (√(nk m : ℝ))⁻¹ * ∑ j : Fin (nk m),
        if k = m then ∑ l : Fin K, r l * condKernelRight ν h l m (Y m j) u else 0) =
      (√(nk k : ℝ))⁻¹ * ∑ i : Fin (nk k), ∑ l : Fin K, r l * condKernelRight ν h l k (Y k i) u := by
    rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [Ne.symm hmk])
      (fun hk_abs ↦ absurd (Finset.mem_univ k) hk_abs)]; simp only [↓reduceIte]
  simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]; linarith

theorem stackedHajekVec_eq_sum_hajekSummandVec {p K : ℕ} {nk : Fin K → ℕ} (hnk : ∀ k, 0 < nk k)
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)]
    {h : E[p] → E[p] → E[p]} (hh_anti : IsAntisymmetricKernel h) (Y : MultiSampleSpace p K nk) :
    stackedHajekVec nk ν h Y = ∑ m : Fin K, (√(nk m : ℝ))⁻¹ • ∑ j : Fin (nk m),
      hajekSummandVec (fun s ↦ (nk s : ℝ) / ((∑ r : Fin K, nk r : ℕ) : ℝ)) ν h m (Y m j) := by
  set r : Fin K → ℝ := fun s ↦ (nk s : ℝ) / ((∑ r : Fin K, nk r : ℕ) : ℝ)
  rw [stackedHajekVec_def, show (fun k : Fin K ↦ √(nk k : ℝ) • hajekTerm nk ν h Y k) =
    ∑ m : Fin K, (√(nk m : ℝ))⁻¹ • ∑ j : Fin (nk m), fun k : Fin K ↦
      hajekSummandBlock r ν h m (Y m j) k from funext fun k ↦ by
      simp only [Finset.sum_apply, Pi.smul_apply]; exact sqrt_nk_smul_hajekTerm_eq hnk hh_anti Y k,
    map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, map_sum]; rfl

theorem memLp_stackedHajekVec {p K : ℕ} {nk : Fin K → ℕ} (hnk : ∀ k, 0 < nk k)
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)] {h : E[p] → E[p] → E[p]}
    (hh_mem : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 2 ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) :
    MemLp (stackedHajekVec nk ν h) 2 (multiSampleMeasure nk ν) := by
  set r : Fin K → ℝ := fun s ↦ (nk s : ℝ) / ((∑ r : Fin K, nk r : ℕ) : ℝ)
  have hm_each : ∀ (m : Fin K) (j : Fin (nk m)),
      MemLp (fun Y : MultiSampleSpace p K nk ↦ hajekSummandVec r ν h m (Y m j))
        2 (multiSampleMeasure nk ν) := fun m j ↦ by
    simpa [Function.comp_def] using
      (memLp_hajekSummandVec one_le_two ENNReal.ofNat_ne_top r hh_mem m).comp_measurePreserving
        (measurePreserving_eval_sample (nk := nk) (ν := ν) m j)
  refine (memLp_finsetSum' Finset.univ fun m _ ↦ (((memLp_finsetSum' Finset.univ fun j _ ↦
      hm_each m j).ae_eq (Eventually.of_forall fun Y ↦ Finset.sum_apply Y Finset.univ _)).const_smul
      (√(nk m : ℝ))⁻¹).ae_eq (Eventually.of_forall fun _ ↦ rfl)).ae_eq
    (Eventually.of_forall fun Y ↦ ?_)
  rw [Finset.sum_apply, stackedHajekVec_eq_sum_hajekSummandVec hnk hh_anti Y]; rfl

theorem integral_stackedHajekVec_eq_zero {p K : ℕ} {nk : Fin K → ℕ} (hnk : ∀ k, 0 < nk k)
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)] {h : E[p] → E[p] → E[p]}
    (hh_int : ∀ k l, Integrable (fun z : E[p] × E[p] ↦ h z.1 z.2) ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) :
    ∫ Y, stackedHajekVec nk ν h Y ∂(multiSampleMeasure nk ν) = 0 := by
  set r : Fin K → ℝ := fun s ↦ (nk s : ℝ) / ((∑ r : Fin K, nk r : ℕ) : ℝ)
  have hmem1 := fun a b ↦ memLp_one_iff_integrable.mpr (hh_int a b)
  have hint_v := fun m ↦ memLp_one_iff_integrable.mp
    (memLp_hajekSummandVec le_rfl ENNReal.one_ne_top r hmem1 m)
  have hint_each := fun (m : Fin K) (j : Fin (nk m)) ↦
    (measurePreserving_eval_sample (nk := nk) (ν := ν) m j).integrable_comp_of_integrable (hint_v m)
  simp_rw [stackedHajekVec_eq_sum_hajekSummandVec hnk hh_anti]
  rw [integral_finsetSum (f := fun m (Y : MultiSampleSpace p K nk) ↦
    (√(nk m : ℝ))⁻¹ • ∑ j : Fin (nk m), hajekSummandVec r ν h m (Y m j)) Finset.univ
    fun m _ ↦ (integrable_finsetSum Finset.univ fun j _ ↦ hint_each m j).smul (√(nk m : ℝ))⁻¹]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [integral_smul, integral_finsetSum (f := fun j (Y : MultiSampleSpace p K nk) ↦
    hajekSummandVec r ν h m (Y m j)) Finset.univ fun j _ ↦ hint_each m j,
    Finset.sum_eq_zero fun j _ ↦ ?_, smul_zero]
  have hmp := measurePreserving_eval_sample (nk := nk) (ν := ν) m j
  have hm_aesm := (hint_v m).aestronglyMeasurable; rw [← hmp.map_eq] at hm_aesm
  rw [(integral_map hmp.measurable.aemeasurable hm_aesm).symm, hmp.map_eq,
    integral_hajekSummandVec_eq_zero r hh_int m]

/-- Exact finite-sample covariance identity for `stackedHajekVec nk ν h`. -/
theorem covMatrix_stackedHajekVec {p K : ℕ} {nk : Fin K → ℕ} (hnk : ∀ k, 0 < nk k)
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)] {h : E[p] → E[p] → E[p]}
    (hh_mem : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 2 ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) :
    TauCeti.covMatrix ((multiSampleMeasure nk ν).map (stackedHajekVec nk ν h)) =
      multiSampleCovMatrix (fun m ↦ (nk m : ℝ) / ((∑ r : Fin K, nk r : ℕ) : ℝ)) ν h := by
  set r : Fin K → ℝ := fun m ↦ (nk m : ℝ) / ((∑ r : Fin K, nk r : ℕ) : ℝ)
  rw [← sum_covMatrix_hajekSummandVec
    (fun m ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hh_mem]
  have hm_stack := memLp_stackedHajekVec hnk hh_mem hh_anti; ext idx₁ idx₂
  have hproj : ∀ idx : Fin (K * p), ∀ {μ : Measure E[K * p]},
      AEStronglyMeasurable (fun z : E[K * p] ↦ z idx) μ := fun idx ↦
    (EuclideanSpace.proj (𝕜 := ℝ) idx).continuous.measurable.aestronglyMeasurable
  let Cm : Fin K → ℝ := fun m ↦ TauCeti.covMatrix ((ν m).map (hajekSummandVec r ν h m)) idx₁ idx₂
  rw [show (∑ m : Fin K, TauCeti.covMatrix ((ν m).map (hajekSummandVec r ν h m))) idx₁ idx₂ =
      ∑ m : Fin K, Cm m by simp [Matrix.sum_apply, Cm], TauCeti.covMatrix_apply,
    covariance_map_fun (hproj idx₁) (hproj idx₂) hm_stack.aemeasurable]
  let ξ : (Σ m : Fin K, Fin (nk m)) → Fin (K * p) → MultiSampleSpace p K nk → ℝ :=
    fun s idx Y ↦ (√(nk s.1 : ℝ))⁻¹ * hajekSummandVec r ν h s.1 (Y s.1 s.2) idx
  have hsum_eq : ∀ (idx : Fin (K * p)) (Y : MultiSampleSpace p K nk),
      stackedHajekVec nk ν h Y idx = ∑ s : Σ m : Fin K, Fin (nk m), ξ s idx Y := fun idx Y ↦ by
    rw [stackedHajekVec_eq_sum_hajekSummandVec hnk hh_anti Y, Fintype.sum_sigma, piLp_sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [PiLp.smul_apply, smul_eq_mul, piLp_sum_apply, Finset.mul_sum]
  have hm_v := fun (m : Fin K) (idx : Fin (K * p)) ↦
    (memLp_hajekSummandVec one_le_two ENNReal.ofNat_ne_top r hh_mem m).eval_piLp idx
  have hm_ξ : ∀ (s : Σ m : Fin K, Fin (nk m)) (idx : Fin (K * p)),
      MemLp (ξ s idx) 2 (multiSampleMeasure nk ν) := fun s idx ↦
    (((hm_v s.1 idx).comp_measurePreserving
      (measurePreserving_eval_sample (nk := nk) (ν := ν) s.1 s.2)).const_mul _).ae_eq
      (Eventually.of_forall fun _ ↦ rfl)
  simp_rw [hsum_eq]; rw [covariance_fun_sum_fun_sum (fun s ↦ hm_ξ s idx₁) (fun s ↦ hm_ξ s idx₂)]
  have hortho : ∀ s₁ s₂ : Σ m : Fin K, Fin (nk m), s₁ ≠ s₂ →
      cov[ξ s₁ idx₁, ξ s₂ idx₂; multiSampleMeasure nk ν] = 0 := fun s₁ s₂ hne ↦ by
    have hmp := measurePreserving_pair_sample (nk := nk) (ν := ν) hne
    have hf₁ := (hm_v s₁.1 idx₁).const_mul (√(nk s₁.1 : ℝ))⁻¹
    have hf₂ := (hm_v s₂.1 idx₂).const_mul (√(nk s₂.1 : ℝ))⁻¹
    have hm₁ := (hf₁.comp_fst (ν s₂.1)).aestronglyMeasurable
    have hm₂ := (hf₂.comp_snd (ν s₁.1)).aestronglyMeasurable
    rw [← hmp.map_eq] at hm₁ hm₂
    have hzero := covariance_fst_snd_prod hf₁ hf₂
    rw [← hmp.map_eq, covariance_map_fun hm₁ hm₂ hmp.measurable.aemeasurable] at hzero; exact hzero
  simp_rw [fun s₁ ↦ Finset.sum_eq_single s₁ (fun s₂ _ h₂₁ ↦ hortho s₁ s₂ h₂₁.symm)
    (fun habs ↦ absurd (Finset.mem_univ s₁) habs)]
  rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm_vec := memLp_hajekSummandVec one_le_two ENNReal.ofNat_ne_top r hh_mem m
  have heach : ∀ j : Fin (nk m),
      cov[ξ ⟨m, j⟩ idx₁, ξ ⟨m, j⟩ idx₂; multiSampleMeasure nk ν] = (nk m : ℝ)⁻¹ * Cm m := fun j ↦ by
    dsimp only [ξ, Cm]; rw [covariance_const_mul_left, covariance_const_mul_right]
    have hmp := measurePreserving_eval_sample (nk := nk) (ν := ν) m j
    have hm1 := (hm_v m idx₁).aestronglyMeasurable; have hm2 := (hm_v m idx₂).aestronglyMeasurable
    have hcov_eq : cov[fun Y : MultiSampleSpace p K nk ↦ hajekSummandVec r ν h m (Y m j) idx₁,
        fun Y : MultiSampleSpace p K nk ↦ hajekSummandVec r ν h m (Y m j) idx₂;
        multiSampleMeasure nk ν] = Cm m := by
      dsimp only [Cm]; rw [TauCeti.covMatrix_apply,
        covariance_map_fun (hproj idx₁) (hproj idx₂) hm_vec.aemeasurable]
      rw [← hmp.map_eq] at hm1 hm2
      rw [← hmp.map_eq, covariance_map_fun hm1 hm2 hmp.measurable.aemeasurable]
    rw [hcov_eq, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hnm : (nk m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hnk m).ne'
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hnm, one_mul]

theorem tendsto_covMatrix_stackedHajekVec {p K : ℕ} {nk : ℕ → Fin K → ℕ} (hnk : ∀ n k, 0 < nk n k)
    {lam : Fin K → ℝ} (hlam : ∀ m : Fin K,
      Tendsto (fun n ↦ (nk n m : ℝ) / ((∑ r : Fin K, nk n r : ℕ) : ℝ)) atTop (𝓝 (lam m)))
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)] {h : E[p] → E[p] → E[p]}
    (hh_mem : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 2 ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) :
    Tendsto (fun n ↦ TauCeti.covMatrix
        ((multiSampleMeasure (nk n) ν).map (stackedHajekVec (nk n) ν h)))
      atTop (𝓝 (multiSampleCovMatrix lam ν h)) := by
  simp_rw [fun n ↦ covMatrix_stackedHajekVec (hnk n) hh_mem hh_anti]
  exact tendsto_multiSampleCovMatrix hlam ν h

end HajekCovariance

/-! ### 3. Spectral Decomposition and Automatic Off-Diagonal Conditional-Kernel Bound -/

section SpectralBounds

/-- Decreasingly ordered eigenvalues `{γ_{p,i}}` of `multiSampleCovMatrix lam ν h`. -/
def multiSampleCovEigenvalues {p K : ℕ} (lam : Fin K → ℝ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) : Fin (K * p) → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_multiSampleCovMatrix lam ν h)).eigenvalues finrank_euclideanSpace_fin
theorem multiSampleCovEigenvalues_def {p K : ℕ} (lam : Fin K → ℝ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) : multiSampleCovEigenvalues lam ν h =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (isHermitian_multiSampleCovMatrix lam ν h)).eigenvalues finrank_euclideanSpace_fin := by rfl

/-- Orthonormal eigenbasis of `multiSampleCovMatrix lam ν h`. -/
def multiSampleCovEigenbasis {p K : ℕ} (lam : Fin K → ℝ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) : OrthonormalBasis (Fin (K * p)) ℝ E[K * p] :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_multiSampleCovMatrix lam ν h)).eigenvectorBasis finrank_euclideanSpace_fin
theorem multiSampleCovEigenbasis_def {p K : ℕ} (lam : Fin K → ℝ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) : multiSampleCovEigenbasis lam ν h =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (isHermitian_multiSampleCovMatrix lam ν h)).eigenvectorBasis
        finrank_euclideanSpace_fin := by rfl
theorem multiSampleCovEigenvalues_antitone {p K : ℕ} (lam : Fin K → ℝ)
    (ν : Fin K → Measure E[p]) (h : E[p] → E[p] → E[p]) :
    Antitone (multiSampleCovEigenvalues lam ν h) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_multiSampleCovMatrix lam ν h)).eigenvalues_antitone finrank_euclideanSpace_fin
theorem toEuclideanLin_multiSampleCovMatrix_eigenbasis {p K : ℕ} (lam : Fin K → ℝ)
    (ν : Fin K → Measure E[p]) (h : E[p] → E[p] → E[p]) (i : Fin (K * p)) :
    (multiSampleCovMatrix lam ν h).toEuclideanLin (multiSampleCovEigenbasis lam ν h i) =
      multiSampleCovEigenvalues lam ν h i • multiSampleCovEigenbasis lam ν h i :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_multiSampleCovMatrix lam ν h)).apply_eigenvectorBasis finrank_euclideanSpace_fin i
theorem multiSampleCovEigenvalues_nonneg {p K : ℕ} {lam : Fin K → ℝ} (hlam : ∀ m, 0 ≤ lam m)
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)] {h : E[p] → E[p] → E[p]}
    (hh_mem : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 2 ((ν k).prod (ν l)))
    (i : Fin (K * p)) : 0 ≤ multiSampleCovEigenvalues lam ν h i := by
  have hnn := (Matrix.isPositive_toEuclideanLin_iff.mpr
    (posSemidef_multiSampleCovMatrix hlam hh_mem)).2 (multiSampleCovEigenbasis lam ν h i)
  rwa [toEuclideanLin_multiSampleCovMatrix_eigenbasis, real_inner_smul_left,
    (multiSampleCovEigenbasis lam ν h).inner_eq_one i, mul_one] at hnn
theorem sum_sq_multiSampleCovEigenvalues_pos_of_ne_zero {p K : ℕ} {lam : Fin K → ℝ}
    {ν : Fin K → Measure E[p]} {h : E[p] → E[p] → E[p]}
    (hne : multiSampleCovMatrix lam ν h ≠ 0) :
    0 < ∑ i : Fin (K * p), (multiSampleCovEigenvalues lam ν h i) ^ 2 := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun h0 ↦ hne ?_
  have hzero : ∀ i : Fin (K * p), multiSampleCovEigenvalues lam ν h i = 0 := fun i ↦
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h0.symm i
      (Finset.mem_univ i))
  apply Matrix.toEuclideanLin.injective; apply (multiSampleCovEigenbasis lam ν h).toBasis.ext
  intro i; simp [toEuclideanLin_multiSampleCovMatrix_eigenbasis, hzero i]

theorem sum_integral_inner_hajekSummandVec_mul_eq {p K : ℕ} {lam : Fin K → ℝ}
    (hlam : ∀ m, 0 ≤ lam m) {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)]
    {h : E[p] → E[p] → E[p]}
    (hh_mem : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 2 ((ν k).prod (ν l)))
    (i j : Fin (K * p)) :
    ∑ m : Fin K, ∫ z, ⟪hajekSummandVec lam ν h m z, multiSampleCovEigenbasis lam ν h i⟫ *
        ⟪hajekSummandVec lam ν h m z, multiSampleCovEigenbasis lam ν h j⟫ ∂(ν m) =
      if i = j then multiSampleCovEigenvalues lam ν h i else 0 := by
  have hh_int := fun a b ↦ (hh_mem a b).integrable one_le_two
  set b := multiSampleCovEigenbasis lam ν h
  have heach : ∀ m : Fin K,
      ∫ z, ⟪hajekSummandVec lam ν h m z, b i⟫ * ⟪hajekSummandVec lam ν h m z, b j⟫ ∂(ν m) =
        ⟪b i, (TauCeti.covMatrix ((ν m).map (hajekSummandVec lam ν h m))).toEuclideanLin (b j)⟫ :=
    fun m ↦ by
      let μ_m := (ν m).map (hajekSummandVec lam ν h m)
      have hm_vec := memLp_hajekSummandVec one_le_two ENNReal.ofNat_ne_top lam hh_mem m
      have _ : IsProbabilityMeasure μ_m :=
        (Measure.isProbabilityMeasure_map_iff hm_vec.aemeasurable).mpr inferInstance
      have hm_map : MemLp id 2 μ_m :=
        (memLp_map_measure_iff aestronglyMeasurable_id hm_vec.aemeasurable).2 hm_vec
      have hmean : ∫ w, id w ∂μ_m = 0 :=
        (integral_map hm_vec.aemeasurable aestronglyMeasurable_id).trans
          (integral_hajekSummandVec_eq_zero lam hh_int m)
      rw [← TauCeti.covarianceBilin_eq_covMatrix μ_m hm_map (b i) (b j),
        covarianceBilin_apply hm_map (b i) (b j), hmean]
      simp_rw [sub_zero]; rw [integral_map hm_vec.aemeasurable
        (((continuous_const.inner continuous_id).mul
          (continuous_const.inner continuous_id)).aestronglyMeasurable)]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only; rw [real_inner_comm (b i), real_inner_comm (b j)])
  simp_rw [heach]
  rw [← inner_sum, ← LinearMap.sum_apply, ← map_sum, sum_covMatrix_hajekSummandVec hlam hh_mem,
    toEuclideanLin_multiSampleCovMatrix_eigenbasis, real_inner_smul_right, b.inner_eq_ite]
  split_ifs with hij <;> [subst hij; skip] <;> ring

theorem sum_integral_norm_sq_hajekSummandVec_eq_sum_eigenvalues {p K : ℕ} {lam : Fin K → ℝ}
    (hlam : ∀ m, 0 ≤ lam m) {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)]
    {h : E[p] → E[p] → E[p]}
    (hh_mem : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 2 ((ν k).prod (ν l))) :
    ∑ m : Fin K, ∫ z, ‖hajekSummandVec lam ν h m z‖ ^ 2 ∂(ν m) =
      ∑ i : Fin (K * p), multiSampleCovEigenvalues lam ν h i := by
  set b := multiSampleCovEigenbasis lam ν h
  have hterm : ∀ m : Fin K, ∫ z, ‖hajekSummandVec lam ν h m z‖ ^ 2 ∂(ν m) =
      ∑ i : Fin (K * p), ∫ z, ⟪hajekSummandVec lam ν h m z, b i⟫ ^ 2 ∂(ν m) := fun m ↦ by
    have hm_vec := memLp_hajekSummandVec one_le_two ENNReal.ofNat_ne_top lam hh_mem m
    have hint_i := fun i : Fin (K * p) ↦ (((innerSL ℝ (b i)).comp_memLp' hm_vec).ae_eq
      (ae_of_all _ fun z ↦ real_inner_comm _ (b i))).integrable_sq
    rw [show (fun z ↦ ‖hajekSummandVec lam ν h m z‖ ^ 2) =
      fun z ↦ ∑ i : Fin (K * p), ⟪hajekSummandVec lam ν h m z, b i⟫ ^ 2 from funext fun z ↦ by
        rw [← b.sum_sq_inner_right]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm],
      integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [sq] using sum_integral_inner_hajekSummandVec_mul_eq hlam hh_mem i i

/-- Off-diagonal conditional-kernel second moment `∫ ‖condKernelRight ν h a b z‖² d(ν b)` is
bounded above by `(lam a * lam b)⁻¹` times the sum of eigenvalues of `multiSampleCovMatrix`. -/
theorem integral_norm_sq_condKernelRight_le_sum_eigenvalues {p K : ℕ} {lam : Fin K → ℝ}
    (hlam : ∀ m, 0 ≤ lam m) {a b : Fin K} (hab : a ≠ b) (ha : 0 < lam a) (hb : 0 < lam b)
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)] {h : E[p] → E[p] → E[p]}
    (hh_mem : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 2 ((ν k).prod (ν l))) :
    ∫ z, ‖condKernelRight ν h a b z‖ ^ 2 ∂(ν b) ≤
      (lam a * lam b)⁻¹ * ∑ i : Fin (K * p), multiSampleCovEigenvalues lam ν h i := by
  have hm_cond := memLp_condKernelRight hh_mem a b
  have hint_cond := (memLp_two_iff_integrable_sq_norm hm_cond.aestronglyMeasurable).1 hm_cond
  have hm_vec := memLp_hajekSummandVec one_le_two ENNReal.ofNat_ne_top lam hh_mem b
  have hint_vec := (memLp_two_iff_integrable_sq_norm hm_vec.aestronglyMeasurable).1 hm_vec
  have hprod_pos : 0 < lam a * lam b := mul_pos ha hb
  have hle1 : (lam a * lam b) * ∫ z, ‖condKernelRight ν h a b z‖ ^ 2 ∂(ν b) ≤
      ∫ z, ‖hajekSummandVec lam ν h b z‖ ^ 2 ∂(ν b) := by
    rw [← integral_const_mul]; refine integral_mono (hint_cond.const_mul _) hint_vec fun z ↦ ?_
    rw [show (lam a * lam b) * ‖condKernelRight ν h a b z‖ ^ 2 =
      ‖hajekSummandBlock lam ν h b z a‖ ^ 2 by
      rw [hajekSummandBlock_of_ne lam ν h hab z, norm_smul, mul_pow,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hprod_pos.le],
      hajekSummandVec_def, norm_stackEquiv_sq]
    exact Finset.single_le_sum (f := fun k : Fin K ↦ ‖hajekSummandBlock lam ν h b z k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
  have htotal := (hle1.trans (Finset.single_le_sum
    (f := fun m : Fin K ↦ ∫ z, ‖hajekSummandVec lam ν h m z‖ ^ 2 ∂(ν m))
    (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ b))).trans_eq
    (sum_integral_norm_sq_hajekSummandVec_eq_sum_eigenvalues hlam hh_mem)
  have hmul := mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr hprod_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hprod_pos.ne', one_mul] at hmul

end SpectralBounds

end Papers.arxiv_2403_16328

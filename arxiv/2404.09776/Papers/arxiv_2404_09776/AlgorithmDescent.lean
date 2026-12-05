module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Kangkang Deng, Hui Zhang, "A
   cut-and-project perspective for linearized Bregman iterations", arXiv:2404.09776,
   https://arxiv.org/abs/2404.09776, DOI: https://doi.org/10.1093/imanum/drag022. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09776.HalfspaceProjection

/-!
# Cut-and-Project Algorithm and Basic Descent Lemma

Section 3.3 of `arXiv:2404.09776`: Algorithm 1 ((3.17)), exact dual
step-size selection and equivalence with the Bregman projection `\Pi_{H_k}^{x*_k}(x_k)`,
existence of exact-dual-step trajectories, and Lemma 3.1 ((3.18) and
(3.19)) with `optSet f` monotonicity corollaries.

All declarations live strictly in `namespace Papers.arxiv_2404_09776` on canonical shared
`Mathlib`, `TauCeti`, and `PaperLib` carriers, using only standard Lean axioms.

## Main declarations

- **Algorithm 1**: `IsCutProjectSeq`, `IsExactDualStepSeq`,
  `mem_bregmanSubdiff_of_isCutProjectSeq`, `eq_gradient_fenchelConj_of_isCutProjectSeq`,
  `xStar_eq_sub_sum_range`, `xStar_eq_sub_sum`, `bregmanProj_eq_succ_of_isDualSol`,
  `exactDualStep`, `exactDualStepSeq`, `isCutProjectSeq_exactDualStepSeq`,
  `isExactDualStepSeq_exactDualStepSeq`, `exists_isCutProjectSeq_exactDualStep`.
- **Lemma 3.1**: `bregmanDist_eq_fenchelConj_add_sub`,
  `bregmanDist_succ_le_add_of_mem_cuttingHalfSpace`, `step_coeff_nonneg_of_mem_Icc`,
  `step_coeff_nonneg_of_mem_Ioc`, `step_coeff_pos_of_mem_Ioo`,
  `bregmanDist_succ_le_of_step_mem_Icc`, `bregmanDist_succ_le_of_step_mem_Ioc`,
  `bregmanDist_succ_le_of_isDualSol_or_eq`, `lembasic`.
- **Optimal-set descent corollaries**: `bregmanDist_succ_le_of_mem_optSet_isDualSol_or_eq`,
  `bregmanDist_succ_le_of_mem_optSet_step_mem_Ioc`,
  `bregmanDist_succ_le_of_mem_optSet_step_mem_Icc`, `bregmanDist_succ_le_of_mem_optSet`,
  `antitone_bregmanDist_of_mem_optSet`, `exists_pos_bregmanDist_descent_of_mem_optSet`.

## Source correspondence (`N-LBreI.tex`, Sec. 3.3, L468–535)

- Algorithm 1 & (3.17) (L476–493): `IsCutProjectSeq`,
  `IsExactDualStepSeq`, `bregmanProj_eq_succ_of_isDualSol`, `exactDualStepSeq`,
  `exists_isCutProjectSeq_exactDualStep`.
- Lemma 3.1, (3.18)–(3.19) (L498–535):
  `bregmanDist_eq_fenchelConj_add_sub`, `bregmanDist_succ_le_add_of_mem_cuttingHalfSpace`,
  `bregmanDist_succ_le_of_step_mem_Ioc`, `bregmanDist_succ_le_of_isDualSol_or_eq`, `lembasic`.
-/

public section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2404_09776

/-! ### Algorithm `ITS`: Iterative Cut-and-Project Scheme -/

section Algorithm1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Iterate sequence predicate for Algorithm `\ref{ITS}` (`\eqref{eq:iter:xkstar}`):
`x*₀ ∈ ∂ω(x₀)`, `x_{k+1} = ∇ω*(x*_k - t_k • ∇f(x_k))`, and
`x*_{k+1} = x*_k - t_k • ∇f(x_k)`. -/
@[expose] def IsCutProjectSeq (ω f : E → ℝ) (t : ℕ → ℝ) (x xStar : ℕ → E) : Prop :=
  xStar 0 ∈ bregmanSubdiff ω (x 0) ∧
    ∀ k : ℕ,
      x (k + 1) = gradient (fenchelConj ω) (xStar k - t k • gradient f (x k)) ∧
        xStar (k + 1) = xStar k - t k • gradient f (x k)

/-- Definitional unfolding of `IsCutProjectSeq`. -/
theorem isCutProjectSeq_def (ω f : E → ℝ) (t : ℕ → ℝ) (x xStar : ℕ → E) :
    IsCutProjectSeq ω f t x xStar =
      (xStar 0 ∈ bregmanSubdiff ω (x 0) ∧
        ∀ k : ℕ,
          x (k + 1) = gradient (fenchelConj ω) (xStar k - t k • gradient f (x k)) ∧
            xStar (k + 1) = xStar k - t k • gradient f (x k)) := rfl

/-- Characterization of `IsCutProjectSeq`. -/
@[simp, grind =]
theorem isCutProjectSeq_iff {ω f : E → ℝ} {t : ℕ → ℝ} {x xStar : ℕ → E} :
    IsCutProjectSeq ω f t x xStar ↔
      xStar 0 ∈ bregmanSubdiff ω (x 0) ∧
        ∀ k : ℕ,
          x (k + 1) = gradient (fenchelConj ω) (xStar k - t k • gradient f (x k)) ∧
            xStar (k + 1) = xStar k - t k • gradient f (x k) := Iff.rfl

/-- Initial subdifferential inclusion `x*₀ ∈ ∂ω(x₀)` from `IsCutProjectSeq`. -/
theorem IsCutProjectSeq.init {ω f : E → ℝ} {t : ℕ → ℝ} {x xStar : ℕ → E}
    (h : IsCutProjectSeq ω f t x xStar) : xStar 0 ∈ bregmanSubdiff ω (x 0) := h.1

/-- Primal update rule `x_{k+1} = ∇ω*(x*_k - t_k • ∇f(x_k))` from `IsCutProjectSeq`. -/
theorem IsCutProjectSeq.step_primal {ω f : E → ℝ} {t : ℕ → ℝ} {x xStar : ℕ → E}
    (h : IsCutProjectSeq ω f t x xStar) (k : ℕ) :
    x (k + 1) = gradient (fenchelConj ω) (xStar k - t k • gradient f (x k)) := (h.2 k).1

/-- Dual update rule `x*_{k+1} = x*_k - t_k • ∇f(x_k)` from `IsCutProjectSeq`. -/
theorem IsCutProjectSeq.step_dual {ω f : E → ℝ} {t : ℕ → ℝ} {x xStar : ℕ → E}
    (h : IsCutProjectSeq ω f t x xStar) (k : ℕ) :
    xStar (k + 1) = xStar k - t k • gradient f (x k) := (h.2 k).2

/-- Primal–dual link at successor indices: `x_{k+1} = ∇ω*(x*_{k+1})`. -/
theorem IsCutProjectSeq.step_primal_eq_gradient {ω f : E → ℝ} {t : ℕ → ℝ} {x xStar : ℕ → E}
    (h : IsCutProjectSeq ω f t x xStar) (k : ℕ) :
    x (k + 1) = gradient (fenchelConj ω) (xStar (k + 1)) := by
  rw [h.step_primal k, h.step_dual k]

/-- Cumulative dual iterate representation for any index `k`:
`x*_k = x*₀ - ∑ i ∈ Finset.range k, t_i • ∇f(x_i)`. -/
theorem xStar_eq_sub_sum_range {ω f : E → ℝ} {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) (k : ℕ) :
    xStar k = xStar 0 - ∑ i ∈ Finset.range k, t i • gradient f (x i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hseq.step_dual k, ih, Finset.sum_range_succ, sub_sub]

/-- Cumulative dual iterate representation `\eqref{eq:iter:xkstar}`:
`x*_{k+1} = x*₀ - ∑ i ∈ Finset.range (k + 1), t_i • ∇f(x_i)`. -/
theorem xStar_eq_sub_sum {ω f : E → ℝ} {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) (k : ℕ) :
    xStar (k + 1) = xStar 0 - ∑ i ∈ Finset.range (k + 1), t i • gradient f (x i) :=
  xStar_eq_sub_sum_range hseq (k + 1)

/-- Step-size predicate stating that every `t k` is an exact solution to the dual problem
`\eqref{D00}` at `(x k, xStar k)`. -/
@[expose] def IsExactDualStepSeq (ω : E → ℝ) (L : ℝ) (f : E → ℝ) (t : ℕ → ℝ)
    (x xStar : ℕ → E) : Prop :=
  ∀ k : ℕ, IsDualSol ω L f (x k) (xStar k) (t k)

/-- Definitional unfolding of `IsExactDualStepSeq`. -/
theorem isExactDualStepSeq_def (ω : E → ℝ) (L : ℝ) (f : E → ℝ) (t : ℕ → ℝ) (x xStar : ℕ → E) :
    IsExactDualStepSeq ω L f t x xStar =
      ∀ k : ℕ, IsDualSol ω L f (x k) (xStar k) (t k) := rfl

/-- Characterization of `IsExactDualStepSeq`. -/
@[simp, grind =]
theorem isExactDualStepSeq_iff {ω : E → ℝ} {L : ℝ} {f : E → ℝ} {t : ℕ → ℝ}
    {x xStar : ℕ → E} :
    IsExactDualStepSeq ω L f t x xStar ↔
      ∀ k : ℕ, IsDualSol ω L f (x k) (xStar k) (t k) := Iff.rfl

/-- Extract `IsDualSol` at step `k` from `IsExactDualStepSeq`. -/
theorem IsExactDualStepSeq.isDualSol {ω : E → ℝ} {L : ℝ} {f : E → ℝ} {t : ℕ → ℝ}
    {x xStar : ℕ → E} (h : IsExactDualStepSeq ω L f t x xStar) (k : ℕ) :
    IsDualSol ω L f (x k) (xStar k) (t k) := h k

/-- Positivity `0 < t k` from `IsExactDualStepSeq`. -/
theorem IsExactDualStepSeq.pos {ω : E → ℝ} {L : ℝ} {f : E → ℝ} {t : ℕ → ℝ}
    {x xStar : ℕ → E} (h : IsExactDualStepSeq ω L f t x xStar) (k : ℕ) : 0 < t k :=
  (h k).pos

/-- At any stationary point `∇f(x) = 0`, `dualObj` is constant, so every positive step size is
an exact dual solution `IsDualSol`. -/
theorem isDualSol_of_gradient_eq_zero {L : ℝ} {ω f : E → ℝ} {x xStar : E}
    (hgrad : gradient f x = 0) {tHat : ℝ} (ht : 0 < tHat) :
    IsDualSol ω L f x xStar tHat := by
  refine ⟨ht, fun s _ ↦ ?_⟩
  change dualObj ω L f x xStar tHat ≤ dualObj ω L f x xStar s
  simp [dualObj_apply, dualBeta_apply, hgrad]

end Algorithm1

section FiniteDimAlgorithm1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every iterate pair `(x k, xStar k)` generated by Algorithm `\ref{ITS}` satisfies
`x*_k ∈ ∂ω(x_k)`. -/
theorem mem_bregmanSubdiff_of_isCutProjectSeq {μ : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) (k : ℕ) :
    xStar k ∈ bregmanSubdiff ω (x k) := by
  cases k with
  | zero => exact hseq.init
  | succ k =>
    rw [hseq.step_primal k, hseq.step_dual k]
    exact mem_bregmanSubdiff_gradient_fenchelConj hμ hω (xStar k - t k • gradient f (x k))

/-- Every iterate pair `(x k, xStar k)` generated by Algorithm `\ref{ITS}` satisfies
`x_k = ∇ω*(x*_k)`. -/
theorem eq_gradient_fenchelConj_of_isCutProjectSeq {μ : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) (k : ℕ) :
    x k = gradient (fenchelConj ω) (xStar k) :=
  eq_gradient_fenchelConj_of_mem_bregmanSubdiff hμ hω
    (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq k)

/-- Whenever `t k` is an exact dual solution (`IsDualSol ω L f (x k) (xStar k) (t k)`), the
primal iterate `x (k + 1)` in Algorithm `\ref{ITS}` coincides with the Bregman projection
`\Pi_{H_k}^{x*_k}(x_k)` (including when `∇f(x_k) = 0`). -/
theorem bregmanProj_eq_succ_of_isDualSol {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {L : ℝ} {f : E → ℝ} {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) {k : ℕ}
    (htHat : IsDualSol ω L f (x k) (xStar k) (t k)) :
    x (k + 1) = bregmanProj ω (cuttingHalfSpace L f (x k)) (x k) (xStar k) := by
  rw [hseq.step_primal k]
  exact (bregmanProj_cuttingHalfSpace_eq_of_isDualSol_aux hμ hω
    (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq k) htHat).symm

/-- Bregman projection identity along an entire exact-dual-step trajectory. -/
theorem bregmanProj_eq_succ_of_isExactDualStepSeq {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {L : ℝ} {f : E → ℝ} {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) (hdual : IsExactDualStepSeq ω L f t x xStar)
    (k : ℕ) :
    x (k + 1) = bregmanProj ω (cuttingHalfSpace L f (x k)) (x k) (xStar k) :=
  bregmanProj_eq_succ_of_isDualSol hμ hω hseq (hdual k)

end FiniteDimAlgorithm1

/-! ### Exact Dual Step Trajectory Construction -/

section ExactDualTrajectory

/-- Canonical single-step exact dual step-size choice: `μ / L` when `∇f(x) = 0`, and
`Classical.epsilon (IsDualSol ω L f x xStar)` otherwise. -/
@[expose] noncomputable def exactDualStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (μ L : ℝ) (ω f : E → ℝ) (x xStar : E) : ℝ :=
  @ite ℝ (gradient f x = 0) (Classical.propDecidable _) (μ / L)
    (Classical.epsilon (IsDualSol ω L f x xStar))

/-- Definitional unfolding of `exactDualStep`. -/
theorem exactDualStep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (μ L : ℝ) (ω f : E → ℝ) (x xStar : E) :
    exactDualStep μ L ω f x xStar =
      @ite ℝ (gradient f x = 0) (Classical.propDecidable _) (μ / L)
        (Classical.epsilon (IsDualSol ω L f x xStar)) := rfl

/-- At a stationary point `∇f(x) = 0`, `exactDualStep` returns `μ / L`. -/
theorem exactDualStep_of_gradient_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (μ L : ℝ) (ω f : E → ℝ) {x : E} (xStar : E)
    (hgrad : gradient f x = 0) : exactDualStep μ L ω f x xStar = μ / L := by
  classical
  rw [exactDualStep_def]
  exact ite_eq_left_iff.mpr fun hc ↦ absurd hgrad hc

/-- At a non-stationary point `∇f(x) ≠ 0`, `exactDualStep` returns
`Classical.epsilon (IsDualSol ω L f x xStar)`. -/
theorem exactDualStep_of_gradient_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (μ L : ℝ) (ω f : E → ℝ) {x : E} (xStar : E)
    (hgrad : gradient f x ≠ 0) :
    exactDualStep μ L ω f x xStar = Classical.epsilon (IsDualSol ω L f x xStar) := by
  classical
  rw [exactDualStep_def]
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hgrad

/-- Whenever `0 < μ`, `StrongConvexOn univ μ ω`, `0 < L`, and `xStar ∈ ∂ω(x)`,
`exactDualStep μ L ω f x xStar` satisfies `IsDualSol`. -/
theorem isDualSol_exactDualStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {μ L : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hL : 0 < L) (f : E → ℝ) {x xStar : E}
    (hx : xStar ∈ bregmanSubdiff ω x) :
    IsDualSol ω L f x xStar (exactDualStep μ L ω f x xStar) := by
  by_cases hgrad : gradient f x = 0
  · rw [exactDualStep_of_gradient_eq_zero μ L ω f xStar hgrad]
    exact isDualSol_of_gradient_eq_zero hgrad (div_pos hμ hL)
  · rw [exactDualStep_of_gradient_ne_zero μ L ω f xStar hgrad]
    exact Classical.epsilon_spec (exists_dualMin_Ioi hμ hω hL hx hgrad)

/-- Canonical Algorithm `\ref{ITS}` trajectory `(t, x, xStar)` initialized at `(x₀, xStar₀)`
with exact dual step sizes (`t_k = μ / L` when `∇f(x_k) = 0`). -/
@[expose] noncomputable def exactDualStepSeq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (μ L : ℝ) (ω f : E → ℝ) (x₀ xStar₀ : E) :
    (ℕ → ℝ) × (ℕ → E) × (ℕ → E) :=
  let state : ℕ → E × E :=
    Nat.rec (x₀, xStar₀) fun _ p ↦
      let s := exactDualStep μ L ω f p.1 p.2
      (gradient (fenchelConj ω) (p.2 - s • gradient f p.1), p.2 - s • gradient f p.1)
  (fun k ↦ exactDualStep μ L ω f (state k).1 (state k).2,
    fun k ↦ (state k).1, fun k ↦ (state k).2)

/-- Initial primal iterate of `exactDualStepSeq`. -/
@[simp, grind =]
theorem exactDualStepSeq_init_primal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (μ L : ℝ) (ω f : E → ℝ) (x₀ xStar₀ : E) :
    (exactDualStepSeq μ L ω f x₀ xStar₀).2.1 0 = x₀ := rfl

/-- Initial dual iterate of `exactDualStepSeq`. -/
@[simp, grind =]
theorem exactDualStepSeq_init_dual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (μ L : ℝ) (ω f : E → ℝ) (x₀ xStar₀ : E) :
    (exactDualStepSeq μ L ω f x₀ xStar₀).2.2 0 = xStar₀ := rfl

/-- Step-size relation of `exactDualStepSeq`. -/
theorem exactDualStepSeq_step_t {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (μ L : ℝ) (ω f : E → ℝ) (x₀ xStar₀ : E) (k : ℕ) :
    (exactDualStepSeq μ L ω f x₀ xStar₀).1 k =
      exactDualStep μ L ω f ((exactDualStepSeq μ L ω f x₀ xStar₀).2.1 k)
        ((exactDualStepSeq μ L ω f x₀ xStar₀).2.2 k) := rfl

/-- Primal successor update of `exactDualStepSeq`. -/
theorem exactDualStepSeq_step_primal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (μ L : ℝ) (ω f : E → ℝ) (x₀ xStar₀ : E)
    (k : ℕ) :
    (exactDualStepSeq μ L ω f x₀ xStar₀).2.1 (k + 1) =
      gradient (fenchelConj ω)
        ((exactDualStepSeq μ L ω f x₀ xStar₀).2.2 k -
          (exactDualStepSeq μ L ω f x₀ xStar₀).1 k •
            gradient f ((exactDualStepSeq μ L ω f x₀ xStar₀).2.1 k)) := rfl

/-- Dual successor update of `exactDualStepSeq`. -/
theorem exactDualStepSeq_step_dual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (μ L : ℝ) (ω f : E → ℝ) (x₀ xStar₀ : E)
    (k : ℕ) :
    (exactDualStepSeq μ L ω f x₀ xStar₀).2.2 (k + 1) =
      (exactDualStepSeq μ L ω f x₀ xStar₀).2.2 k -
        (exactDualStepSeq μ L ω f x₀ xStar₀).1 k •
          gradient f ((exactDualStepSeq μ L ω f x₀ xStar₀).2.1 k) := rfl

/-- `exactDualStepSeq` satisfies `IsCutProjectSeq` whenever `xStar₀ ∈ ∂ω(x₀)`. -/
theorem isCutProjectSeq_exactDualStepSeq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (μ L : ℝ) {ω f : E → ℝ} {x₀ xStar₀ : E}
    (hx₀ : xStar₀ ∈ bregmanSubdiff ω x₀) :
    let seq := exactDualStepSeq μ L ω f x₀ xStar₀
    IsCutProjectSeq ω f seq.1 seq.2.1 seq.2.2 :=
  ⟨hx₀, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- `exactDualStepSeq` satisfies `IsExactDualStepSeq` under `0 < μ`, `StrongConvexOn univ μ ω`,
`0 < L`, and `xStar₀ ∈ ∂ω(x₀)`. -/
theorem isExactDualStepSeq_exactDualStepSeq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {μ L : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hL : 0 < L) (f : E → ℝ) {x₀ xStar₀ : E}
    (hx₀ : xStar₀ ∈ bregmanSubdiff ω x₀) :
    let seq := exactDualStepSeq μ L ω f x₀ xStar₀
    IsExactDualStepSeq ω L f seq.1 seq.2.1 seq.2.2 := fun k ↦
  isDualSol_exactDualStep hμ hω hL f
    (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω
      (isCutProjectSeq_exactDualStepSeq μ L hx₀) k)

/-- Existence of an Algorithm `\ref{ITS}` trajectory with exact dual step sizes from any valid
initialization `xStar₀ ∈ ∂ω(x₀)`. -/
theorem exists_isCutProjectSeq_exactDualStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {μ L : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hL : 0 < L) (f : E → ℝ) {x₀ xStar₀ : E}
    (hx₀ : xStar₀ ∈ bregmanSubdiff ω x₀) :
    ∃ (t : ℕ → ℝ) (x xStar : ℕ → E),
      x 0 = x₀ ∧ xStar 0 = xStar₀ ∧ IsCutProjectSeq ω f t x xStar ∧
        ∀ k : ℕ, IsDualSol ω L f (x k) (xStar k) (t k) :=
  let seq := exactDualStepSeq μ L ω f x₀ xStar₀
  ⟨seq.1, seq.2.1, seq.2.2, rfl, rfl, isCutProjectSeq_exactDualStepSeq μ L hx₀,
    isExactDualStepSeq_exactDualStepSeq hμ hω hL f hx₀⟩

end ExactDualTrajectory

/-! ### Lemma `lembasic`: Basic Descent Lemma -/

section BasicDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Subgradient–conjugate expansion of the Bregman distance:
`D_ω^{x*}(y, x) = ω*(x*) - ⟪x*, y⟫ + ω(y)` whenever `x* ∈ ∂ω(x)`. -/
theorem bregmanDist_eq_fenchelConj_add_sub {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {x xStar : E} (hx : xStar ∈ bregmanSubdiff ω x)
    (y : E) :
    bregmanDist ω xStar y x = fenchelConj ω xStar - ⟪xStar, y⟫_ℝ + ω y := by
  have hfy : ω x + fenchelConj ω xStar = ⟪x, xStar⟫_ℝ :=
    ((fenchelYoung_tfae_of_strongConvexOn hμ hω x xStar).out 1 2).mpr hx
  have hc : ⟪xStar, x⟫_ℝ = ⟪x, xStar⟫_ℝ := real_inner_comm x xStar
  rw [bregmanDist_apply, inner_sub_right]
  linarith

private lemma dualObj_le_fenchelConj_add {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (L : ℝ) (f : E → ℝ) {x xStar : E}
    (hx : xStar ∈ bregmanSubdiff ω x) (s : ℝ) :
    dualObj ω L f x xStar s ≤
      fenchelConj ω xStar + (s ^ 2 / (2 * μ) - s / L) * ‖gradient f x‖ ^ 2 := by
  have hconj := isGradientLipschitz_fenchelConj_of_strongConvexOn hμ hω
  have hquad := hconj.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq xStar
    (xStar - s • gradient f x)
  have hgrad : gradient (fenchelConj ω) xStar = x :=
    (eq_gradient_fenchelConj_of_mem_bregmanSubdiff hμ hω hx).symm
  have hdiff : xStar - s • gradient f x - xStar = -(s • gradient f x) := by abel
  rw [hgrad, hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at hquad
  have hc : ⟪x, gradient f x⟫_ℝ = ⟪gradient f x, x⟫_ℝ := real_inner_comm (gradient f x) x
  have hμne : μ ≠ 0 := hμ.ne'
  have hcoef : (1 / μ) / 2 * (s ^ 2 * ‖gradient f x‖ ^ 2) =
      s ^ 2 / (2 * μ) * ‖gradient f x‖ ^ 2 := by
    field_simp
  rw [hc, hcoef] at hquad
  have hbeta : s * dualBeta L f x = s * ⟪gradient f x, x⟫_ℝ - s / L * ‖gradient f x‖ ^ 2 := by
    rw [dualBeta_apply]; ring
  have hdist : (s ^ 2 / (2 * μ) - s / L) * ‖gradient f x‖ ^ 2 =
      s ^ 2 / (2 * μ) * ‖gradient f x‖ ^ 2 - s / L * ‖gradient f x‖ ^ 2 := by
    ring
  rw [dualObj_apply, hbeta, hdist]
  linarith

private lemma bregmanDist_succ_le_dualObj_sub_add {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {L : ℝ} {f : E → ℝ} {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) {k : ℕ} (htk : 0 ≤ t k) {y : E}
    (hy : y ∈ cuttingHalfSpace L f (x k)) :
    bregmanDist ω (xStar (k + 1)) y (x (k + 1)) ≤
      dualObj ω L f (x k) (xStar k) (t k) - ⟪xStar k, y⟫_ℝ + ω y := by
  have hsucc := mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq (k + 1)
  rw [bregmanDist_eq_fenchelConj_add_sub hμ hω hsucc y, hseq.step_dual k,
    inner_sub_left, real_inner_smul_left]
  have hhy := mul_le_mul_of_nonneg_left (mem_cuttingHalfSpace_iff_inner_le_dualBeta.mp hy) htk
  rw [dualObj_apply]
  linarith

/-- General parameterized one-step Bregman distance bound for any `y ∈ cuttingHalfSpace L f (x k)`
and `0 ≤ t k`. -/
theorem bregmanDist_succ_le_add_of_mem_cuttingHalfSpace {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {L : ℝ} {f : E → ℝ} {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) {k : ℕ} (htk : 0 ≤ t k) {y : E}
    (hy : y ∈ cuttingHalfSpace L f (x k)) :
    bregmanDist ω (xStar (k + 1)) y (x (k + 1)) ≤
      bregmanDist ω (xStar k) y (x k) +
        ((t k) ^ 2 / (2 * μ) - t k / L) * ‖gradient f (x k)‖ ^ 2 := by
  have hxk := mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq k
  have h1 := bregmanDist_succ_le_dualObj_sub_add hμ hω hseq htk hy
  have h2 := dualObj_le_fenchelConj_add hμ hω L f hxk (t k)
  have h3 := bregmanDist_eq_fenchelConj_add_sub hμ hω hxk y
  linarith

/-- Nonnegativity of the step-size descent factor `s / L - s^2 / (2 * μ)` on
`Set.Icc 0 (2 * μ / L)`. -/
theorem step_coeff_nonneg_of_mem_Icc {μ L s : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hs : s ∈ Set.Icc 0 (2 * μ / L)) : 0 ≤ s / L - s ^ 2 / (2 * μ) := by
  have hs_le : s * L ≤ 2 * μ := (le_div_iff₀ hL).mp hs.2
  have hfac : s / L - s ^ 2 / (2 * μ) = s * (2 * μ - s * L) / (2 * μ * L) := by
    have hμne : μ ≠ 0 := hμ.ne'
    have hLne : L ≠ 0 := hL.ne'
    field_simp
  rw [hfac]
  exact div_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs_le)) (by positivity)

/-- Nonnegativity of the step-size descent factor `s / L - s^2 / (2 * μ)` on
`Set.Ioc 0 (2 * μ / L)`. -/
theorem step_coeff_nonneg_of_mem_Ioc {μ L s : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hs : s ∈ Set.Ioc 0 (2 * μ / L)) : 0 ≤ s / L - s ^ 2 / (2 * μ) :=
  step_coeff_nonneg_of_mem_Icc hμ hL (Ioc_subset_Icc_self hs)

/-- Strict positivity of the step-size descent factor `s / L - s^2 / (2 * μ)` on
`Set.Ioo 0 (2 * μ / L)`. -/
theorem step_coeff_pos_of_mem_Ioo {μ L s : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hs : s ∈ Set.Ioo 0 (2 * μ / L)) : 0 < s / L - s ^ 2 / (2 * μ) := by
  have hs_lt : s * L < 2 * μ := (lt_div_iff₀ hL).mp hs.2
  have hfac : s / L - s ^ 2 / (2 * μ) = s * (2 * μ - s * L) / (2 * μ * L) := by
    have hμne : μ ≠ 0 := hμ.ne'
    have hLne : L ≠ 0 := hL.ne'
    field_simp
  rw [hfac]
  exact div_pos (mul_pos hs.1 (sub_pos.mpr hs_lt)) (by positivity)

/-- Basic descent inequality `\eqref{desc2}` for `t k ∈ Set.Icc 0 (2 * μ / L)`. -/
theorem bregmanDist_succ_le_of_step_mem_Icc {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) {k : ℕ} (htk : t k ∈ Set.Icc 0 (2 * μ / L))
    {y : E} (hy : y ∈ cuttingHalfSpace L f (x k)) :
    bregmanDist ω (xStar (k + 1)) y (x (k + 1)) ≤
      bregmanDist ω (xStar k) y (x k) -
        (t k / L - (t k) ^ 2 / (2 * μ)) * ‖gradient f (x k)‖ ^ 2 := by
  have h := bregmanDist_succ_le_add_of_mem_cuttingHalfSpace hμ hω hseq htk.1 hy
  linarith [show ((t k) ^ 2 / (2 * μ) - t k / L) * ‖gradient f (x k)‖ ^ 2 =
    -((t k / L - (t k) ^ 2 / (2 * μ)) * ‖gradient f (x k)‖ ^ 2) by ring]

/-- Basic descent inequality `\eqref{desc2}` for `t k ∈ Set.Ioc 0 (2 * μ / L)`, together with
nonnegativity of `t k / L - (t k)^2 / (2 * μ)`. -/
theorem bregmanDist_succ_le_of_step_mem_Ioc {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hL : 0 < L) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) {k : ℕ} (htk : t k ∈ Set.Ioc 0 (2 * μ / L))
    {y : E} (hy : y ∈ cuttingHalfSpace L f (x k)) :
    bregmanDist ω (xStar (k + 1)) y (x (k + 1)) ≤
      bregmanDist ω (xStar k) y (x k) -
        (t k / L - (t k) ^ 2 / (2 * μ)) * ‖gradient f (x k)‖ ^ 2 ∧
      0 ≤ t k / L - (t k) ^ 2 / (2 * μ) :=
  ⟨bregmanDist_succ_le_of_step_mem_Icc hμ hω hseq (Ioc_subset_Icc_self htk) hy,
    step_coeff_nonneg_of_mem_Ioc hμ hL htk⟩

/-- Basic descent inequality `\eqref{desc1}`: if `t k` is an exact dual solution (`IsDualSol`)
or equals `μ / L`, then for every `y ∈ cuttingHalfSpace L f (x k)`,
`D_ω^{x*_{k+1}}(y, x_{k+1}) ≤ D_ω^{x*_k}(y, x_k) - μ / (2 * L^2) * ‖∇f(x_k)‖^2`. -/
theorem bregmanDist_succ_le_of_isDualSol_or_eq {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hL : 0 < L) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) {k : ℕ}
    (htk : IsDualSol ω L f (x k) (xStar k) (t k) ∨ t k = μ / L)
    {y : E} (hy : y ∈ cuttingHalfSpace L f (x k)) :
    bregmanDist ω (xStar (k + 1)) y (x (k + 1)) ≤
      bregmanDist ω (xStar k) y (x k) - μ / (2 * L ^ 2) * ‖gradient f (x k)‖ ^ 2 := by
  have hμne : μ ≠ 0 := hμ.ne'
  have hLne : L ≠ 0 := hL.ne'
  have hcoef : (μ / L) ^ 2 / (2 * μ) - (μ / L) / L = -(μ / (2 * L ^ 2)) := by
    field_simp; ring
  rcases htk with htHat | hteq
  · have hxk := mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq k
    have h1 := bregmanDist_succ_le_dualObj_sub_add hμ hω hseq htHat.pos.le hy
    have hmin : dualObj ω L f (x k) (xStar k) (t k) ≤
        dualObj ω L f (x k) (xStar k) (μ / L) :=
      (htHat.isMinOn_univ hμ hω) (mem_univ (μ / L))
    have h2 := dualObj_le_fenchelConj_add hμ hω L f hxk (μ / L)
    have h3 := bregmanDist_eq_fenchelConj_add_sub hμ hω hxk y
    rw [hcoef] at h2
    linarith
  · have h := bregmanDist_succ_le_add_of_mem_cuttingHalfSpace hμ hω hseq
      (hteq ▸ div_nonneg hμ.le hL.le) hy
    rw [hteq, hcoef] at h
    linarith

/-- **Lemma `lembasic` (Basic descent lemma, `\eqref{desc1}`–`\eqref{desc2}`)**: combines the
exact-dual / `μ / L` descent inequality `\eqref{desc1}` and the `(0, 2 * μ / L]` descent
inequality `\eqref{desc2}` on `cuttingHalfSpace L f (x k)`. -/
theorem lembasic {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hL : 0 < L) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) (k : ℕ) :
    ((IsDualSol ω L f (x k) (xStar k) (t k) ∨ t k = μ / L) →
      ∀ y ∈ cuttingHalfSpace L f (x k),
        bregmanDist ω (xStar (k + 1)) y (x (k + 1)) ≤
          bregmanDist ω (xStar k) y (x k) - μ / (2 * L ^ 2) * ‖gradient f (x k)‖ ^ 2) ∧
    (t k ∈ Set.Ioc 0 (2 * μ / L) →
      ∀ y ∈ cuttingHalfSpace L f (x k),
        bregmanDist ω (xStar (k + 1)) y (x (k + 1)) ≤
          bregmanDist ω (xStar k) y (x k) -
            (t k / L - (t k) ^ 2 / (2 * μ)) * ‖gradient f (x k)‖ ^ 2 ∧
          0 ≤ t k / L - (t k) ^ 2 / (2 * μ)) :=
  ⟨fun htk _ hy ↦ bregmanDist_succ_le_of_isDualSol_or_eq hμ hω hL hseq htk hy,
    fun htk _ hy ↦ bregmanDist_succ_le_of_step_mem_Ioc hμ hω hL hseq htk hy⟩

end BasicDescent

/-! ### Optimal-Set Descent Corollaries -/

section OptSetDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Optimal-set specialization of `\eqref{desc1}` via `optSet_subset_cuttingHalfSpace`. -/
theorem bregmanDist_succ_le_of_mem_optSet_isDualSol_or_eq {μ L : ℝ} {ω f : E → ℝ}
    (hμ : 0 < μ) (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) {k : ℕ}
    (htk : IsDualSol ω L f (x k) (xStar k) (t k) ∨ t k = μ / L)
    {y : E} (hy : y ∈ optSet f) :
    bregmanDist ω (xStar (k + 1)) y (x (k + 1)) ≤
      bregmanDist ω (xStar k) y (x k) - μ / (2 * L ^ 2) * ‖gradient f (x k)‖ ^ 2 :=
  bregmanDist_succ_le_of_isDualSol_or_eq hμ hω hL.pos hseq htk
    (optSet_subset_cuttingHalfSpace hf hL (x k) hy)

/-- Optimal-set specialization of `\eqref{desc2}` for `t k ∈ Set.Ioc 0 (2 * μ / L)`. -/
theorem bregmanDist_succ_le_of_mem_optSet_step_mem_Ioc {μ L : ℝ} {ω f : E → ℝ}
    (hμ : 0 < μ) (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) {k : ℕ} (htk : t k ∈ Set.Ioc 0 (2 * μ / L))
    {y : E} (hy : y ∈ optSet f) :
    bregmanDist ω (xStar (k + 1)) y (x (k + 1)) ≤
      bregmanDist ω (xStar k) y (x k) -
        (t k / L - (t k) ^ 2 / (2 * μ)) * ‖gradient f (x k)‖ ^ 2 :=
  (bregmanDist_succ_le_of_step_mem_Ioc hμ hω hL.pos hseq htk
    (optSet_subset_cuttingHalfSpace hf hL (x k) hy)).1

/-- One-step non-increase of `bregmanDist` to `y ∈ optSet f` for `t k ∈ Set.Icc 0 (2 * μ / L)`. -/
theorem bregmanDist_succ_le_of_mem_optSet_step_mem_Icc {μ L : ℝ} {ω f : E → ℝ}
    (hμ : 0 < μ) (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) {k : ℕ} (htk : t k ∈ Set.Icc 0 (2 * μ / L))
    {y : E} (hy : y ∈ optSet f) :
    bregmanDist ω (xStar (k + 1)) y (x (k + 1)) ≤ bregmanDist ω (xStar k) y (x k) := by
  have h := bregmanDist_succ_le_of_step_mem_Icc hμ hω hseq htk
    (optSet_subset_cuttingHalfSpace hf hL (x k) hy)
  have hnonneg : 0 ≤ (t k / L - (t k) ^ 2 / (2 * μ)) * ‖gradient f (x k)‖ ^ 2 :=
    mul_nonneg (step_coeff_nonneg_of_mem_Icc hμ hL.pos htk) (sq_nonneg _)
  linarith

/-- One-step non-increase of `bregmanDist` to `y ∈ optSet f` whenever `t k` is an exact dual
solution or lies in `Set.Icc 0 (2 * μ / L)`. -/
theorem bregmanDist_succ_le_of_mem_optSet {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) {k : ℕ}
    (htk : IsDualSol ω L f (x k) (xStar k) (t k) ∨ t k ∈ Set.Icc 0 (2 * μ / L))
    {y : E} (hy : y ∈ optSet f) :
    bregmanDist ω (xStar (k + 1)) y (x (k + 1)) ≤ bregmanDist ω (xStar k) y (x k) := by
  rcases htk with htHat | hIcc
  · have h := bregmanDist_succ_le_of_mem_optSet_isDualSol_or_eq hμ hω hf hL hseq
      (Or.inl htHat) hy
    have hnonneg : 0 ≤ μ / (2 * L ^ 2) * ‖gradient f (x k)‖ ^ 2 := by positivity
    linarith
  · exact bregmanDist_succ_le_of_mem_optSet_step_mem_Icc hμ hω hf hL hseq hIcc hy

/-- Monotone non-increase (`Antitone`) of `k ↦ D_ω^{x*_k}(y, x_k)` for every `y ∈ optSet f`
whenever each step size is an exact dual solution or lies in `Set.Icc 0 (2 * μ / L)`. -/
theorem antitone_bregmanDist_of_mem_optSet {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar)
    (hstep : ∀ k : ℕ, IsDualSol ω L f (x k) (xStar k) (t k) ∨ t k ∈ Set.Icc 0 (2 * μ / L))
    {y : E} (hy : y ∈ optSet f) :
    Antitone fun k : ℕ ↦ bregmanDist ω (xStar k) y (x k) :=
  antitone_nat_of_succ_le fun k ↦
    bregmanDist_succ_le_of_mem_optSet hμ hω hf hL hseq (hstep k) hy

/-- Uniform positive descent constant `δ > 0` for Algorithm `\ref{ITS}` under either exact dual
steps or a constant step size in `(0, 2 * μ / L)`:
`δ * ‖∇f(x_k)‖^2 ≤ D_ω^{x*_k}(y, x_k) - D_ω^{x*_{k+1}}(y, x_{k+1})` for all `y ∈ optSet f`. -/
theorem exists_pos_bregmanDist_descent_of_mem_optSet {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar)
    (hstep : IsExactDualStepSeq ω L f t x xStar ∨
      ∃ c ∈ Set.Ioo 0 (2 * μ / L), ∀ k : ℕ, t k = c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ optSet f, ∀ k : ℕ,
      δ * ‖gradient f (x k)‖ ^ 2 ≤
        bregmanDist ω (xStar k) y (x k) - bregmanDist ω (xStar (k + 1)) y (x (k + 1)) := by
  rcases hstep with hdual | ⟨c, hc, htc⟩
  · refine ⟨μ / (2 * L ^ 2), by have hLp := hL.pos; positivity, fun y hy k ↦ ?_⟩
    linarith [bregmanDist_succ_le_of_mem_optSet_isDualSol_or_eq hμ hω hf hL hseq
      (Or.inl (hdual k)) hy]
  · refine ⟨c / L - c ^ 2 / (2 * μ), step_coeff_pos_of_mem_Ioo hμ hL.pos hc, fun y hy k ↦ ?_⟩
    have hmem : t k ∈ Set.Ioc 0 (2 * μ / L) := by
      rw [htc k]
      exact Ioo_subset_Ioc_self hc
    have hdesc := bregmanDist_succ_le_of_mem_optSet_step_mem_Ioc hμ hω hf hL hseq hmem hy
    rw [htc k] at hdesc
    linarith

end OptSetDescent

end Papers.arxiv_2404_09776

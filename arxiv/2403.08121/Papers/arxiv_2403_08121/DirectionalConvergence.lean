module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Early
   Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations",
   arXiv:2403.08121 (v1), https://arxiv.org/abs/2403.08121. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08121.NCFConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Early Directional Convergence of Small-Initialization Gradient Flow (Theorem 1)

Formalization of early directional convergence for small-initialization empirical-loss gradient
flow in deep homogeneous neural networks ($L > 2$) from Akshay Kumar and Jarvis Haupt,
*"Early Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations"*,
`arXiv:2403.08121v1` (2025), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Empirical-loss regularity & adjoint formula**: `differentiable_empiricalLoss`,
   `gradient_empiricalLoss_eq_sum`, `gradient_empiricalLoss_eq_adjoint`,
   `locallyLipschitz_grad_empiricalLoss`, `lipschitz_netJacobian_on_closedBall`, and
   `lipschitz_lossDerivVec_on_closedBall`.
2. **Time-scale rescaling & Grönwall closeness**: `rescaled_empirical_flow_hasDerivWithinAt` and
   `rescaled_flow_closeness_and_existence` (proving uniform $\varepsilon$-closeness on
   $[0, T_\varepsilon]$ and unique local forward existence of the empirical-loss flow on
   $[0, T_\varepsilon / \delta^{L - 2}]$ via `ODE.exists_globalForwardODESol_or_compact_exit`).
3. **Main Theorem (`thm_align_init`) & specializations**: `thm_align_init`,
   `thm_align_init_exists`, `thm_align_init_squareLoss`, and `thm_align_init_logisticLoss`.
4. **Concrete multi-dimensional Squared-ReLU non-vacuity witness**:
   `exists_nonvacuous_squared_relu_thm_align_init` exhibiting a 2-layer width-2 Squared-ReLU
   network ($L = 3 > 2$) on non-collinear data with `squareLoss` and unit initialization.

## Source correspondence

- Problem setup & gradient flow (`main.tex`, lines 125–135):
  `\label{loss_gn}`, `\label{gf_upd_gen}` (`gradient_empiricalLoss_eq_sum`,
  `gradient_empiricalLoss_eq_adjoint`, `locallyLipschitz_grad_empiricalLoss`).
- Main result (`main.tex`, lines 150–165, 171): `\label{thm_align_init}`, `\label{const_ncf_thm}`
  (`thm_align_init`, `thm_align_init_exists`, `thm_align_init_squareLoss`,
  `thm_align_init_logisticLoss`).
- Proof of Theorem 1 (`main.tex`, lines 938–1111):
  `rescaled_empirical_flow_hasDerivWithinAt`, `rescaled_flow_closeness_and_existence`,
  `thm_align_init`.

## Formalization Notes

None for the theorem statements; in the proof of Case $\mathbf{u}(t) \to \mathbf{0}$ at
`main.tex:947`, the uniform trajectory bound $B_\varepsilon$ on $[0, T_\varepsilon]$ is taken as
$1 = \|\mathbf{w}_0\|_2 \ge \|\mathbf{u}(t)\|_2$ (antitone norm via `lemma_ncf_convg_global`)
rather than $\varepsilon$ (since $\|\mathbf{u}(0)\|_2 = 1$).
-/

public section

open Filter Set MeasureTheory
open scoped Topology NNReal Pointwise InnerProductSpace Matrix Interval

namespace Papers.arxiv_2403_08121

/-! ### 1. Empirical-Loss Regularity, Gradient Formula, and Local Lipschitz Bounds -/

section EmpiricalLossRegularity

private lemma locallyLipschitz_sum {E F ι : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup F] (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, LocallyLipschitz (f i)) :
    LocallyLipschitz (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LipschitzWith.const (0 : F)).locallyLipschitz
  | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      intro x
      obtain ⟨Ka, Ua, hUa, haL⟩ := hf a (Finset.mem_insert_self a t) x
      obtain ⟨Kt, Ut, hUt, htL⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) x
      exact ⟨Ka + Kt, Ua ∩ Ut, Filter.inter_mem hUa hUt,
        (haL.mono inter_subset_left).add (htL.mono inter_subset_right)⟩

private lemma locallyLipschitz_smul_real {E F : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} {g : E → F}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x • g x) := by
  intro x
  obtain ⟨Kf, Uf, hUf, hflip⟩ := hf x
  obtain ⟨Kg, Ug, hUg, hglip⟩ := hg x
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hUf hUg)
  let Mf : ℝ≥0 := ‖f x‖₊ + Kf * ⟨r, hr.le⟩
  let Mg : ℝ≥0 := ‖g x‖₊ + Kg * ⟨r, hr.le⟩
  refine ⟨Kf * Mg + Mf * Kg, Metric.ball x r, Metric.ball_mem_nhds x hr, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y hy z hz
  have hyU := hsub hy
  have hzU := hsub hz
  have hfyz : ‖f y - f z‖ ≤ (Kf : ℝ) * dist y z := by
    simpa [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp hflip) y hyU.1 z hzU.1
  have hgyz : ‖g y - g z‖ ≤ (Kg : ℝ) * dist y z := by
    simpa [dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.mp hglip) y hyU.2 z hzU.2
  have hgy : ‖g y‖ ≤ (Mg : ℝ) := by
    have h1 : ‖g y - g x‖ ≤ (Kg : ℝ) * r := by
      have := (lipschitzOnWith_iff_dist_le_mul.mp hglip) y hyU.2 x
        (hsub (Metric.mem_ball_self hr)).2
      rw [dist_eq_norm] at this
      exact this.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le Kg.coe_nonneg)
    have h2 : ‖g y‖ ≤ ‖g y - g x‖ + ‖g x‖ := norm_le_norm_sub_add _ _
    change ‖g y‖ ≤ ‖g x‖ + (Kg : ℝ) * r
    linarith
  have hfz : ‖f z‖ ≤ (Mf : ℝ) := by
    have h1 : ‖f z - f x‖ ≤ (Kf : ℝ) * r := by
      have := (lipschitzOnWith_iff_dist_le_mul.mp hflip) z hzU.1 x
        (hsub (Metric.mem_ball_self hr)).1
      rw [Real.dist_eq] at this
      exact this.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hz).le Kf.coe_nonneg)
    have h2 : ‖f z‖ ≤ ‖f z - f x‖ + ‖f x‖ := norm_le_norm_sub_add _ _
    change ‖f z‖ ≤ ‖f x‖ + (Kf : ℝ) * r
    linarith
  have hdiff : f y • g y - f z • g z = (f y - f z) • g y + f z • (g y - g z) := by
    rw [sub_smul, smul_sub]
    abel
  rw [dist_eq_norm, hdiff]
  calc ‖(f y - f z) • g y + f z • (g y - g z)‖
      ≤ ‖(f y - f z) • g y‖ + ‖f z • (g y - g z)‖ := norm_add_le _ _
    _ = ‖f y - f z‖ * ‖g y‖ + ‖f z‖ * ‖g y - g z‖ := by
        rw [norm_smul, norm_smul]
    _ ≤ ((Kf : ℝ) * dist y z) * (Mg : ℝ) + (Mf : ℝ) * ((Kg : ℝ) * dist y z) := by
        gcongr
    _ = ((↑(Kf * Mg + Mf * Kg : ℝ≥0) : ℝ)) * dist y z := by
        push_cast
        ring

private lemma locallyLipschitz_toLp {E ι : Type*} [SeminormedAddCommGroup E]
    [Fintype ι] {f : ι → E → ℝ} (hf : ∀ i : ι, LocallyLipschitz (f i)) :
    LocallyLipschitz (fun x ↦ (WithLp.toLp 2 fun i ↦ f i x : EuclideanSpace ℝ ι)) := by
  classical
  intro x
  choose K U hU hlip using fun i : ι ↦ hf i x
  refine ⟨∑ i : ι, K i, ⋂ i : ι, U i, Filter.iInter_mem.2 hU, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y hy z hz
  have hdiff : (WithLp.toLp 2 fun i ↦ f i y) - (WithLp.toLp 2 fun i ↦ f i z) =
      ∑ i : ι, (f i y - f i z) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [dist_eq_norm, hdiff]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : ι, ‖(f i y - f i z) • EuclideanSpace.single i (1 : ℝ)‖
      = ∑ i : ι, |f i y - f i z| := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
    _ ≤ ∑ i : ι, (K i : ℝ) * dist y z := Finset.sum_le_sum fun i _ ↦ by
          simpa [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp (hlip i))
            y (mem_iInter.mp hy i) z (mem_iInter.mp hz i)
    _ = (↑(∑ i : ι, K i : ℝ≥0) : ℝ) * dist y z := by
          rw [NNReal.coe_sum, Finset.sum_mul]

private lemma hasGradientAt_empiricalLoss {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    {loss : ℝ → ℝ → ℝ} (hH : IsSmoothHomogeneousNet L H) (hloss : IsAdmissibleLoss loss)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin k)) :
    HasGradientAt (empiricalLoss loss X y H)
      (∑ i : Fin n,
        deriv (fun u ↦ loss u (y.ofLp i)) (H (X i) w) • gradient (H (X i)) w) w := by
  have hsum : ∀ s : Finset (Fin n),
      HasFDerivAt (fun u ↦ ∑ i ∈ s, loss (H (X i) u) (y.ofLp i))
        (∑ i ∈ s, deriv (fun u ↦ loss u (y.ofLp i)) (H (X i) w) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) (gradient (H (X i)) w)) w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hasFDerivAt_const (0 : ℝ) w
    | insert a t ha ih =>
        have hl : HasDerivAt (fun u ↦ loss u (y.ofLp a))
            (deriv (fun u ↦ loss u (y.ofLp a)) (H (X a) w)) (H (X a) w) :=
          ((isAdmissibleLoss_iff.mp hloss).1 (y.ofLp a) (H (X a) w)).hasDerivAt
        have hH_fd : HasFDerivAt (H (X a))
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) (gradient (H (X a)) w)) w :=
          (hH.differentiable (X a) w).hasGradientAt.hasFDerivAt
        have ha_fd : HasFDerivAt (fun u ↦ loss (H (X a) u) (y.ofLp a))
            (deriv (fun u ↦ loss u (y.ofLp a)) (H (X a) w) •
              InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) (gradient (H (X a)) w)) w :=
          hl.comp_hasFDerivAt w hH_fd
        simpa [Finset.sum_insert ha] using ha_fd.fun_add ih
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hsum Finset.univ using 1
  · ext u
    exact empiricalLoss_apply loss X y H u
  · ext v
    simp

/-- `empiricalLoss loss X y H` is Fréchet differentiable everywhere when `H` is a smooth
homogeneous network and `loss` is admissible. -/
theorem differentiable_empiricalLoss {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    {loss : ℝ → ℝ → ℝ} (hH : IsSmoothHomogeneousNet L H) (hloss : IsAdmissibleLoss loss)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    Differentiable ℝ (empiricalLoss loss X y H) :=
  fun w ↦ (hasGradientAt_empiricalLoss hH hloss X y w).differentiableAt

/-- Explicit sum formula for $\nabla \mathcal{L}(\mathbf{w})$. -/
theorem gradient_empiricalLoss_eq_sum {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    {loss : ℝ → ℝ → ℝ} (hH : IsSmoothHomogeneousNet L H) (hloss : IsAdmissibleLoss loss)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin k)) :
    gradient (empiricalLoss loss X y H) w =
      ∑ i : Fin n,
        deriv (fun u ↦ loss u (y.ofLp i)) (H (X i) w) • gradient (H (X i)) w :=
  (hasGradientAt_empiricalLoss hH hloss X y w).gradient

/-- Adjoint Jacobian representation
$\nabla \mathcal{L}(\mathbf{w}) = \mathcal{J}(\mathbf{X}; \mathbf{w})^\top
\ell'(\mathcal{H}(\mathbf{X}; \mathbf{w}), \mathbf{y})$. -/
theorem gradient_empiricalLoss_eq_adjoint {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    {loss : ℝ → ℝ → ℝ} (hH : IsSmoothHomogeneousNet L H) (hloss : IsAdmissibleLoss loss)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin k)) :
    gradient (empiricalLoss loss X y H) w =
      (netJacobian X H w).adjoint (lossDerivVec loss (netOutputVec X H w) y) := by
  rw [netJacobian_adjoint_eq_gradient_ncf hH, gradient_ncf_eq_sum hH,
    gradient_empiricalLoss_eq_sum hH hloss]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lossDerivVec_ofLp, netOutputVec_ofLp]

/-- `gradient (empiricalLoss loss X y H)` is locally Lipschitz everywhere. -/
theorem locallyLipschitz_grad_empiricalLoss {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    {loss : ℝ → ℝ → ℝ} (hH : IsSmoothHomogeneousNet L H) (hloss : IsAdmissibleLoss loss)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    LocallyLipschitz (gradient (empiricalLoss loss X y H)) := by
  have heq : gradient (empiricalLoss loss X y H) = fun w ↦
      ∑ i : Fin n, deriv (fun u ↦ loss u (y.ofLp i)) (H (X i) w) • gradient (H (X i)) w :=
    funext (gradient_empiricalLoss_eq_sum hH hloss X y)
  rw [heq]
  exact locallyLipschitz_sum Finset.univ fun i _ ↦
    locallyLipschitz_smul_real
      (((isAdmissibleLoss_iff.mp hloss).2 (y.ofLp i)).comp (hH.locallyLipschitz (X i)))
      (hH.locallyLipschitz_grad (X i))

private lemma netJacobian_apply_ofLp_local {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (w v : EuclideanSpace ℝ (Fin k)) (i : Fin n) :
    (netJacobian X H w v).ofLp i = ⟪gradient (H (X i)) w, v⟫_ℝ := by
  let pi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i
  have hcomp : HasFDerivAt (fun u ↦ pi (netOutputVec X H u))
      (pi.comp (fderiv ℝ (netOutputVec X H) w)) w :=
    pi.hasFDerivAt.comp w (differentiable_netOutputVec hH X w).hasFDerivAt
  have heq : (fun u ↦ pi (netOutputVec X H u)) = H (X i) := by
    ext u
    simp [pi, netOutputVec_ofLp]
  rw [heq] at hcomp
  have huniq := hcomp.unique (hH.differentiable (X i) w).hasGradientAt.hasFDerivAt
  have hv := DFunLike.congr_fun huniq v
  rw [netJacobian_apply]
  simpa [pi] using hv

private lemma norm_netJacobian_sub_le {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (w₁ w₂ : EuclideanSpace ℝ (Fin k)) :
    ‖netJacobian X H w₁ - netJacobian X H w₂‖ ≤
      ∑ i : Fin n, ‖gradient (H (X i)) w₁ - gradient (H (X i)) w₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    fun v ↦ ?_
  refine le_of_sq_le_sq ?_
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg v))
  rw [EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ i : Fin n,
      ‖((netJacobian X H w₁ - netJacobian X H w₂) v).ofLp i‖ ^ 2 ≤
        (‖gradient (H (X i)) w₁ - gradient (H (X i)) w₂‖ * ‖v‖) ^ 2 := fun i ↦ by
    rw [Real.norm_eq_abs, sq_abs]
    have hdiff : ((netJacobian X H w₁ - netJacobian X H w₂) v).ofLp i =
        ⟪gradient (H (X i)) w₁ - gradient (H (X i)) w₂, v⟫_ℝ := by
      simp only [sub_apply, PiLp.sub_apply,
        netJacobian_apply_ofLp_local hH, inner_sub_left]
    rw [hdiff]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact abs_real_inner_le_norm _ _)
  have hsq_sum : ∀ (s : Finset (Fin n)) (a : Fin n → ℝ), (∀ i ∈ s, 0 ≤ a i) →
      ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
    classical
    intro s a ha
    induction s using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_sq]
        have h1 := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
        have h2 : 0 ≤ 2 * a j * ∑ i ∈ t, a i :=
          mul_nonneg (mul_nonneg two_pos.le (ha j (Finset.mem_insert_self j t)))
            (Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
        linarith
  calc ∑ i : Fin n, ‖((netJacobian X H w₁ - netJacobian X H w₂) v).ofLp i‖ ^ 2
      ≤ ∑ i : Fin n, (‖gradient (H (X i)) w₁ - gradient (H (X i)) w₂‖ * ‖v‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ ≤ (∑ i : Fin n, ‖gradient (H (X i)) w₁ - gradient (H (X i)) w₂‖ * ‖v‖) ^ 2 :=
        hsq_sum _ _ fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    _ = ((∑ i : Fin n, ‖gradient (H (X i)) w₁ - gradient (H (X i)) w₂‖) * ‖v‖) ^ 2 := by
        rw [← Finset.sum_mul]

/-- `netJacobian X H` is locally Lipschitz in operator norm. -/
theorem locallyLipschitz_netJacobian {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    LocallyLipschitz (netJacobian X H) := by
  classical
  intro w₀
  choose K U hU hlip using fun i : Fin n ↦ hH.locallyLipschitz_grad (X i) w₀
  refine ⟨∑ i : Fin n, K i, ⋂ i : Fin n, U i, Filter.iInter_mem.mpr hU, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro w₁ hw₁ w₂ hw₂
  rw [dist_eq_norm]
  refine (norm_netJacobian_sub_le hH X w₁ w₂).trans ?_
  calc ∑ i : Fin n, ‖gradient (H (X i)) w₁ - gradient (H (X i)) w₂‖
      ≤ ∑ i : Fin n, (K i : ℝ) * dist w₁ w₂ := Finset.sum_le_sum fun i _ ↦ by
          simpa [dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.mp (hlip i))
            w₁ (mem_iInter.mp hw₁ i) w₂ (mem_iInter.mp hw₂ i)
    _ = (↑(∑ i : Fin n, K i : ℝ≥0) : ℝ) * dist w₁ w₂ := by
          rw [NNReal.coe_sum, Finset.sum_mul]

/-- On any closed ball `closedBall 0 R`, `netJacobian X H` is globally Lipschitz in operator
norm. -/
theorem lipschitz_netJacobian_on_closedBall {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (X : Fin n → EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    ∃ K ≥ (0 : ℝ),
      ∀ w₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R,
      ∀ w₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R,
        ‖netJacobian X H w₁ - netJacobian X H w₂‖ ≤ K * ‖w₁ - w₂‖ := by
  obtain ⟨K, hK⟩ :=
    (locallyLipschitz_netJacobian hH X).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) R)
  refine ⟨(K : ℝ), K.coe_nonneg, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  simpa only [dist_eq_norm] using hK.dist_le_mul w₁ hw₁ w₂ hw₂

/-- `lossDerivVec loss · y` is locally Lipschitz for any admissible loss. -/
theorem locallyLipschitz_lossDerivVec {n : ℕ} {loss : ℝ → ℝ → ℝ}
    (hloss : IsAdmissibleLoss loss) (y : EuclideanSpace ℝ (Fin n)) :
    LocallyLipschitz (fun z : EuclideanSpace ℝ (Fin n) ↦ lossDerivVec loss z y) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ lossDerivVec loss z y) =
      fun z ↦ WithLp.toLp 2 fun i ↦ deriv (fun u ↦ loss u (y.ofLp i)) (z.ofLp i) :=
    funext fun z ↦ by rw [lossDerivVec_def]
  rw [heq]
  refine locallyLipschitz_toLp fun i ↦ ?_
  have hproj : LocallyLipschitz (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).lipschitzWith.locallyLipschitz
  exact ((isAdmissibleLoss_iff.mp hloss).2 (y.ofLp i)).comp hproj

/-- On any closed ball `closedBall 0 R`, `lossDerivVec loss · y` is globally Lipschitz. -/
theorem lipschitz_lossDerivVec_on_closedBall {n : ℕ} {loss : ℝ → ℝ → ℝ}
    (hloss : IsAdmissibleLoss loss) (y : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ∃ β_hat ≥ (0 : ℝ),
      ∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖lossDerivVec loss z₁ y - lossDerivVec loss z₂ y‖ ≤ β_hat * ‖z₁ - z₂‖ := by
  obtain ⟨K, hK⟩ :=
    (locallyLipschitz_lossDerivVec hloss y).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
  refine ⟨(K : ℝ), K.coe_nonneg, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  simpa only [dist_eq_norm] using hK.dist_le_mul z₁ hz₁ z₂ hz₂

end EmpiricalLossRegularity

/-! ### 2. Time-Scale Rescaling and Empirical-vs-NCF Grönwall Closeness -/

section RescaledFlow

private lemma adjoint_sub_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T₁ T₂ : E →L[ℝ] F) (y : F) :
    (T₁ - T₂).adjoint y = T₁.adjoint y - T₂.adjoint y :=
  ext_inner_right ℝ fun v ↦ by
    simp only [ContinuousLinearMap.adjoint_inner_left, inner_sub_left,
      sub_apply, inner_sub_right]

private lemma adjoint_smul_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (c : ℝ) (T : E →L[ℝ] F) (y : F) :
    (c • T).adjoint y = c • T.adjoint y :=
  ext_inner_right ℝ fun v ↦ by
    simp only [ContinuousLinearMap.adjoint_inner_left, smul_apply,
      inner_smul_right, inner_smul_left, RCLike.conj_to_real]

private lemma norm_adjoint_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (y : F) :
    ‖T.adjoint y‖ ≤ ‖T‖ * ‖y‖ := by
  by_cases hy : T.adjoint y = 0
  · rw [hy, norm_zero]
    positivity
  · have hpos : 0 < ‖T.adjoint y‖ := norm_pos_iff.mpr hy
    have hsq : ‖T.adjoint y‖ * ‖T.adjoint y‖ ≤ (‖T‖ * ‖y‖) * ‖T.adjoint y‖ := by
      calc ‖T.adjoint y‖ * ‖T.adjoint y‖
          = ⟪T.adjoint y, T.adjoint y⟫_ℝ := by rw [← sq, real_inner_self_eq_norm_sq]
        _ = ⟪y, T (T.adjoint y)⟫_ℝ :=
            ContinuousLinearMap.adjoint_inner_left T (T.adjoint y) y
        _ ≤ ‖y‖ * ‖T (T.adjoint y)‖ := real_inner_le_norm y _
        _ ≤ ‖y‖ * (‖T‖ * ‖T.adjoint y‖) :=
            mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg y)
        _ = (‖T‖ * ‖y‖) * ‖T.adjoint y‖ := by ring
    exact le_of_mul_le_mul_right hsq hpos

/-- **Time-scale rescaling of empirical-loss gradient flow**: if `w` solves
$\dot{\mathbf{w}} = -\nabla\mathcal{L}(\mathbf{w})$ on $[0, T / \delta^{L - 2}]$, then
$\mathbf{s}(t) := \delta^{-1}\mathbf{w}(t / \delta^{L - 2})$ solves
$\dot{\mathbf{s}}(t) = \nabla \mathcal{N}_{-\ell'(\mathbf{0}, \mathbf{y}), \mathcal{H}}
(\mathbf{s}(t)) - \mathcal{J}(\mathbf{X}; \mathbf{s}(t))^\top
(\ell'(\delta^L \mathcal{H}(\mathbf{X}; \mathbf{s}(t)), \mathbf{y}) -
\ell'(\mathbf{0}, \mathbf{y}))$ on $[0, T]$. -/
theorem rescaled_empirical_flow_hasDerivWithinAt {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    {loss : ℝ → ℝ → ℝ} (hH : IsSmoothHomogeneousNet L H) (hloss : IsAdmissibleLoss loss)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    {δ T : ℝ} (hδ : 0 < δ) {w : ℝ → EuclideanSpace ℝ (Fin k)}
    (hw : ∀ τ ∈ Icc 0 (T / δ ^ (L - 2)),
      HasDerivWithinAt w (-gradient (empiricalLoss loss X y H) (w τ))
        (Icc 0 (T / δ ^ (L - 2))) τ) :
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun r ↦ δ⁻¹ • w (r / δ ^ (L - 2)))
        (gradient (ncf (-lossDerivVec loss 0 y) X H) (δ⁻¹ • w (t / δ ^ (L - 2))) -
          (netJacobian X H (δ⁻¹ • w (t / δ ^ (L - 2)))).adjoint
            (lossDerivVec loss (δ ^ L • netOutputVec X H (δ⁻¹ • w (t / δ ^ (L - 2)))) y -
              lossDerivVec loss 0 y))
        (Icc 0 T) t := by
  intro t ht
  set c : ℝ := δ ^ (L - 2)
  have hc : 0 < c := Real.rpow_pos_of_pos hδ (L - 2)
  have hmaps : MapsTo (fun r : ℝ ↦ r / c) (Icc 0 T) (Icc 0 (T / c)) := fun r hr ↦
    ⟨div_nonneg hr.1 hc.le, div_le_div_of_nonneg_right hr.2 hc.le⟩
  have hdiv : HasDerivWithinAt (fun r : ℝ ↦ r / c) c⁻¹ (Icc 0 T) t := by
    simpa [one_div] using ((hasDerivAt_id' t).div_const c).hasDerivWithinAt
  have hcomp := (hw (t / c) (hmaps ht)).scomp t hdiv hmaps
  have hscaled := hcomp.const_smul δ⁻¹
  refine hscaled.congr_deriv ?_
  let st : EuclideanSpace ℝ (Fin k) := δ⁻¹ • w (t / c)
  have hw_eq : w (t / c) = δ • st := (smul_inv_smul₀ hδ.ne' (w (t / c))).symm
  have hJ : netJacobian X H (δ • st) = δ ^ (L - 1) • netJacobian X H st :=
    (lemma_euler hH (0 : EuclideanSpace ℝ (Fin n)) X st).2.2.2 δ hδ.le
  have hH_out : netOutputVec X H (δ • st) = δ ^ L • netOutputVec X H st := by
    ext i
    rw [netOutputVec_ofLp, PiLp.smul_apply, netOutputVec_ofLp, smul_eq_mul]
    exact hH.homogeneous (X i) δ hδ st
  have hscalar : δ⁻¹ * c⁻¹ * δ ^ (L - 1) = 1 := by
    dsimp only [c]
    rw [← Real.rpow_neg_one δ, ← Real.rpow_neg hδ.le, mul_assoc,
      ← Real.rpow_add hδ, ← Real.rpow_add hδ,
      show (-1 : ℝ) + (-(L - 2) + (L - 1)) = 0 by ring, Real.rpow_zero]
  rw [smul_neg, smul_neg, hw_eq, gradient_empiricalLoss_eq_adjoint hH hloss X y (δ • st), hJ,
    hH_out, adjoint_smul_apply, smul_smul, smul_smul, hscalar, one_smul,
    inv_smul_smul₀ hδ.ne']
  rw [show gradient (ncf (-lossDerivVec loss 0 y) X H) st =
      (netJacobian X H st).adjoint (-lossDerivVec loss 0 y) from
    (netJacobian_adjoint_eq_gradient_ncf hH (-lossDerivVec loss 0 y) X st).symm]
  rw [map_neg, map_sub]
  abel

/-- **Empirical-vs-NCF Grönwall closeness and local forward ODE existence**: given a local
forward NCF gradient-flow solution `u` on `[0, T_eps]` (`‖u t‖ ≤ B_eps`), for sufficiently small
`δ ∈ (0, delta_bar)`, (1) every empirical-loss gradient-flow solution starting at `δ • w₀`
satisfies `‖δ⁻¹ • w (t / δ ^ (L - 2)) - u t‖ ≤ ε` on `[0, T'] ⊆ [0, T_eps]`, and (2) a unique
local forward empirical-loss gradient-flow solution exists on `[0, T_eps / δ ^ (L - 2)]`. -/
theorem rescaled_flow_closeness_and_existence {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    {loss : ℝ → ℝ → ℝ} (hH : IsHomogeneousNet L H) (hloss : IsAdmissibleLoss loss)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (w₀ : EuclideanSpace ℝ (Fin k)) (u : ℝ → EuclideanSpace ℝ (Fin k))
    {T_eps B_eps ε : ℝ} (hT_eps : 0 < T_eps) (hB_eps : 0 < B_eps) (hε : 0 < ε)
    (hu_sol : ODE.IsLocalForwardODESol (gradient (ncf (-lossDerivVec loss 0 y) X H))
      univ w₀ T_eps u)
    (hu_bd : ∀ t ∈ Icc 0 T_eps, ‖u t‖ ≤ B_eps) :
    ∃ delta_bar > (0 : ℝ), delta_bar ≤ 1 ∧
      ∀ δ ∈ Ioo (0 : ℝ) delta_bar,
        (∀ T' ∈ Icc 0 T_eps, ∀ w : ℝ → EuclideanSpace ℝ (Fin k),
          w 0 = δ • w₀ →
          (∀ τ ∈ Icc 0 (T' / δ ^ (L - 2)),
            HasDerivWithinAt w (-gradient (empiricalLoss loss X y H) (w τ))
              (Icc 0 (T' / δ ^ (L - 2))) τ) →
          ∀ t ∈ Icc 0 T', ‖δ⁻¹ • w (t / δ ^ (L - 2)) - u t‖ ≤ ε) ∧
        (∃ w : ℝ → EuclideanSpace ℝ (Fin k),
          ODE.IsLocalForwardODESol (-gradient (empiricalLoss loss X y H)) univ (δ • w₀)
            (T_eps / δ ^ (L - 2)) w ∧
          ∀ y' : ℝ → EuclideanSpace ℝ (Fin k),
            ODE.IsLocalForwardODESol (-gradient (empiricalLoss loss X y H)) univ (δ • w₀)
              (T_eps / δ ^ (L - 2)) y' →
            EqOn y' w (Icc 0 (T_eps / δ ^ (L - 2)))) := by
  have hS := hH.toIsSmoothHomogeneousNet
  have hL_pos : 0 < L := hS.deg_pos
  have hL1_nn : 0 ≤ L - 1 := by linarith [hH.two_lt_deg]
  let B_tilde : ℝ := B_eps + ε
  have hBt_pos : 0 < B_tilde := add_pos hB_eps hε
  obtain ⟨K_eps, hK_nn, hK_lip⟩ := lipschitz_netJacobian_on_closedBall hS X B_tilde
  let β : ℝ := sphereOutputSup X H
  have hβ_nn : 0 ≤ β := sphereOutputSup_nonneg X H
  let α : ℝ := sphereJacobianSup X H
  have hα_nn : 0 ≤ α := sphereJacobianSup_nonneg X H
  obtain ⟨β_hat, hβhat_nn, hβhat_lip⟩ :=
    lipschitz_lossDerivVec_on_closedBall hloss y (β * B_tilde ^ L)
  let C_eps : ℝ := β * β_hat * B_tilde ^ L
  have hC_nn : 0 ≤ C_eps := mul_nonneg (mul_nonneg hβ_nn hβhat_nn) (Real.rpow_nonneg hBt_pos.le L)
  let z₀ : EuclideanSpace ℝ (Fin n) := -lossDerivVec loss 0 y
  let M_pos : ℝ :=
    4 * α * B_tilde ^ (L - 1) * C_eps * T_eps * Real.exp (2 * T_eps * K_eps * ‖z₀‖) + 1
  have hM_ge : 4 * α * B_tilde ^ (L - 1) * C_eps * T_eps *
      Real.exp (2 * T_eps * K_eps * ‖z₀‖) ≤ M_pos := by
    dsimp only [M_pos]
    linarith
  have hM_pos : 0 < M_pos := by
    have hprod_nn : 0 ≤ 4 * α * B_tilde ^ (L - 1) * C_eps * T_eps *
        Real.exp (2 * T_eps * K_eps * ‖z₀‖) := by
      have : 0 ≤ B_tilde ^ (L - 1) := Real.rpow_nonneg hBt_pos.le (L - 1)
      positivity
    dsimp only [M_pos]
    linarith
  let delta_bar : ℝ := min 1 ((ε / M_pos) ^ L⁻¹)
  have hdb_pos : 0 < delta_bar := lt_min one_pos (Real.rpow_pos_of_pos (div_pos hε hM_pos) _)
  refine ⟨delta_bar, hdb_pos, min_le_left _ _, fun δ hδ ↦ ?_⟩
  have hδ_le1 : δ ≤ 1 := (hδ.2.trans_le (min_le_left _ _)).le
  have hδL_le1 : δ ^ L ≤ 1 := Real.rpow_le_one hδ.1.le hδ_le1 hL_pos.le
  have hδL_lt : δ ^ L < ε / M_pos := by
    have h1 : δ < (ε / M_pos) ^ L⁻¹ := hδ.2.trans_le (min_le_right _ _)
    have h2 := Real.rpow_lt_rpow hδ.1.le h1 hL_pos
    rwa [← Real.rpow_mul (div_pos hε hM_pos).le, inv_mul_cancel₀ hL_pos.ne', Real.rpow_one] at h2
  have hclose : ∀ T' ∈ Icc 0 T_eps, ∀ w : ℝ → EuclideanSpace ℝ (Fin k),
      w 0 = δ • w₀ →
      (∀ τ ∈ Icc 0 (T' / δ ^ (L - 2)),
        HasDerivWithinAt w (-gradient (empiricalLoss loss X y H) (w τ))
          (Icc 0 (T' / δ ^ (L - 2))) τ) →
      ∀ t ∈ Icc 0 T', ‖δ⁻¹ • w (t / δ ^ (L - 2)) - u t‖ ≤ ε := by
    intro T' hT' w hw0 hw_deriv
    let s : ℝ → EuclideanSpace ℝ (Fin k) := fun t ↦ δ⁻¹ • w (t / δ ^ (L - 2))
    have hs_deriv : ∀ t ∈ Icc 0 T',
        HasDerivWithinAt s
          (gradient (ncf z₀ X H) (s t) -
            (netJacobian X H (s t)).adjoint
              (lossDerivVec loss (δ ^ L • netOutputVec X H (s t)) y - lossDerivVec loss 0 y))
          (Icc 0 T') t :=
      rescaled_empirical_flow_hasDerivWithinAt hS hloss X y hδ.1 hw_deriv
    have hs_cont : ContinuousOn s (Icc 0 T') := fun t ht ↦ (hs_deriv t ht).continuousWithinAt
    have hu_sub : Icc 0 T' ⊆ Icc 0 T_eps := Icc_subset_Icc_right hT'.2
    have hu_cont : ContinuousOn u (Icc 0 T') := hu_sol.continuousOn.mono hu_sub
    by_contra hnot
    push Not at hnot
    obtain ⟨t_bad, ht_bad, hbad⟩ := hnot
    let badSet : Set ℝ := {t ∈ Icc 0 T' | ε ≤ ‖s t - u t‖}
    have hbad_ne : badSet.Nonempty := ⟨t_bad, ht_bad, hbad.le⟩
    have hbad_cl : IsClosed badSet :=
      (hs_cont.sub hu_cont).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hbad_bdd : BddBelow badSet := ⟨0, fun _ ht ↦ ht.1.1⟩
    let t_bar : ℝ := sInf badSet
    have ht_bar_mem : t_bar ∈ badSet := hbad_cl.csInf_mem hbad_ne hbad_bdd
    have hs0 : s 0 = w₀ := by
      dsimp only [s]
      rw [zero_div, hw0, inv_smul_smul₀ hδ.1.ne']
    have ht_bar_pos : 0 < t_bar := by
      refine lt_of_le_of_ne ht_bar_mem.1.1 (fun h0 ↦ ?_)
      have h0mem : (0 : ℝ) ∈ badSet := h0 ▸ ht_bar_mem
      have : ε ≤ ‖s 0 - u 0‖ := h0mem.2
      rw [hs0, hu_sol.apply_zero, sub_self, norm_zero] at this
      linarith
    have hle_lt : ∀ t ∈ Ico 0 t_bar, ‖s t - u t‖ < ε := fun t ht ↦ by
      by_contra hge
      have hmem : t ∈ badSet := ⟨⟨ht.1, ht.2.le.trans ht_bar_mem.1.2⟩, not_lt.mp hge⟩
      exact absurd ht.2 (not_lt.mpr (csInf_le hbad_bdd hmem))
    have ht_bar_le : ‖s t_bar - u t_bar‖ ≤ ε := by
      have hcwa : ContinuousWithinAt (fun t ↦ ‖s t - u t‖) (Icc 0 T') t_bar :=
        ((hs_cont.sub hu_cont).norm) t_bar ht_bar_mem.1
      have hlim : Tendsto (fun t ↦ ‖s t - u t‖) (𝓝[<] t_bar) (𝓝 ‖s t_bar - u t_bar‖) :=
        hcwa.tendsto.mono_left
          (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ico_mem_nhdsLT ht_bar_pos)
            fun t ht ↦ ⟨ht.1, ht.2.le.trans ht_bar_mem.1.2⟩))
      have : (𝓝[<] t_bar).NeBot := nhdsWithin_Iio_neBot le_rfl
      exact le_of_tendsto hlim
        (Filter.Eventually.mono (Ico_mem_nhdsLT ht_bar_pos) fun t ht ↦ (hle_lt t ht).le)
    have ht_bar_eq : ‖s t_bar - u t_bar‖ = ε := le_antisymm ht_bar_le ht_bar_mem.2
    have hdiff_le : ∀ t ∈ Icc 0 t_bar, ‖s t - u t‖ ≤ ε := fun t ht ↦
      (lt_or_eq_of_le ht.2).elim (fun hlt ↦ (hle_lt t ⟨ht.1, hlt⟩).le)
        (fun heq ↦ heq ▸ ht_bar_eq.le)
    have hsub_bar : Icc 0 t_bar ⊆ Icc 0 T' := Icc_subset_Icc_right ht_bar_mem.1.2
    have hu_bar_bd : ∀ t ∈ Icc 0 t_bar, ‖u t‖ ≤ B_tilde := fun t ht ↦
      (hu_bd t (hu_sub (hsub_bar ht))).trans (le_add_of_nonneg_right hε.le)
    have hs_bar_bd : ∀ t ∈ Icc 0 t_bar, ‖s t‖ ≤ B_tilde := fun t ht ↦
      calc ‖s t‖ ≤ ‖s t - u t‖ + ‖u t‖ := norm_le_norm_sub_add _ _
        _ ≤ ε + B_eps := add_le_add (hdiff_le t ht) (hu_bd t (hu_sub (hsub_bar ht)))
        _ = B_tilde := add_comm ε B_eps
    let ξ : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦
      lossDerivVec loss (δ ^ L • netOutputVec X H (s r)) y - lossDerivVec loss 0 y
    have hξ_bd : ∀ r ∈ Icc 0 t_bar, ‖ξ r‖ ≤ C_eps * δ ^ L := fun r hr ↦ by
      have hout_bd : ‖netOutputVec X H (s r)‖ ≤ β * B_tilde ^ L :=
        (norm_netOutputVec_le hS X (s r)).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (hs_bar_bd r hr) hL_pos.le) hβ_nn)
      have hmem1 : δ ^ L • netOutputVec X H (s r) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (β * B_tilde ^ L) := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hδ.1.le L)]
        calc δ ^ L * ‖netOutputVec X H (s r)‖
            ≤ 1 * (β * B_tilde ^ L) :=
              mul_le_mul hδL_le1 hout_bd (norm_nonneg _) zero_le_one
          _ = β * B_tilde ^ L := one_mul _
      have hmem0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (β * B_tilde ^ L) :=
        Metric.mem_closedBall_self (mul_nonneg hβ_nn (Real.rpow_nonneg hBt_pos.le L))
      have hlip := hβhat_lip _ hmem1 0 hmem0
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hδ.1.le L)] at hlip
      calc ‖ξ r‖ ≤ β_hat * (δ ^ L * ‖netOutputVec X H (s r)‖) := hlip
        _ ≤ β_hat * (δ ^ L * (β * B_tilde ^ L)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hout_bd (Real.rpow_nonneg hδ.1.le L)) hβhat_nn
        _ = C_eps * δ ^ L := by dsimp only [C_eps]; ring
    let s' : ℝ → EuclideanSpace ℝ (Fin k) := fun r ↦
      gradient (ncf z₀ X H) (s r) - (netJacobian X H (s r)).adjoint (ξ r)
    let φ' : ℝ → ℝ := fun r ↦ ⟪s r - u r, s' r - gradient (ncf z₀ X H) (u r)⟫_ℝ
    have hs'_cont : ContinuousOn s' (Icc 0 t_bar) := by
      have hs_c : ContinuousOn s (Icc 0 t_bar) := hs_cont.mono hsub_bar
      have hgrad_c : ContinuousOn (fun r ↦ gradient (ncf z₀ X H) (s r)) (Icc 0 t_bar) :=
        (locallyLipschitz_grad_ncf hS z₀ X).continuous.comp_continuousOn hs_c
      have hadj : Continuous (ContinuousLinearMap.adjoint :
          (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) →
            (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))) :=
        (ContinuousLinearMap.adjoint :
          (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
            (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))).continuous
      have hJ_c : ContinuousOn (fun r ↦ (netJacobian X H (s r)).adjoint) (Icc 0 t_bar) :=
        hadj.comp_continuousOn ((continuous_netJacobian hS X).comp_continuousOn hs_c)
      have hξ_c : ContinuousOn ξ (Icc 0 t_bar) := by
        have harg : ContinuousOn (fun r ↦ δ ^ L • netOutputVec X H (s r)) (Icc 0 t_bar) :=
          ((differentiable_netOutputVec hS X).continuous.comp_continuousOn hs_c).const_smul
            (δ ^ L)
        exact ((locallyLipschitz_lossDerivVec hloss y).continuous.comp_continuousOn harg).sub
          continuousOn_const
      exact hgrad_c.sub (hJ_c.clm_apply hξ_c)
    have hφ'_cont : ContinuousOn φ' (Icc 0 t_bar) := by
      have hs_c := hs_cont.mono hsub_bar
      have hu_c := hu_cont.mono hsub_bar
      have hug_c : ContinuousOn (fun r ↦ gradient (ncf z₀ X H) (u r)) (Icc 0 t_bar) :=
        (locallyLipschitz_grad_ncf hS z₀ X).continuous.comp_continuousOn hu_c
      exact (hs_c.sub hu_c).inner (𝕜 := ℝ) (hs'_cont.sub hug_c)
    have hφ'_bound : ∀ r ∈ Icc 0 t_bar,
        φ' r ≤ K_eps * ‖z₀‖ * ‖s r - u r‖ ^ 2 + α * ε * B_tilde ^ (L - 1) * C_eps * δ ^ L := by
      intro r hr
      have hsub_eq : s' r - gradient (ncf z₀ X H) (u r) =
          (netJacobian X H (s r) - netJacobian X H (u r)).adjoint z₀ -
            (netJacobian X H (s r)).adjoint (ξ r) := by
        dsimp only [s']
        rw [← netJacobian_adjoint_eq_gradient_ncf hS z₀ X (s r),
          ← netJacobian_adjoint_eq_gradient_ncf hS z₀ X (u r), adjoint_sub_apply]
        abel
      have hmem_s : s r ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) B_tilde :=
        mem_closedBall_zero_iff.mpr (hs_bar_bd r hr)
      have hmem_u : u r ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) B_tilde :=
        mem_closedBall_zero_iff.mpr (hu_bar_bd r hr)
      have hterm1 : ⟪s r - u r, (netJacobian X H (s r) - netJacobian X H (u r)).adjoint z₀⟫_ℝ ≤
          K_eps * ‖z₀‖ * ‖s r - u r‖ ^ 2 :=
        calc ⟪s r - u r, (netJacobian X H (s r) - netJacobian X H (u r)).adjoint z₀⟫_ℝ
            ≤ ‖s r - u r‖ * ‖(netJacobian X H (s r) - netJacobian X H (u r)).adjoint z₀‖ :=
              real_inner_le_norm _ _
          _ ≤ ‖s r - u r‖ * (‖netJacobian X H (s r) - netJacobian X H (u r)‖ * ‖z₀‖) :=
              mul_le_mul_of_nonneg_left (norm_adjoint_le _ z₀) (norm_nonneg _)
          _ ≤ ‖s r - u r‖ * (K_eps * ‖s r - u r‖ * ‖z₀‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hK_lip _ hmem_s _ hmem_u) (norm_nonneg _))
                (norm_nonneg _)
          _ = K_eps * ‖z₀‖ * ‖s r - u r‖ ^ 2 := by ring
      have hterm2 : -⟪s r - u r, (netJacobian X H (s r)).adjoint (ξ r)⟫_ℝ ≤
          α * ε * B_tilde ^ (L - 1) * C_eps * δ ^ L := by
        have hJ_bd : ‖netJacobian X H (s r)‖ ≤ α * B_tilde ^ (L - 1) :=
          (norm_netJacobian_le hS X (s r)).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hs_bar_bd r hr) hL1_nn)
              hα_nn)
        have h1 : -⟪s r - u r, (netJacobian X H (s r)).adjoint (ξ r)⟫_ℝ ≤
            ‖s r - u r‖ * ‖(netJacobian X H (s r)).adjoint (ξ r)‖ := by
          simpa only [neg_le] using neg_le_abs _ |>.trans (abs_real_inner_le_norm _ _)
        have h2 : ‖(netJacobian X H (s r)).adjoint (ξ r)‖ ≤
            α * B_tilde ^ (L - 1) * (C_eps * δ ^ L) :=
          (norm_adjoint_le _ _).trans (mul_le_mul hJ_bd (hξ_bd r hr) (norm_nonneg _)
            (mul_nonneg hα_nn (Real.rpow_nonneg hBt_pos.le (L - 1))))
        calc -⟪s r - u r, (netJacobian X H (s r)).adjoint (ξ r)⟫_ℝ
            ≤ ‖s r - u r‖ * ‖(netJacobian X H (s r)).adjoint (ξ r)‖ := h1
          _ ≤ ε * (α * B_tilde ^ (L - 1) * (C_eps * δ ^ L)) :=
              mul_le_mul (hdiff_le r hr) h2 (norm_nonneg _) hε.le
          _ = α * ε * B_tilde ^ (L - 1) * C_eps * δ ^ L := by ring
      dsimp only [φ']
      rw [hsub_eq, inner_sub_right]
      linarith
    have hgron_hyp : ∀ t₁ ∈ Icc 0 t_bar,
        ‖s t₁ - u t₁‖ ^ 2 ≤ (2 * α * ε * B_tilde ^ (L - 1) * C_eps * δ ^ L) * t₁ +
          ∫ r in (0 : ℝ)..t₁, (2 * K_eps * ‖z₀‖) * ‖s r - u r‖ ^ 2 := by
      intro t₁ ht₁
      have hsub₁ : Icc 0 t₁ ⊆ Icc 0 t_bar := Icc_subset_Icc_right ht₁.2
      have hφ_cont : ContinuousOn (fun r ↦ (1 / 2 : ℝ) * ‖s r - u r‖ ^ 2) (Icc 0 t₁) :=
        continuousOn_const.mul (((hs_cont.sub hu_cont).mono (hsub₁.trans hsub_bar)).norm.pow 2)
      have hφ_deriv : ∀ r ∈ Ioo 0 t₁,
          HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ‖s τ - u τ‖ ^ 2) (φ' r) r := fun r hr ↦ by
        have hr_T' : r ∈ Ioo 0 T' := ⟨hr.1, hr.2.trans_le (ht₁.2.trans ht_bar_mem.1.2)⟩
        have hr_Te : r ∈ Ioo 0 T_eps :=
          ⟨hr.1, hr.2.trans_le (ht₁.2.trans (ht_bar_mem.1.2.trans hT'.2))⟩
        have hrs := (hs_deriv r (Ioo_subset_Icc_self hr_T')).hasDerivAt
          (Icc_mem_nhds hr_T'.1 hr_T'.2)
        have hru := (hu_sol.hasDerivWithinAt (Ioo_subset_Icc_self hr_Te)).hasDerivAt
          (Icc_mem_nhds hr_Te.1 hr_Te.2)
        have hdin : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ⟪s τ - u τ, s τ - u τ⟫_ℝ)
            ((1 / 2 : ℝ) * (⟪s r - u r, s' r - gradient (ncf z₀ X H) (u r)⟫_ℝ +
              ⟪s' r - gradient (ncf z₀ X H) (u r), s r - u r⟫_ℝ)) r :=
          ((hrs.sub hru).inner ℝ (hrs.sub hru)).const_mul (1 / 2 : ℝ)
        have hfn : (fun τ ↦ (1 / 2 : ℝ) * ⟪s τ - u τ, s τ - u τ⟫_ℝ) =
            fun τ ↦ (1 / 2 : ℝ) * ‖s τ - u τ‖ ^ 2 := by
          ext τ
          rw [real_inner_self_eq_norm_sq]
        rw [hfn] at hdin
        refine hdin.congr_deriv ?_
        dsimp only [φ', s']
        rw [real_inner_comm (s' r - gradient (ncf z₀ X H) (u r))]
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁.1 hφ_cont hφ_deriv
        ((uIcc_of_le ht₁.1 ▸ (hφ'_cont.mono hsub₁)).intervalIntegrable)
      have h0 : (1 / 2 : ℝ) * ‖s 0 - u 0‖ ^ 2 = 0 := by
        rw [hs0, hu_sol.apply_zero, sub_self, norm_zero]
        norm_num
      rw [h0, sub_zero] at hftc
      have hrhs_cont : ContinuousOn (fun r ↦ K_eps * ‖z₀‖ * ‖s r - u r‖ ^ 2 +
          α * ε * B_tilde ^ (L - 1) * C_eps * δ ^ L) (Icc 0 t₁) :=
        (continuousOn_const.mul
          (((hs_cont.sub hu_cont).mono (hsub₁.trans hsub_bar)).norm.pow 2)).add continuousOn_const
      have hint_le : ∫ r in (0 : ℝ)..t₁, φ' r ≤
          ∫ r in (0 : ℝ)..t₁, (K_eps * ‖z₀‖ * ‖s r - u r‖ ^ 2 +
            α * ε * B_tilde ^ (L - 1) * C_eps * δ ^ L) :=
        intervalIntegral.integral_mono_on ht₁.1
          ((uIcc_of_le ht₁.1 ▸ (hφ'_cont.mono hsub₁)).intervalIntegrable)
          ((uIcc_of_le ht₁.1 ▸ hrhs_cont).intervalIntegrable)
          fun r hr ↦ hφ'_bound r (hsub₁ hr)
      have hint_add : ∫ r in (0 : ℝ)..t₁, (K_eps * ‖z₀‖ * ‖s r - u r‖ ^ 2 +
            α * ε * B_tilde ^ (L - 1) * C_eps * δ ^ L) =
          (∫ r in (0 : ℝ)..t₁, K_eps * ‖z₀‖ * ‖s r - u r‖ ^ 2) +
            (α * ε * B_tilde ^ (L - 1) * C_eps * δ ^ L) * t₁ := by
        rw [intervalIntegral.integral_add
          ((uIcc_of_le ht₁.1 ▸ (continuousOn_const.mul
            (((hs_cont.sub hu_cont).mono (hsub₁.trans hsub_bar)).norm.pow 2))).intervalIntegrable)
          intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        ring
      have hmul2 : ∫ r in (0 : ℝ)..t₁, (2 * K_eps * ‖z₀‖) * ‖s r - u r‖ ^ 2 =
          2 * ∫ r in (0 : ℝ)..t₁, K_eps * ‖z₀‖ * ‖s r - u r‖ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        ring
      linarith
    have hBt1_nn : 0 ≤ B_tilde ^ (L - 1) := Real.rpow_nonneg hBt_pos.le (L - 1)
    have hδL_nn : 0 ≤ δ ^ L := Real.rpow_nonneg hδ.1.le L
    have hgron := lemma_gronwall_monotone ht_bar_mem.1.1
      (fun t ↦ (2 * α * ε * B_tilde ^ (L - 1) * C_eps * δ ^ L) * t)
      (fun _ ↦ 2 * K_eps * ‖z₀‖)
      (fun t ↦ ‖s t - u t‖ ^ 2)
      (fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab (by positivity))
      continuousOn_const
      (((hs_cont.sub hu_cont).mono hsub_bar).norm.pow 2)
      (fun _ _ ↦ by positivity)
      hgron_hyp t_bar ⟨ht_bar_mem.1.1, le_rfl⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hgron
    have hexp_le : Real.exp (t_bar * (2 * K_eps * ‖z₀‖)) ≤
        Real.exp (2 * T_eps * K_eps * ‖z₀‖) := by
      refine Real.exp_le_exp.mpr ?_
      have ht_bar_T_eps : t_bar ≤ T_eps := ht_bar_mem.1.2.trans hT'.2
      have hKnorm : 0 ≤ K_eps * ‖z₀‖ := mul_nonneg hK_nn (norm_nonneg _)
      nlinarith
    have hpre : (2 * α * ε * B_tilde ^ (L - 1) * C_eps * δ ^ L * t_bar) *
          Real.exp (t_bar * (2 * K_eps * ‖z₀‖)) ≤ (ε / 2) * (M_pos * δ ^ L) := by
      have ht_bar_T_eps : t_bar ≤ T_eps := ht_bar_mem.1.2.trans hT'.2
      have hfac1 : (2 * α * ε * B_tilde ^ (L - 1) * C_eps * δ ^ L * t_bar) *
            Real.exp (t_bar * (2 * K_eps * ‖z₀‖)) ≤
          (2 * α * ε * B_tilde ^ (L - 1) * C_eps * δ ^ L * T_eps) *
            Real.exp (2 * T_eps * K_eps * ‖z₀‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht_bar_T_eps (by positivity))
          hexp_le (Real.exp_pos _).le (by positivity)
      have hfac2 : (ε / 2) * ((4 * α * B_tilde ^ (L - 1) * C_eps * T_eps *
            Real.exp (2 * T_eps * K_eps * ‖z₀‖)) * δ ^ L) ≤ (ε / 2) * (M_pos * δ ^ L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM_ge hδL_nn) (half_pos hε).le
      exact hfac1.trans ((le_of_eq (by ring)).trans hfac2)
    have hlt_eps : (ε / 2) * (M_pos * δ ^ L) < ε ^ 2 / 2 := by
      have hMδ : M_pos * δ ^ L < ε := (lt_div_iff₀' hM_pos).mp hδL_lt
      linarith [mul_lt_mul_of_pos_left hMδ (half_pos hε)]
    rw [ht_bar_eq] at hgron
    linarith [sq_pos_of_pos hε]
  refine ⟨hclose, ?_⟩
  let v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun x ↦ -gradient (empiricalLoss loss X y H) x
  have hv_lip : LocallyLipschitzOn univ v := fun x _ ↦ by
    obtain ⟨K, U, hU, hK⟩ := locallyLipschitz_grad_empiricalLoss hS hloss X y x
    rw [nhdsWithin_univ]
    refine ⟨K, U, hU, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha b hb
    have hba := (lipschitzOnWith_iff_dist_le_mul.mp hK) b hb a ha
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev b a] at hba
    rw [dist_eq_norm, dist_eq_norm,
      show v a - v b = gradient (empiricalLoss loss X y H) b -
        gradient (empiricalLoss loss X y H) a by dsimp only [v]; abel]
    exact hba
  have hc_pos : 0 < δ ^ (L - 2) := Real.rpow_pos_of_pos hδ.1 (L - 2)
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_lip
      (mem_univ (δ • w₀)) with
    ⟨w, hw_glob, _⟩ | ⟨T_max, _, w, _, hw_ico, _, hexit⟩
  · have hw_loc := hw_glob.restrict_Icc (div_nonneg hT_eps.le hc_pos.le)
    exact ⟨w, hw_loc, fun y' hy' ↦ ODE.eqOn_Icc_of_locallyLipschitzOn hv_lip hy' hw_loc⟩
  · have hT_lt : T_eps / δ ^ (L - 2) < T_max := by
      by_contra hnot
      have hT_le : T_max ≤ T_eps / δ ^ (L - 2) := not_lt.mp hnot
      let R : ℝ := δ * (B_eps + ε)
      obtain ⟨t₀, ht₀, hout⟩ :=
        hexit (Metric.closedBall 0 R) (isCompact_closedBall 0 R) (subset_univ _)
      let T' : ℝ := t₀ * δ ^ (L - 2)
      have hT'_mem : T' ∈ Icc 0 T_eps := ⟨mul_nonneg ht₀.1 hc_pos.le,
        ((mul_le_mul_of_nonneg_right (ht₀.2.le.trans hT_le) hc_pos.le).trans_eq
          (div_mul_cancel₀ _ hc_pos.ne'))⟩
      have hT'_div : T' / δ ^ (L - 2) = t₀ := mul_div_cancel_right₀ t₀ hc_pos.ne'
      have hw_loc := hw_ico.restrict_Icc ht₀.1 ht₀.2
      have hcl := hclose T' hT'_mem w hw_ico.apply_zero
        (fun τ hτ ↦ by rw [hT'_div] at hτ ⊢; exact hw_loc.hasDerivWithinAt hτ)
        T' ⟨hT'_mem.1, le_rfl⟩
      rw [hT'_div] at hcl
      have hwt₀_le : ‖w t₀‖ ≤ R := by
        have h1 : ‖δ⁻¹ • w t₀‖ ≤ ‖u T'‖ + ε := by
          calc ‖δ⁻¹ • w t₀‖ ≤ ‖δ⁻¹ • w t₀ - u T'‖ + ‖u T'‖ := norm_le_norm_sub_add _ _
            _ ≤ ε + ‖u T'‖ := add_le_add hcl le_rfl
            _ = ‖u T'‖ + ε := add_comm _ _
        have h2 : ‖w t₀‖ = δ * ‖δ⁻¹ • w t₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.1.le),
            ← mul_assoc, mul_inv_cancel₀ hδ.1.ne', one_mul]
        calc ‖w t₀‖ = δ * ‖δ⁻¹ • w t₀‖ := h2
          _ ≤ δ * (‖u T'‖ + ε) := mul_le_mul_of_nonneg_left h1 hδ.1.le
          _ ≤ δ * (B_eps + ε) :=
              mul_le_mul_of_nonneg_left (add_le_add (hu_bd T' hT'_mem) le_rfl) hδ.1.le
      exact hout t₀ ⟨le_rfl, ht₀.2⟩ (mem_closedBall_zero_iff.mpr hwt₀_le)
    have hw_loc := hw_ico.restrict_Icc (div_nonneg hT_eps.le hc_pos.le) hT_lt
    exact ⟨w, hw_loc, fun y' hy' ↦ ODE.eqOn_Icc_of_locallyLipschitzOn hv_lip hy' hw_loc⟩

end RescaledFlow

/-! ### 3. Main Theorem: Early Directional Convergence (`thm_align_init`) -/

section MainTheorem

private lemma scaled_trajectory_norm_bound {k : ℕ} {L δ T_eps B ε : ℝ}
    (hδ : 0 < δ) {u w : ℝ → EuclideanSpace ℝ (Fin k)}
    (hu_bd : ∀ t ∈ Icc 0 T_eps, ‖u t‖ ≤ B)
    (hcl : ∀ t ∈ Icc 0 T_eps, ‖δ⁻¹ • w (t / δ ^ (L - 2)) - u t‖ ≤ ε) :
    ∀ τ ∈ Icc 0 (T_eps / δ ^ (L - 2)), ‖w τ‖ ≤ (B + ε) * δ := fun τ hτ ↦ by
  have hc_pos : 0 < δ ^ (L - 2) := Real.rpow_pos_of_pos hδ (L - 2)
  let t : ℝ := τ * δ ^ (L - 2)
  have ht_mem : t ∈ Icc 0 T_eps := ⟨mul_nonneg hτ.1 hc_pos.le,
    (mul_le_mul_of_nonneg_right hτ.2 hc_pos.le).trans_eq (div_mul_cancel₀ _ hc_pos.ne')⟩
  have hcl_t := hcl t ht_mem
  rw [show t / δ ^ (L - 2) = τ from mul_div_cancel_right₀ τ hc_pos.ne'] at hcl_t
  have h1 : ‖δ⁻¹ • w τ‖ ≤ B + ε :=
    (norm_le_norm_sub_add _ (u t)).trans (by linarith [hu_bd t ht_mem])
  have h2 : ‖w τ‖ = δ * ‖δ⁻¹ • w τ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),
      ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
  rw [h2, mul_comm (B + ε) δ]
  exact mul_le_mul_of_nonneg_left h1 hδ.le

private theorem thm_align_init_exists_align {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    {loss : ℝ → ℝ → ℝ} (hH : IsHomogeneousNet L H) (hloss : IsAdmissibleLoss loss)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    {w₀ : EuclideanSpace ℝ (Fin k)}
    (hzero : ¬ ∃ u : ℝ → EuclideanSpace ℝ (Fin k),
      ODE.IsGlobalForwardODESol (gradient (ncf (-lossDerivVec loss 0 y) X H)) univ w₀ u ∧
        Tendsto u atTop (𝓝 0)) :
    ∃ η > (0 : ℝ), ∃ u_star : EuclideanSpace ℝ (Fin k),
      IsNonnegSphereKKTPoint 1 (ncf (-lossDerivVec loss 0 y) X H) u_star ∧
      ∀ ε ∈ Ioo (0 : ℝ) (η / 2), ∃ T_eps > (0 : ℝ),
        ∃ B_tilde_eps > (0 : ℝ), ∃ delta_bar > (0 : ℝ),
          ∀ δ ∈ Ioo (0 : ℝ) delta_bar,
            (∃ w : ℝ → EuclideanSpace ℝ (Fin k),
              ODE.IsLocalForwardODESol (-gradient (empiricalLoss loss X y H)) univ (δ • w₀)
                (T_eps / δ ^ (L - 2)) w ∧
              ∀ y' : ℝ → EuclideanSpace ℝ (Fin k),
                ODE.IsLocalForwardODESol (-gradient (empiricalLoss loss X y H)) univ (δ • w₀)
                  (T_eps / δ ^ (L - 2)) y' →
                EqOn y' w (Icc 0 (T_eps / δ ^ (L - 2)))) ∧
            (∀ w : ℝ → EuclideanSpace ℝ (Fin k),
              w 0 = δ • w₀ →
              (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)),
                HasDerivWithinAt w (-gradient (empiricalLoss loss X y H) (w t))
                  (Icc 0 (T_eps / δ ^ (L - 2))) t) →
              (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)), ‖w t‖ ≤ B_tilde_eps * δ) ∧
              δ * η / 2 ≤ ‖w (T_eps / δ ^ (L - 2))‖ ∧
              1 - (1 + 3 / η) * ε ≤
                ⟪u_star,
                  ‖w (T_eps / δ ^ (L - 2))‖⁻¹ • w (T_eps / δ ^ (L - 2))⟫_ℝ) := by
  let z : EuclideanSpace ℝ (Fin n) := -lossDerivVec loss 0 y
  obtain ⟨u, η_tilde, _, u_star, ⟨hη_tilde, _⟩, hkkt, h_eps⟩ := lemma_low_bd_U hH z X w₀ hzero
  let η : ℝ := min η_tilde 1
  have hη_pos : 0 < η := lt_min hη_tilde one_pos
  have hη_le : η ≤ η_tilde := min_le_left _ _
  refine ⟨η, hη_pos, u_star, hkkt, fun ε hε ↦ ?_⟩
  have hε1 : ε < 1 := by linarith [hε.2, min_le_right η_tilde (1 : ℝ)]
  obtain ⟨T_eps, hT_ge, B_eps, hB_eps, hT_pos, hu_all, hu0, _, halign, _⟩ :=
    h_eps ε ⟨hε.1, hε1⟩
  have hu_sol : ODE.IsLocalForwardODESol (gradient (ncf z X H)) univ w₀ T_eps u :=
    ⟨hT_pos.le, hu0, fun _ _ ↦ mem_univ _, fun t ht ↦ (hu_all t ht).1⟩
  obtain ⟨delta_bar, hdb_pos, _, hres⟩ :=
    rescaled_flow_closeness_and_existence hH hloss X y w₀ u
      hT_pos hB_eps hε.1 hu_sol (fun t ht ↦ (hu_all t ht).2.2)
  refine ⟨T_eps, hT_pos, B_eps + ε, add_pos hB_eps hε.1, delta_bar, hdb_pos, fun δ hδ ↦ ?_⟩
  obtain ⟨hclose, hex⟩ := hres δ hδ
  refine ⟨hex, fun w hw0 hw_deriv ↦ ?_⟩
  have hcl := hclose T_eps ⟨hT_pos.le, le_rfl⟩ w hw0 hw_deriv
  refine ⟨scaled_trajectory_norm_bound hδ.1 (fun t ht ↦ (hu_all t ht).2.2) hcl, ?_⟩
  let T_bar : ℝ := T_eps / δ ^ (L - 2)
  let ζ : EuclideanSpace ℝ (Fin k) := δ⁻¹ • w T_bar - u T_eps
  have hζ_le : ‖ζ‖ ≤ ε := hcl T_eps ⟨hT_pos.le, le_rfl⟩
  have hw_decomp : δ⁻¹ • w T_bar = u T_eps + ζ := by dsimp only [ζ]; abel
  have huT_ge : η ≤ ‖u T_eps‖ := hη_le.trans ((hu_all T_eps ⟨hT_pos.le, le_rfl⟩).2.1 hT_ge)
  have hsum_ge : η / 2 ≤ ‖u T_eps + ζ‖ := by
    have htri : ‖u T_eps‖ ≤ ‖u T_eps + ζ‖ + ‖ζ‖ := by
      simpa using norm_le_norm_sub_add (u T_eps) (-ζ)
    linarith [hε.2]
  have hsum_pos : 0 < ‖u T_eps + ζ‖ := lt_of_lt_of_le (half_pos hη_pos) hsum_ge
  have hwt : w T_bar = δ • (u T_eps + ζ) := by rw [← hw_decomp, smul_inv_smul₀ hδ.1.ne']
  have hwT_norm : ‖w T_bar‖ = δ * ‖u T_eps + ζ‖ := by
    rw [hwt, norm_smul, Real.norm_of_nonneg hδ.1.le]
  refine ⟨by rw [hwT_norm]; nlinarith [hδ.1], ?_⟩
  have hdir_eq : ‖w T_bar‖⁻¹ • w T_bar = ‖u T_eps + ζ‖⁻¹ • (u T_eps + ζ) := by
    rw [hwT_norm, hwt, mul_inv, smul_smul]; congr 1; field_simp [hδ.1.ne', hsum_pos.ne']
  rw [hdir_eq, inner_smul_right, inner_add_right]
  have hus_norm : ‖u_star‖ = 1 :=
    (sq_eq_one_iff.mp ((isSphereKKTPoint_ncf_iff hH.toIsSmoothHomogeneousNet z X u_star).mp
      (isNonnegSphereKKTPoint_iff.mp hkkt).1 |>.1)).resolve_right (by linarith [norm_nonneg u_star])
  have huT_pos : 0 < ‖u T_eps‖ := lt_of_lt_of_le hη_pos huT_ge
  have hin1 : (1 - ε) * ‖u T_eps‖ ≤ ⟪u_star, u T_eps⟫_ℝ := by
    have hrew : ⟪u_star, u T_eps⟫_ℝ = ‖u T_eps‖ * ⟪‖u T_eps‖⁻¹ • u T_eps, u_star⟫_ℝ := by
      rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real, ← mul_assoc,
        mul_inv_cancel₀ huT_pos.ne', one_mul]
    rw [hrew]; nlinarith [halign, huT_pos]
  have hin2 : -ε ≤ ⟪u_star, ζ⟫_ℝ := by
    have hcs : |⟪u_star, ζ⟫_ℝ| ≤ ‖u_star‖ * ‖ζ‖ := abs_real_inner_le_norm u_star ζ
    rw [hus_norm, one_mul] at hcs; linarith [(abs_le.mp hcs).1]
  have hcomb : ((1 - ε) * ‖u T_eps‖ - ε) / ‖u T_eps + ζ‖ ≤
      ‖u T_eps + ζ‖⁻¹ * (⟪u_star, u T_eps⟫_ℝ + ⟪u_star, ζ⟫_ℝ) := by
    rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right (by linarith) hsum_pos.le
  have hsum_le : ‖u T_eps + ζ‖ ≤ ‖u T_eps‖ + ε := (norm_add_le (u T_eps) ζ).trans (by gcongr)
  have hε_pos : 0 < ε := hε.1
  have hterm1 : (1 - ε) * (1 - ε / η) ≤ (1 - ε) * ‖u T_eps‖ / ‖u T_eps + ζ‖ := by
    have hstep1 : (1 - ε) * (1 - ε / η) ≤ (1 - ε) / (1 + ε / η) := by
      rw [le_div_iff₀ (by positivity : 0 < 1 + ε / η),
        show (1 - ε) * (1 - ε / η) * (1 + ε / η) = (1 - ε) * (1 - (ε / η) ^ 2) by ring]
      exact mul_le_of_le_one_right (by linarith [hε1]) (by nlinarith [sq_nonneg (ε / η)])
    have hstep2 : (1 - ε) / (1 + ε / η) ≤ (1 - ε) * ‖u T_eps‖ / (‖u T_eps‖ + ε) := by
      rw [(show (1 - ε) * ‖u T_eps‖ / (‖u T_eps‖ + ε) = (1 - ε) / (1 + ε / ‖u T_eps‖) by
        field_simp [huT_pos.ne'])]
      exact div_le_div_of_nonneg_left (by linarith [hε1]) (by positivity) (by gcongr)
    exact hstep1.trans (hstep2.trans (div_le_div_of_nonneg_left
      (mul_nonneg (by linarith [hε1]) huT_pos.le) hsum_pos hsum_le))
  have hterm2 : -2 * ε / η ≤ -ε / ‖u T_eps + ζ‖ := by
    have hpos_div : ε / ‖u T_eps + ζ‖ ≤ ε / (η / 2) :=
      div_le_div_of_nonneg_left hε.1.le (half_pos hη_pos) hsum_ge
    rw [show -2 * ε / η = -(ε / (η / 2)) by ring,
      show -ε / ‖u T_eps + ζ‖ = -(ε / ‖u T_eps + ζ‖) by ring]
    linarith
  have hfin : 1 - (1 + 3 / η) * ε ≤ (1 - ε) * (1 - ε / η) + -2 * ε / η := by
    have heq : (1 - ε) * (1 - ε / η) + -2 * ε / η - (1 - (1 + 3 / η) * ε) = ε ^ 2 / η := by
      field_simp [hη_pos.ne']; ring
    linarith [show 0 ≤ ε ^ 2 / η by positivity]
  rw [show ((1 - ε) * ‖u T_eps‖ - ε) / ‖u T_eps + ζ‖ =
    (1 - ε) * ‖u T_eps‖ / ‖u T_eps + ζ‖ + (-ε / ‖u T_eps + ζ‖) by ring] at hcomb
  linarith

/-- **Early directional convergence with local solution existence**:
strengthening of `thm_align_init` delivering `η > 0` and either a fixed non-negative sphere KKT
point `u_star` of `ncf (-lossDerivVec loss 0 y) X H` (with alignment and `‖w‖ ≥ δ * η / 2`) or
the small-norm alternative `‖w‖ ≤ 2 * δ * ε`, together with unique local forward empirical-loss
flow existence for every `ε ∈ (0, η / 2)` and `δ ∈ (0, delta_bar)`. -/
theorem thm_align_init_exists {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    {loss : ℝ → ℝ → ℝ} (hH : IsHomogeneousNet L H) (hloss : IsAdmissibleLoss loss)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : ‖w₀‖ = 1) :
    ∃ η > (0 : ℝ),
      (∃ u_star : EuclideanSpace ℝ (Fin k),
        IsNonnegSphereKKTPoint 1 (ncf (-lossDerivVec loss 0 y) X H) u_star ∧
        ∀ ε ∈ Ioo (0 : ℝ) (η / 2), ∃ T_eps > (0 : ℝ),
          ∃ B_tilde_eps > (0 : ℝ), ∃ delta_bar > (0 : ℝ),
            ∀ δ ∈ Ioo (0 : ℝ) delta_bar,
              (∃ w : ℝ → EuclideanSpace ℝ (Fin k),
                ODE.IsLocalForwardODESol (-gradient (empiricalLoss loss X y H)) univ (δ • w₀)
                  (T_eps / δ ^ (L - 2)) w ∧
                ∀ y' : ℝ → EuclideanSpace ℝ (Fin k),
                  ODE.IsLocalForwardODESol (-gradient (empiricalLoss loss X y H)) univ (δ • w₀)
                    (T_eps / δ ^ (L - 2)) y' →
                  EqOn y' w (Icc 0 (T_eps / δ ^ (L - 2)))) ∧
              (∀ w : ℝ → EuclideanSpace ℝ (Fin k),
                w 0 = δ • w₀ →
                (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)),
                  HasDerivWithinAt w (-gradient (empiricalLoss loss X y H) (w t))
                    (Icc 0 (T_eps / δ ^ (L - 2))) t) →
                (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)), ‖w t‖ ≤ B_tilde_eps * δ) ∧
                δ * η / 2 ≤ ‖w (T_eps / δ ^ (L - 2))‖ ∧
                1 - (1 + 3 / η) * ε ≤
                  ⟪u_star,
                    ‖w (T_eps / δ ^ (L - 2))‖⁻¹ • w (T_eps / δ ^ (L - 2))⟫_ℝ)) ∨
      (∀ ε ∈ Ioo (0 : ℝ) (η / 2), ∃ T_eps > (0 : ℝ),
        ∃ B_tilde_eps > (0 : ℝ), ∃ delta_bar > (0 : ℝ),
          ∀ δ ∈ Ioo (0 : ℝ) delta_bar,
            (∃ w : ℝ → EuclideanSpace ℝ (Fin k),
              ODE.IsLocalForwardODESol (-gradient (empiricalLoss loss X y H)) univ (δ • w₀)
                (T_eps / δ ^ (L - 2)) w ∧
              ∀ y' : ℝ → EuclideanSpace ℝ (Fin k),
                ODE.IsLocalForwardODESol (-gradient (empiricalLoss loss X y H)) univ (δ • w₀)
                  (T_eps / δ ^ (L - 2)) y' →
                EqOn y' w (Icc 0 (T_eps / δ ^ (L - 2)))) ∧
            (∀ w : ℝ → EuclideanSpace ℝ (Fin k),
              w 0 = δ • w₀ →
              (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)),
                HasDerivWithinAt w (-gradient (empiricalLoss loss X y H) (w t))
                  (Icc 0 (T_eps / δ ^ (L - 2))) t) →
              (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)), ‖w t‖ ≤ B_tilde_eps * δ) ∧
              ‖w (T_eps / δ ^ (L - 2))‖ ≤ 2 * δ * ε)) := by
  let z : EuclideanSpace ℝ (Fin n) := -lossDerivVec loss 0 y
  by_cases hzero : ∃ u : ℝ → EuclideanSpace ℝ (Fin k),
      ODE.IsGlobalForwardODESol (gradient (ncf z X H)) univ w₀ u ∧ Tendsto u atTop (𝓝 0)
  · obtain ⟨u, hu_sol, hu_lim⟩ := hzero
    obtain ⟨_, hanti, _, _⟩ := lemma_ncf_convg_global hH z X hu_sol
    refine ⟨2, two_pos, Or.inr fun ε hε ↦ ?_⟩
    obtain ⟨T_eps, hT1, hTu⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (hu_lim.eventually (Metric.ball_mem_nhds 0 hε.1))).exists
    have hT_pos : 0 < T_eps := zero_lt_one.trans_le hT1
    have hTu_le : ‖u T_eps‖ ≤ ε := (mem_ball_zero_iff.mp hTu).le
    have hu_bd : ∀ t ∈ Icc 0 T_eps, ‖u t‖ ≤ (1 : ℝ) := fun t ht ↦ by
      calc ‖u t‖ ≤ ‖u 0‖ := hanti le_rfl ht.1 ht.1
        _ = ‖w₀‖ := by rw [hu_sol.apply_zero]
        _ = 1 := hw₀
    obtain ⟨delta_bar, hdb_pos, _, hres⟩ :=
      rescaled_flow_closeness_and_existence hH hloss X y w₀ u
        hT_pos one_pos hε.1 (hu_sol.restrict_Icc hT_pos.le) hu_bd
    refine ⟨T_eps, hT_pos, 1 + ε, by linarith [hε.1], delta_bar, hdb_pos, fun δ hδ ↦ ?_⟩
    obtain ⟨hclose, hex⟩ := hres δ hδ
    refine ⟨hex, fun w hw0 hw_deriv ↦ ?_⟩
    have hcl := hclose T_eps ⟨hT_pos.le, le_rfl⟩ w hw0 hw_deriv
    refine ⟨scaled_trajectory_norm_bound hδ.1 hu_bd hcl, ?_⟩
    have hcl_T := hcl T_eps ⟨hT_pos.le, le_rfl⟩
    have h1 : ‖δ⁻¹ • w (T_eps / δ ^ (L - 2))‖ ≤ 2 * ε :=
      (norm_le_norm_sub_add _ (u T_eps)).trans (by linarith [hcl_T, hTu_le])
    have h2 : ‖w (T_eps / δ ^ (L - 2))‖ = δ * ‖δ⁻¹ • w (T_eps / δ ^ (L - 2))‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.1.le),
        ← mul_assoc, mul_inv_cancel₀ hδ.1.ne', one_mul]
    calc ‖w (T_eps / δ ^ (L - 2))‖ = δ * ‖δ⁻¹ • w (T_eps / δ ^ (L - 2))‖ := h2
      _ ≤ δ * (2 * ε) := mul_le_mul_of_nonneg_left h1 hδ.1.le
      _ = 2 * δ * ε := by ring
  · obtain ⟨η, hη, u_star, hkkt, hrest⟩ := thm_align_init_exists_align hH hloss X y hzero
    exact ⟨η, hη, Or.inl ⟨u_star, hkkt, hrest⟩⟩

/-- **Early directional convergence in deep homogeneous networks (Theorem 1)**: for any fixed
unit initialization `w₀`, `IsHomogeneousNet L H`
(`L > 2`), and admissible loss `loss`, there exists `η > 0` independent of `ε`, `δ` such that
either there exists a fixed non-negative sphere KKT point `u_star` of
`ncf (-lossDerivVec loss 0 y) X H` toward which all small-initialization empirical-loss gradient
flows align at `T_eps / δ ^ (L - 2)` with norm at least `δ * η / 2`, or for every `ε ∈ (0, η / 2)`
they lie in the ball of radius `2 * δ * ε`. -/
theorem thm_align_init {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    {loss : ℝ → ℝ → ℝ} (hH : IsHomogeneousNet L H) (hloss : IsAdmissibleLoss loss)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : ‖w₀‖ = 1) :
    ∃ η > (0 : ℝ),
      (∃ u_star : EuclideanSpace ℝ (Fin k),
        IsNonnegSphereKKTPoint 1 (ncf (-lossDerivVec loss 0 y) X H) u_star ∧
        ∀ ε ∈ Ioo (0 : ℝ) (η / 2), ∃ T_eps > (0 : ℝ),
          ∃ B_tilde_eps > (0 : ℝ), ∃ delta_bar > (0 : ℝ),
            ∀ δ ∈ Ioo (0 : ℝ) delta_bar, ∀ w : ℝ → EuclideanSpace ℝ (Fin k),
              w 0 = δ • w₀ →
              (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)),
                HasDerivWithinAt w (-gradient (empiricalLoss loss X y H) (w t))
                  (Icc 0 (T_eps / δ ^ (L - 2))) t) →
              (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)), ‖w t‖ ≤ B_tilde_eps * δ) ∧
              δ * η / 2 ≤ ‖w (T_eps / δ ^ (L - 2))‖ ∧
              1 - (1 + 3 / η) * ε ≤
                ⟪u_star, ‖w (T_eps / δ ^ (L - 2))‖⁻¹ • w (T_eps / δ ^ (L - 2))⟫_ℝ) ∨
      (∀ ε ∈ Ioo (0 : ℝ) (η / 2), ∃ T_eps > (0 : ℝ),
        ∃ B_tilde_eps > (0 : ℝ), ∃ delta_bar > (0 : ℝ),
          ∀ δ ∈ Ioo (0 : ℝ) delta_bar, ∀ w : ℝ → EuclideanSpace ℝ (Fin k),
            w 0 = δ • w₀ →
            (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)),
              HasDerivWithinAt w (-gradient (empiricalLoss loss X y H) (w t))
                (Icc 0 (T_eps / δ ^ (L - 2))) t) →
            (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)), ‖w t‖ ≤ B_tilde_eps * δ) ∧
            ‖w (T_eps / δ ^ (L - 2))‖ ≤ 2 * δ * ε) := by
  obtain ⟨η, hη, hbranch⟩ := thm_align_init_exists hH hloss X y hw₀
  refine ⟨η, hη, hbranch.imp
    (fun ⟨u_star, hkkt, hrest⟩ ↦ ⟨u_star, hkkt, fun ε hε ↦ by
      obtain ⟨T_eps, hT, B_tilde_eps, hB, delta_bar, hdb, hδ⟩ := hrest ε hε
      exact ⟨T_eps, hT, B_tilde_eps, hB, delta_bar, hdb, fun δ hδ' ↦ (hδ δ hδ').2⟩⟩)
    (fun hrest ε hε ↦ by
      obtain ⟨T_eps, hT, B_tilde_eps, hB, delta_bar, hdb, hδ⟩ := hrest ε hε
      exact ⟨T_eps, hT, B_tilde_eps, hB, delta_bar, hdb, fun δ hδ' ↦ (hδ δ hδ').2⟩)⟩

/-- **Theorem 1 specialization for square loss (`main.tex:171`)**:
`-lossDerivVec squareLoss 0 y = y`, so directional alignment targets a non-negative sphere KKT
point of `ncf y X H`. -/
theorem thm_align_init_squareLoss {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : ‖w₀‖ = 1) :
    ∃ η > (0 : ℝ),
      (∃ u_star : EuclideanSpace ℝ (Fin k),
        IsNonnegSphereKKTPoint 1 (ncf y X H) u_star ∧
        ∀ ε ∈ Ioo (0 : ℝ) (η / 2), ∃ T_eps > (0 : ℝ),
          ∃ B_tilde_eps > (0 : ℝ), ∃ delta_bar > (0 : ℝ),
            ∀ δ ∈ Ioo (0 : ℝ) delta_bar, ∀ w : ℝ → EuclideanSpace ℝ (Fin k),
              w 0 = δ • w₀ →
              (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)),
                HasDerivWithinAt w (-gradient (empiricalLoss squareLoss X y H) (w t))
                  (Icc 0 (T_eps / δ ^ (L - 2))) t) →
              (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)), ‖w t‖ ≤ B_tilde_eps * δ) ∧
              δ * η / 2 ≤ ‖w (T_eps / δ ^ (L - 2))‖ ∧
              1 - (1 + 3 / η) * ε ≤
                ⟪u_star, ‖w (T_eps / δ ^ (L - 2))‖⁻¹ • w (T_eps / δ ^ (L - 2))⟫_ℝ) ∨
      (∀ ε ∈ Ioo (0 : ℝ) (η / 2), ∃ T_eps > (0 : ℝ),
        ∃ B_tilde_eps > (0 : ℝ), ∃ delta_bar > (0 : ℝ),
          ∀ δ ∈ Ioo (0 : ℝ) delta_bar, ∀ w : ℝ → EuclideanSpace ℝ (Fin k),
            w 0 = δ • w₀ →
            (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)),
              HasDerivWithinAt w (-gradient (empiricalLoss squareLoss X y H) (w t))
                (Icc 0 (T_eps / δ ^ (L - 2))) t) →
            (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)), ‖w t‖ ≤ B_tilde_eps * δ) ∧
            ‖w (T_eps / δ ^ (L - 2))‖ ≤ 2 * δ * ε) := by
  simpa only [neg_lossDerivVec_squareLoss_zero] using
    thm_align_init hH isAdmissibleLoss_squareLoss X y hw₀

/-- **Theorem 1 specialization for logistic loss (`main.tex:171`)**:
`-lossDerivVec logisticLoss 0 y = (1 / 2 : ℝ) • y`, so directional alignment targets a
non-negative sphere KKT point of `ncf ((1 / 2 : ℝ) • y) X H`. -/
theorem thm_align_init_logisticLoss {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : ‖w₀‖ = 1) :
    ∃ η > (0 : ℝ),
      (∃ u_star : EuclideanSpace ℝ (Fin k),
        IsNonnegSphereKKTPoint 1 (ncf ((1 / 2 : ℝ) • y) X H) u_star ∧
        ∀ ε ∈ Ioo (0 : ℝ) (η / 2), ∃ T_eps > (0 : ℝ),
          ∃ B_tilde_eps > (0 : ℝ), ∃ delta_bar > (0 : ℝ),
            ∀ δ ∈ Ioo (0 : ℝ) delta_bar, ∀ w : ℝ → EuclideanSpace ℝ (Fin k),
              w 0 = δ • w₀ →
              (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)),
                HasDerivWithinAt w (-gradient (empiricalLoss logisticLoss X y H) (w t))
                  (Icc 0 (T_eps / δ ^ (L - 2))) t) →
              (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)), ‖w t‖ ≤ B_tilde_eps * δ) ∧
              δ * η / 2 ≤ ‖w (T_eps / δ ^ (L - 2))‖ ∧
              1 - (1 + 3 / η) * ε ≤
                ⟪u_star, ‖w (T_eps / δ ^ (L - 2))‖⁻¹ • w (T_eps / δ ^ (L - 2))⟫_ℝ) ∨
      (∀ ε ∈ Ioo (0 : ℝ) (η / 2), ∃ T_eps > (0 : ℝ),
        ∃ B_tilde_eps > (0 : ℝ), ∃ delta_bar > (0 : ℝ),
          ∀ δ ∈ Ioo (0 : ℝ) delta_bar, ∀ w : ℝ → EuclideanSpace ℝ (Fin k),
            w 0 = δ • w₀ →
            (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)),
              HasDerivWithinAt w (-gradient (empiricalLoss logisticLoss X y H) (w t))
                (Icc 0 (T_eps / δ ^ (L - 2))) t) →
            (∀ t ∈ Icc 0 (T_eps / δ ^ (L - 2)), ‖w t‖ ≤ B_tilde_eps * δ) ∧
            ‖w (T_eps / δ ^ (L - 2))‖ ≤ 2 * δ * ε) := by
  simpa only [neg_lossDerivVec_logisticLoss_zero] using
    thm_align_init hH isAdmissibleLoss_logisticLoss X y hw₀

end MainTheorem

/-! ### 4. Concrete Multi-Dimensional Squared-ReLU Non-Vacuity Witness -/

section NonVacuityWitness

private noncomputable def sqReluScalar (t : ℝ) : ℝ := (max t 0) ^ 2

private lemma hasDerivAt_sqReluScalar (t : ℝ) :
    HasDerivAt sqReluScalar (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : sqReluScalar =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with y hy
      simp [sqReluScalar, max_eq_right hy.le]
    simpa [max_eq_right ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [show (2 : ℝ) * max (0 : ℝ) 0 = 0 by simp, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun r : ℝ ↦ ‖r‖) (fun r ↦ ?_) ?_
    · simp only [sqReluScalar, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, smul_eq_mul, norm_mul, norm_inv]
      rcases le_or_gt r 0 with hr | hr
      · rw [zero_add, max_eq_right hr]; simp
      · rw [zero_add, max_eq_left hr.le, Real.norm_of_nonneg (sq_nonneg r), sq,
          ← mul_assoc, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne', one_mul]
    · simpa using (continuous_norm.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · have hev : sqReluScalar =ᶠ[𝓝 t] fun y : ℝ ↦ y ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      simp [sqReluScalar, max_eq_left hy.le]
    simpa [max_eq_left ht.le] using ((hasDerivAt_id' t).pow 2).congr_of_eventuallyEq hev

private lemma isDefinableFun_linear_two_coords (D : Real.OMinimalStructure) (c₀ c₁ : ℝ)
    (i₀ i₁ : Fin 6) :
    D.IsDefinableFun Set.univ (fun w : Fin 6 → ℝ ↦ w i₀ * c₀ + w i₁ * c₁) := by
  have hU := Real.OMinimalStructure.IsDefinable.univ D 6
  exact ((Real.OMinimalStructure.IsDefinableFun.proj hU i₀).mul
      (Real.OMinimalStructure.IsDefinableFun.const hU c₀)).add
    ((Real.OMinimalStructure.IsDefinableFun.proj hU i₁).mul
      (Real.OMinimalStructure.IsDefinableFun.const hU c₁))

private lemma isDefinableFun_max_zero {n : ℕ} (D : Real.OMinimalStructure)
    {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun Set.univ f) :
    D.IsDefinableFun Set.univ (fun w ↦ max (f w) 0) := by
  have hU := Real.OMinimalStructure.IsDefinable.univ D n
  refine ((hf.add hf.abs).div (Real.OMinimalStructure.IsDefinableFun.const hU 2)
    (fun _ _ ↦ by norm_num)).congr fun w _ ↦ ?_
  dsimp only
  rcases le_total 0 (f w) with hw | hw
  · rw [abs_of_nonneg hw, max_eq_left hw]; ring
  · rw [abs_of_nonpos hw, max_eq_right hw]; ring

private lemma locallyLipschitz_max_zero {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} (hf : LocallyLipschitz f) :
    LocallyLipschitz (fun w ↦ max (f w) 0) :=
  (LipschitzWith.id.max (LipschitzWith.const 0)).locallyLipschitz.comp hf

private lemma locallyLipschitz_sqRelu_net_coord {k : ℕ} (i : Fin k) :
    LocallyLipschitz (fun w : EuclideanSpace ℝ (Fin k) ↦ w.ofLp i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).lipschitzWith.locallyLipschitz

private lemma locallyLipschitz_linear2 (c₀ c₁ : ℝ) (i₀ i₁ : Fin 6) :
    LocallyLipschitz (fun w : EuclideanSpace ℝ (Fin 6) ↦ w.ofLp i₀ * c₀ + w.ofLp i₁ * c₁) :=
  locallyLipschitz_smul_real (locallyLipschitz_sqRelu_net_coord i₀)
    (LipschitzWith.const c₀).locallyLipschitz |>.add
    (locallyLipschitz_smul_real (locallyLipschitz_sqRelu_net_coord i₁)
      (LipschitzWith.const c₁).locallyLipschitz)

private lemma locallyLipschitz_of_eq {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {f g : E → F} (hf : LocallyLipschitz f)
    (h : ∀ w, f w = g w) : LocallyLipschitz g :=
  (funext h) ▸ hf

private lemma max_linear2_smul (i₀ i₁ : Fin 6) {c : ℝ} (hc : 0 < c)
    (w : EuclideanSpace ℝ (Fin 6)) (a b : ℝ) :
    max ((c • w).ofLp i₀ * a + (c • w).ofLp i₁ * b) 0 =
      c * max (w.ofLp i₀ * a + w.ofLp i₁ * b) 0 := by
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [show c * w.ofLp i₀ * a + c * w.ofLp i₁ * b = c * (w.ofLp i₀ * a + w.ofLp i₁ * b) by ring]
  simpa [mul_zero] using (mul_max_of_nonneg (w.ofLp i₀ * a + w.ofLp i₁ * b) 0 hc.le).symm

/-- **Concrete multi-dimensional Squared-ReLU non-vacuity witness**: for the explicit 2-layer
width-2 Squared-ReLU network
$H(\mathbf{x}; \mathbf{w}) = w_0 \max(w_2 x_0 + w_3 x_1, 0)^2 +
w_1 \max(w_4 x_0 + w_5 x_1, 0)^2$ ($L = 3 > 2$), non-collinear dataset
$\mathbf{X} = [(1, 0), (0, 1)]$, $\mathbf{y} = [1, 1]$, unit initialization
$\mathbf{w}_0 = \frac{1}{2}(1, 1, 1, 0, 0, 1)$, and `squareLoss`, $H$ is definable in every
o-minimal structure on $\mathbb{R}$, satisfies `IsHomogeneousNet 3 H` for any o-minimal
structure expanding $\exp$, and non-vacuously inhabits the fixed-KKT directional-alignment
branch of `thm_align_init_exists`. -/
theorem exists_nonvacuous_squared_relu_thm_align_init :
    let H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 6) → ℝ := fun x w ↦
      w.ofLp 0 * (max (w.ofLp 2 * x.ofLp 0 + w.ofLp 3 * x.ofLp 1) 0) ^ 2 +
        w.ofLp 1 * (max (w.ofLp 4 * x.ofLp 0 + w.ofLp 5 * x.ofLp 1) 0) ^ 2
    ∃ (X : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2))
      (w₀ : EuclideanSpace ℝ (Fin 6)),
      X 0 ≠ X 1 ∧ y = WithLp.toLp 2 ![1, 1] ∧ ‖w₀‖ = 1 ∧ 0 < ncf y X H w₀ ∧
      (∀ D : Real.OMinimalStructure, ∀ x,
        D.IsDefinableFun Set.univ (fun w : Fin 6 → ℝ ↦ H x (WithLp.toLp 2 w))) ∧
      ∀ D : Real.OMinimalStructure,
        D.IsDefinableFun Set.univ (fun t : Fin 1 → ℝ ↦ Real.exp (t 0)) →
        IsHomogeneousNet 3 H ∧ IsAdmissibleLoss squareLoss ∧
        (∃ η > (0 : ℝ), ∃ u_star : EuclideanSpace ℝ (Fin 6),
          IsNonnegSphereKKTPoint 1 (ncf (-lossDerivVec squareLoss 0 y) X H) u_star ∧
          ∀ ε ∈ Ioo (0 : ℝ) (η / 2), ∃ T_eps > (0 : ℝ),
            ∃ B_tilde_eps > (0 : ℝ), ∃ delta_bar > (0 : ℝ),
              ∀ δ ∈ Ioo (0 : ℝ) delta_bar,
                (∃ w : ℝ → EuclideanSpace ℝ (Fin 6),
                  ODE.IsLocalForwardODESol (-gradient (empiricalLoss squareLoss X y H)) univ
                    (δ • w₀) (T_eps / δ ^ ((3 : ℝ) - 2)) w ∧
                  ∀ y' : ℝ → EuclideanSpace ℝ (Fin 6),
                    ODE.IsLocalForwardODESol (-gradient (empiricalLoss squareLoss X y H)) univ
                      (δ • w₀) (T_eps / δ ^ ((3 : ℝ) - 2)) y' →
                    EqOn y' w (Icc 0 (T_eps / δ ^ ((3 : ℝ) - 2)))) ∧
                (∀ w : ℝ → EuclideanSpace ℝ (Fin 6),
                  w 0 = δ • w₀ →
                  (∀ t ∈ Icc 0 (T_eps / δ ^ ((3 : ℝ) - 2)),
                    HasDerivWithinAt w (-gradient (empiricalLoss squareLoss X y H) (w t))
                      (Icc 0 (T_eps / δ ^ ((3 : ℝ) - 2))) t) →
                  (∀ t ∈ Icc 0 (T_eps / δ ^ ((3 : ℝ) - 2)), ‖w t‖ ≤ B_tilde_eps * δ) ∧
                  δ * η / 2 ≤ ‖w (T_eps / δ ^ ((3 : ℝ) - 2))‖ ∧
                  1 - (1 + 3 / η) * ε ≤
                    ⟪u_star,
                      ‖w (T_eps / δ ^ ((3 : ℝ) - 2))‖⁻¹ •
                        w (T_eps / δ ^ ((3 : ℝ) - 2))⟫_ℝ)) := by
  let H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 6) → ℝ := fun x w ↦
    w.ofLp 0 * (max (w.ofLp 2 * x.ofLp 0 + w.ofLp 3 * x.ofLp 1) 0) ^ 2 +
      w.ofLp 1 * (max (w.ofLp 4 * x.ofLp 0 + w.ofLp 5 * x.ofLp 1) 0) ^ 2
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1] ]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let w₀ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2, 0, 0, 1 / 2]
  have hX_ne : X 0 ≠ X 1 := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    norm_num [X] at h0
  have hw₀_norm : ‖w₀‖ = 1 := by
    have hsq : ‖w₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [w₀, Fin.sum_univ_succ]; norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg w₀])
  have hncf_pos : 0 < ncf y X H w₀ := by
    rw [ncf_apply, Fin.sum_univ_two]
    have h0 : H (X 0) w₀ = 1 / 8 := by dsimp only [H, X, w₀]; norm_num
    have h1 : H (X 1) w₀ = 1 / 8 := by dsimp only [H, X, w₀]; norm_num
    have hy0 : y.ofLp 0 = 1 := by simp [y]
    have hy1 : y.ofLp 1 = 1 := by simp [y]
    rw [h0, h1, hy0, hy1]; norm_num
  have hdef : ∀ D : Real.OMinimalStructure, ∀ x,
      D.IsDefinableFun Set.univ (fun w : Fin 6 → ℝ ↦ H x (WithLp.toLp 2 w)) := fun D x ↦ by
    have hU := Real.OMinimalStructure.IsDefinable.univ D 6
    have ha0 := isDefinableFun_max_zero D
      (isDefinableFun_linear_two_coords D (x.ofLp 0) (x.ofLp 1) 2 3)
    have ha1 := isDefinableFun_max_zero D
      (isDefinableFun_linear_two_coords D (x.ofLp 0) (x.ofLp 1) 4 5)
    have ht0 := (Real.OMinimalStructure.IsDefinableFun.proj hU 0).mul (ha0.mul ha0)
    have ht1 := (Real.OMinimalStructure.IsDefinableFun.proj hU 1).mul (ha1.mul ha1)
    exact (ht0.add ht1).congr fun w _ ↦ by dsimp only [H]; simp only [sq]
  have hhom : ∀ x (c : ℝ), 0 < c → ∀ w, H x (c • w) = c ^ (3 : ℝ) * H x w := fun x c hc w ↦ by
    dsimp only [H]
    rw [max_linear2_smul 2 3 hc w, max_linear2_smul 4 5 hc w]
    simp only [PiLp.smul_apply, smul_eq_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    ring
  have hlip : ∀ x, LocallyLipschitz (H x) := fun x ↦ by
    have hm0 := locallyLipschitz_max_zero (locallyLipschitz_linear2 (x.ofLp 0) (x.ofLp 1) 2 3)
    have hm1 := locallyLipschitz_max_zero (locallyLipschitz_linear2 (x.ofLp 0) (x.ofLp 1) 4 5)
    have hs0 := locallyLipschitz_smul_real (locallyLipschitz_sqRelu_net_coord 0)
      (locallyLipschitz_smul_real hm0 hm0)
    have hs1 := locallyLipschitz_smul_real (locallyLipschitz_sqRelu_net_coord 1)
      (locallyLipschitz_smul_real hm1 hm1)
    have heq : H x = fun w ↦
        w.ofLp 0 * (max (w.ofLp 2 * x.ofLp 0 + w.ofLp 3 * x.ofLp 1) 0 *
          max (w.ofLp 2 * x.ofLp 0 + w.ofLp 3 * x.ofLp 1) 0) +
        w.ofLp 1 * (max (w.ofLp 4 * x.ofLp 0 + w.ofLp 5 * x.ofLp 1) 0 *
          max (w.ofLp 4 * x.ofLp 0 + w.ofLp 5 * x.ofLp 1) 0) := by
      ext w; dsimp only [H]; simp only [sq]
    rw [heq]; exact hs0.add hs1
  let gradH : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
    fun x w ↦
      let a0 := w.ofLp 2 * x.ofLp 0 + w.ofLp 3 * x.ofLp 1
      let a1 := w.ofLp 4 * x.ofLp 0 + w.ofLp 5 * x.ofLp 1
      WithLp.toLp 2 ![sqReluScalar a0, sqReluScalar a1,
        w.ofLp 0 * (2 * max a0 0) * x.ofLp 0, w.ofLp 0 * (2 * max a0 0) * x.ofLp 1,
        w.ofLp 1 * (2 * max a1 0) * x.ofLp 0, w.ofLp 1 * (2 * max a1 0) * x.ofLp 1]
  have hgrad_at : ∀ x w, HasGradientAt (H x) (gradH x w) w := fun x w ↦ by
    let p : Fin 6 → EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
    have ha_fd : ∀ i₀ i₁ : Fin 6, HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin 6) ↦ u.ofLp i₀ * x.ofLp 0 + u.ofLp i₁ * x.ofLp 1)
        (x.ofLp 0 • p i₀ + x.ofLp 1 • p i₁) w := fun i₀ i₁ ↦ by
      have heq : (fun u : EuclideanSpace ℝ (Fin 6) ↦
          u.ofLp i₀ * x.ofLp 0 + u.ofLp i₁ * x.ofLp 1) = x.ofLp 0 • p i₀ + x.ofLp 1 • p i₁ := by
        ext u; simp [p, mul_comm]
      exact heq ▸ (x.ofLp 0 • p i₀ + x.ofLp 1 • p i₁).hasFDerivAt
    have hsq0 := (hasDerivAt_sqReluScalar _).comp_hasFDerivAt w (ha_fd 2 3)
    have hsq1 := (hasDerivAt_sqReluScalar _).comp_hasFDerivAt w (ha_fd 4 5)
    have hsum_fd := ((p 0).hasFDerivAt.fun_mul hsq0).fun_add ((p 1).hasFDerivAt.fun_mul hsq1)
    have hH_eq : H x = fun u ↦
        (p 0 u) * (sqReluScalar (u.ofLp 2 * x.ofLp 0 + u.ofLp 3 * x.ofLp 1)) +
        (p 1 u) * (sqReluScalar (u.ofLp 4 * x.ofLp 0 + u.ofLp 5 * x.ofLp 1)) := rfl
    rw [hasGradientAt_iff_hasFDerivAt, hH_eq]
    refine hsum_fd.congr_fderiv ?_
    ext v
    simp [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six,
      gradH, p, sqReluScalar]
    ring
  have hdiff : ∀ x, Differentiable ℝ (H x) := fun x w ↦ (hgrad_at x w).differentiableAt
  have hgrad_lip : ∀ x, LocallyLipschitz (fun w ↦ gradient (H x) w) := fun x ↦ by
    rw [show (fun w ↦ gradient (H x) w) = gradH x from funext fun w ↦ (hgrad_at x w).gradient]
    have hm0 := locallyLipschitz_max_zero (locallyLipschitz_linear2 (x.ofLp 0) (x.ofLp 1) 2 3)
    have hm1 := locallyLipschitz_max_zero (locallyLipschitz_linear2 (x.ofLp 0) (x.ofLp 1) 4 5)
    have h2m0 := locallyLipschitz_smul_real (LipschitzWith.const (2 : ℝ)).locallyLipschitz hm0
    have h2m1 := locallyLipschitz_smul_real (LipschitzWith.const (2 : ℝ)).locallyLipschitz hm1
    have hmul : ∀ (i₀ : Fin 6) {g : EuclideanSpace ℝ (Fin 6) → ℝ}, LocallyLipschitz g →
        ∀ s : ℝ, LocallyLipschitz (fun w : EuclideanSpace ℝ (Fin 6) ↦ w.ofLp i₀ * g w * s) :=
      fun i₀ _ hg s ↦ locallyLipschitz_smul_real
        (locallyLipschitz_smul_real (locallyLipschitz_sqRelu_net_coord i₀) hg)
        (LipschitzWith.const s).locallyLipschitz
    have hc0 : LocallyLipschitz (fun w ↦ (gradH x w).ofLp 0) :=
      locallyLipschitz_of_eq (locallyLipschitz_smul_real hm0 hm0) fun _ ↦ by
        simp [gradH, sqReluScalar, sq]
    have hc1 : LocallyLipschitz (fun w ↦ (gradH x w).ofLp 1) :=
      locallyLipschitz_of_eq (locallyLipschitz_smul_real hm1 hm1) fun _ ↦ by
        simp [gradH, sqReluScalar, sq]
    have hc2 : LocallyLipschitz (fun w ↦ (gradH x w).ofLp 2) :=
      locallyLipschitz_of_eq (hmul 0 h2m0 (x.ofLp 0)) fun _ ↦ by simp [gradH]
    have hc3 : LocallyLipschitz (fun w ↦ (gradH x w).ofLp 3) :=
      locallyLipschitz_of_eq (hmul 0 h2m0 (x.ofLp 1)) fun _ ↦ by simp [gradH]
    have hc4 : LocallyLipschitz (fun w ↦ (gradH x w).ofLp 4) :=
      locallyLipschitz_of_eq (hmul 1 h2m1 (x.ofLp 0)) fun _ ↦ by simp [gradH]
    have hc5 : LocallyLipschitz (fun w ↦ (gradH x w).ofLp 5) :=
      locallyLipschitz_of_eq (hmul 1 h2m1 (x.ofLp 1)) fun _ ↦ by simp [gradH]
    refine locallyLipschitz_of_eq (locallyLipschitz_toLp (f := fun i w ↦ (gradH x w).ofLp i)
      fun i ↦ by fin_cases i <;> assumption) fun w ↦ by ext i; rfl
  refine ⟨X, y, w₀, hX_ne, rfl, hw₀_norm, hncf_pos, hdef, fun D hD_exp ↦ ?_⟩
  have hH_net : IsHomogeneousNet 3 H :=
    { two_lt_deg := by norm_num
      locallyLipschitz := hlip
      definable_exp := ⟨D, hD_exp, hdef D⟩
      homogeneous := hhom
      differentiable := hdiff
      locallyLipschitz_grad := hgrad_lip }
  have hzero : ¬ ∃ u : ℝ → EuclideanSpace ℝ (Fin 6),
      ODE.IsGlobalForwardODESol (gradient (ncf (-lossDerivVec squareLoss 0 y) X H)) univ w₀ u ∧
        Tendsto u atTop (𝓝 0) := by
    rintro ⟨u, hu_sol, _⟩
    have hnp := (lemma_ncf_convg_global hH_net (-lossDerivVec squareLoss 0 y) X hu_sol).1 0 le_rfl
    rw [hu_sol.apply_zero, neg_lossDerivVec_squareLoss_zero] at hnp
    exact not_lt_of_ge hnp hncf_pos
  exact ⟨hH_net, isAdmissibleLoss_squareLoss,
    thm_align_init_exists_align hH_net isAdmissibleLoss_squareLoss X y hzero⟩

end NonVacuityWitness

end Papers.arxiv_2403_08121

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, Qin Huang, "An adaptive heavy
   ball method for ill-posed inverse problems", arXiv:2404.03218,
   https://arxiv.org/abs/2404.03218. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03218.Defs
public import Papers.arxiv_2404_03218.Solution
public import Papers.arxiv_2404_03218.Algorithms

/-!
# Dual Derivation, Bregman Surrogate Bounds, and Finite Termination

Formalization of Section 2.2 of Jin–Huang (`arXiv:2404.03218`):
1. The Fenchel dual formulation (`dualObjective`), weak duality identities, continuous
   differentiability and gradient formula for `dualObjective`, and pushforward of heavy ball
   iterations on `dualObjective` under $A^*$ to the AHB recursion (`ahbSeq`, `ahb0Seq`).
2. One-step Bregman descent bounds and the surrogate
   inequality (Section 2.2, Eq. (20), Lemma 2.1).
3. Monotonic Bregman descent and $B_{2\rho}(x_0)$ ball invariance (Lemma 2.2).
4. Finite termination under the discrepancy principle (Theorem 2.3) and
   the stopping index `discrepancyStop`.

## Main declarations

- Dual problem: `dualObjective`, `dualObjective_def`, `dualObjective_apply`,
  `iInf_sub_inner_eq_neg_fenchelConjugate_add`, `iInf_sub_inner_eq_neg_dualObjective`,
  `neg_dualObjective_le`, `hasGradientAt_dualObjective`, `gradient_dualObjective`,
  `continuous_gradient_dualObjective`, `adjoint_heavyBallStep_dualObjective`,
  `adjoint_heavyBall_dualObjective_eq`, `ahbSeq_eq_ahb0Seq_of_delta_zero`,
  `ahbSeq_of_dual_heavyBall`.
- One-step bounds & Lemma 2.1: `ahbSeq_gamma_succ_le`, `ahbSeq_gamma_le_gammaTilde`,
  `ahbSeq_bregmanDistReal_sub_le`, `ahbSeq_bregmanDistReal_sub_le_alpha`.
- Lemma 2.2: `ahbSeq_mem_closedBall_two_rho_and_bregmanDistReal_rMinimizer_le`,
  `ahbSeq_mem_closedBall_two_rho`, `ahbSeq_bregmanDistReal_succ_le`,
  `ahbSeq_bregmanDistReal_le_init`, `ahbSeq_sum_alpha_norm_sq_le`.
- Theorem 2.3 & stopping rule: `exists_discrepancy_termination`, `discrepancyStop`,
  `discrepancyStop_spec`, `discrepancyStop_le`, `lt_discrepancyStop`,
  `discrepancyStop_mul_le`.

## Source correspondence

- `main_2024.tex` (`arXiv:2404.03218`):
  - Dual problem: `dualObjective`, `iInf_sub_inner_eq_neg_dualObjective`,
    `gradient_dualObjective`, `ahbSeq_of_dual_heavyBall`.
  - One-step Bregman bounds:
    `ahbSeq_bregmanDistReal_sub_le`, `ahbSeq_bregmanDistReal_sub_le_alpha`.
  - Surrogate bound and Lemma 2.1:
    `ahbSeq_gamma_succ_le`, `ahbSeq_gamma_le_gammaTilde`.
  - Lemma 2.2:
    `ahbSeq_mem_closedBall_two_rho`, `ahbSeq_bregmanDistReal_succ_le`,
    `ahbSeq_bregmanDistReal_le_init`.
  - Theorem 2.3:
    `exists_discrepancy_termination`, `discrepancyStop`, `discrepancyStop_spec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03218

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Dual problem and pushforward of heavy ball under `A.adjoint` -/

section DualProblem

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The dual minimization objective for a bounded linear forward operator
$A : X \to_L Y$: $\lambda \mapsto (\mathcal{R}^*(A^* \lambda)).\mathrm{toReal} -
\langle \lambda, y \rangle$. -/
@[expose] noncomputable def dualObjective (R : X → EReal) (A : X →L[ℝ] Y) (y : Y)
    (la : Y) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ X) R (A.adjoint la)).toReal - ⟪la, y⟫_ℝ

/-- Definitional unfolding of `dualObjective`. -/
theorem dualObjective_def (R : X → EReal) (A : X →L[ℝ] Y) (y la : Y) :
    dualObjective R A y la =
      (TauCeti.fenchelConjugate (innerₗ X) R (A.adjoint la)).toReal - ⟪la, y⟫_ℝ := rfl

/-- Evaluation formula for `dualObjective`. -/
@[simp, grind =] theorem dualObjective_apply (R : X → EReal) (A : X →L[ℝ] Y) (y la : Y) :
    dualObjective R A y la =
      (TauCeti.fenchelConjugate (innerₗ X) R (A.adjoint la)).toReal - ⟪la, y⟫_ℝ := rfl

private lemma ereal_le_neg_of_le_neg {a b : EReal} (h : a ≤ -b) : b ≤ -a := by
  induction a using EReal.rec <;> induction b using EReal.rec <;>
    simp_all [← EReal.coe_neg]; linarith

private lemma ereal_neg_iSup {ι : Type*} (g : ι → EReal) : -(⨆ x, g x) = ⨅ x, (-g x) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ ?_
    exact EReal.neg_le_neg_iff.mpr (le_iSup g x)
  · refine ereal_le_neg_of_le_neg ?_
    refine iSup_le fun x ↦ ?_
    exact ereal_le_neg_of_le_neg (iInf_le (fun z ↦ -g z) x)

private lemma ereal_iInf_add_coe {ι : Type*} (f : ι → EReal) (c : ℝ) :
    (⨅ x, f x) + (c : EReal) = ⨅ x, (f x + (c : EReal)) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ ?_
    exact add_le_add_left (iInf_le f x) (c : EReal)
  · have hsub : ∀ a : EReal, a ≤ (a - (c : EReal)) + (c : EReal) := by
      intro a
      induction a using EReal.rec with
      | bot => simp
      | top => simp
      | coe r => rw [← EReal.coe_sub, ← EReal.coe_add]; simp
    have hle : (⨅ x, (f x + (c : EReal))) - (c : EReal) ≤ ⨅ x, f x := by
      refine le_iInf fun x ↦ ?_
      exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c))
        (.inl (EReal.coe_ne_top c))).2 (iInf_le (fun z ↦ f z + (c : EReal)) x)
    exact (hsub _).trans (add_le_add_left hle (c : EReal))

private lemma ereal_neg_coe_sub (a : ℝ) (b : EReal) : -((a : EReal) - b) = b - (a : EReal) := by
  induction b using EReal.rec with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    ring

private lemma ereal_sub_coe_sub_coe (b : EReal) (c d : ℝ) :
    b - ((c - d : ℝ) : EReal) = (b - (c : EReal)) + (d : EReal) := by
  induction b using EReal.rec with
  | bot => simp
  | top =>
    have h1 : (⊤ : EReal) - ((c - d : ℝ) : EReal) = ⊤ := rfl
    have h2 : (⊤ : EReal) - (c : EReal) = ⊤ := rfl
    rw [h1, h2]
    rfl
  | coe r =>
    rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring

/-- Fenchel / Lagrange dual identity on `EReal`:
$\inf_{x \in X} \{ \mathcal{R}(x) - \langle \lambda, A x - y \rangle \} =
-\mathcal{R}^*(A^* \lambda) + \langle \lambda, y \rangle$. -/
theorem iInf_sub_inner_eq_neg_fenchelConjugate_add (R : X → EReal) (A : X →L[ℝ] Y)
    (y la : Y) :
    (⨅ x : X, (R x - ((⟪la, A x - y⟫_ℝ : ℝ) : EReal))) =
      -(TauCeti.fenchelConjugate (innerₗ X) R (A.adjoint la)) + ((⟪la, y⟫_ℝ : ℝ) : EReal) := by
  rw [TauCeti.fenchelConjugate_apply, ereal_neg_iSup, ereal_iInf_add_coe]
  refine iInf_congr fun x ↦ ?_
  have hinner : innerₗ X x (A.adjoint la) = ⟪la, A x⟫_ℝ := by
    rw [innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hsub : ⟪la, A x - y⟫_ℝ = ⟪la, A x⟫_ℝ - ⟪la, y⟫_ℝ := inner_sub_right _ _ _
  rw [hinner, hsub, ereal_neg_coe_sub, ereal_sub_coe_sub_coe]

/-- When `IsRegPotential R σ`, the Lagrange dual function equals `-dualObjective R A y la` in
`EReal`. -/
theorem iInf_sub_inner_eq_neg_dualObjective {R : X → EReal} {σ : ℝ}
    (hR : IsRegPotential R σ) (A : X →L[ℝ] Y) (y la : Y) :
    (⨅ x : X, (R x - ((⟪la, A x - y⟫_ℝ : ℝ) : EReal))) =
      ((-dualObjective R A y la : ℝ) : EReal) := by
  rw [iInf_sub_inner_eq_neg_fenchelConjugate_add]
  obtain ⟨x₀, hx₀⟩ := hR.isProperPotential.exists_ne_top
  have htop : TauCeti.fenchelConjugate (innerₗ X) R (A.adjoint la) ≠ ⊤ :=
    fenchelConjugate_ne_top hR (A.adjoint la)
  have hbot : TauCeti.fenchelConjugate (innerₗ X) R (A.adjoint la) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ X) hx₀ (A.adjoint la)
  conv_lhs =>
    lhs
    rw [← EReal.coe_toReal htop hbot]
  rw [← EReal.coe_neg, ← EReal.coe_add, dualObjective_apply]
  congr 1
  ring

/-- Weak duality inequality: for any `x` with `A x = y` and `R x ≠ ⊤`,
`-dualObjective R A y la ≤ (R x).toReal`. -/
theorem neg_dualObjective_le {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ)
    (A : X →L[ℝ] Y) {y : Y} (la : Y) {x : X} (hx : A x = y) (hx_top : R x ≠ ⊤) :
    -dualObjective R A y la ≤ (R x).toReal := by
  have hle : (⨅ z : X, (R z - ((⟪la, A z - y⟫_ℝ : ℝ) : EReal))) ≤
      R x - ((⟪la, A x - y⟫_ℝ : ℝ) : EReal) := iInf_le _ x
  rw [iInf_sub_inner_eq_neg_dualObjective hR, hx, sub_self, inner_zero_right,
    EReal.coe_zero, sub_zero, ← EReal.coe_toReal hx_top (hR.isProperPotential.ne_bot x),
    EReal.coe_le_coe_iff] at hle
  exact hle

/-- Gradient formula for `dualObjective`: `dualObjective R A y` has gradient
$A \nabla \mathcal{R}^*(A^* \lambda) - y$ at every $\lambda \in Y$. -/
theorem hasGradientAt_dualObjective {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ)
    (A : X →L[ℝ] Y) (y la : Y) :
    HasGradientAt (dualObjective R A y) (A (conjGrad R (A.adjoint la)) - y) la := by
  have hspec := VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_gradient_spec
    hR.isProperPotential hR.convex_epigraph hR.lowerSemicontinuous
    (by linarith [hR.sigma_pos]) hR.isStronglyConvexWith
  have hgrad_conj : HasGradientAt
      (fun ξ : X ↦ (TauCeti.fenchelConjugate (innerₗ X) R ξ).toReal)
      (conjGrad R (A.adjoint la)) (A.adjoint la) := by
    rw [conjGrad_def]
    exact hspec.2.1 (A.adjoint la)
  have hfderiv_conj : HasFDerivAt
      (fun ξ : X ↦ (TauCeti.fenchelConjugate (innerₗ X) R ξ).toReal)
      (innerSL ℝ (conjGrad R (A.adjoint la))) (A.adjoint la) :=
    hasGradientAt_iff_hasFDerivAt.mp hgrad_conj
  have hfderiv_comp : HasFDerivAt
      (fun η : Y ↦ (TauCeti.fenchelConjugate (innerₗ X) R (A.adjoint η)).toReal)
      ((innerSL ℝ (conjGrad R (A.adjoint la))).comp A.adjoint) la :=
    hfderiv_conj.comp la A.adjoint.hasFDerivAt
  have hcomp_eq : (innerSL ℝ (conjGrad R (A.adjoint la))).comp A.adjoint =
      innerSL ℝ (A (conjGrad R (A.adjoint la))) := by
    ext v
    simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.adjoint_inner_right]
  rw [hcomp_eq] at hfderiv_comp
  have hfderiv_lin : HasFDerivAt (fun η : Y ↦ ⟪η, y⟫_ℝ) (innerSL ℝ y) la := by
    have hfun : (fun η : Y ↦ ⟪η, y⟫_ℝ) = fun η : Y ↦ (innerSL ℝ y) η := by
      ext η; simp [innerSL_apply_apply, real_inner_comm]
    rw [hfun]
    exact (innerSL ℝ y).hasFDerivAt
  have hsub_eq : (InnerProductSpace.toDual ℝ Y) (A (conjGrad R (A.adjoint la)) - y) =
      innerSL ℝ (A (conjGrad R (A.adjoint la))) - innerSL ℝ y := by
    ext v
    simp [innerSL_apply_apply]
  rw [hasGradientAt_iff_hasFDerivAt, hsub_eq]
  exact hfderiv_comp.sub hfderiv_lin

/-- Explicit formula for `gradient (dualObjective R A y) la`. -/
theorem gradient_dualObjective {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ)
    (A : X →L[ℝ] Y) (y la : Y) :
    gradient (dualObjective R A y) la = A (conjGrad R (A.adjoint la)) - y :=
  (hasGradientAt_dualObjective hR A y la).gradient

/-- Continuous differentiability of `dualObjective`: its gradient is continuous on $Y$. -/
theorem continuous_gradient_dualObjective {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ)
    (A : X →L[ℝ] Y) (y : Y) :
    Continuous (gradient (dualObjective R A y)) := by
  have hfun : gradient (dualObjective R A y) =
      fun la ↦ A (conjGrad R (A.adjoint la)) - y :=
    funext fun la ↦ gradient_dualObjective hR A y la
  rw [hfun]
  exact ((A.continuous.comp (continuous_conjGrad hR)).comp A.adjoint.continuous).sub
    continuous_const

/-- One heavy ball step on `dualObjective` pushes forward under $A^*$ to
$\xi_{\mathrm{next}} = \xi - \alpha A^*(A \nabla \mathcal{R}^*(\xi) - y) +
\beta (\xi - \xi_{\mathrm{prev}})$. -/
theorem adjoint_heavyBallStep_dualObjective {R : X → EReal} {σ : ℝ}
    (hR : IsRegPotential R σ) (A : X →L[ℝ] Y) (y laCurr laPrev : Y) (α β : ℝ) :
    A.adjoint (laCurr - α • gradient (dualObjective R A y) laCurr + β • (laCurr - laPrev)) =
      A.adjoint laCurr - α • A.adjoint (A (conjGrad R (A.adjoint laCurr)) - y) +
        β • (A.adjoint laCurr - A.adjoint laPrev) := by
  rw [gradient_dualObjective hR A y laCurr, map_add, map_sub, map_smul, map_smul, map_sub]
  simp only [map_sub]

/-- Any sequence `{la n}` generated by the heavy ball method on `dualObjective R A y` pushes
forward under $\xi_n := A^* \lambda_n$, $x_n := \nabla \mathcal{R}^*(\xi_n)$ to the primal-dual
heavy ball recurrence $\xi_{n+1} = \xi_n - \alpha_n A^*(A x_n - y) +
\beta_n (\xi_n - \xi_{n-1})$. -/
theorem adjoint_heavyBall_dualObjective_eq {R : X → EReal} {σ : ℝ}
    (hR : IsRegPotential R σ) (A : X →L[ℝ] Y) (y : Y) (la : ℕ → Y) (α β : ℕ → ℝ)
    (hla : ∀ n, la (n + 1) =
      la n - α n • gradient (dualObjective R A y) (la n) + β n • (la n - la (n - 1))) :
    let xi : ℕ → X := fun n ↦ A.adjoint (la n)
    let x : ℕ → X := fun n ↦ conjGrad R (xi n)
    ∀ n, xi (n + 1) = xi n - α n • A.adjoint (A (x n) - y) + β n • (xi n - xi (n - 1)) := by
  intro xi x n
  dsimp only [xi, x]
  rw [hla n]
  exact adjoint_heavyBallStep_dualObjective hR A y (la n) (la (n - 1)) (α n) (β n)

/-- With exact data ($y^\delta = y$, $\delta = 0$), Algorithm 1 (`ahbSeq`) reduces identically to
Algorithm 2 (`ahb0Seq`). -/
theorem ahbSeq_eq_ahb0Seq_of_delta_zero (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (y : Y) (ξ₀ : X) (n : ℕ) :
    ahbSeq p R σ F L η Lmax y 0 ξ₀ n = ahb0Seq p R σ F L η Lmax y ξ₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ahbSeq_succ, ahb0Seq_succ, ih, ahbStep_def, ahb0Step_def]
    have hα : ahbAlpha p F L Lmax y 0 (ahb0Seq p R σ F L η Lmax y ξ₀ n).x =
        ahb0Alpha p F L Lmax y (ahb0Seq p R σ F L η Lmax y ξ₀ n).x := by
      rw [ahbAlpha_def, ahb0Alpha_def]
      cases p.rule
      · rfl
      · dsimp only
        rw [mul_zero]
    simp [hα]

/-- When a dual sequence `la : ℕ → Y` runs the heavy ball method on `dualObjective R A y` with
the AHB step sizes and momentum parameters initialized at $\xi_0 = A^* \lambda_0$, pushing
forward via $\xi_n = A^* \lambda_n$ and $x_n = \nabla \mathcal{R}^*(\xi_n)$ reproduces the exact
states of `ahbSeq` (at $y^\delta = y$, $\delta = 0$, $F = A$, $L \equiv A$). -/
theorem ahbSeq_of_dual_heavyBall {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ)
    (p : AHBParams) (A : X →L[ℝ] Y) (η Lmax : ℝ) (y la₀ : Y) (la : ℕ → Y)
    (hla₀ : la 0 = la₀)
    (hla_step : ∀ n,
      let s := ahbSeq p R σ A (fun _ ↦ A) η Lmax y 0 (A.adjoint la₀)
      let x := conjGrad R (A.adjoint (la n))
      let α := ahbAlpha p A (fun _ ↦ A) Lmax y 0 x
      let g := A.adjoint (gradient (dualObjective R A y) (la n))
      let m := A.adjoint (la n) - A.adjoint (la (n - 1))
      let βn := ahbBeta p σ g m α (s n).gammaTilde
      la (n + 1) = la n - α • gradient (dualObjective R A y) (la n) + βn • (la n - la (n - 1))) :
    let s := ahbSeq p R σ A (fun _ ↦ A) η Lmax y 0 (A.adjoint la₀)
    ∀ n, (s n).xi = A.adjoint (la n) ∧ (s n).xiPrev = A.adjoint (la (n - 1)) ∧
      (s n).x = conjGrad R (A.adjoint (la n)) := by
  intro s n
  induction n with
  | zero =>
    simp [s, hla₀]
  | succ n ih =>
    rcases ih with ⟨hxi, hxiPrev, hx⟩
    have hstep := hla_step n
    dsimp only at hstep
    have hpush : A.adjoint (la (n + 1)) = (s (n + 1)).xi := by
      rw [hstep, adjoint_heavyBallStep_dualObjective hR A y (la n) (la (n - 1))]
      simp only [s, ahbSeq_succ, ahbStep_def]
      rw [← hx, ← hxi, ← hxiPrev, gradient_dualObjective hR A y (la n), ← hx]
    refine ⟨hpush.symm, ?_, ?_⟩
    · simp [s, ahbSeq_succ, ahbStep_def, hxi]
    · simp only [s, ahbSeq_succ, ahbStep_def] at hpush ⊢
      exact congrArg (conjGrad R) hpush.symm

end DualProblem

/-! ### Bregman surrogate inequality (Lemma 2.1) and one-step descent bounds -/

section Lemma21AndOneStep

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {R : X → EReal} {σ : ℝ} {F : X → Y} {D : Set X} {y : Y}
  {x₀ ξ₀ : X} {ρ : ℝ} {L : X → (X →L[ℝ] Y)} {η Lmax : ℝ}

private lemma neg_alpha_inner_adjoint_le
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {yδ : Y} {δ : ℝ} (hyδ : ‖yδ - y‖ ≤ δ)
    {x xhat : X} (hxB : x ∈ Metric.closedBall x₀ (2 * ρ))
    (hxhatB : xhat ∈ Metric.closedBall x₀ (2 * ρ)) (hxhatF : F xhat = y)
    {α : ℝ} (hα : 0 ≤ α) :
    -α * ⟪(L x).adjoint (F x - yδ), x - xhat⟫_ℝ ≤
      -(1 - η) * α * ‖F x - yδ‖ ^ 2 + (1 + η) * α * δ * ‖F x - yδ‖ := by
  set r : Y := F x - yδ
  have hη : 0 ≤ η := hA.tangentialConeOn.1
  have hadj : ⟪(L x).adjoint r, x - xhat⟫_ℝ = ⟪r, L x (x - xhat)⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left (L x) (x - xhat) r
  have hdecomp : L x (x - xhat) = r + (yδ - y) + (F xhat - F x - L x (xhat - x)) := by
    dsimp only [r]
    rw [hxhatF, show xhat - x = -(x - xhat) by abel, map_neg]
    abel
  have hinner_eq : ⟪(L x).adjoint r, x - xhat⟫_ℝ =
      ‖r‖ ^ 2 + ⟪r, yδ - y⟫_ℝ + ⟪r, F xhat - F x - L x (xhat - x)⟫_ℝ := by
    rw [hadj, hdecomp, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
  have hcs1 : -(‖r‖ * δ) ≤ ⟪r, yδ - y⟫_ℝ := by
    have h1 := neg_abs_le ⟪r, yδ - y⟫_ℝ
    have h2 : |⟪r, yδ - y⟫_ℝ| ≤ ‖r‖ * δ :=
      (abs_real_inner_le_norm r (yδ - y)).trans (mul_le_mul_of_nonneg_left hyδ (norm_nonneg r))
    linarith
  have hcone : ‖F xhat - F x - L x (xhat - x)‖ ≤ η * ‖y - F x‖ := by
    have hc := hA.tangentialConeOn.2.2.2.2.2 xhat hxhatB x hxB
    change ‖F xhat - F x - L x (xhat - x)‖ ≤ η * ‖F xhat - F x‖ at hc
    exact hc.trans_eq (by rw [hxhatF])
  have hyFx : ‖y - F x‖ ≤ ‖r‖ + δ := by
    have heq : y - F x = (y - yδ) - r := by dsimp only [r]; abel
    calc ‖y - F x‖ = ‖(y - yδ) - r‖ := congrArg norm heq
      _ ≤ ‖y - yδ‖ + ‖r‖ := norm_sub_le _ _
      _ = ‖yδ - y‖ + ‖r‖ := by rw [norm_sub_rev]
      _ ≤ δ + ‖r‖ := add_le_add hyδ le_rfl
      _ = ‖r‖ + δ := add_comm _ _
  have hcs2 : -(‖r‖ * (η * (‖r‖ + δ))) ≤ ⟪r, F xhat - F x - L x (xhat - x)⟫_ℝ := by
    have h1 := neg_abs_le ⟪r, F xhat - F x - L x (xhat - x)⟫_ℝ
    have h2 : |⟪r, F xhat - F x - L x (xhat - x)⟫_ℝ| ≤ ‖r‖ * (η * (‖r‖ + δ)) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      exact mul_le_mul_of_nonneg_left (hcone.trans (mul_le_mul_of_nonneg_left hyFx hη))
        (norm_nonneg r)
    linarith
  have hinner_ge : (1 - η) * ‖r‖ ^ 2 - (1 + η) * δ * ‖r‖ ≤ ⟪(L x).adjoint r, x - xhat⟫_ℝ := by
    rw [hinner_eq]
    linarith
  have hmul : α * ((1 - η) * ‖r‖ ^ 2 - (1 + η) * δ * ‖r‖) ≤
      α * ⟪(L x).adjoint r, x - xhat⟫_ℝ := mul_le_mul_of_nonneg_left hinner_ge hα
  linarith

private noncomputable def stepRes (F : X → Y) (yδ : Y) (s : AHBState X) : Y :=
  F s.x - yδ

private noncomputable def stepGrad (F : X → Y) (L : X → (X →L[ℝ] Y)) (yδ : Y)
    (s : AHBState X) : X :=
  (L s.x).adjoint (F s.x - yδ)

private noncomputable def stepAlpha (p : AHBParams) (F : X → Y) (L : X → (X →L[ℝ] Y))
    (Lmax : ℝ) (yδ : Y) (δ : ℝ) (s : AHBState X) : ℝ :=
  ahbAlpha p F L Lmax yδ δ s.x

private noncomputable def stepMom (s : AHBState X) : X :=
  s.xi - s.xiPrev

private noncomputable def stepBeta (p : AHBParams) (σ : ℝ) (F : X → Y) (L : X → (X →L[ℝ] Y))
    (Lmax : ℝ) (yδ : Y) (δ : ℝ) (s : AHBState X) : ℝ :=
  ahbBeta p σ ((L s.x).adjoint (F s.x - yδ)) (s.xi - s.xiPrev)
    (ahbAlpha p F L Lmax yδ δ s.x) s.gammaTilde

/-- Surrogate one-step inequality: for any solution `xhat ∈ B_{2ρ}(x_0)` of
$F(x) = y$ and any step `n` with `(s n).x ∈ B_{2\rho}(x_0)`,
$\gamma_{n+1}^\delta \le \langle m_{n+1}^\delta, x_{n+1}^\delta - x_n^\delta \rangle -
(1 - \eta)\alpha_n^\delta \|r_n^\delta\|^2 + (1 + \eta)\alpha_n^\delta \delta \|r_n^\delta\| +
\beta_n^\delta \gamma_n^\delta$. -/
theorem ahbSeq_gamma_succ_le (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hμ₀ : 0 ≤ p.μ₀) (hμ₁ : 0 ≤ p.μ₁)
    {yδ : Y} {δ : ℝ} (hyδ : ‖yδ - y‖ ≤ δ) (n : ℕ)
    (hnB : (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x ∈ Metric.closedBall x₀ (2 * ρ))
    {xhat : X} (hxhatB : xhat ∈ Metric.closedBall x₀ (2 * ρ)) (hxhatF : F xhat = y) :
    let s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
    let α := ahbAlpha p F L Lmax yδ δ (s n).x
    let r := F (s n).x - yδ
    let βn := ahbBeta p σ ((L (s n).x).adjoint r) ((s n).xi - (s n).xiPrev) α (s n).gammaTilde
    ⟪(s (n + 1)).xi - (s (n + 1)).xiPrev, (s (n + 1)).x - xhat⟫_ℝ ≤
      ⟪(s (n + 1)).xi - (s n).xi, (s (n + 1)).x - (s n).x⟫_ℝ -
        (1 - η) * α * ‖r‖ ^ 2 + (1 + η) * α * δ * ‖r‖ +
        βn * ⟪(s n).xi - (s n).xiPrev, (s n).x - xhat⟫_ℝ := by
  dsimp only
  set s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
  change ⟪(s (n + 1)).xi - (s (n + 1)).xiPrev, (s (n + 1)).x - xhat⟫_ℝ ≤
    ⟪(s (n + 1)).xi - (s n).xi, (s (n + 1)).x - (s n).x⟫_ℝ -
      (1 - η) * stepAlpha p F L Lmax yδ δ (s n) * ‖stepRes F yδ (s n)‖ ^ 2 +
      (1 + η) * stepAlpha p F L Lmax yδ δ (s n) * δ * ‖stepRes F yδ (s n)‖ +
      stepBeta p σ F L Lmax yδ δ (s n) * ⟪stepMom (s n), (s n).x - xhat⟫_ℝ
  have hm_next : (s (n + 1)).xi - (s (n + 1)).xiPrev = (s (n + 1)).xi - (s n).xi := by
    simp [s, ahbSeq_succ, ahbStep_def]
  have hdiff : (s (n + 1)).x - xhat = ((s (n + 1)).x - (s n).x) + ((s n).x - xhat) := by abel
  rw [hm_next, hdiff, inner_add_right]
  have hstep_m : (s (n + 1)).xi - (s n).xi =
      -(stepAlpha p F L Lmax yδ δ (s n) • stepGrad F L yδ (s n)) +
        stepBeta p σ F L Lmax yδ δ (s n) • stepMom (s n) := by
    simp only [s, ahbSeq_succ, ahbStep_def, stepAlpha, stepGrad, stepBeta, stepMom]
    abel
  have hlin : ⟪(s (n + 1)).xi - (s n).xi, (s n).x - xhat⟫_ℝ =
      -(stepAlpha p F L Lmax yδ δ (s n)) * ⟪stepGrad F L yδ (s n), (s n).x - xhat⟫_ℝ +
        stepBeta p σ F L Lmax yδ δ (s n) * ⟪stepMom (s n), (s n).x - xhat⟫_ℝ := by
    rw [hstep_m, inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left]
    ring
  rw [hlin]
  have hbound := neg_alpha_inner_adjoint_le hA hyδ hnB hxhatB hxhatF
    (ahbAlpha_nonneg hμ₀ hμ₁ F L Lmax yδ δ (s n).x)
  change -(stepAlpha p F L Lmax yδ δ (s n)) * ⟪stepGrad F L yδ (s n), (s n).x - xhat⟫_ℝ ≤
    -(1 - η) * stepAlpha p F L Lmax yδ δ (s n) * ‖stepRes F yδ (s n)‖ ^ 2 +
      (1 + η) * stepAlpha p F L Lmax yδ δ (s n) * δ * ‖stepRes F yδ (s n)‖ at hbound
  linarith

/-- **Lemma 2.1**: if `(s m).x ∈ B_{2\rho}(x_0)` for all `m < k`, then
$\gamma_n^\delta = \langle \xi_n^\delta - \xi_{n-1}^\delta, x_n^\delta - \hat{x} \rangle \le
\tilde{\gamma}_n^\delta$ for all `n ≤ k` and every solution $\hat{x} \in B_{2\rho}(x_0)$ of
$F(x) = y$. -/
theorem ahbSeq_gamma_le_gammaTilde (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hμ₀ : 0 ≤ p.μ₀) (hμ₁ : 0 ≤ p.μ₁)
    {yδ : Y} {δ : ℝ} (hyδ : ‖yδ - y‖ ≤ δ) (k : ℕ)
    (hx_ball : ∀ m < k, (ahbSeq p R σ F L η Lmax yδ δ ξ₀ m).x ∈ Metric.closedBall x₀ (2 * ρ))
    {xhat : X} (hxhatB : xhat ∈ Metric.closedBall x₀ (2 * ρ)) (hxhatF : F xhat = y) :
    ∀ n ≤ k,
      ⟪(ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).xi -
          (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).xiPrev,
        (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x - xhat⟫_ℝ ≤
      (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).gammaTilde := by
  set s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
  intro n hn
  induction n with
  | zero =>
    simp [s]
  | succ n ih =>
    have hnk : n < k := Nat.lt_of_succ_le hn
    have ihn := ih hnk.le
    have h4 := ahbSeq_gamma_succ_le hA hμ₀ hμ₁ hyδ n (hx_ball n hnk) hxhatB hxhatF
    dsimp only at h4
    have hβ : 0 ≤ stepBeta p σ F L Lmax yδ δ (s n) :=
      ahbBeta_nonneg p σ _ _ _ (s n).gammaTilde
    have hmul : stepBeta p σ F L Lmax yδ δ (s n) * ⟪stepMom (s n), (s n).x - xhat⟫_ℝ ≤
        stepBeta p σ F L Lmax yδ δ (s n) * (s n).gammaTilde :=
      mul_le_mul_of_nonneg_left ihn hβ
    have hgt : (s (n + 1)).gammaTilde =
        ⟪(s (n + 1)).xi - (s n).xi, (s (n + 1)).x - (s n).x⟫_ℝ -
          (1 - η) * stepAlpha p F L Lmax yδ δ (s n) * ‖stepRes F yδ (s n)‖ ^ 2 +
          (1 + η) * stepAlpha p F L Lmax yδ δ (s n) * δ * ‖stepRes F yδ (s n)‖ +
          stepBeta p σ F L Lmax yδ δ (s n) * (s n).gammaTilde := by
      simp [s, ahbSeq_succ, ahbStep_def, stepAlpha, stepRes, stepBeta]
    change ⟪(s (n + 1)).xi - (s (n + 1)).xiPrev, (s (n + 1)).x - xhat⟫_ℝ ≤
      ⟪(s (n + 1)).xi - (s n).xi, (s (n + 1)).x - (s n).x⟫_ℝ -
        (1 - η) * stepAlpha p F L Lmax yδ δ (s n) * ‖stepRes F yδ (s n)‖ ^ 2 +
        (1 + η) * stepAlpha p F L Lmax yδ δ (s n) * δ * ‖stepRes F yδ (s n)‖ +
        stepBeta p σ F L Lmax yδ δ (s n) * ⟪(s n).xi - (s n).xiPrev, (s n).x - xhat⟫_ℝ at h4
    change _ ≤ (s (n + 1)).gammaTilde
    rw [hgt]
    change stepBeta p σ F L Lmax yδ δ (s n) * ⟪(s n).xi - (s n).xiPrev, (s n).x - xhat⟫_ℝ ≤
      stepBeta p σ F L Lmax yδ δ (s n) * (s n).gammaTilde at hmul
    linarith

/-- One-step Bregman distance inequality: for any solution
$\hat{x} \in B_{2\rho}(x_0) \cap \mathrm{dom}(\mathcal{R})$ and any step `n` with
`(s n).x ∈ B_{2\rho}(x_0)`,
$\Delta_{n+1}^\delta - \Delta_n^\delta \le \frac{1}{4\sigma}(\alpha_n^\delta)^2 \|g_n^\delta\|^2 -
(1-\eta)\alpha_n^\delta \|r_n^\delta\|^2 + (1+\eta)\alpha_n^\delta \delta \|r_n^\delta\| +
\frac{1}{4\sigma}(\beta_n^\delta)^2 \|m_n^\delta\|^2 + \beta_n^\delta \gamma_n^\delta -
\frac{1}{2\sigma}\alpha_n^\delta \beta_n^\delta \langle g_n^\delta, m_n^\delta \rangle$. -/
theorem ahbSeq_bregmanDistReal_sub_le (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hμ₀ : 0 ≤ p.μ₀) (hμ₁ : 0 ≤ p.μ₁)
    {yδ : Y} {δ : ℝ} (hyδ : ‖yδ - y‖ ≤ δ) (n : ℕ)
    (hnB : (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x ∈ Metric.closedBall x₀ (2 * ρ))
    {xhat : X} (hxhatB : xhat ∈ Metric.closedBall x₀ (2 * ρ)) (hxhatF : F xhat = y)
    (hxhat_top : R xhat ≠ ⊤) :
    let s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
    let r := F (s n).x - yδ
    let g := (L (s n).x).adjoint r
    let α := ahbAlpha p F L Lmax yδ δ (s n).x
    let m := (s n).xi - (s n).xiPrev
    let βn := ahbBeta p σ g m α (s n).gammaTilde
    bregmanDistReal R (s (n + 1)).xi xhat (s (n + 1)).x -
        bregmanDistReal R (s n).xi xhat (s n).x ≤
      (1 / (4 * σ)) * α ^ 2 * ‖g‖ ^ 2 - (1 - η) * α * ‖r‖ ^ 2 +
        (1 + η) * α * δ * ‖r‖ +
        ((1 / (4 * σ)) * βn ^ 2 * ‖m‖ ^ 2 + βn * ⟪m, (s n).x - xhat⟫_ℝ -
          (1 / (2 * σ)) * α * βn * ⟪g, m⟫_ℝ) := by
  dsimp only
  set s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
  change bregmanDistReal R (s (n + 1)).xi xhat (s (n + 1)).x -
      bregmanDistReal R (s n).xi xhat (s n).x ≤
    (1 / (4 * σ)) * (stepAlpha p F L Lmax yδ δ (s n)) ^ 2 * ‖stepGrad F L yδ (s n)‖ ^ 2 -
      (1 - η) * stepAlpha p F L Lmax yδ δ (s n) * ‖stepRes F yδ (s n)‖ ^ 2 +
      (1 + η) * stepAlpha p F L Lmax yδ δ (s n) * δ * ‖stepRes F yδ (s n)‖ +
      ((1 / (4 * σ)) * (stepBeta p σ F L Lmax yδ δ (s n)) ^ 2 * ‖stepMom (s n)‖ ^ 2 +
        stepBeta p σ F L Lmax yδ δ (s n) * ⟪stepMom (s n), (s n).x - xhat⟫_ℝ -
        (1 / (2 * σ)) * stepAlpha p F L Lmax yδ δ (s n) *
          stepBeta p σ F L Lmax yδ δ (s n) * ⟪stepGrad F L yδ (s n), stepMom (s n)⟫_ℝ)
  have hR := hA.isRegPotential
  have hxn : (s n).x = conjGrad R (s n).xi := ahbSeq_x_eq_conjGrad p R σ F L η Lmax yδ δ ξ₀ n
  have hxnext : (s (n + 1)).x = conjGrad R (s (n + 1)).xi :=
    ahbSeq_x_eq_conjGrad p R σ F L η Lmax yδ δ ξ₀ (n + 1)
  have hDn : bregmanDistReal R (s n).xi xhat (s n).x =
      (R xhat).toReal + (TauCeti.fenchelConjugate (innerₗ X) R (s n).xi).toReal -
        ⟪(s n).xi, xhat⟫_ℝ := by
    rw [hxn]
    exact bregmanDistReal_conjGrad_eq hR (s n).xi xhat hxhat_top
  have hDnext : bregmanDistReal R (s (n + 1)).xi xhat (s (n + 1)).x =
      (R xhat).toReal + (TauCeti.fenchelConjugate (innerₗ X) R (s (n + 1)).xi).toReal -
        ⟪(s (n + 1)).xi, xhat⟫_ℝ := by
    rw [hxnext]
    exact bregmanDistReal_conjGrad_eq hR (s (n + 1)).xi xhat hxhat_top
  have hdiff_id : bregmanDistReal R (s (n + 1)).xi xhat (s (n + 1)).x -
      bregmanDistReal R (s n).xi xhat (s n).x =
      ((TauCeti.fenchelConjugate (innerₗ X) R (s (n + 1)).xi).toReal -
          (TauCeti.fenchelConjugate (innerₗ X) R (s n).xi).toReal -
          ⟪(s (n + 1)).xi - (s n).xi, conjGrad R (s n).xi⟫_ℝ) +
        ⟪(s (n + 1)).xi - (s n).xi, (s n).x - xhat⟫_ℝ := by
    rw [hDnext, hDn, ← hxn]
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hquad := fenchelConjugate_sub_le_quad hR (s (n + 1)).xi (s n).xi
  have hstep : (s (n + 1)).xi - (s n).xi =
      -(stepAlpha p F L Lmax yδ δ (s n) • stepGrad F L yδ (s n)) +
        stepBeta p σ F L Lmax yδ δ (s n) • stepMom (s n) := by
    simp only [s, ahbSeq_succ, ahbStep_def, stepAlpha, stepGrad, stepBeta, stepMom]
    abel
  have hnorm_sq : ‖(s (n + 1)).xi - (s n).xi‖ ^ 2 =
      (stepAlpha p F L Lmax yδ δ (s n)) ^ 2 * ‖stepGrad F L yδ (s n)‖ ^ 2 -
        2 * stepAlpha p F L Lmax yδ δ (s n) * stepBeta p σ F L Lmax yδ δ (s n) *
          ⟪stepGrad F L yδ (s n), stepMom (s n)⟫_ℝ +
        (stepBeta p σ F L Lmax yδ δ (s n)) ^ 2 * ‖stepMom (s n)‖ ^ 2 := by
    rw [hstep, show -(stepAlpha p F L Lmax yδ δ (s n) • stepGrad F L yδ (s n)) +
        stepBeta p σ F L Lmax yδ δ (s n) • stepMom (s n) =
        stepBeta p σ F L Lmax yδ δ (s n) • stepMom (s n) -
          stepAlpha p F L Lmax yδ δ (s n) • stepGrad F L yδ (s n) by abel,
      norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, real_inner_comm]
    ring
  have hlin : ⟪(s (n + 1)).xi - (s n).xi, (s n).x - xhat⟫_ℝ =
      -(stepAlpha p F L Lmax yδ δ (s n)) * ⟪stepGrad F L yδ (s n), (s n).x - xhat⟫_ℝ +
        stepBeta p σ F L Lmax yδ δ (s n) * ⟪stepMom (s n), (s n).x - xhat⟫_ℝ := by
    rw [hstep, inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left]
    ring
  have hadj := neg_alpha_inner_adjoint_le hA hyδ hnB hxhatB hxhatF
    (ahbAlpha_nonneg hμ₀ hμ₁ F L Lmax yδ δ (s n).x)
  change -(stepAlpha p F L Lmax yδ δ (s n)) * ⟪stepGrad F L yδ (s n), (s n).x - xhat⟫_ℝ ≤
    -(1 - η) * stepAlpha p F L Lmax yδ δ (s n) * ‖stepRes F yδ (s n)‖ ^ 2 +
      (1 + η) * stepAlpha p F L Lmax yδ δ (s n) * δ * ‖stepRes F yδ (s n)‖ at hadj
  have hσ : 0 < σ := hR.sigma_pos
  have hcoeff : (1 / (4 * σ)) *
        ((stepAlpha p F L Lmax yδ δ (s n)) ^ 2 * ‖stepGrad F L yδ (s n)‖ ^ 2 -
          2 * stepAlpha p F L Lmax yδ δ (s n) * stepBeta p σ F L Lmax yδ δ (s n) *
            ⟪stepGrad F L yδ (s n), stepMom (s n)⟫_ℝ +
          (stepBeta p σ F L Lmax yδ δ (s n)) ^ 2 * ‖stepMom (s n)‖ ^ 2) =
      (1 / (4 * σ)) * (stepAlpha p F L Lmax yδ δ (s n)) ^ 2 * ‖stepGrad F L yδ (s n)‖ ^ 2 +
        (1 / (4 * σ)) * (stepBeta p σ F L Lmax yδ δ (s n)) ^ 2 * ‖stepMom (s n)‖ ^ 2 -
        (1 / (2 * σ)) * stepAlpha p F L Lmax yδ δ (s n) *
          stepBeta p σ F L Lmax yδ δ (s n) * ⟪stepGrad F L yδ (s n), stepMom (s n)⟫_ℝ := by
    field_simp [hσ.ne']
    ring
  rw [hdiff_id, hlin]
  rw [hnorm_sq, hcoeff] at hquad
  linarith

/-- One-step Bregman descent bound when `p.τ * δ < ‖F (s n).x - yδ‖` and
$c_0 := 1 - \frac{1+\eta}{\tau} - \eta - \frac{\mu_0}{4\sigma} > 0$. -/
theorem ahbSeq_bregmanDistReal_sub_le_alpha
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    {yδ : Y} {δ : ℝ} (hδ : 0 ≤ δ) (hyδ : ‖yδ - y‖ ≤ δ) (n : ℕ)
    (hnB : (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x ∈ Metric.closedBall x₀ (2 * ρ))
    (hres : p.τ * δ < ‖F (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x - yδ‖)
    {xhat : X} (hxhatB : xhat ∈ Metric.closedBall x₀ (2 * ρ)) (hxhatF : F xhat = y)
    (hxhat_top : R xhat ≠ ⊤) :
    let s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
    let r := F (s n).x - yδ
    let g := (L (s n).x).adjoint r
    let α := ahbAlpha p F L Lmax yδ δ (s n).x
    let m := (s n).xi - (s n).xiPrev
    let βn := ahbBeta p σ g m α (s n).gammaTilde
    bregmanDistReal R (s (n + 1)).xi xhat (s (n + 1)).x -
        bregmanDistReal R (s n).xi xhat (s n).x ≤
      -(1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ)) * α * ‖r‖ ^ 2 +
        ((1 / (4 * σ)) * βn ^ 2 * ‖m‖ ^ 2 + βn * ⟪m, (s n).x - xhat⟫_ℝ -
          (1 / (2 * σ)) * α * βn * ⟪g, m⟫_ℝ) := by
  dsimp only
  set s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
  have hσ : 0 < σ := hA.isRegPotential.sigma_pos
  have hc_pos : 0 < 1 - (1 + η) / p.τ - η := by
    have hpos : 0 < p.μ₀ / (4 * σ) := by positivity
    linarith
  have hα_nonneg : 0 ≤ stepAlpha p F L Lmax yδ δ (s n) :=
    ahbAlpha_nonneg hμ₀.le hμ₁.le F L Lmax yδ δ (s n).x
  have hα_bnd := ahbAlpha_bounds hA hτ hμ₀ hμ₁ hc_pos hδ hyδ hnB hres
  have hg_quad : (1 / (4 * σ)) * (stepAlpha p F L Lmax yδ δ (s n)) ^ 2 *
        ‖stepGrad F L yδ (s n)‖ ^ 2 ≤
      (p.μ₀ / (4 * σ)) * stepAlpha p F L Lmax yδ δ (s n) * ‖stepRes F yδ (s n)‖ ^ 2 := by
    have hmul : (1 / (4 * σ)) * stepAlpha p F L Lmax yδ δ (s n) *
          (stepAlpha p F L Lmax yδ δ (s n) * ‖stepGrad F L yδ (s n)‖ ^ 2) ≤
        (1 / (4 * σ)) * stepAlpha p F L Lmax yδ δ (s n) *
          (p.μ₀ * ‖stepRes F yδ (s n)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hα_bnd.2 (by positivity)
    have h1 : (1 / (4 * σ)) * (stepAlpha p F L Lmax yδ δ (s n)) ^ 2 *
          ‖stepGrad F L yδ (s n)‖ ^ 2 =
        (1 / (4 * σ)) * stepAlpha p F L Lmax yδ δ (s n) *
          (stepAlpha p F L Lmax yδ δ (s n) * ‖stepGrad F L yδ (s n)‖ ^ 2) := by ring
    have h2 : (1 / (4 * σ)) * stepAlpha p F L Lmax yδ δ (s n) *
          (p.μ₀ * ‖stepRes F yδ (s n)‖ ^ 2) =
        (p.μ₀ / (4 * σ)) * stepAlpha p F L Lmax yδ δ (s n) * ‖stepRes F yδ (s n)‖ ^ 2 := by ring
    linarith
  have hτ_pos : 0 < p.τ := by linarith
  have hδ_le : δ ≤ ‖stepRes F yδ (s n)‖ / p.τ := (le_div_iff₀' hτ_pos).mpr hres.le
  have hδ_quad : (1 + η) * stepAlpha p F L Lmax yδ δ (s n) * δ * ‖stepRes F yδ (s n)‖ ≤
      ((1 + η) / p.τ) * stepAlpha p F L Lmax yδ δ (s n) * ‖stepRes F yδ (s n)‖ ^ 2 := by
    have h1η : 0 ≤ 1 + η := by linarith [hA.tangentialConeOn.1]
    have hmul : (1 + η) * stepAlpha p F L Lmax yδ δ (s n) * δ * ‖stepRes F yδ (s n)‖ ≤
        (1 + η) * stepAlpha p F L Lmax yδ δ (s n) * (‖stepRes F yδ (s n)‖ / p.τ) *
          ‖stepRes F yδ (s n)‖ := by
      gcongr
    have heq : (1 + η) * stepAlpha p F L Lmax yδ δ (s n) * (‖stepRes F yδ (s n)‖ / p.τ) *
          ‖stepRes F yδ (s n)‖ =
        ((1 + η) / p.τ) * stepAlpha p F L Lmax yδ δ (s n) * ‖stepRes F yδ (s n)‖ ^ 2 := by
      ring
    linarith
  have h83 := ahbSeq_bregmanDistReal_sub_le hA hμ₀.le hμ₁.le hyδ n hnB hxhatB hxhatF hxhat_top
  dsimp only at h83
  dsimp only [stepAlpha, stepGrad, stepRes] at hg_quad hδ_quad
  have hc_eq : (p.μ₀ / (4 * σ)) * ahbAlpha p F L Lmax yδ δ (s n).x * ‖F (s n).x - yδ‖ ^ 2 -
        (1 - η) * ahbAlpha p F L Lmax yδ δ (s n).x * ‖F (s n).x - yδ‖ ^ 2 +
        ((1 + η) / p.τ) * ahbAlpha p F L Lmax yδ δ (s n).x * ‖F (s n).x - yδ‖ ^ 2 =
      -(1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ)) *
        ahbAlpha p F L Lmax yδ δ (s n).x * ‖F (s n).x - yδ‖ ^ 2 := by
    ring
  change _ ≤ _ at h83
  linarith

end Lemma21AndOneStep

/-! ### Monotonic Bregman descent and `B_{2ρ}(x_0)` invariance (Lemma 2.2) -/

section Lemma22

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {R : X → EReal} {σ : ℝ} {F : X → Y} {D : Set X} {y : Y}
  {x₀ ξ₀ : X} {ρ : ℝ} {L : X → (X →L[ℝ] Y)} {η Lmax : ℝ}

/-- Simultaneous induction: while `p.τ * δ < ‖F (s n).x - yδ‖` holds for all
`n < k`, the iterates stay in $B_{2\rho}(x_0)$ and the Bregman distance to $x^\dagger$ is bounded
by $D_{\mathcal{R}}^{\xi_0}(x^\dagger, x_0)$. -/
theorem ahbSeq_mem_closedBall_two_rho_and_bregmanDistReal_rMinimizer_le
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    {yδ : Y} {δ : ℝ} (hδ : 0 ≤ δ) (hyδ : ‖yδ - y‖ ≤ δ) (k : ℕ)
    (hk : ∀ n < k, p.τ * δ < ‖F (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x - yδ‖) :
    let s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
    let xDag := rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax
    (∀ n ≤ k, (s n).x ∈ Metric.closedBall x₀ (2 * ρ)) ∧
      (∀ n ≤ k, bregmanDistReal R (s n).xi xDag (s n).x ≤ bregmanDistReal R ξ₀ xDag x₀) := by
  intro s xDag
  have hR := hA.isRegPotential
  have hσ : 0 < σ := hR.sigma_pos
  have hρ : 0 < ρ := hA.rho_pos
  have hxDagB := rMinimizer_mem_closedBall_two_rho hA
  have hxDagF := rMinimizer_apply_eq hA
  have hxDag_top := rMinimizer_ne_top hA
  have hxDag_rho := rMinimizer_mem_closedBall_rho hA
  have hx₀_eq : x₀ = conjGrad R ξ₀ := hA.x₀_eq_conjGrad
  suffices h : ∀ l ≤ k,
      (∀ n ≤ l, (s n).x ∈ Metric.closedBall x₀ (2 * ρ)) ∧
        (∀ n ≤ l, bregmanDistReal R (s n).xi xDag (s n).x ≤ bregmanDistReal R ξ₀ xDag x₀) from
    h k le_rfl
  intro l hl
  induction l with
  | zero =>
    refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst hn0
      have hx0 : (s 0).x = x₀ := by simp [s, hx₀_eq]
      rw [hx0, Metric.mem_closedBall, dist_self]
      linarith
    · have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst hn0
      have hxi0 : (s 0).xi = ξ₀ := rfl
      have hx0 : (s 0).x = x₀ := by simp [s, hx₀_eq]
      rw [hxi0, hx0]
  | succ l ih =>
    have hlk : l < k := Nat.lt_of_succ_le hl
    rcases ih hlk.le with ⟨ih_ball, ih_dist⟩
    have hlem1 := ahbSeq_gamma_le_gammaTilde hA hμ₀.le hμ₁.le hyδ (l + 1)
      (fun m hm ↦ ih_ball m (Nat.lt_succ_iff.mp hm)) hxDagB hxDagF l (Nat.le_succ l)
    have h6 := ahbSeq_bregmanDistReal_sub_le_alpha hA hτ hμ₀ hμ₁ hc₀ hδ hyδ l
      (ih_ball l le_rfl) (hk l hlk) hxDagB hxDagF hxDag_top
    dsimp only at h6
    have hβ_nonneg : 0 ≤ stepBeta p σ F L Lmax yδ δ (s l) :=
      ahbBeta_nonneg p σ _ _ _ (s l).gammaTilde
    have hβ_gamma : stepBeta p σ F L Lmax yδ δ (s l) * ⟪stepMom (s l), (s l).x - xDag⟫_ℝ ≤
        stepBeta p σ F L Lmax yδ δ (s l) * (s l).gammaTilde :=
      mul_le_mul_of_nonneg_left hlem1 hβ_nonneg
    have hquad := ahbBeta_quad_nonpos p hσ (stepGrad F L yδ (s l)) (stepMom (s l))
      (stepAlpha p F L Lmax yδ δ (s l)) (s l).gammaTilde
    change (1 / (4 * σ)) * (stepBeta p σ F L Lmax yδ δ (s l)) ^ 2 * ‖stepMom (s l)‖ ^ 2 +
      stepBeta p σ F L Lmax yδ δ (s l) * (s l).gammaTilde -
      (1 / (2 * σ)) * stepAlpha p F L Lmax yδ δ (s l) * stepBeta p σ F L Lmax yδ δ (s l) *
        ⟪stepGrad F L yδ (s l), stepMom (s l)⟫_ℝ ≤ 0 at hquad
    have hα_nonneg : 0 ≤ stepAlpha p F L Lmax yδ δ (s l) :=
      ahbAlpha_nonneg hμ₀.le hμ₁.le F L Lmax yδ δ (s l).x
    have hc_term : 0 ≤ (1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ)) *
        stepAlpha p F L Lmax yδ δ (s l) * ‖stepRes F yδ (s l)‖ ^ 2 :=
      mul_nonneg (mul_nonneg hc₀.le hα_nonneg) (sq_nonneg _)
    have hDl1_le : bregmanDistReal R (s (l + 1)).xi xDag (s (l + 1)).x ≤
        bregmanDistReal R ξ₀ xDag x₀ := by
      have h1 : bregmanDistReal R (s (l + 1)).xi xDag (s (l + 1)).x ≤
          bregmanDistReal R (s l).xi xDag (s l).x := by
        change _ ≤ _ at h6
        dsimp only [stepBeta, stepMom, stepAlpha, stepGrad, stepRes] at hquad hc_term
        change stepBeta p σ F L Lmax yδ δ (s l) * ⟪(s l).xi - (s l).xiPrev, (s l).x - xDag⟫_ℝ ≤
          stepBeta p σ F L Lmax yδ δ (s l) * (s l).gammaTilde at hβ_gamma
        dsimp only [stepBeta] at hβ_gamma
        linarith
      exact h1.trans (ih_dist l le_rfl)
    have hx_sub : (s (l + 1)).xi ∈ subdiff R (s (l + 1)).x := by
      rw [ahbSeq_x_eq_conjGrad]
      exact mem_subdiff_conjGrad hR (s (l + 1)).xi
    have hsc := bregmanDistReal_ge_of_mem_subdiff hR hx_sub hxDag_top
    have hsq : ‖xDag - (s (l + 1)).x‖ ^ 2 ≤ ρ ^ 2 :=
      le_of_mul_le_mul_left (hsc.trans (hDl1_le.trans hxDag_rho.1)) hσ
    have hdist_dag : ‖(s (l + 1)).x - xDag‖ ≤ ρ := by
      rw [norm_sub_rev]
      nlinarith [norm_nonneg (xDag - (s (l + 1)).x)]
    have hdag_x0 : ‖xDag - x₀‖ ≤ ρ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hxDag_rho.2
    have hl1_ball : (s (l + 1)).x ∈ Metric.closedBall x₀ (2 * ρ) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖(s (l + 1)).x - x₀‖ = ‖((s (l + 1)).x - xDag) + (xDag - x₀)‖ := by
            congr 1; abel
        _ ≤ ‖(s (l + 1)).x - xDag‖ + ‖xDag - x₀‖ := norm_add_le _ _
        _ ≤ ρ + ρ := add_le_add hdist_dag hdag_x0
        _ = 2 * ρ := by ring
    refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · rcases Nat.lt_or_eq_of_le hn with hlt | rfl
      · exact ih_ball n (Nat.lt_succ_iff.mp hlt)
      · exact hl1_ball
    · rcases Nat.lt_or_eq_of_le hn with hlt | rfl
      · exact ih_dist n (Nat.lt_succ_iff.mp hlt)
      · exact hDl1_le

/-- Ball invariance from **Lemma 2.2**: `(s n).x ∈ B_{2\rho}(x_0)` for all
`n ≤ k` provided `p.τ * δ < ‖F (s m).x - yδ‖` for all `m < k`. -/
theorem ahbSeq_mem_closedBall_two_rho
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    {yδ : Y} {δ : ℝ} (hδ : 0 ≤ δ) (hyδ : ‖yδ - y‖ ≤ δ) (k : ℕ)
    (hk : ∀ n < k, p.τ * δ < ‖F (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x - yδ‖) :
    ∀ n ≤ k, (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x ∈ Metric.closedBall x₀ (2 * ρ) :=
  (ahbSeq_mem_closedBall_two_rho_and_bregmanDistReal_rMinimizer_le
    hA hτ hμ₀ hμ₁ hc₀ hδ hyδ k hk).1

/-- **Lemma 2.2**: under `c₀ > 0` and
`p.τ * δ < ‖F (s n).x - yδ‖` for all `n < k`, for every solution
$\hat{x} \in B_{2\rho}(x_0) \cap \mathrm{dom}(\mathcal{R})$ of $F(x) = y$ and every `n < k`,
$D_{\mathcal{R}}^{\xi_{n+1}^\delta}(\hat{x}, x_{n+1}^\delta) \le
D_{\mathcal{R}}^{\xi_n^\delta}(\hat{x}, x_n^\delta) -
c_0 \alpha_n^\delta \|F(x_n^\delta) - y^\delta\|^2$. -/
theorem ahbSeq_bregmanDistReal_succ_le
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    {yδ : Y} {δ : ℝ} (hδ : 0 ≤ δ) (hyδ : ‖yδ - y‖ ≤ δ) (k : ℕ)
    (hk : ∀ n < k, p.τ * δ < ‖F (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x - yδ‖)
    {xhat : X} (hxhatB : xhat ∈ Metric.closedBall x₀ (2 * ρ)) (hxhatF : F xhat = y)
    (hxhat_top : R xhat ≠ ⊤) :
    let s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
    ∀ n < k,
      bregmanDistReal R (s (n + 1)).xi xhat (s (n + 1)).x ≤
        bregmanDistReal R (s n).xi xhat (s n).x -
          (1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ)) *
            ahbAlpha p F L Lmax yδ δ (s n).x * ‖F (s n).x - yδ‖ ^ 2 := by
  intro s n hn
  have hball := ahbSeq_mem_closedBall_two_rho hA hτ hμ₀ hμ₁ hc₀ hδ hyδ k hk
  have hlem1 := ahbSeq_gamma_le_gammaTilde hA hμ₀.le hμ₁.le hyδ k
    (fun m hm ↦ hball m hm.le) hxhatB hxhatF n hn.le
  have h6 := ahbSeq_bregmanDistReal_sub_le_alpha hA hτ hμ₀ hμ₁ hc₀ hδ hyδ n
    (hball n hn.le) (hk n hn) hxhatB hxhatF hxhat_top
  dsimp only at h6
  have hβ_nonneg : 0 ≤ stepBeta p σ F L Lmax yδ δ (s n) :=
    ahbBeta_nonneg p σ _ _ _ (s n).gammaTilde
  have hβ_gamma : stepBeta p σ F L Lmax yδ δ (s n) * ⟪stepMom (s n), (s n).x - xhat⟫_ℝ ≤
      stepBeta p σ F L Lmax yδ δ (s n) * (s n).gammaTilde :=
    mul_le_mul_of_nonneg_left hlem1 hβ_nonneg
  have hquad := ahbBeta_quad_nonpos p hA.isRegPotential.sigma_pos (stepGrad F L yδ (s n))
    (stepMom (s n)) (stepAlpha p F L Lmax yδ δ (s n)) (s n).gammaTilde
  change (1 / (4 * σ)) * (stepBeta p σ F L Lmax yδ δ (s n)) ^ 2 * ‖stepMom (s n)‖ ^ 2 +
    stepBeta p σ F L Lmax yδ δ (s n) * (s n).gammaTilde -
    (1 / (2 * σ)) * stepAlpha p F L Lmax yδ δ (s n) * stepBeta p σ F L Lmax yδ δ (s n) *
      ⟪stepGrad F L yδ (s n), stepMom (s n)⟫_ℝ ≤ 0 at hquad
  change _ ≤ _ at h6
  dsimp only [stepBeta, stepMom, stepAlpha, stepGrad, stepRes] at hquad
  change stepBeta p σ F L Lmax yδ δ (s n) * ⟪(s n).xi - (s n).xiPrev, (s n).x - xhat⟫_ℝ ≤
    stepBeta p σ F L Lmax yδ δ (s n) * (s n).gammaTilde at hβ_gamma
  dsimp only [stepBeta] at hβ_gamma
  linarith

/-- Monotonic upper bound relative to the initialization: for all `n ≤ k`,
$D_{\mathcal{R}}^{\xi_n^\delta}(\hat{x}, x_n^\delta) \le
D_{\mathcal{R}}^{\xi_0}(\hat{x}, x_0)$. -/
theorem ahbSeq_bregmanDistReal_le_init
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    {yδ : Y} {δ : ℝ} (hδ : 0 ≤ δ) (hyδ : ‖yδ - y‖ ≤ δ) (k : ℕ)
    (hk : ∀ n < k, p.τ * δ < ‖F (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x - yδ‖)
    {xhat : X} (hxhatB : xhat ∈ Metric.closedBall x₀ (2 * ρ)) (hxhatF : F xhat = y)
    (hxhat_top : R xhat ≠ ⊤) :
    let s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
    ∀ n ≤ k, bregmanDistReal R (s n).xi xhat (s n).x ≤ bregmanDistReal R ξ₀ xhat x₀ := by
  intro s n hn
  have hsucc := ahbSeq_bregmanDistReal_succ_le hA hτ hμ₀ hμ₁ hc₀ hδ hyδ k hk
    hxhatB hxhatF hxhat_top
  induction n with
  | zero =>
    have hxi0 : (s 0).xi = ξ₀ := rfl
    have hx0 : (s 0).x = x₀ := by simp [s, hA.x₀_eq_conjGrad]
    rw [hxi0, hx0]
  | succ n ih =>
    have hnk : n < k := Nat.lt_of_succ_le hn
    have hstep := hsucc n hnk
    have hα_nonneg : 0 ≤ ahbAlpha p F L Lmax yδ δ (s n).x :=
      ahbAlpha_nonneg hμ₀.le hμ₁.le F L Lmax yδ δ (s n).x
    have hc_term : 0 ≤ (1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ)) *
        ahbAlpha p F L Lmax yδ δ (s n).x * ‖F (s n).x - yδ‖ ^ 2 :=
      mul_nonneg (mul_nonneg hc₀.le hα_nonneg) (sq_nonneg _)
    linarith [ih hnk.le]

/-- Telescoping sum bound over `0 ≤ n < k`:
$c_0 \sum_{n=0}^{k-1} \alpha_n^\delta \|F(x_n^\delta) - y^\delta\|^2 \le
D_{\mathcal{R}}^{\xi_0}(\hat{x}, x_0) - D_{\mathcal{R}}^{\xi_k^\delta}(\hat{x}, x_k^\delta)$. -/
theorem ahbSeq_sum_alpha_norm_sq_le
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    {yδ : Y} {δ : ℝ} (hδ : 0 ≤ δ) (hyδ : ‖yδ - y‖ ≤ δ) (k : ℕ)
    (hk : ∀ n < k, p.τ * δ < ‖F (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x - yδ‖)
    {xhat : X} (hxhatB : xhat ∈ Metric.closedBall x₀ (2 * ρ)) (hxhatF : F xhat = y)
    (hxhat_top : R xhat ≠ ⊤) :
    let s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
    (1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ)) *
        ∑ n ∈ Finset.range k, ahbAlpha p F L Lmax yδ δ (s n).x * ‖F (s n).x - yδ‖ ^ 2 ≤
      bregmanDistReal R ξ₀ xhat x₀ - bregmanDistReal R (s k).xi xhat (s k).x := by
  intro s
  have hsucc := ahbSeq_bregmanDistReal_succ_le hA hτ hμ₀ hμ₁ hc₀ hδ hyδ k hk
    hxhatB hxhatF hxhat_top
  rw [Finset.mul_sum]
  have hsum : ∑ n ∈ Finset.range k, (1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ)) *
      (ahbAlpha p F L Lmax yδ δ (s n).x * ‖F (s n).x - yδ‖ ^ 2) ≤
      ∑ n ∈ Finset.range k,
        (bregmanDistReal R (s n).xi xhat (s n).x -
          bregmanDistReal R (s (n + 1)).xi xhat (s (n + 1)).x) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hnk : n < k := Finset.mem_range.mp hn
    have hstep := hsucc n hnk
    linarith
  have htele : ∑ n ∈ Finset.range k,
      (bregmanDistReal R (s n).xi xhat (s n).x -
        bregmanDistReal R (s (n + 1)).xi xhat (s (n + 1)).x) =
      bregmanDistReal R (s 0).xi xhat (s 0).x -
        bregmanDistReal R (s k).xi xhat (s k).x :=
    Finset.sum_range_sub' (fun n ↦ bregmanDistReal R (s n).xi xhat (s n).x) k
  have hxi0 : (s 0).xi = ξ₀ := rfl
  have hx0 : (s 0).x = x₀ := by simp [s, hA.x₀_eq_conjGrad]
  rw [htele, hxi0, hx0] at hsum
  exact hsum

end Lemma22

/-! ### Finite termination under the discrepancy principle (Theorem 2.3) -/

section DiscrepancyTermination

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {R : X → EReal} {σ : ℝ} {F : X → Y} {D : Set X} {y : Y}
  {x₀ ξ₀ : X} {ρ : ℝ} {L : X → (X →L[ℝ] Y)} {η Lmax : ℝ}

/-- Lower bound for `(l : ℝ) * c₀ * min (μ₀ / Lmax²) μ₁ * (τ * δ)²` whenever the discrepancy
criterion has not yet triggered for `n < l`. -/
private lemma mul_const_le_bregmanDistReal_init
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    {yδ : Y} {δ : ℝ} (hδ : 0 ≤ δ) (hyδ : ‖yδ - y‖ ≤ δ) (k : ℕ)
    (hk : ∀ n < k, p.τ * δ < ‖F (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x - yδ‖)
    {xhat : X} (hxhatB : xhat ∈ Metric.closedBall x₀ (2 * ρ)) (hxhatF : F xhat = y)
    (hxhat_top : R xhat ≠ ⊤) :
    (k : ℝ) * ((1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ)) *
        min (p.μ₀ / Lmax ^ 2) p.μ₁ * (p.τ * δ) ^ 2) ≤
      bregmanDistReal R ξ₀ xhat x₀ := by
  set s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
  have hR := hA.isRegPotential
  have hball := ahbSeq_mem_closedBall_two_rho hA hτ hμ₀ hμ₁ hc₀ hδ hyδ k hk
  have hc_pos : 0 < 1 - (1 + η) / p.τ - η := by
    have hpos : 0 < p.μ₀ / (4 * σ) := by positivity [hR.sigma_pos]
    linarith
  have hterm : ∀ n ∈ Finset.range k,
      min (p.μ₀ / Lmax ^ 2) p.μ₁ * (p.τ * δ) ^ 2 ≤
        ahbAlpha p F L Lmax yδ δ (s n).x * ‖F (s n).x - yδ‖ ^ 2 := by
    intro n hn
    have hnk : n < k := Finset.mem_range.mp hn
    have hα_bnd := ahbAlpha_bounds hA hτ hμ₀ hμ₁ hc_pos hδ hyδ (hball n hnk.le) (hk n hnk)
    have hτδ_nn : 0 ≤ p.τ * δ := mul_nonneg (by linarith) hδ
    have hsq : (p.τ * δ) ^ 2 ≤ ‖F (s n).x - yδ‖ ^ 2 :=
      pow_le_pow_left₀ hτδ_nn (hk n hnk).le 2
    have hmin_nn : 0 ≤ min (p.μ₀ / Lmax ^ 2) p.μ₁ :=
      le_min (by positivity) hμ₁.le
    exact mul_le_mul hα_bnd.1 hsq (sq_nonneg _)
      (hmin_nn.trans hα_bnd.1)
  have hsum_le : (k : ℝ) * (min (p.μ₀ / Lmax ^ 2) p.μ₁ * (p.τ * δ) ^ 2) ≤
      ∑ n ∈ Finset.range k, ahbAlpha p F L Lmax yδ δ (s n).x * ‖F (s n).x - yδ‖ ^ 2 := by
    calc (k : ℝ) * (min (p.μ₀ / Lmax ^ 2) p.μ₁ * (p.τ * δ) ^ 2)
        = ∑ _ ∈ Finset.range k, min (p.μ₀ / Lmax ^ 2) p.μ₁ * (p.τ * δ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.range k,
            ahbAlpha p F L Lmax yδ δ (s n).x * ‖F (s n).x - yδ‖ ^ 2 :=
          Finset.sum_le_sum hterm
  have htele := ahbSeq_sum_alpha_norm_sq_le hA hτ hμ₀ hμ₁ hc₀ hδ hyδ k hk
    hxhatB hxhatF hxhat_top
  have hDk_nn : 0 ≤ bregmanDistReal R (s k).xi xhat (s k).x := by
    have hx_sub : (s k).xi ∈ subdiff R (s k).x := by
      rw [ahbSeq_x_eq_conjGrad]
      exact mem_subdiff_conjGrad hR (s k).xi
    exact bregmanDistReal_nonneg_of_mem_subdiff hR hx_sub hxhat_top
  have hmul := mul_le_mul_of_nonneg_left hsum_le hc₀.le
  linarith

/-- **Theorem 2.3**: for noisy data $y^\delta$ with
$\|y^\delta - y\| \le \delta$ and noise level $\delta > 0$, Algorithm 1 terminates in finitely many
steps at the discrepancy stopping index $n_\delta$. -/
theorem exists_discrepancy_termination
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    {yδ : Y} {δ : ℝ} (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ) :
    let s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
    ∃ nδ : ℕ, ‖F (s nδ).x - yδ‖ ≤ p.τ * δ ∧ ∀ n < nδ, p.τ * δ < ‖F (s n).x - yδ‖ := by
  intro s
  have hex : ∃ n : ℕ, ‖F (s n).x - yδ‖ ≤ p.τ * δ := by
    by_contra hnone
    push Not at hnone
    set xDag := rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax
    have hLmax : 0 < Lmax := hA.tangentialConeOn.2.2.1
    have hmin_pos : 0 < min (p.μ₀ / Lmax ^ 2) p.μ₁ := lt_min (by positivity) hμ₁
    have hτ_pos : 0 < p.τ := by linarith
    set κ : ℝ := (1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ)) *
      min (p.μ₀ / Lmax ^ 2) p.μ₁ * (p.τ * δ) ^ 2
    have hκ_pos : 0 < κ := mul_pos (mul_pos hc₀ hmin_pos) (sq_pos_of_pos (mul_pos hτ_pos hδ))
    obtain ⟨k, hk_gt⟩ := exists_nat_gt (bregmanDistReal R ξ₀ xDag x₀ / κ)
    have hk_bound := mul_const_le_bregmanDistReal_init hA hτ hμ₀ hμ₁ hc₀ hδ.le hyδ k
      (fun n _ ↦ hnone n) (rMinimizer_mem_closedBall_two_rho hA)
      (rMinimizer_apply_eq hA) (rMinimizer_ne_top hA)
    have hcontra : bregmanDistReal R ξ₀ xDag x₀ < (k : ℝ) * κ := (div_lt_iff₀ hκ_pos).mp hk_gt
    exact not_le_of_gt hcontra hk_bound
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, fun n hn ↦ ?_⟩
  exact not_le.mp (Nat.find_min hex hn)

/-- The discrepancy stopping index $n_\delta := \min \{ n \in \mathbb{N} \mid
\|F(x_n^\delta) - y^\delta\| \le \tau \delta \}$ (defaulting to `0` if the set is empty). -/
noncomputable def discrepancyStop (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (yδ : Y) (δ : ℝ) (ξ₀ : X) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, ‖F (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x - yδ‖ ≤ p.τ * δ then
    Nat.find h
  else 0

/-- If there exists an index satisfying `‖F (s n).x - yδ‖ ≤ p.τ * δ`, then `discrepancyStop`
equals `Nat.find hex`. -/
theorem discrepancyStop_eq_find {p : AHBParams} {R : X → EReal} {σ : ℝ} {F : X → Y}
    {L : X → (X →L[ℝ] Y)} {η Lmax : ℝ} {yδ : Y} {δ : ℝ} {ξ₀ : X}
    (hex : ∃ n : ℕ, ‖F (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x - yδ‖ ≤ p.τ * δ) :
    discrepancyStop p R σ F L η Lmax yδ δ ξ₀ = Nat.find hex := by
  classical
  simp [discrepancyStop, hex]

/-- Discrepancy principle specification for `discrepancyStop` under the hypotheses of
Theorem 2.3. -/
theorem discrepancyStop_spec (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    {yδ : Y} {δ : ℝ} (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ) :
    let s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
    let nδ := discrepancyStop p R σ F L η Lmax yδ δ ξ₀
    ‖F (s nδ).x - yδ‖ ≤ p.τ * δ ∧ ∀ n < nδ, p.τ * δ < ‖F (s n).x - yδ‖ := by
  intro s nδ
  obtain ⟨m, hm, _⟩ := exists_discrepancy_termination hA hτ hμ₀ hμ₁ hc₀ hδ hyδ
  have hex : ∃ n : ℕ, ‖F (s n).x - yδ‖ ≤ p.τ * δ := ⟨m, hm⟩
  have heq : nδ = Nat.find hex := discrepancyStop_eq_find hex
  rw [heq]
  exact ⟨Nat.find_spec hex, fun n hn ↦ not_le.mp (Nat.find_min hex hn)⟩

/-- Minimality of `discrepancyStop`: if `‖F (s n).x - yδ‖ ≤ p.τ * δ`, then
`discrepancyStop ... ≤ n`. -/
theorem discrepancyStop_le {p : AHBParams} {R : X → EReal} {σ : ℝ} {F : X → Y}
    {L : X → (X →L[ℝ] Y)} {η Lmax : ℝ} {yδ : Y} {δ : ℝ} {ξ₀ : X} {n : ℕ}
    (hn : ‖F (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x - yδ‖ ≤ p.τ * δ) :
    discrepancyStop p R σ F L η Lmax yδ δ ξ₀ ≤ n := by
  have hex : ∃ m : ℕ, ‖F (ahbSeq p R σ F L η Lmax yδ δ ξ₀ m).x - yδ‖ ≤ p.τ * δ := ⟨n, hn⟩
  rw [discrepancyStop_eq_find hex]
  exact Nat.find_le hn

/-- Strict residual lower bound prior to termination: for every `n < discrepancyStop ...`,
`p.τ * δ < ‖F (s n).x - yδ‖`. -/
theorem lt_discrepancyStop {p : AHBParams} {R : X → EReal} {σ : ℝ} {F : X → Y}
    {L : X → (X →L[ℝ] Y)} {η Lmax : ℝ} {yδ : Y} {δ : ℝ} {ξ₀ : X} {n : ℕ}
    (hn : n < discrepancyStop p R σ F L η Lmax yδ δ ξ₀) :
    p.τ * δ < ‖F (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x - yδ‖ := by
  by_contra hle
  push Not at hle
  exact Nat.not_lt_of_ge (discrepancyStop_le hle) hn

/-- Quantitative iteration-count bound for `discrepancyStop`:
$n_\delta \, c_0 \min\{\mu_0 / L_{\max}^2, \mu_1\} (\tau \delta)^2 \le
D_{\mathcal{R}}^{\xi_0}(\hat{x}, x_0)$ for any solution
$\hat{x} \in B_{2\rho}(x_0) \cap \mathrm{dom}(\mathcal{R})$. -/
theorem discrepancyStop_mul_le
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    {yδ : Y} {δ : ℝ} (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ)
    {xhat : X} (hxhatB : xhat ∈ Metric.closedBall x₀ (2 * ρ)) (hxhatF : F xhat = y)
    (hxhat_top : R xhat ≠ ⊤) :
    (discrepancyStop p R σ F L η Lmax yδ δ ξ₀ : ℝ) *
        ((1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ)) *
          min (p.μ₀ / Lmax ^ 2) p.μ₁ * (p.τ * δ) ^ 2) ≤
      bregmanDistReal R ξ₀ xhat x₀ :=
  mul_const_le_bregmanDistReal_init hA hτ hμ₀ hμ₁ hc₀ hδ.le hyδ
    (discrepancyStop p R σ F L η Lmax yδ δ ξ₀)
    (fun _ hn ↦ lt_discrepancyStop hn) hxhatB hxhatF hxhat_top

end DiscrepancyTermination

attribute [nolint defsWithUnderscore]
  dualObjective discrepancyStop

end Papers.arxiv_2404_03218

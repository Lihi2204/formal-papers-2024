module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chuanzhi Lv, Xunmin Yin, Hongdan Li, and Huanshui Zhang, "Optimal control of discrete-time
nonlinear systems", arXiv:2411.01484, https://arxiv.org/abs/2411.01484. Original paper copyright
(c) 2025 Chuanzhi Lv, Xunmin Yin, Hongdan Li, and Huanshui Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_01484.TrajectoryReduction

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# FBDE Gradient and Hessian Computation (`arXiv:2411.01484`, Sections III-B and III-C)

This module formalizes Section III-B (*Computation of Gradient*) and Section III-C (*Computation of
Hessian Matrix*) of Chuanzhi Lv, Xunmin Yin, Hongdan Li, and Huanshui Zhang, *"Optimal control of
discrete-time nonlinear systems"* (`arXiv:2411.01484`):

1. **Hamiltonian, costate, and FBDE gradient (`\label{H_N}`–`\label{lambda_k}`)**:
   Stage-indexed multi-input (`stageHamiltonian`, `stageCostate`, `stageFBDEGradient`),
   time-invariant multi-input (`hamiltonian`, `costate`, `fbdeGradient`), and scalar-control
   (`scalarHamiltonian`, `scalarCostate`, `scalarFBDEGradient`) formulations, with the exact
   gradient identities `gradient_stageReducedCost`, `gradient_reducedCost`, and
   `gradient_scalarReducedCost` under $C^1$ regularity, plus Bolza terminal costate specialization.
2. **Second-order Hamiltonian and Hessian (`\label{OCP2_cost}`–`\label{hessian}`)**:
   Hamiltonian partial derivatives (`stageG`, `stageL`, `scalarG`, `scalarL`), row-indexed
   second-order Hamiltonians (`stageSecondHamiltonian`, `secondHamiltonian`,
   `scalarSecondHamiltonian`), forward $\beta_k$ and backward $\alpha_k$ multiplier recursions
   (`stageBetaSeq`, `stageAlphaSeq`, `betaSeq`, `alphaSeq`, `scalarBetaSeq`, `scalarAlphaSeq`),
   and exact Hessian matrix and row formulas `hessianMatrix_stageReducedCost_eq`,
   `hessianMatrix_reducedCost_eq`, `hessianMatrix_scalarReducedCost_row`, and
   `hessianMatrix_scalarReducedCost_eq` under $C^2$ regularity.

## Main declarations

* `Papers.arxiv_2411_01484.stageHamiltonian`, `Papers.arxiv_2411_01484.stageCostate`,
  `Papers.arxiv_2411_01484.stageFBDEGradient`,
  `Papers.arxiv_2411_01484.gradient_stageReducedCost`.
* `Papers.arxiv_2411_01484.hamiltonian`, `Papers.arxiv_2411_01484.costate`,
  `Papers.arxiv_2411_01484.fbdeGradient`, `Papers.arxiv_2411_01484.gradient_reducedCost`.
* `Papers.arxiv_2411_01484.scalarHamiltonian`, `Papers.arxiv_2411_01484.scalarCostate`,
  `Papers.arxiv_2411_01484.scalarFBDEGradient`,
  `Papers.arxiv_2411_01484.gradient_scalarReducedCost`.
* `Papers.arxiv_2411_01484.stageG`, `Papers.arxiv_2411_01484.stageL`,
  `Papers.arxiv_2411_01484.stageSecondHamiltonian`, `Papers.arxiv_2411_01484.stageBetaSeq`,
  `Papers.arxiv_2411_01484.stageAlphaSeq`, `Papers.arxiv_2411_01484.stageFBDEHessianMatrix`,
  `Papers.arxiv_2411_01484.hessianMatrix_stageReducedCost_eq`.
* `Papers.arxiv_2411_01484.secondHamiltonian`, `Papers.arxiv_2411_01484.betaSeq`,
  `Papers.arxiv_2411_01484.alphaSeq`, `Papers.arxiv_2411_01484.fbdeHessianMatrix`,
  `Papers.arxiv_2411_01484.hessianMatrix_reducedCost_eq`.
* `Papers.arxiv_2411_01484.scalarG`, `Papers.arxiv_2411_01484.scalarL`,
  `Papers.arxiv_2411_01484.scalarSecondHamiltonian`, `Papers.arxiv_2411_01484.scalarBetaSeq`,
  `Papers.arxiv_2411_01484.scalarAlphaSeq`, `Papers.arxiv_2411_01484.scalarFBDEHessianMatrix`,
  `Papers.arxiv_2411_01484.hessianMatrix_scalarReducedCost_row`,
  `Papers.arxiv_2411_01484.hessianMatrix_scalarReducedCost_eq`.

## Source correspondence

* `T-arXiv.tex`, Section III-B (lines 217–249):
  `\label{H_N}` (`stageHamiltonian`, `hamiltonian`, `scalarHamiltonian`),
  `\label{lambda_k}` (`stageCostate`, `costate`, `scalarCostate`), and
  `\label{gradient}` (`stageFBDEGradient`, `fbdeGradient`, `scalarFBDEGradient`,
  `gradient_stageReducedCost`, `gradient_reducedCost`, `gradient_scalarReducedCost`).
* `T-arXiv.tex`, Section III-C (lines 250–360):
  lines 256–257 and `\label{OCP2_cost}`–`\label{OCP2_backward}` (`stageG`, `stageL`, `scalarG`,
  `scalarL`), `\label{H_i_L}` and `\label{H_i}` (`stageSecondHamiltonian`, `secondHamiltonian`,
  `scalarSecondHamiltonian`), `\label{beta}` (`stageBetaSeq`, `betaSeq`, `scalarBetaSeq`),
  `\label{alpha}` (`stageAlphaSeq`, `alphaSeq`, `scalarAlphaSeq`), and `\label{hessian}`
  (`stageFBDEHessianMatrix`, `fbdeHessianMatrix`, `scalarFBDEHessianMatrix`,
  `hessianMatrix_stageReducedCost_eq`, `hessianMatrix_reducedCost_eq`,
  `hessianMatrix_scalarReducedCost_row`, `hessianMatrix_scalarReducedCost_eq`).

## Formalization Notes

None in Sections III-B and III-C.
-/

@[expose] public section

namespace Papers.arxiv_2411_01484

open scoped BigOperators Gradient InnerProductSpace ContDiff

section PrivateHelpers

private lemma sum_fin_succ_sub_castSucc {M : ℕ} (g : Fin (M + 1) → ℝ) :
    ∑ k : Fin M, (g k.succ - g k.castSucc) = g (Fin.last M) - g 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep := ih (fun j ↦ g j.castSucc)
    simp only [Fin.castSucc_zero] at hstep
    have hsucc : ∀ k : Fin M, k.castSucc.succ = k.succ.castSucc := fun _ ↦ rfl
    simp only [hsucc, hstep, Fin.succ_last]; ring

section FDerivHelpers
variable {Z E₁ E₂ E₃ F : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma hasFDerivAt_fst_uncurry {g : E₁ → E₂ → F} {a : E₁} {b : E₂}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (a, b)) :
    HasFDerivAt (fun x ↦ g x b)
      ((fderiv ℝ (Function.uncurry g) (a, b)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)) a := by
  change HasFDerivAt ((Function.uncurry g) ∘ fun x ↦ (x, b)) _ a
  exact hg.hasFDerivAt.comp a ((hasFDerivAt_id a).prodMk (hasFDerivAt_const b a))

private lemma hasFDerivAt_snd_uncurry {g : E₁ → E₂ → F} {a : E₁} {b : E₂}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (a, b)) :
    HasFDerivAt (fun u ↦ g a u)
      ((fderiv ℝ (Function.uncurry g) (a, b)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) b := by
  change HasFDerivAt ((Function.uncurry g) ∘ fun u ↦ (a, u)) _ b
  exact hg.hasFDerivAt.comp b ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b))

private lemma fderiv_uncurry_decomp {g : E₁ → E₂ → F} {a : E₁} {b : E₂}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (a, b)) (da : E₁) (db : E₂) :
    fderiv ℝ (Function.uncurry g) (a, b) (da, db) =
      fderiv ℝ (fun x ↦ g x b) a da + fderiv ℝ (fun u ↦ g a u) b db := by
  rw [(hasFDerivAt_fst_uncurry hg).fderiv, (hasFDerivAt_snd_uncurry hg).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private lemma hasFDerivAt_fst3 {g : E₁ → E₂ → E₃ → F} {a : E₁} {b : E₂} {c : E₃}
    (hg : DifferentiableAt ℝ (fun w : E₁ × E₂ × E₃ ↦ g w.1 w.2.1 w.2.2) (a, b, c)) :
    HasFDerivAt (fun x ↦ g x b c)
      ((fderiv ℝ (fun w : E₁ × E₂ × E₃ ↦ g w.1 w.2.1 w.2.2) (a, b, c)).comp
        (ContinuousLinearMap.inl ℝ E₁ (E₂ × E₃))) a := by
  change HasFDerivAt ((fun w : E₁ × E₂ × E₃ ↦ g w.1 w.2.1 w.2.2) ∘ fun x ↦ (x, b, c)) _ a
  exact hg.hasFDerivAt.comp a ((hasFDerivAt_id a).prodMk (hasFDerivAt_const (b, c) a))

private lemma hasFDerivAt_snd3 {g : E₁ → E₂ → E₃ → F} {a : E₁} {b : E₂} {c : E₃}
    (hg : DifferentiableAt ℝ (fun w : E₁ × E₂ × E₃ ↦ g w.1 w.2.1 w.2.2) (a, b, c)) :
    HasFDerivAt (fun u ↦ g a u c)
      ((fderiv ℝ (fun w : E₁ × E₂ × E₃ ↦ g w.1 w.2.1 w.2.2) (a, b, c)).comp
        ((ContinuousLinearMap.inr ℝ E₁ (E₂ × E₃)).comp (ContinuousLinearMap.inl ℝ E₂ E₃))) b := by
  have hin : HasFDerivAt (fun u : E₂ ↦ (a, (u, c)))
      ((0 : E₂ →L[ℝ] E₁).prod ((ContinuousLinearMap.id ℝ E₂).prod 0)) b :=
    (hasFDerivAt_const a b).prodMk ((hasFDerivAt_id b).prodMk (hasFDerivAt_const c b))
  change HasFDerivAt ((fun w : E₁ × E₂ × E₃ ↦ g w.1 w.2.1 w.2.2) ∘ fun u ↦ (a, u, c)) _ b
  exact (hg.hasFDerivAt.comp b hin).congr_fderiv (by ext v; rfl)

private lemma hasFDerivAt_thd3 {g : E₁ → E₂ → E₃ → F} {a : E₁} {b : E₂} {c : E₃}
    (hg : DifferentiableAt ℝ (fun w : E₁ × E₂ × E₃ ↦ g w.1 w.2.1 w.2.2) (a, b, c)) :
    HasFDerivAt (fun l ↦ g a b l)
      ((fderiv ℝ (fun w : E₁ × E₂ × E₃ ↦ g w.1 w.2.1 w.2.2) (a, b, c)).comp
        ((ContinuousLinearMap.inr ℝ E₁ (E₂ × E₃)).comp (ContinuousLinearMap.inr ℝ E₂ E₃))) c := by
  have hin : HasFDerivAt (fun l : E₃ ↦ (a, (b, l)))
      ((0 : E₃ →L[ℝ] E₁).prod ((0 : E₃ →L[ℝ] E₂).prod (ContinuousLinearMap.id ℝ E₃))) c :=
    (hasFDerivAt_const a c).prodMk ((hasFDerivAt_const b c).prodMk (hasFDerivAt_id c))
  change HasFDerivAt ((fun w : E₁ × E₂ × E₃ ↦ g w.1 w.2.1 w.2.2) ∘ fun l ↦ (a, b, l)) _ c
  exact (hg.hasFDerivAt.comp c hin).congr_fderiv (by ext v; rfl)

private lemma fderiv_comp_triple {g : E₁ → E₂ → E₃ → F} {fa : Z → E₁} {fb : Z → E₂} {fc : Z → E₃}
    {z : Z} (hg : DifferentiableAt ℝ (fun w : E₁ × E₂ × E₃ ↦ g w.1 w.2.1 w.2.2) (fa z, fb z, fc z))
    (ha : DifferentiableAt ℝ fa z) (hb : DifferentiableAt ℝ fb z)
    (hc : DifferentiableAt ℝ fc z) (δz : Z) :
    fderiv ℝ (fun w ↦ g (fa w) (fb w) (fc w)) z δz =
      fderiv ℝ (fun x ↦ g x (fb z) (fc z)) (fa z) (fderiv ℝ fa z δz) +
        fderiv ℝ (fun u ↦ g (fa z) u (fc z)) (fb z) (fderiv ℝ fb z δz) +
        fderiv ℝ (fun l ↦ g (fa z) (fb z) l) (fc z) (fderiv ℝ fc z δz) := by
  have hcomp : HasFDerivAt (fun w ↦ g (fa w) (fb w) (fc w))
      ((fderiv ℝ (fun w : E₁ × E₂ × E₃ ↦ g w.1 w.2.1 w.2.2) (fa z, fb z, fc z)).comp
        ((fderiv ℝ fa z).prod ((fderiv ℝ fb z).prod (fderiv ℝ fc z)))) z := by
    change HasFDerivAt
      ((fun w : E₁ × E₂ × E₃ ↦ g w.1 w.2.1 w.2.2) ∘ fun w ↦ (fa w, fb w, fc w)) _ z
    exact hg.hasFDerivAt.comp z (ha.hasFDerivAt.prodMk (hb.hasFDerivAt.prodMk hc.hasFDerivAt))
  rw [hcomp.fderiv, (hasFDerivAt_fst3 hg).fderiv, (hasFDerivAt_snd3 hg).fderiv,
    (hasFDerivAt_thd3 hg).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk,
    add_zero, zero_add]

end FDerivHelpers

private lemma inner_gradient_add_inner {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {g : E₁ → ℝ} {f : E₁ → E₂} {lam : E₂} {y dy : E₁}
    (hg : DifferentiableAt ℝ g y) (hf : DifferentiableAt ℝ f y) :
    ⟪∇ (fun x ↦ g x + ⟪lam, f x⟫_ℝ) y, dy⟫_ℝ = fderiv ℝ g y dy + ⟪lam, fderiv ℝ f y dy⟫_ℝ := by
  rw [inner_gradient_left]
  have h : HasFDerivAt (fun x ↦ g x + ⟪lam, f x⟫_ℝ)
      (fderiv ℝ g y + (innerSL ℝ lam).comp (fderiv ℝ f y)) y :=
    hg.hasFDerivAt.add ((innerSL ℝ lam).hasFDerivAt.comp y hf.hasFDerivAt)
  rw [h.fderiv]; rfl

private lemma inner_gradient_ite_add_inner {E : Type*} {n : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (cond : Prop) [Decidable cond] (h0 : E → ℝ) (f₁ f₂ : E → EuclideanSpace ℝ (Fin n))
    (α β : EuclideanSpace ℝ (Fin n)) {y dy : E} (hh0 : cond → DifferentiableAt ℝ h0 y)
    (hf₁ : DifferentiableAt ℝ f₁ y) (hf₂ : DifferentiableAt ℝ f₂ y) :
    ⟪∇ (fun w ↦ (if cond then h0 w else 0) + ⟪α, f₁ w⟫_ℝ + ⟪β, f₂ w⟫_ℝ) y, dy⟫_ℝ =
      (if cond then fderiv ℝ h0 y dy else 0) + ⟪α, fderiv ℝ f₁ y dy⟫_ℝ +
        ⟪β, fderiv ℝ f₂ y dy⟫_ℝ := by
  rw [inner_gradient_left]
  have hI : HasFDerivAt (fun w ↦ if cond then h0 w else 0)
      (if cond then fderiv ℝ h0 y else 0) y := by
    split_ifs with hc; exacts [(hh0 hc).hasFDerivAt, hasFDerivAt_const 0 y]
  have hfd : HasFDerivAt (fun w ↦ (if cond then h0 w else 0) + ⟪α, f₁ w⟫_ℝ + ⟪β, f₂ w⟫_ℝ)
      ((if cond then fderiv ℝ h0 y else 0) + (innerSL ℝ α).comp (fderiv ℝ f₁ y) +
        (innerSL ℝ β).comp (fderiv ℝ f₂ y)) y :=
    (hI.add ((innerSL ℝ α).hasFDerivAt.comp y hf₁.hasFDerivAt)).add
      ((innerSL ℝ β).hasFDerivAt.comp y hf₂.hasFDerivAt)
  rw [hfd.fderiv]; simp [apply_ite (fun L : E →L[ℝ] ℝ ↦ L dy)]

private lemma gradient_fin1_ofLp_zero (g : ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin 1)) :
    (∇ (fun u : EuclideanSpace ℝ (Fin 1) ↦ g (u.ofLp 0)) u₀).ofLp 0 = deriv g (u₀.ofLp 0) := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let incl0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  by_cases hg : DifferentiableAt ℝ g (u₀.ofLp 0)
  · have hfd : HasFDerivAt (g ∘ proj0)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g (u₀.ofLp 0))).comp proj0) u₀ :=
      hg.hasDerivAt.hasFDerivAt.comp u₀ proj0.hasFDerivAt
    have hgrad : HasGradientAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ g (u.ofLp 0))
        (WithLp.toLp 2 fun _ ↦ deriv g (u₀.ofLp 0)) u₀ := by
      rw [hasGradientAt_iff_hasFDerivAt]; refine hfd.congr_fderiv ?_; ext v
      simp [proj0, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, mul_comm]
    rw [hgrad.gradient]
  · have hnd : ¬ DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 1) ↦ g (u.ofLp 0)) u₀ := by
      intro hf
      have hu : incl0 (u₀.ofLp 0) = u₀ := by ext r; fin_cases r; simp [incl0]
      have hgf : g = (fun u : EuclideanSpace ℝ (Fin 1) ↦ g (u.ofLp 0)) ∘ incl0 := by
        funext t; simp [incl0]
      rw [hgf] at hg; exact hg ((hu ▸ hf).comp (u₀.ofLp 0) incl0.differentiableAt)
    rw [gradient_eq_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hg]; rfl

private lemma gradient_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (c : ℝ) (x : E) : ∇ (fun y ↦ f y + c) x = ∇ f x := by
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ f y + c) x) =
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)
  rw [fderiv_add_const]

private lemma contDiff_pair_fin1 {n : ℕ} {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) ↦
      (p.1, p.2.ofLp 0)) := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  exact contDiff_fst.prodMk (proj0.contDiff.comp contDiff_snd)

end PrivateHelpers

/-! ### 1. Section III-B: Pontryagin Hamiltonian, Costate FBDE, and Gradient Formula -/

section StageGradient

section StageGradientDefs
variable {N n m : ℕ}
  (Φ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
  (F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n))

/-- Stage-indexed Pontryagin Hamiltonian $H_k(x, u, \lambda_{k+1})$. -/
noncomputable def stageHamiltonian (k : Fin (N + 1)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (lamNext : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Φ k x u + ⟪lamNext, F k x u⟫_ℝ
/-- Definitional unfolding of `stageHamiltonian`. -/
theorem stageHamiltonian_def (k : Fin (N + 1)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (lamNext : EuclideanSpace ℝ (Fin n)) :
    stageHamiltonian Φ F k x u lamNext = Φ k x u + ⟪lamNext, F k x u⟫_ℝ := rfl
@[simp, grind =] lemma stageHamiltonian_apply (k : Fin (N + 1)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (lamNext : EuclideanSpace ℝ (Fin n)) :
    stageHamiltonian Φ F k x u lamNext = Φ k x u + ⟪lamNext, F k x u⟫_ℝ := rfl

section StageGradientHorizon
variable (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m))

/-- Stage-indexed costate $\lambda_{N+1} = 0$, $\lambda_k = \nabla_x H_k(x_k, u_k, \lambda_{k+1})$.
-/
noncomputable def stageCostate : Fin (N + 2) → EuclideanSpace ℝ (Fin n) :=
  Fin.reverseInduction 0 fun k lamNext ↦
    ∇ (fun x ↦ stageHamiltonian Φ F k x (controlAt z k) lamNext) (stageTrajectory F x₀ z k.val)
/-- Definitional unfolding of `stageCostate`. -/
theorem stageCostate_def : stageCostate Φ F x₀ z = Fin.reverseInduction 0 fun k lamNext ↦
    ∇ (fun x ↦ stageHamiltonian Φ F k x (controlAt z k) lamNext)
      (stageTrajectory F x₀ z k.val) := rfl
@[simp, grind =] lemma stageCostate_last : stageCostate Φ F x₀ z (Fin.last (N + 1)) = 0 :=
  Fin.reverseInduction_last
@[simp, grind =] lemma stageCostate_castSucc (k : Fin (N + 1)) :
    stageCostate Φ F x₀ z k.castSucc =
      ∇ (fun x ↦ stageHamiltonian Φ F k x (controlAt z k) (stageCostate Φ F x₀ z k.succ))
        (stageTrajectory F x₀ z k.val) := Fin.reverseInduction_castSucc k

/-- Stacked FBDE gradient vector with stage-$k$ block $\nabla_u H_k(x_k, u_k, \lambda_{k+1})$. -/
noncomputable def stageFBDEGradient : EuclideanSpace ℝ (Fin (N + 1) × Fin m) :=
  stackControls fun k ↦
    ∇ (fun u ↦ stageHamiltonian Φ F k (stageTrajectory F x₀ z k.val) u
      (stageCostate Φ F x₀ z k.succ)) (controlAt z k)
/-- Definitional unfolding of `stageFBDEGradient`. -/
theorem stageFBDEGradient_def : stageFBDEGradient Φ F x₀ z = stackControls fun k ↦
    ∇ (fun u ↦ stageHamiltonian Φ F k (stageTrajectory F x₀ z k.val) u
      (stageCostate Φ F x₀ z k.succ)) (controlAt z k) := rfl
@[simp, grind =] lemma stageFBDEGradient_ofLp (p : Fin (N + 1) × Fin m) :
    (stageFBDEGradient Φ F x₀ z).ofLp p =
      (∇ (fun u ↦ stageHamiltonian Φ F p.1 (stageTrajectory F x₀ z p.1.val) u
        (stageCostate Φ F x₀ z p.1.succ)) (controlAt z p.1)).ofLp p.2 := rfl
@[simp, grind =] lemma controlAt_stageFBDEGradient (k : Fin (N + 1)) :
    controlAt (stageFBDEGradient Φ F x₀ z) k =
      ∇ (fun u ↦ stageHamiltonian Φ F k (stageTrajectory F x₀ z k.val) u
        (stageCostate Φ F x₀ z k.succ)) (controlAt z k) := controlAt_stackControls _ k

end StageGradientHorizon
end StageGradientDefs

private lemma stageTrajectory_hasFDerivAt_succ {N n m : ℕ}
    {F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)}
    (hF : ∀ k : Fin (N + 1), ContDiff ℝ 1 (Function.uncurry (F k)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z δz : EuclideanSpace ℝ (Fin (N + 1) × Fin m))
    (k : Fin (N + 1)) :
    fderiv ℝ (fun w ↦ stageTrajectory F x₀ w (k.val + 1)) z δz =
      fderiv ℝ (fun x ↦ F k x (controlAt z k)) (stageTrajectory F x₀ z k.val)
          (fderiv ℝ (fun w ↦ stageTrajectory F x₀ w k.val) z δz) +
        fderiv ℝ (fun u ↦ F k (stageTrajectory F x₀ z k.val) u) (controlAt z k)
          (controlAt δz k) := by
  have hstep : (fun w ↦ stageTrajectory F x₀ w (k.val + 1)) =
      (Function.uncurry (F k)) ∘ fun w ↦ (stageTrajectory F x₀ w k.val, controlAtCLM N m k w) :=
    funext fun w ↦ stageTrajectory_succ_coe F x₀ w k
  have hdF : DifferentiableAt ℝ (Function.uncurry (F k))
      (stageTrajectory F x₀ z k.val, controlAt z k) := (hF k).differentiable one_ne_zero _
  have htraj : DifferentiableAt ℝ (fun w ↦ stageTrajectory F x₀ w k.val) z :=
    (contDiff_stageTrajectory hF x₀ (Nat.le_of_lt k.isLt)).differentiable one_ne_zero z
  have hcomp : HasFDerivAt (fun w ↦ stageTrajectory F x₀ w (k.val + 1))
      ((fderiv ℝ (Function.uncurry (F k)) (stageTrajectory F x₀ z k.val, controlAt z k)).comp
        ((fderiv ℝ (fun w ↦ stageTrajectory F x₀ w k.val) z).prod (controlAtCLM N m k))) z := by
    rw [hstep]
    exact hdF.hasFDerivAt.comp z (htraj.hasFDerivAt.prodMk (controlAtCLM N m k).hasFDerivAt)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    controlAtCLM_apply]
  exact fderiv_uncurry_decomp hdF _ _

/-- **Stage-Indexed FBDE Gradient Theorem**: for $C^1$ stage costs and transitions,
$\nabla J(x_0, z)$ equals `stageFBDEGradient Φ F x₀ z`. -/
theorem gradient_stageReducedCost {N n m : ℕ}
    {Φ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)}
    (hΦ : ∀ k : Fin (N + 1), ContDiff ℝ 1 (Function.uncurry (Φ k)))
    (hF : ∀ k : Fin (N + 1), ContDiff ℝ 1 (Function.uncurry (F k)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    ∇ (stageReducedCost Φ F x₀) z = stageFBDEGradient Φ F x₀ z := by
  apply ext_inner_right ℝ; intro δz; rw [inner_gradient_left]
  let δx : ℕ → EuclideanSpace ℝ (Fin n) := fun t ↦ fderiv ℝ (fun w ↦ stageTrajectory F x₀ w t) z δz
  have hδx0 : δx 0 = 0 := by change fderiv ℝ (fun w ↦ stageTrajectory F x₀ w 0) z δz = 0; simp
  have htrajDiff : ∀ {t : ℕ}, t ≤ N + 1 → DifferentiableAt ℝ (fun w ↦ stageTrajectory F x₀ w t) z :=
    fun ht ↦ (contDiff_stageTrajectory hF x₀ ht).differentiable one_ne_zero z
  have hJ_fderiv : fderiv ℝ (stageReducedCost Φ F x₀) z δz =
      ∑ k : Fin (N + 1),
        (fderiv ℝ (fun x ↦ Φ k x (controlAt z k)) (stageTrajectory F x₀ z k.val) (δx k.val) +
          fderiv ℝ (fun u ↦ Φ k (stageTrajectory F x₀ z k.val) u) (controlAt z k)
            (controlAt δz k)) := by
    have hcost_eq : stageReducedCost Φ F x₀ = fun w ↦
        ∑ k : Fin (N + 1),
          (Function.uncurry (Φ k)) (stageTrajectory F x₀ w k.val, controlAtCLM N m k w) :=
      funext fun w ↦ stageReducedCost_apply Φ F x₀ w
    have hsum : HasFDerivAt (stageReducedCost Φ F x₀)
        (∑ k : Fin (N + 1), (fderiv ℝ (Function.uncurry (Φ k))
            (stageTrajectory F x₀ z k.val, controlAt z k)).comp
            ((fderiv ℝ (fun w ↦ stageTrajectory F x₀ w k.val) z).prod (controlAtCLM N m k))) z := by
      rw [hcost_eq]
      exact HasFDerivAt.fun_sum fun k _ ↦ ((hΦ k).differentiable one_ne_zero _).hasFDerivAt.comp z
        ((htrajDiff (Nat.le_of_lt k.isLt)).hasFDerivAt.prodMk (controlAtCLM N m k).hasFDerivAt)
    rw [hsum.fderiv, _root_.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, controlAtCLM_apply]
    exact fderiv_uncurry_decomp ((hΦ k).differentiable one_ne_zero _) (δx k.val) (controlAt δz k)
  have hstage : ∀ k : Fin (N + 1),
      ⟪controlAt (stageFBDEGradient Φ F x₀ z) k, controlAt δz k⟫_ℝ =
        (fderiv ℝ (fun x ↦ Φ k x (controlAt z k)) (stageTrajectory F x₀ z k.val) (δx k.val) +
          fderiv ℝ (fun u ↦ Φ k (stageTrajectory F x₀ z k.val) u) (controlAt z k)
            (controlAt δz k)) +
        (⟪stageCostate Φ F x₀ z k.succ, δx k.succ.val⟫_ℝ -
          ⟪stageCostate Φ F x₀ z k.castSucc, δx k.castSucc.val⟫_ℝ) := by
    intro k
    set xk := stageTrajectory F x₀ z k.val; set uk := controlAt z k
    set lamNext := stageCostate Φ F x₀ z k.succ
    have hdΦ := (hΦ k).differentiable one_ne_zero (xk, uk)
    have hdF := (hF k).differentiable one_ne_zero (xk, uk)
    have hxH : ⟪stageCostate Φ F x₀ z k.castSucc, δx k.val⟫_ℝ =
        fderiv ℝ (fun x ↦ Φ k x uk) xk (δx k.val) +
          ⟪lamNext, fderiv ℝ (fun x ↦ F k x uk) xk (δx k.val)⟫_ℝ := by
      rw [stageCostate_castSucc]
      exact inner_gradient_add_inner (hasFDerivAt_fst_uncurry hdΦ).differentiableAt
        (hasFDerivAt_fst_uncurry hdF).differentiableAt
    have huH : ⟪controlAt (stageFBDEGradient Φ F x₀ z) k, controlAt δz k⟫_ℝ =
        fderiv ℝ (fun u ↦ Φ k xk u) uk (controlAt δz k) +
          ⟪lamNext, fderiv ℝ (fun u ↦ F k xk u) uk (controlAt δz k)⟫_ℝ := by
      rw [controlAt_stageFBDEGradient]
      exact inner_gradient_add_inner (hasFDerivAt_snd_uncurry hdΦ).differentiableAt
        (hasFDerivAt_snd_uncurry hdF).differentiableAt
    have hsucc_val : k.succ.val = k.val + 1 := rfl
    have hcast_val : k.castSucc.val = k.val := Fin.val_castSucc k
    rw [hsucc_val, hcast_val, hxH, huH]
    dsimp only [δx]; rw [stageTrajectory_hasFDerivAt_succ hF x₀ z δz k, inner_add_right]; ring
  rw [inner_eq_sum_inner_controlAt (stageFBDEGradient Φ F x₀ z) δz, hJ_fderiv]
  calc ∑ k : Fin (N + 1),
        (fderiv ℝ (fun x ↦ Φ k x (controlAt z k)) (stageTrajectory F x₀ z k.val) (δx k.val) +
          fderiv ℝ (fun u ↦ Φ k (stageTrajectory F x₀ z k.val) u) (controlAt z k)
            (controlAt δz k))
      = (∑ k : Fin (N + 1),
          (fderiv ℝ (fun x ↦ Φ k x (controlAt z k)) (stageTrajectory F x₀ z k.val) (δx k.val) +
            fderiv ℝ (fun u ↦ Φ k (stageTrajectory F x₀ z k.val) u) (controlAt z k)
              (controlAt δz k))) +
        ∑ k : Fin (N + 1), (⟪stageCostate Φ F x₀ z k.succ, δx k.succ.val⟫_ℝ -
          ⟪stageCostate Φ F x₀ z k.castSucc, δx k.castSucc.val⟫_ℝ) := by
        rw [sum_fin_succ_sub_castSucc
          (fun j : Fin (N + 2) ↦ ⟪stageCostate Φ F x₀ z j, δx j.val⟫_ℝ)]
        simp [hδx0]
    _ = ∑ k : Fin (N + 1), ⟪controlAt (stageFBDEGradient Φ F x₀ z) k, controlAt δz k⟫_ℝ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ (hstage k).symm

/-- In Bolza form (`bolzaStageCost`), the costate at stage $N$ equals $\nabla \psi(x_N)$. -/
theorem stageCostate_bolzaStageCost_castSucc_last {N n m : ℕ}
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    stageCostate (bolzaStageCost ℓ ψ) F x₀ z (Fin.last N).castSucc =
      ∇ ψ (stageTrajectory F x₀ z N) := by
  have hsucc : (Fin.last N).succ = Fin.last (N + 1) := Fin.succ_last N
  rw [stageCostate_castSucc, hsucc, stageCostate_last]; simp

/-- In Bolza form (`bolzaStageCost`), the stage-$N$ block of `stageFBDEGradient` vanishes. -/
theorem controlAt_stageFBDEGradient_bolzaStageCost_last {N n m : ℕ}
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    controlAt (stageFBDEGradient (bolzaStageCost ℓ ψ) F x₀ z) (Fin.last N) = 0 := by
  have hsucc : (Fin.last N).succ = Fin.last (N + 1) := Fin.succ_last N
  rw [controlAt_stageFBDEGradient, hsucc, stageCostate_last]; simp

end StageGradient

section TimeInvariantAndScalarGradient

section TimeInvariantGradientDefs
variable {n m : ℕ}
  (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
  (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))

/-- Time-invariant Pontryagin Hamiltonian $H(x, u, \lambda_{k+1})$. -/
noncomputable def hamiltonian (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (lamNext : EuclideanSpace ℝ (Fin n)) : ℝ := Φ x u + ⟪lamNext, F x u⟫_ℝ
/-- Definitional unfolding of `hamiltonian`. -/
theorem hamiltonian_def (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (lamNext : EuclideanSpace ℝ (Fin n)) :
    hamiltonian Φ F x u lamNext = Φ x u + ⟪lamNext, F x u⟫_ℝ := rfl
@[simp, grind =] lemma hamiltonian_apply (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (lamNext : EuclideanSpace ℝ (Fin n)) :
    hamiltonian Φ F x u lamNext = Φ x u + ⟪lamNext, F x u⟫_ℝ := rfl

section TimeInvariantGradientHorizon
variable (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m))

/-- Time-invariant costate $\lambda_{N+1} = 0$, $\lambda_k = \nabla_x H$. -/
noncomputable def costate : Fin (N + 2) → EuclideanSpace ℝ (Fin n) :=
  Fin.reverseInduction 0 fun k lamNext ↦
    ∇ (fun x ↦ hamiltonian Φ F x (controlAt z k) lamNext) (stateTrajectory F N x₀ z k.val)
/-- Definitional unfolding of `costate`. -/
theorem costate_def : costate Φ F N x₀ z = Fin.reverseInduction 0 fun k lamNext ↦
    ∇ (fun x ↦ hamiltonian Φ F x (controlAt z k) lamNext) (stateTrajectory F N x₀ z k.val) := rfl
@[simp, grind =] lemma costate_last : costate Φ F N x₀ z (Fin.last (N + 1)) = 0 :=
  Fin.reverseInduction_last
@[simp, grind =] lemma costate_castSucc (k : Fin (N + 1)) :
    costate Φ F N x₀ z k.castSucc =
      ∇ (fun x ↦ hamiltonian Φ F x (controlAt z k) (costate Φ F N x₀ z k.succ))
        (stateTrajectory F N x₀ z k.val) := Fin.reverseInduction_castSucc k

/-- Agreement of `costate` with constant-stage `stageCostate`. -/
theorem costate_eq_stageCostate :
    costate Φ F N x₀ z = stageCostate (fun _ ↦ Φ) (fun _ ↦ F) x₀ z := by
  refine funext fun j ↦ Fin.reverseInduction (by simp) (fun k ih ↦ ?_) j
  rw [costate_castSucc, stageCostate_castSucc, ih,
    stateTrajectory_eq_stageTrajectory F N x₀ z (Nat.le_of_lt k.isLt)]; rfl

/-- Time-invariant FBDE gradient vector. -/
noncomputable def fbdeGradient : EuclideanSpace ℝ (Fin (N + 1) × Fin m) :=
  stackControls fun k ↦
    ∇ (fun u ↦ hamiltonian Φ F (stateTrajectory F N x₀ z k.val) u
      (costate Φ F N x₀ z k.succ)) (controlAt z k)
/-- Definitional unfolding of `fbdeGradient`. -/
theorem fbdeGradient_def : fbdeGradient Φ F N x₀ z = stackControls fun k ↦
    ∇ (fun u ↦ hamiltonian Φ F (stateTrajectory F N x₀ z k.val) u
      (costate Φ F N x₀ z k.succ)) (controlAt z k) := rfl
@[simp, grind =] lemma fbdeGradient_ofLp (p : Fin (N + 1) × Fin m) :
    (fbdeGradient Φ F N x₀ z).ofLp p =
      (∇ (fun u ↦ hamiltonian Φ F (stateTrajectory F N x₀ z p.1.val) u
        (costate Φ F N x₀ z p.1.succ)) (controlAt z p.1)).ofLp p.2 := rfl
@[simp, grind =] lemma controlAt_fbdeGradient (k : Fin (N + 1)) :
    controlAt (fbdeGradient Φ F N x₀ z) k =
      ∇ (fun u ↦ hamiltonian Φ F (stateTrajectory F N x₀ z k.val) u
        (costate Φ F N x₀ z k.succ)) (controlAt z k) := controlAt_stackControls _ k

/-- Agreement of `fbdeGradient` with constant-stage `stageFBDEGradient`. -/
theorem fbdeGradient_eq_stageFBDEGradient :
    fbdeGradient Φ F N x₀ z = stageFBDEGradient (fun _ ↦ Φ) (fun _ ↦ F) x₀ z := by
  ext p
  rw [fbdeGradient_ofLp, stageFBDEGradient_ofLp, costate_eq_stageCostate,
    stateTrajectory_eq_stageTrajectory F N x₀ z (Nat.le_of_lt p.1.isLt)]; rfl

end TimeInvariantGradientHorizon
end TimeInvariantGradientDefs

/-- **Multi-Input FBDE Gradient Formula**: for $C^1$ cost $\Phi$ and
transition $F$, $\nabla J(x_0, z)$ equals `fbdeGradient Φ F N x₀ z`. -/
theorem gradient_reducedCost {n m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiff ℝ 1 (Function.uncurry Φ)) (hF : ContDiff ℝ 1 (Function.uncurry F))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    ∇ (reducedCost Φ F N x₀) z = fbdeGradient Φ F N x₀ z := by
  have heq : reducedCost Φ F N x₀ = stageReducedCost (fun _ ↦ Φ) (fun _ ↦ F) x₀ :=
    funext fun w ↦ reducedCost_eq_stageReducedCost Φ F N x₀ w
  rw [heq, gradient_stageReducedCost (fun _ ↦ hΦ) (fun _ ↦ hF) x₀ z,
    fbdeGradient_eq_stageFBDEGradient]

section ScalarGradientDefs
variable {n : ℕ}
  (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
  (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))

/-- Scalar-control Pontryagin Hamiltonian $H(x, u, \lambda_{k+1})$. -/
noncomputable def scalarHamiltonian (x : EuclideanSpace ℝ (Fin n)) (u : ℝ)
    (lamNext : EuclideanSpace ℝ (Fin n)) : ℝ := Φ x u + ⟪lamNext, F x u⟫_ℝ
/-- Definitional unfolding of `scalarHamiltonian`. -/
theorem scalarHamiltonian_def (x : EuclideanSpace ℝ (Fin n)) (u : ℝ)
    (lamNext : EuclideanSpace ℝ (Fin n)) :
    scalarHamiltonian Φ F x u lamNext = Φ x u + ⟪lamNext, F x u⟫_ℝ := rfl
@[simp, grind =] lemma scalarHamiltonian_apply (x : EuclideanSpace ℝ (Fin n)) (u : ℝ)
    (lamNext : EuclideanSpace ℝ (Fin n)) :
    scalarHamiltonian Φ F x u lamNext = Φ x u + ⟪lamNext, F x u⟫_ℝ := rfl

section ScalarGradientHorizon
variable (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1)))

/-- Scalar-control costate $\lambda_{N+1} = 0$, $\lambda_k = \nabla_x H$. -/
noncomputable def scalarCostate : Fin (N + 2) → EuclideanSpace ℝ (Fin n) :=
  Fin.reverseInduction 0 fun k lamNext ↦
    ∇ (fun x ↦ scalarHamiltonian Φ F x (z.ofLp k) lamNext) (scalarTrajectory F N x₀ z k.val)
/-- Definitional unfolding of `scalarCostate`. -/
theorem scalarCostate_def : scalarCostate Φ F N x₀ z = Fin.reverseInduction 0 fun k lamNext ↦
    ∇ (fun x ↦ scalarHamiltonian Φ F x (z.ofLp k) lamNext)
      (scalarTrajectory F N x₀ z k.val) := rfl
@[simp, grind =] lemma scalarCostate_last : scalarCostate Φ F N x₀ z (Fin.last (N + 1)) = 0 :=
  Fin.reverseInduction_last
@[simp, grind =] lemma scalarCostate_castSucc (k : Fin (N + 1)) :
    scalarCostate Φ F N x₀ z k.castSucc =
      ∇ (fun x ↦ scalarHamiltonian Φ F x (z.ofLp k) (scalarCostate Φ F N x₀ z k.succ))
        (scalarTrajectory F N x₀ z k.val) := Fin.reverseInduction_castSucc k

/-- Bridge identifying `scalarCostate` with `costate` along `scalarToMultiControl`. -/
theorem scalarCostate_eq_costate :
    scalarCostate Φ F N x₀ z =
      costate (fun x (u : EuclideanSpace ℝ (Fin 1)) ↦ Φ x (u.ofLp 0))
        (fun x (u : EuclideanSpace ℝ (Fin 1)) ↦ F x (u.ofLp 0)) N x₀
        (scalarToMultiControl N z) := by
  refine funext fun j ↦ Fin.reverseInduction (by simp) (fun k ih ↦ ?_) j
  rw [scalarCostate_castSucc, costate_castSucc, ih,
    scalarTrajectory_eq_stateTrajectory F N x₀ z (Nat.le_of_lt k.isLt)]; rfl

/-- Scalar-control FBDE gradient vector. -/
noncomputable def scalarFBDEGradient : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 fun k : Fin (N + 1) ↦
    deriv (fun u ↦ scalarHamiltonian Φ F (scalarTrajectory F N x₀ z k.val) u
      (scalarCostate Φ F N x₀ z k.succ)) (z.ofLp k)
/-- Definitional unfolding of `scalarFBDEGradient`. -/
theorem scalarFBDEGradient_def : scalarFBDEGradient Φ F N x₀ z = WithLp.toLp 2 fun k : Fin (N + 1) ↦
    deriv (fun u ↦ scalarHamiltonian Φ F (scalarTrajectory F N x₀ z k.val) u
      (scalarCostate Φ F N x₀ z k.succ)) (z.ofLp k) := rfl
@[simp, grind =] lemma scalarFBDEGradient_ofLp (k : Fin (N + 1)) :
    (scalarFBDEGradient Φ F N x₀ z).ofLp k =
      deriv (fun u ↦ scalarHamiltonian Φ F (scalarTrajectory F N x₀ z k.val) u
        (scalarCostate Φ F N x₀ z k.succ)) (z.ofLp k) := rfl

end ScalarGradientHorizon
end ScalarGradientDefs

/-- **FBDE Gradient Formula (`arXiv:2411.01484`, Section III-B)**: for $C^1$
running cost $\Phi$ and transition map $F$, the gradient of `scalarReducedCost Φ F N x₀` at $z$
equals the vector of stagewise control derivatives $\partial_{u_k} H(x_k, u_k, \lambda_{k+1})$. -/
theorem gradient_scalarReducedCost {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiff ℝ 1 (Function.uncurry Φ)) (hF : ContDiff ℝ 1 (Function.uncurry F))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1))) :
    ∇ (scalarReducedCost Φ F N x₀) z =
      WithLp.toLp 2 fun k : Fin (N + 1) ↦
        deriv (fun u ↦ scalarHamiltonian Φ F (scalarTrajectory F N x₀ z k.val) u
          (scalarCostate Φ F N x₀ z k.succ)) (z.ofLp k) := by
  let Φ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x u ↦ Φ x (u.ofLp 0)
  let F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n) :=
    fun x u ↦ F x (u.ofLp 0)
  have hΦ' : ContDiff ℝ 1 (Function.uncurry Φ') := hΦ.comp contDiff_pair_fin1
  have hF' : ContDiff ℝ 1 (Function.uncurry F') := hF.comp contDiff_pair_fin1
  have hdiff : DifferentiableAt ℝ (reducedCost Φ' F' N x₀) (scalarToMultiControl N z) :=
    (contDiff_reducedCost hΦ' hF' N x₀).differentiable one_ne_zero _
  rw [scalarReducedCost_eq_reducedCost_comp, gradient_comp_scalarToMultiControl hdiff,
    gradient_reducedCost hΦ' hF' N x₀]
  ext k; rw [scalarToMultiControl_symm_ofLp, fbdeGradient_ofLp]; dsimp only
  rw [← scalarTrajectory_eq_stateTrajectory F N x₀ z (Nat.le_of_lt k.isLt),
    ← congr_fun (scalarCostate_eq_costate Φ F N x₀ z) k.succ]
  exact gradient_fin1_ofLp_zero (fun u ↦ scalarHamiltonian Φ F (scalarTrajectory F N x₀ z k.val) u
    (scalarCostate Φ F N x₀ z k.succ)) (controlAt (scalarToMultiControl N z) k)

/-- Equivalent restatement of `gradient_scalarReducedCost` in terms of `scalarFBDEGradient`. -/
theorem gradient_scalarReducedCost_eq_scalarFBDEGradient {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiff ℝ 1 (Function.uncurry Φ)) (hF : ContDiff ℝ 1 (Function.uncurry F))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1))) :
    ∇ (scalarReducedCost Φ F N x₀) z = scalarFBDEGradient Φ F N x₀ z :=
  gradient_scalarReducedCost hΦ hF N x₀ z

end TimeInvariantAndScalarGradient

/-! ### 2. Section III-C: Second-Order Hamiltonian, Multiplier FBDEs, and Hessian Formula -/

section StageHessian

section StageHessianDefs
variable {N n m : ℕ}
  (Φ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
  (F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n))

/-- Stage-indexed state partial gradient $G_k = \nabla_x H_k(x, u, \lambda_{k+1})$. -/
noncomputable def stageG (k : Fin (N + 1)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (lamNext : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := ∇ (fun x' ↦ stageHamiltonian Φ F k x' u lamNext) x
/-- Definitional unfolding of `stageG`. -/
theorem stageG_def (k : Fin (N + 1)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (lamNext : EuclideanSpace ℝ (Fin n)) :
    stageG Φ F k x u lamNext = ∇ (fun x' ↦ stageHamiltonian Φ F k x' u lamNext) x := rfl

/-- Coordinate-$r$ control partial derivative $L_{k, r} = (\nabla_u H_k)_r$. -/
noncomputable def stageL (k : Fin (N + 1)) (r : Fin m) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (lamNext : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∇ (fun u' ↦ stageHamiltonian Φ F k x u' lamNext) u).ofLp r
/-- Definitional unfolding of `stageL`. -/
theorem stageL_def (k : Fin (N + 1)) (r : Fin m) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (lamNext : EuclideanSpace ℝ (Fin n)) :
    stageL Φ F k r x u lamNext = (∇ (fun u' ↦ stageHamiltonian Φ F k x u' lamNext) u).ofLp r :=
  rfl

/-- Stage-indexed second-order Hamiltonian $H_{p, k}$. -/
noncomputable def stageSecondHamiltonian (p : Fin (N + 1) × Fin m) (k : Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (lamNext alphaNext betaCur : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (if k = p.1 then stageL Φ F k p.2 x u lamNext else 0) +
    ⟪alphaNext, F k x u⟫_ℝ + ⟪betaCur, stageG Φ F k x u lamNext⟫_ℝ
/-- Definitional unfolding of `stageSecondHamiltonian`. -/
theorem stageSecondHamiltonian_def (p : Fin (N + 1) × Fin m) (k : Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (lamNext alphaNext betaCur : EuclideanSpace ℝ (Fin n)) :
    stageSecondHamiltonian Φ F p k x u lamNext alphaNext betaCur =
      (if k = p.1 then stageL Φ F k p.2 x u lamNext else 0) +
        ⟪alphaNext, F k x u⟫_ℝ + ⟪betaCur, stageG Φ F k x u lamNext⟫_ℝ := rfl
@[simp, grind =] lemma stageSecondHamiltonian_of_eq {p : Fin (N + 1) × Fin m} {k : Fin (N + 1)}
    (h : k = p.1) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (lamNext alphaNext betaCur : EuclideanSpace ℝ (Fin n)) :
    stageSecondHamiltonian Φ F p k x u lamNext alphaNext betaCur =
      stageL Φ F k p.2 x u lamNext +
        ⟪alphaNext, F k x u⟫_ℝ + ⟪betaCur, stageG Φ F k x u lamNext⟫_ℝ := by
  simp [stageSecondHamiltonian, h]
@[simp, grind =] lemma stageSecondHamiltonian_of_ne {p : Fin (N + 1) × Fin m} {k : Fin (N + 1)}
    (h : k ≠ p.1) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (lamNext alphaNext betaCur : EuclideanSpace ℝ (Fin n)) :
    stageSecondHamiltonian Φ F p k x u lamNext alphaNext betaCur =
      ⟪alphaNext, F k x u⟫_ℝ + ⟪betaCur, stageG Φ F k x u lamNext⟫_ℝ := by
  simp [stageSecondHamiltonian, h]

private lemma gradient_lam_stageSecondHamiltonian_eq (p : Fin (N + 1) × Fin m) (k : Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (lam₀ alpha₁ alpha₂ betaCur : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun lam ↦ stageSecondHamiltonian Φ F p k x u lam alpha₁ betaCur) lam₀ =
      ∇ (fun lam ↦ stageSecondHamiltonian Φ F p k x u lam alpha₂ betaCur) lam₀ := by
  have h1 : (fun lam ↦ stageSecondHamiltonian Φ F p k x u lam alpha₁ betaCur) =
      fun lam ↦ ((if k = p.1 then stageL Φ F k p.2 x u lam else 0) +
        ⟪betaCur, stageG Φ F k x u lam⟫_ℝ) + ⟪alpha₁, F k x u⟫_ℝ := by
    funext lam; simp only [stageSecondHamiltonian_def]; ring
  have h2 : (fun lam ↦ stageSecondHamiltonian Φ F p k x u lam alpha₂ betaCur) =
      fun lam ↦ ((if k = p.1 then stageL Φ F k p.2 x u lam else 0) +
        ⟪betaCur, stageG Φ F k x u lam⟫_ℝ) + ⟪alpha₂, F k x u⟫_ℝ := by
    funext lam; simp only [stageSecondHamiltonian_def]; ring
  rw [h1, h2, gradient_add_const, gradient_add_const]

section StageHessianHorizon
variable (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m))

/-- Stage-indexed forward multiplier $\beta_0 = 0$, $\beta_{k+1} = \nabla_\lambda H_{p,k}$. -/
noncomputable def stageBetaSeq (p : Fin (N + 1) × Fin m) :
    Fin (N + 2) → EuclideanSpace ℝ (Fin n) :=
  Fin.induction 0 fun k betaCur ↦
    ∇ (fun lam ↦ stageSecondHamiltonian Φ F p k (stageTrajectory F x₀ z k.val) (controlAt z k)
      lam 0 betaCur) (stageCostate Φ F x₀ z k.succ)
/-- Definitional unfolding of `stageBetaSeq`. -/
theorem stageBetaSeq_def (p : Fin (N + 1) × Fin m) :
    stageBetaSeq Φ F x₀ z p = Fin.induction 0 fun k betaCur ↦
      ∇ (fun lam ↦ stageSecondHamiltonian Φ F p k (stageTrajectory F x₀ z k.val) (controlAt z k)
        lam 0 betaCur) (stageCostate Φ F x₀ z k.succ) := rfl
@[simp, grind =] lemma stageBetaSeq_zero (p : Fin (N + 1) × Fin m) :
    stageBetaSeq Φ F x₀ z p 0 = 0 := Fin.induction_zero _ _

/-- Stage-indexed backward multiplier $\alpha_{N+1} = 0$, $\alpha_k = \nabla_x H_{p,k}$. -/
noncomputable def stageAlphaSeq (p : Fin (N + 1) × Fin m) :
    Fin (N + 2) → EuclideanSpace ℝ (Fin n) :=
  Fin.reverseInduction 0 fun k alphaNext ↦
    ∇ (fun x ↦ stageSecondHamiltonian Φ F p k x (controlAt z k)
      (stageCostate Φ F x₀ z k.succ) alphaNext (stageBetaSeq Φ F x₀ z p k.castSucc))
      (stageTrajectory F x₀ z k.val)
/-- Definitional unfolding of `stageAlphaSeq`. -/
theorem stageAlphaSeq_def (p : Fin (N + 1) × Fin m) :
    stageAlphaSeq Φ F x₀ z p = Fin.reverseInduction 0 fun k alphaNext ↦
      ∇ (fun x ↦ stageSecondHamiltonian Φ F p k x (controlAt z k)
        (stageCostate Φ F x₀ z k.succ) alphaNext (stageBetaSeq Φ F x₀ z p k.castSucc))
        (stageTrajectory F x₀ z k.val) := rfl
@[simp, grind =] lemma stageAlphaSeq_last (p : Fin (N + 1) × Fin m) :
    stageAlphaSeq Φ F x₀ z p (Fin.last (N + 1)) = 0 := Fin.reverseInduction_last
@[simp, grind =] lemma stageAlphaSeq_castSucc (p : Fin (N + 1) × Fin m) (k : Fin (N + 1)) :
    stageAlphaSeq Φ F x₀ z p k.castSucc =
      ∇ (fun x ↦ stageSecondHamiltonian Φ F p k x (controlAt z k)
        (stageCostate Φ F x₀ z k.succ) (stageAlphaSeq Φ F x₀ z p k.succ)
        (stageBetaSeq Φ F x₀ z p k.castSucc)) (stageTrajectory F x₀ z k.val) :=
  Fin.reverseInduction_castSucc k

@[simp, grind =] lemma stageBetaSeq_succ (p : Fin (N + 1) × Fin m) (k : Fin (N + 1)) :
    stageBetaSeq Φ F x₀ z p k.succ =
      ∇ (fun lam ↦ stageSecondHamiltonian Φ F p k (stageTrajectory F x₀ z k.val) (controlAt z k)
        lam (stageAlphaSeq Φ F x₀ z p k.succ) (stageBetaSeq Φ F x₀ z p k.castSucc))
        (stageCostate Φ F x₀ z k.succ) := by
  have hind : stageBetaSeq Φ F x₀ z p k.succ =
      ∇ (fun lam ↦ stageSecondHamiltonian Φ F p k (stageTrajectory F x₀ z k.val) (controlAt z k)
        lam 0 (stageBetaSeq Φ F x₀ z p k.castSucc)) (stageCostate Φ F x₀ z k.succ) :=
    Fin.induction_succ (motive := fun _ ↦ EuclideanSpace ℝ (Fin n)) _ _ k
  rw [hind]
  exact gradient_lam_stageSecondHamiltonian_eq Φ F p k _ _ _ 0 (stageAlphaSeq Φ F x₀ z p k.succ) _

/-- Stage-indexed FBDE Hessian matrix of `stageReducedCost Φ F x₀` at `z`. -/
noncomputable def stageFBDEHessianMatrix :
    Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin m) ℝ :=
  Matrix.of fun p q ↦
    (∇ (fun u ↦ stageSecondHamiltonian Φ F p q.1 (stageTrajectory F x₀ z q.1.val) u
      (stageCostate Φ F x₀ z q.1.succ) (stageAlphaSeq Φ F x₀ z p q.1.succ)
      (stageBetaSeq Φ F x₀ z p q.1.castSucc)) (controlAt z q.1)).ofLp q.2
/-- Definitional unfolding of `stageFBDEHessianMatrix`. -/
theorem stageFBDEHessianMatrix_def :
    stageFBDEHessianMatrix Φ F x₀ z = Matrix.of fun p q ↦
      (∇ (fun u ↦ stageSecondHamiltonian Φ F p q.1 (stageTrajectory F x₀ z q.1.val) u
        (stageCostate Φ F x₀ z q.1.succ) (stageAlphaSeq Φ F x₀ z p q.1.succ)
        (stageBetaSeq Φ F x₀ z p q.1.castSucc)) (controlAt z q.1)).ofLp q.2 := rfl
@[simp, grind =] lemma stageFBDEHessianMatrix_apply (p q : Fin (N + 1) × Fin m) :
    stageFBDEHessianMatrix Φ F x₀ z p q =
      (∇ (fun u ↦ stageSecondHamiltonian Φ F p q.1 (stageTrajectory F x₀ z q.1.val) u
        (stageCostate Φ F x₀ z q.1.succ) (stageAlphaSeq Φ F x₀ z p q.1.succ)
        (stageBetaSeq Φ F x₀ z p q.1.castSucc)) (controlAt z q.1)).ofLp q.2 := rfl

end StageHessianHorizon
end StageHessianDefs

private lemma contDiff_stageHamiltonian_triple {N n m : ℕ}
    {Φ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)}
    (hΦ : ∀ k : Fin (N + 1), ContDiff ℝ 2 (Function.uncurry (Φ k)))
    (hF : ∀ k : Fin (N + 1), ContDiff ℝ 2 (Function.uncurry (F k))) (k : Fin (N + 1)) :
    ContDiff ℝ 2
      (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
        stageHamiltonian Φ F k w.1 w.2.1 w.2.2) :=
  ((hΦ k).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).add
    ((contDiff_snd.comp contDiff_snd).inner ℝ
      ((hF k).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))

private lemma contDiff_stageG_triple {N n m : ℕ}
    {Φ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)}
    (hΦ : ∀ k : Fin (N + 1), ContDiff ℝ 2 (Function.uncurry (Φ k)))
    (hF : ∀ k : Fin (N + 1), ContDiff ℝ 2 (Function.uncurry (F k))) (k : Fin (N + 1)) :
    ContDiff ℝ 1
      (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
        stageG Φ F k w.1 w.2.1 w.2.2) := by
  let Htup :=
    fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      stageHamiltonian Φ F k w.1 w.2.1 w.2.2
  have hH := contDiff_stageHamiltonian_triple hΦ hF k
  let inlX := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
  let dualInv := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  have heq : (fun w ↦ stageG Φ F k w.1 w.2.1 w.2.2) =
      (dualInv.comp (inlX.precomp ℝ)) ∘ fderiv ℝ Htup := by
    funext w
    have hfd := (hasFDerivAt_fst3 (g := stageHamiltonian Φ F k)
      (hH.differentiable (by norm_num) w)).fderiv
    change dualInv (fderiv ℝ (fun x' ↦ stageHamiltonian Φ F k x' w.2.1 w.2.2) w.1) = _
    rw [hfd]; rfl
  rw [heq]
  exact (dualInv.comp (inlX.precomp ℝ)).contDiff.comp (hH.fderiv_right (m := 1) (by norm_num))

private lemma contDiff_stageL_triple {N n m : ℕ}
    {Φ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)}
    (hΦ : ∀ k : Fin (N + 1), ContDiff ℝ 2 (Function.uncurry (Φ k)))
    (hF : ∀ k : Fin (N + 1), ContDiff ℝ 2 (Function.uncurry (F k)))
    (k : Fin (N + 1)) (r : Fin m) :
    ContDiff ℝ 1
      (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
        stageL Φ F k r w.1 w.2.1 w.2.2) := by
  let Htup :=
    fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      stageHamiltonian Φ F k w.1 w.2.1 w.2.2
  have hH := contDiff_stageHamiltonian_triple hΦ hF k
  let inclU := (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
  let evalR := ContinuousLinearMap.apply ℝ ℝ (inclU (EuclideanSpace.single r (1 : ℝ)))
  have heq : (fun w ↦ stageL Φ F k r w.1 w.2.1 w.2.2) = evalR ∘ fderiv ℝ Htup := by
    funext w
    have hfd := (hasFDerivAt_snd3 (g := stageHamiltonian Φ F k)
      (hH.differentiable (by norm_num) w)).fderiv
    have hcoord : (∇ (fun u' ↦ stageHamiltonian Φ F k w.1 u' w.2.2) w.2.1).ofLp r =
        ⟪∇ (fun u' ↦ stageHamiltonian Φ F k w.1 u' w.2.2) w.2.1,
          EuclideanSpace.single r (1 : ℝ)⟫_ℝ := by
      simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
    rw [stageL_def, hcoord, inner_gradient_left]
    change fderiv ℝ (fun u' ↦ stageHamiltonian Φ F k w.1 u' w.2.2) w.2.1
        (EuclideanSpace.single r (1 : ℝ)) = evalR (fderiv ℝ Htup w)
    rw [hfd]; rfl
  rw [heq]; exact evalR.contDiff.comp (hH.fderiv_right (m := 1) (by norm_num))

private lemma contDiff_stageCostate {N n m : ℕ}
    {Φ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)}
    (hΦ : ∀ k : Fin (N + 1), ContDiff ℝ 2 (Function.uncurry (Φ k)))
    (hF : ∀ k : Fin (N + 1), ContDiff ℝ 2 (Function.uncurry (F k)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (j : Fin (N + 2)) :
    ContDiff ℝ 1 (fun w ↦ stageCostate Φ F x₀ w j) := by
  refine Fin.reverseInduction (by simp only [stageCostate_last]; exact contDiff_const) ?_ j
  intro k ih
  have hF1 : ∀ q : Fin (N + 1), ContDiff ℝ 1 (Function.uncurry (F q)) :=
    fun q ↦ (hF q).of_le (by norm_num)
  have hstep : (fun w ↦ stageCostate Φ F x₀ w k.castSucc) =
      (fun t : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
        stageG Φ F k t.1 t.2.1 t.2.2) ∘
        fun w ↦ (stageTrajectory F x₀ w k.val, (controlAt w k, stageCostate Φ F x₀ w k.succ)) :=
    funext fun w ↦ stageCostate_castSucc Φ F x₀ w k
  rw [hstep]
  exact (contDiff_stageG_triple hΦ hF k).comp
    ((contDiff_stageTrajectory hF1 x₀ (Nat.le_of_lt k.isLt)).prodMk
      ((contDiff_controlAt k).prodMk ih))

private lemma stageCostate_fderiv_castSucc {N n m : ℕ}
    {Φ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)}
    (hΦ : ∀ k : Fin (N + 1), ContDiff ℝ 2 (Function.uncurry (Φ k)))
    (hF : ∀ k : Fin (N + 1), ContDiff ℝ 2 (Function.uncurry (F k)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z δz : EuclideanSpace ℝ (Fin (N + 1) × Fin m))
    (k : Fin (N + 1)) :
    fderiv ℝ (fun w ↦ stageCostate Φ F x₀ w k.castSucc) z δz =
      fderiv ℝ (fun x ↦ stageG Φ F k x (controlAt z k) (stageCostate Φ F x₀ z k.succ))
          (stageTrajectory F x₀ z k.val)
          (fderiv ℝ (fun w ↦ stageTrajectory F x₀ w k.val) z δz) +
        fderiv ℝ (fun u ↦ stageG Φ F k (stageTrajectory F x₀ z k.val) u
          (stageCostate Φ F x₀ z k.succ)) (controlAt z k) (controlAt δz k) +
        fderiv ℝ (fun l ↦ stageG Φ F k (stageTrajectory F x₀ z k.val) (controlAt z k) l)
          (stageCostate Φ F x₀ z k.succ)
          (fderiv ℝ (fun w ↦ stageCostate Φ F x₀ w k.succ) z δz) := by
  have hF1 : ∀ q, ContDiff ℝ 1 (Function.uncurry (F q)) := fun q ↦ (hF q).of_le (by norm_num)
  have hstep : (fun w ↦ stageCostate Φ F x₀ w k.castSucc) =
      fun w ↦ stageG Φ F k (stageTrajectory F x₀ w k.val) (controlAtCLM N m k w)
        (stageCostate Φ F x₀ w k.succ) := funext fun w ↦ stageCostate_castSucc Φ F x₀ w k
  rw [hstep]
  simpa only [controlAtCLM_apply, ContinuousLinearMap.fderiv] using
    fderiv_comp_triple (g := stageG Φ F k)
      ((contDiff_stageG_triple hΦ hF k).differentiable one_ne_zero _)
      ((contDiff_stageTrajectory hF1 x₀ (Nat.le_of_lt k.isLt)).differentiable one_ne_zero z)
      (controlAtCLM N m k).differentiableAt
      ((contDiff_stageCostate hΦ hF x₀ k.succ).differentiable one_ne_zero z) δz

private lemma stageSecondHamiltonian_stage_inner {N n m : ℕ}
    {Φ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)}
    (hΦ : ∀ k : Fin (N + 1), ContDiff ℝ 2 (Function.uncurry (Φ k)))
    (hF : ∀ k : Fin (N + 1), ContDiff ℝ 2 (Function.uncurry (F k)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z δz : EuclideanSpace ℝ (Fin (N + 1) × Fin m))
    (p : Fin (N + 1) × Fin m) (k : Fin (N + 1)) :
    ⟪∇ (fun u ↦ stageSecondHamiltonian Φ F p k (stageTrajectory F x₀ z k.val) u
        (stageCostate Φ F x₀ z k.succ) (stageAlphaSeq Φ F x₀ z p k.succ)
        (stageBetaSeq Φ F x₀ z p k.castSucc)) (controlAt z k), controlAt δz k⟫_ℝ =
      (if k = p.1 then
          fderiv ℝ (fun w ↦ stageL Φ F k p.2 (stageTrajectory F x₀ w k.val)
            (controlAtCLM N m k w) (stageCostate Φ F x₀ w k.succ)) z δz else 0) +
        (⟪stageAlphaSeq Φ F x₀ z p k.succ,
            fderiv ℝ (fun w ↦ stageTrajectory F x₀ w k.succ.val) z δz⟫_ℝ -
          ⟪stageAlphaSeq Φ F x₀ z p k.castSucc,
            fderiv ℝ (fun w ↦ stageTrajectory F x₀ w k.castSucc.val) z δz⟫_ℝ) -
        (⟪stageBetaSeq Φ F x₀ z p k.succ, fderiv ℝ (fun w ↦ stageCostate Φ F x₀ w k.succ) z δz⟫_ℝ -
          ⟪stageBetaSeq Φ F x₀ z p k.castSucc,
            fderiv ℝ (fun w ↦ stageCostate Φ F x₀ w k.castSucc) z δz⟫_ℝ) := by
  let xk := stageTrajectory F x₀ z k.val; let uk := controlAt z k
  let lamk := stageCostate Φ F x₀ z k.succ
  let αk := stageAlphaSeq Φ F x₀ z p k.succ; let βk := stageBetaSeq Φ F x₀ z p k.castSucc
  have hF1 : ∀ q, ContDiff ℝ 1 (Function.uncurry (F q)) := fun q ↦ (hF q).of_le (by norm_num)
  have hdF : DifferentiableAt ℝ (Function.uncurry (F k)) (xk, uk) :=
    (hF1 k).differentiable one_ne_zero _
  have hdG := (contDiff_stageG_triple hΦ hF k).differentiable one_ne_zero (xk, uk, lamk)
  have hdL := (contDiff_stageL_triple hΦ hF k p.2).differentiable one_ne_zero (xk, uk, lamk)
  have hα_inner :
      ⟪stageAlphaSeq Φ F x₀ z p k.castSucc,
        fderiv ℝ (fun w ↦ stageTrajectory F x₀ w k.val) z δz⟫_ℝ =
      (if k = p.1 then fderiv ℝ (fun x ↦ stageL Φ F k p.2 x uk lamk) xk
          (fderiv ℝ (fun w ↦ stageTrajectory F x₀ w k.val) z δz) else 0) +
        ⟪αk, fderiv ℝ (fun x ↦ F k x uk) xk
          (fderiv ℝ (fun w ↦ stageTrajectory F x₀ w k.val) z δz)⟫_ℝ +
        ⟪βk, fderiv ℝ (fun x ↦ stageG Φ F k x uk lamk) xk
          (fderiv ℝ (fun w ↦ stageTrajectory F x₀ w k.val) z δz)⟫_ℝ := by
    rw [stageAlphaSeq_castSucc]
    exact inner_gradient_ite_add_inner (k = p.1) (fun x ↦ stageL Φ F k p.2 x uk lamk)
      (fun x ↦ F k x uk) (fun x ↦ stageG Φ F k x uk lamk) αk βk
      (fun _ ↦ (hasFDerivAt_fst3 hdL).differentiableAt)
      (hasFDerivAt_fst_uncurry hdF).differentiableAt (hasFDerivAt_fst3 hdG).differentiableAt
  have hβ_inner :
      ⟪stageBetaSeq Φ F x₀ z p k.succ,
        fderiv ℝ (fun w ↦ stageCostate Φ F x₀ w k.succ) z δz⟫_ℝ =
      (if k = p.1 then fderiv ℝ (fun l ↦ stageL Φ F k p.2 xk uk l) lamk
          (fderiv ℝ (fun w ↦ stageCostate Φ F x₀ w k.succ) z δz) else 0) +
        ⟪βk, fderiv ℝ (fun l ↦ stageG Φ F k xk uk l) lamk
          (fderiv ℝ (fun w ↦ stageCostate Φ F x₀ w k.succ) z δz)⟫_ℝ := by
    rw [stageBetaSeq_succ]
    have h0 := inner_gradient_ite_add_inner (k = p.1) (fun l ↦ stageL Φ F k p.2 xk uk l)
      (fun _ ↦ F k xk uk) (fun l ↦ stageG Φ F k xk uk l) αk βk
      (fun _ ↦ (hasFDerivAt_thd3 hdL).differentiableAt)
      (differentiableAt_const (c := F k xk uk)) (hasFDerivAt_thd3 hdG).differentiableAt
      (y := lamk) (dy := fderiv ℝ (fun w ↦ stageCostate Φ F x₀ w k.succ) z δz)
    simp only [fderiv_const_apply, zero_apply, inner_zero_right, add_zero] at h0; exact h0
  have hgu_inner :
      ⟪∇ (fun u ↦ stageSecondHamiltonian Φ F p k xk u lamk αk βk) uk, controlAt δz k⟫_ℝ =
      (if k = p.1 then fderiv ℝ (fun u ↦ stageL Φ F k p.2 xk u lamk) uk (controlAt δz k) else 0) +
        ⟪αk, fderiv ℝ (fun u ↦ F k xk u) uk (controlAt δz k)⟫_ℝ +
        ⟪βk, fderiv ℝ (fun u ↦ stageG Φ F k xk u lamk) uk (controlAt δz k)⟫_ℝ :=
    inner_gradient_ite_add_inner (k = p.1) (fun u ↦ stageL Φ F k p.2 xk u lamk)
      (fun u ↦ F k xk u) (fun u ↦ stageG Φ F k xk u lamk) αk βk
      (fun _ ↦ (hasFDerivAt_snd3 hdL).differentiableAt)
      (hasFDerivAt_snd_uncurry hdF).differentiableAt (hasFDerivAt_snd3 hdG).differentiableAt
      (y := uk) (dy := controlAt δz k)
  have hL_comp : fderiv ℝ (fun w ↦ stageL Φ F k p.2 (stageTrajectory F x₀ w k.val)
      (controlAtCLM N m k w) (stageCostate Φ F x₀ w k.succ)) z δz =
      fderiv ℝ (fun x ↦ stageL Φ F k p.2 x uk lamk) xk
          (fderiv ℝ (fun w ↦ stageTrajectory F x₀ w k.val) z δz) +
        fderiv ℝ (fun u ↦ stageL Φ F k p.2 xk u lamk) uk (controlAt δz k) +
        fderiv ℝ (fun l ↦ stageL Φ F k p.2 xk uk l) lamk
          (fderiv ℝ (fun w ↦ stageCostate Φ F x₀ w k.succ) z δz) := by
    simpa only [controlAtCLM_apply, ContinuousLinearMap.fderiv] using
      fderiv_comp_triple (g := stageL Φ F k p.2) hdL
        ((contDiff_stageTrajectory hF1 x₀ (Nat.le_of_lt k.isLt)).differentiable one_ne_zero z)
        (controlAtCLM N m k).differentiableAt
        ((contDiff_stageCostate hΦ hF x₀ k.succ).differentiable one_ne_zero z) δz
  have hsucc_val : k.succ.val = k.val + 1 := rfl
  have hcast_val : k.castSucc.val = k.val := Fin.val_castSucc k
  rw [hsucc_val, hcast_val, hα_inner, hβ_inner, hgu_inner,
    stageTrajectory_hasFDerivAt_succ hF1 x₀ z δz k, stageCostate_fderiv_castSucc hΦ hF x₀ z δz k]
  simp only [inner_add_right]
  split_ifs with hkp
  · rw [hL_comp]; ring
  · ring

/-- **Stage-Indexed FBDE Hessian Theorem**: for $C^2$ stage costs and transitions, the Hessian
matrix of `stageReducedCost Φ F x₀` at $z$ equals `stageFBDEHessianMatrix Φ F x₀ z`. -/
theorem hessianMatrix_stageReducedCost_eq {N n m : ℕ}
    {Φ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)}
    (hΦ : ∀ k : Fin (N + 1), ContDiff ℝ 2 (Function.uncurry (Φ k)))
    (hF : ∀ k : Fin (N + 1), ContDiff ℝ 2 (Function.uncurry (F k)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    Optimization.hessianMatrix (stageReducedCost Φ F x₀) z = stageFBDEHessianMatrix Φ F x₀ z := by
  have hΦ1 : ∀ k, ContDiff ℝ 1 (Function.uncurry (Φ k)) := fun k ↦ (hΦ k).of_le (by norm_num)
  have hF1 : ∀ k, ContDiff ℝ 1 (Function.uncurry (F k)) := fun k ↦ (hF k).of_le (by norm_num)
  have hJ2 : ContDiff ℝ 2 (stageReducedCost Φ F x₀) := contDiff_stageReducedCost hΦ hF x₀
  have hdiff_fderiv : DifferentiableAt ℝ (fderiv ℝ (stageReducedCost Φ F x₀)) z :=
    (hJ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  ext p q
  rw [(Optimization.hessianMatrix_isSymm (x := z) hJ2.contDiffAt).apply q p,
    Optimization.hessianMatrix_eq_fderiv_gradient hdiff_fderiv q p]
  let δz : EuclideanSpace ℝ (Fin (N + 1) × Fin m) := EuclideanSpace.single q 1
  let projp : EuclideanSpace ℝ (Fin (N + 1) × Fin m) →L[ℝ] ℝ := EuclideanSpace.proj p
  let dualInv :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1) × Fin m))).symm.toContinuousLinearMap
  have hgrad_diff : DifferentiableAt ℝ (∇ (stageReducedCost Φ F x₀)) z := by
    have hgrad_eq : ∇ (stageReducedCost Φ F x₀) = dualInv ∘ fderiv ℝ (stageReducedCost Φ F x₀) :=
      rfl
    rw [hgrad_eq]; exact dualInv.differentiableAt.comp z hdiff_fderiv
  have hJp_fderiv : (fderiv ℝ (∇ (stageReducedCost Φ F x₀)) z δz).ofLp p =
      fderiv ℝ (fun w ↦ stageL Φ F p.1 p.2 (stageTrajectory F x₀ w p.1.val)
        (controlAtCLM N m p.1 w) (stageCostate Φ F x₀ w p.1.succ)) z δz := by
    have hfun : (fun w ↦ stageL Φ F p.1 p.2 (stageTrajectory F x₀ w p.1.val)
        (controlAtCLM N m p.1 w) (stageCostate Φ F x₀ w p.1.succ)) =
        projp ∘ ∇ (stageReducedCost Φ F x₀) := by
      funext w
      change stageL Φ F p.1 p.2 (stageTrajectory F x₀ w p.1.val) (controlAt w p.1)
        (stageCostate Φ F x₀ w p.1.succ) = (∇ (stageReducedCost Φ F x₀) w).ofLp p
      rw [gradient_stageReducedCost hΦ1 hF1 x₀ w, stageFBDEGradient_ofLp, stageL_def]
    rw [hfun, (projp.hasFDerivAt.comp z hgrad_diff.hasFDerivAt).fderiv]; rfl
  let δx : ℕ → EuclideanSpace ℝ (Fin n) := fun t ↦ fderiv ℝ (fun w ↦ stageTrajectory F x₀ w t) z δz
  let δlam : Fin (N + 2) → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ fderiv ℝ (fun w ↦ stageCostate Φ F x₀ w j) z δz
  have hδx0 : δx 0 = 0 := by change fderiv ℝ (fun w ↦ stageTrajectory F x₀ w 0) z δz = 0; simp
  have hδlam_last : δlam (Fin.last (N + 1)) = 0 := by
    change fderiv ℝ (fun w ↦ stageCostate Φ F x₀ w (Fin.last (N + 1))) z δz = 0; simp
  let gu : Fin (N + 1) → EuclideanSpace ℝ (Fin m) := fun k ↦
    ∇ (fun u ↦ stageSecondHamiltonian Φ F p k (stageTrajectory F x₀ z k.val) u
      (stageCostate Φ F x₀ z k.succ) (stageAlphaSeq Φ F x₀ z p k.succ)
      (stageBetaSeq Φ F x₀ z p k.castSucc)) (controlAt z k)
  have hsum_gu : ∑ k : Fin (N + 1), ⟪gu k, controlAt δz k⟫_ℝ =
      stageFBDEHessianMatrix Φ F x₀ z p q := by
    have hstack := inner_eq_sum_inner_controlAt (stackControls gu) δz
    simp only [controlAt_stackControls] at hstack
    rw [← hstack, stageFBDEHessianMatrix_apply]
    simp only [δz, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]; rfl
  rw [hJp_fderiv, ← hsum_gu]
  calc fderiv ℝ (fun w ↦ stageL Φ F p.1 p.2 (stageTrajectory F x₀ w p.1.val)
          (controlAtCLM N m p.1 w) (stageCostate Φ F x₀ w p.1.succ)) z δz
      = ∑ k : Fin (N + 1),
          if k = p.1 then fderiv ℝ (fun w ↦ stageL Φ F k p.2 (stageTrajectory F x₀ w k.val)
            (controlAtCLM N m k w) (stageCostate Φ F x₀ w k.succ)) z δz else 0 := by simp
    _ = (∑ k : Fin (N + 1),
          if k = p.1 then fderiv ℝ (fun w ↦ stageL Φ F k p.2 (stageTrajectory F x₀ w k.val)
            (controlAtCLM N m k w) (stageCostate Φ F x₀ w k.succ)) z δz else 0) +
        (∑ k : Fin (N + 1), (⟪stageAlphaSeq Φ F x₀ z p k.succ, δx k.succ.val⟫_ℝ -
          ⟪stageAlphaSeq Φ F x₀ z p k.castSucc, δx k.castSucc.val⟫_ℝ)) -
        (∑ k : Fin (N + 1), (⟪stageBetaSeq Φ F x₀ z p k.succ, δlam k.succ⟫_ℝ -
          ⟪stageBetaSeq Φ F x₀ z p k.castSucc, δlam k.castSucc⟫_ℝ)) := by
        rw [sum_fin_succ_sub_castSucc
            (fun j : Fin (N + 2) ↦ ⟪stageAlphaSeq Φ F x₀ z p j, δx j.val⟫_ℝ),
          sum_fin_succ_sub_castSucc
            (fun j : Fin (N + 2) ↦ ⟪stageBetaSeq Φ F x₀ z p j, δlam j⟫_ℝ)]
        simp [hδx0, hδlam_last]
    _ = ∑ k : Fin (N + 1), ⟪gu k, controlAt δz k⟫_ℝ := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦
          (stageSecondHamiltonian_stage_inner hΦ hF x₀ z δz p k).symm

end StageHessian

section TimeInvariantAndScalarHessian

section TimeInvariantHessianDefs
variable {n m : ℕ}
  (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
  (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))

/-- Time-invariant second-order Hamiltonian $H_{p, k}$. -/
noncomputable def secondHamiltonian {N : ℕ} (p : Fin (N + 1) × Fin m) (k : Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (lamNext alphaNext betaCur : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (if k = p.1 then (∇ (fun u' ↦ hamiltonian Φ F x u' lamNext) u).ofLp p.2 else 0) +
    ⟪alphaNext, F x u⟫_ℝ + ⟪betaCur, ∇ (fun x' ↦ hamiltonian Φ F x' u lamNext) x⟫_ℝ
/-- Definitional unfolding of `secondHamiltonian`. -/
theorem secondHamiltonian_def {N : ℕ} (p : Fin (N + 1) × Fin m) (k : Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (lamNext alphaNext betaCur : EuclideanSpace ℝ (Fin n)) :
    secondHamiltonian Φ F p k x u lamNext alphaNext betaCur =
      (if k = p.1 then (∇ (fun u' ↦ hamiltonian Φ F x u' lamNext) u).ofLp p.2 else 0) +
        ⟪alphaNext, F x u⟫_ℝ + ⟪betaCur, ∇ (fun x' ↦ hamiltonian Φ F x' u lamNext) x⟫_ℝ := rfl
@[simp, grind =] lemma secondHamiltonian_of_eq {N : ℕ} {p : Fin (N + 1) × Fin m} {k : Fin (N + 1)}
    (h : k = p.1) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (lamNext alphaNext betaCur : EuclideanSpace ℝ (Fin n)) :
    secondHamiltonian Φ F p k x u lamNext alphaNext betaCur =
      (∇ (fun u' ↦ hamiltonian Φ F x u' lamNext) u).ofLp p.2 +
        ⟪alphaNext, F x u⟫_ℝ + ⟪betaCur, ∇ (fun x' ↦ hamiltonian Φ F x' u lamNext) x⟫_ℝ := by
  simp [secondHamiltonian, h]
@[simp, grind =] lemma secondHamiltonian_of_ne {N : ℕ} {p : Fin (N + 1) × Fin m} {k : Fin (N + 1)}
    (h : k ≠ p.1) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (lamNext alphaNext betaCur : EuclideanSpace ℝ (Fin n)) :
    secondHamiltonian Φ F p k x u lamNext alphaNext betaCur =
      ⟪alphaNext, F x u⟫_ℝ + ⟪betaCur, ∇ (fun x' ↦ hamiltonian Φ F x' u lamNext) x⟫_ℝ := by
  simp [secondHamiltonian, h]

section TimeInvariantHessianHorizon
variable (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m))

/-- Time-invariant forward multiplier $\beta_0 = 0$, $\beta_{k+1} = \nabla_\lambda H_{p,k}$. -/
noncomputable def betaSeq (p : Fin (N + 1) × Fin m) : Fin (N + 2) → EuclideanSpace ℝ (Fin n) :=
  Fin.induction 0 fun k betaCur ↦
    ∇ (fun lam ↦ secondHamiltonian Φ F p k (stateTrajectory F N x₀ z k.val) (controlAt z k)
      lam 0 betaCur) (costate Φ F N x₀ z k.succ)
/-- Definitional unfolding of `betaSeq`. -/
theorem betaSeq_def (p : Fin (N + 1) × Fin m) :
    betaSeq Φ F N x₀ z p = Fin.induction 0 fun k betaCur ↦
      ∇ (fun lam ↦ secondHamiltonian Φ F p k (stateTrajectory F N x₀ z k.val) (controlAt z k)
        lam 0 betaCur) (costate Φ F N x₀ z k.succ) := rfl
@[simp, grind =] lemma betaSeq_zero (p : Fin (N + 1) × Fin m) :
    betaSeq Φ F N x₀ z p 0 = 0 := Fin.induction_zero _ _

/-- Agreement of `betaSeq` with constant-stage `stageBetaSeq`. -/
theorem betaSeq_eq_stageBetaSeq (p : Fin (N + 1) × Fin m) :
    betaSeq Φ F N x₀ z p = stageBetaSeq (fun _ ↦ Φ) (fun _ ↦ F) x₀ z p := by
  refine funext fun j ↦ Fin.induction (by simp) (fun k ih ↦ ?_) j
  have hl : betaSeq Φ F N x₀ z p k.succ =
      ∇ (fun lam ↦ secondHamiltonian Φ F p k (stateTrajectory F N x₀ z k.val) (controlAt z k)
        lam 0 (betaSeq Φ F N x₀ z p k.castSucc)) (costate Φ F N x₀ z k.succ) :=
    Fin.induction_succ (motive := fun _ ↦ EuclideanSpace ℝ (Fin n)) _ _ k
  have hr : stageBetaSeq (fun _ ↦ Φ) (fun _ ↦ F) x₀ z p k.succ =
      ∇ (fun lam ↦ stageSecondHamiltonian (fun _ ↦ Φ) (fun _ ↦ F) p k
        (stageTrajectory (fun _ ↦ F) x₀ z k.val) (controlAt z k) lam 0
        (stageBetaSeq (fun _ ↦ Φ) (fun _ ↦ F) x₀ z p k.castSucc))
        (stageCostate (fun _ ↦ Φ) (fun _ ↦ F) x₀ z k.succ) :=
    Fin.induction_succ (motive := fun _ ↦ EuclideanSpace ℝ (Fin n)) _ _ k
  rw [hl, hr, ih, costate_eq_stageCostate,
    stateTrajectory_eq_stageTrajectory F N x₀ z (Nat.le_of_lt k.isLt)]; rfl

/-- Time-invariant backward multiplier $\alpha_{N+1} = 0$, $\alpha_k = \nabla_x H_{p,k}$. -/
noncomputable def alphaSeq (p : Fin (N + 1) × Fin m) : Fin (N + 2) → EuclideanSpace ℝ (Fin n) :=
  Fin.reverseInduction 0 fun k alphaNext ↦
    ∇ (fun x ↦ secondHamiltonian Φ F p k x (controlAt z k)
      (costate Φ F N x₀ z k.succ) alphaNext (betaSeq Φ F N x₀ z p k.castSucc))
      (stateTrajectory F N x₀ z k.val)
/-- Definitional unfolding of `alphaSeq`. -/
theorem alphaSeq_def (p : Fin (N + 1) × Fin m) :
    alphaSeq Φ F N x₀ z p = Fin.reverseInduction 0 fun k alphaNext ↦
      ∇ (fun x ↦ secondHamiltonian Φ F p k x (controlAt z k)
        (costate Φ F N x₀ z k.succ) alphaNext (betaSeq Φ F N x₀ z p k.castSucc))
        (stateTrajectory F N x₀ z k.val) := rfl
@[simp, grind =] lemma alphaSeq_last (p : Fin (N + 1) × Fin m) :
    alphaSeq Φ F N x₀ z p (Fin.last (N + 1)) = 0 := Fin.reverseInduction_last
@[simp, grind =] lemma alphaSeq_castSucc (p : Fin (N + 1) × Fin m) (k : Fin (N + 1)) :
    alphaSeq Φ F N x₀ z p k.castSucc =
      ∇ (fun x ↦ secondHamiltonian Φ F p k x (controlAt z k)
        (costate Φ F N x₀ z k.succ) (alphaSeq Φ F N x₀ z p k.succ)
        (betaSeq Φ F N x₀ z p k.castSucc)) (stateTrajectory F N x₀ z k.val) :=
  Fin.reverseInduction_castSucc k

/-- Agreement of `alphaSeq` with constant-stage `stageAlphaSeq`. -/
theorem alphaSeq_eq_stageAlphaSeq (p : Fin (N + 1) × Fin m) :
    alphaSeq Φ F N x₀ z p = stageAlphaSeq (fun _ ↦ Φ) (fun _ ↦ F) x₀ z p := by
  refine funext fun j ↦ Fin.reverseInduction (by simp) (fun k ih ↦ ?_) j
  rw [alphaSeq_castSucc, stageAlphaSeq_castSucc, ih, betaSeq_eq_stageBetaSeq,
    costate_eq_stageCostate, stateTrajectory_eq_stageTrajectory F N x₀ z (Nat.le_of_lt k.isLt)]; rfl

@[simp, grind =] lemma betaSeq_succ (p : Fin (N + 1) × Fin m) (k : Fin (N + 1)) :
    betaSeq Φ F N x₀ z p k.succ =
      ∇ (fun lam ↦ secondHamiltonian Φ F p k (stateTrajectory F N x₀ z k.val) (controlAt z k)
        lam (alphaSeq Φ F N x₀ z p k.succ) (betaSeq Φ F N x₀ z p k.castSucc))
        (costate Φ F N x₀ z k.succ) := by
  rw [betaSeq_eq_stageBetaSeq, alphaSeq_eq_stageAlphaSeq, stageBetaSeq_succ,
    costate_eq_stageCostate, stateTrajectory_eq_stageTrajectory F N x₀ z (Nat.le_of_lt k.isLt)]; rfl

/-- Time-invariant FBDE Hessian matrix of `reducedCost Φ F N x₀` at `z`. -/
noncomputable def fbdeHessianMatrix : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin m) ℝ :=
  Matrix.of fun p q ↦
    (∇ (fun u ↦ secondHamiltonian Φ F p q.1 (stateTrajectory F N x₀ z q.1.val) u
      (costate Φ F N x₀ z q.1.succ) (alphaSeq Φ F N x₀ z p q.1.succ)
      (betaSeq Φ F N x₀ z p q.1.castSucc)) (controlAt z q.1)).ofLp q.2
/-- Definitional unfolding of `fbdeHessianMatrix`. -/
theorem fbdeHessianMatrix_def :
    fbdeHessianMatrix Φ F N x₀ z = Matrix.of fun p q ↦
      (∇ (fun u ↦ secondHamiltonian Φ F p q.1 (stateTrajectory F N x₀ z q.1.val) u
        (costate Φ F N x₀ z q.1.succ) (alphaSeq Φ F N x₀ z p q.1.succ)
        (betaSeq Φ F N x₀ z p q.1.castSucc)) (controlAt z q.1)).ofLp q.2 := rfl
@[simp, grind =] lemma fbdeHessianMatrix_apply (p q : Fin (N + 1) × Fin m) :
    fbdeHessianMatrix Φ F N x₀ z p q =
      (∇ (fun u ↦ secondHamiltonian Φ F p q.1 (stateTrajectory F N x₀ z q.1.val) u
        (costate Φ F N x₀ z q.1.succ) (alphaSeq Φ F N x₀ z p q.1.succ)
        (betaSeq Φ F N x₀ z p q.1.castSucc)) (controlAt z q.1)).ofLp q.2 := rfl

/-- Agreement of `fbdeHessianMatrix` with constant-stage `stageFBDEHessianMatrix`. -/
theorem fbdeHessianMatrix_eq_stageFBDEHessianMatrix :
    fbdeHessianMatrix Φ F N x₀ z = stageFBDEHessianMatrix (fun _ ↦ Φ) (fun _ ↦ F) x₀ z := by
  ext p q
  rw [fbdeHessianMatrix_apply, stageFBDEHessianMatrix_apply, alphaSeq_eq_stageAlphaSeq,
    betaSeq_eq_stageBetaSeq, costate_eq_stageCostate,
    stateTrajectory_eq_stageTrajectory F N x₀ z (Nat.le_of_lt q.1.isLt)]; rfl

end TimeInvariantHessianHorizon
end TimeInvariantHessianDefs

/-- **Multi-Input FBDE Hessian Formula**: for $C^2$ cost $\Phi$ and transition
$F$, `Optimization.hessianMatrix (reducedCost Φ F N x₀) z` equals `fbdeHessianMatrix Φ F N x₀ z`. -/
theorem hessianMatrix_reducedCost_eq {n m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (hF : ContDiff ℝ 2 (Function.uncurry F))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    Optimization.hessianMatrix (reducedCost Φ F N x₀) z = fbdeHessianMatrix Φ F N x₀ z := by
  have heq : reducedCost Φ F N x₀ = stageReducedCost (fun _ ↦ Φ) (fun _ ↦ F) x₀ :=
    funext fun w ↦ reducedCost_eq_stageReducedCost Φ F N x₀ w
  rw [heq, hessianMatrix_stageReducedCost_eq (fun _ ↦ hΦ) (fun _ ↦ hF) x₀ z,
    fbdeHessianMatrix_eq_stageFBDEHessianMatrix]

section ScalarHessianDefs
variable {n : ℕ}
  (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
  (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))

/-- Scalar-control state partial gradient $G = \nabla_x H$ (`T-arXiv.tex`, line 256). -/
noncomputable def scalarG (x : EuclideanSpace ℝ (Fin n)) (u : ℝ)
    (lamNext : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∇ (fun x' ↦ scalarHamiltonian Φ F x' u lamNext) x
/-- Definitional unfolding of `scalarG`. -/
theorem scalarG_def (x : EuclideanSpace ℝ (Fin n)) (u : ℝ)
    (lamNext : EuclideanSpace ℝ (Fin n)) :
    scalarG Φ F x u lamNext = ∇ (fun x' ↦ scalarHamiltonian Φ F x' u lamNext) x := rfl

/-- Scalar-control partial derivative $L = \partial_u H$ (`T-arXiv.tex`, line 257). -/
noncomputable def scalarL (x : EuclideanSpace ℝ (Fin n)) (u : ℝ)
    (lamNext : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (fun u' ↦ scalarHamiltonian Φ F x u' lamNext) u
/-- Definitional unfolding of `scalarL`. -/
theorem scalarL_def (x : EuclideanSpace ℝ (Fin n)) (u : ℝ)
    (lamNext : EuclideanSpace ℝ (Fin n)) :
    scalarL Φ F x u lamNext = deriv (fun u' ↦ scalarHamiltonian Φ F x u' lamNext) u := rfl

/-- Scalar-control second-order Hamiltonian $H_i$. -/
noncomputable def scalarSecondHamiltonian {N : ℕ} (i k : Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin n)) (u : ℝ) (lamNext alphaNext betaCur : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  (if k = i then scalarL Φ F x u lamNext else 0) +
    ⟪alphaNext, F x u⟫_ℝ + ⟪betaCur, scalarG Φ F x u lamNext⟫_ℝ
/-- Definitional unfolding of `scalarSecondHamiltonian`. -/
theorem scalarSecondHamiltonian_def {N : ℕ} (i k : Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin n)) (u : ℝ) (lamNext alphaNext betaCur : EuclideanSpace ℝ (Fin n)) :
    scalarSecondHamiltonian Φ F i k x u lamNext alphaNext betaCur =
      (if k = i then scalarL Φ F x u lamNext else 0) +
        ⟪alphaNext, F x u⟫_ℝ + ⟪betaCur, scalarG Φ F x u lamNext⟫_ℝ := rfl
@[simp, grind =] lemma scalarSecondHamiltonian_of_eq {N : ℕ} {i k : Fin (N + 1)} (h : k = i)
    (x : EuclideanSpace ℝ (Fin n)) (u : ℝ) (lamNext alphaNext betaCur : EuclideanSpace ℝ (Fin n)) :
    scalarSecondHamiltonian Φ F i k x u lamNext alphaNext betaCur =
      scalarL Φ F x u lamNext + ⟪alphaNext, F x u⟫_ℝ + ⟪betaCur, scalarG Φ F x u lamNext⟫_ℝ := by
  simp [scalarSecondHamiltonian, h]
@[simp, grind =] lemma scalarSecondHamiltonian_of_ne {N : ℕ} {i k : Fin (N + 1)} (h : k ≠ i)
    (x : EuclideanSpace ℝ (Fin n)) (u : ℝ) (lamNext alphaNext betaCur : EuclideanSpace ℝ (Fin n)) :
    scalarSecondHamiltonian Φ F i k x u lamNext alphaNext betaCur =
      ⟪alphaNext, F x u⟫_ℝ + ⟪betaCur, scalarG Φ F x u lamNext⟫_ℝ := by
  simp [scalarSecondHamiltonian, h]

private lemma scalarSecondHamiltonian_eq_secondHamiltonian {N : ℕ} (i k : Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin 1))
    (lamNext alphaNext betaCur : EuclideanSpace ℝ (Fin n)) :
    scalarSecondHamiltonian Φ F i k x (u.ofLp 0) lamNext alphaNext betaCur =
      secondHamiltonian (fun x' (u' : EuclideanSpace ℝ (Fin 1)) ↦ Φ x' (u'.ofLp 0))
        (fun x' (u' : EuclideanSpace ℝ (Fin 1)) ↦ F x' (u'.ofLp 0))
        (i, 0) k x u lamNext alphaNext betaCur := by
  rw [scalarSecondHamiltonian_def, secondHamiltonian_def, scalarL_def, scalarG_def]
  have hL := gradient_fin1_ofLp_zero (fun t ↦ scalarHamiltonian Φ F x t lamNext) u
  change (if k = i then deriv (fun u' ↦ scalarHamiltonian Φ F x u' lamNext) (u.ofLp 0) else 0) +
      ⟪alphaNext, F x (u.ofLp 0)⟫_ℝ +
      ⟪betaCur, ∇ (fun x' ↦ scalarHamiltonian Φ F x' (u.ofLp 0) lamNext) x⟫_ℝ = _
  rw [← hL]; rfl

section ScalarHessianHorizon
variable (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1)))

/-- Scalar-control forward multiplier $\beta_0 = 0$, $\beta_{k+1} = \nabla_\lambda H_i$. -/
noncomputable def scalarBetaSeq (i : Fin (N + 1)) : Fin (N + 2) → EuclideanSpace ℝ (Fin n) :=
  Fin.induction 0 fun k betaCur ↦
    ∇ (fun lam ↦ scalarSecondHamiltonian Φ F i k (scalarTrajectory F N x₀ z k.val) (z.ofLp k)
      lam 0 betaCur) (scalarCostate Φ F N x₀ z k.succ)
/-- Definitional unfolding of `scalarBetaSeq`. -/
theorem scalarBetaSeq_def (i : Fin (N + 1)) :
    scalarBetaSeq Φ F N x₀ z i = Fin.induction 0 fun k betaCur ↦
      ∇ (fun lam ↦ scalarSecondHamiltonian Φ F i k (scalarTrajectory F N x₀ z k.val) (z.ofLp k)
        lam 0 betaCur) (scalarCostate Φ F N x₀ z k.succ) := rfl
@[simp, grind =] lemma scalarBetaSeq_zero (i : Fin (N + 1)) :
    scalarBetaSeq Φ F N x₀ z i 0 = 0 := Fin.induction_zero _ _

/-- Bridge identifying `scalarBetaSeq` with `betaSeq` along `scalarToMultiControl`. -/
theorem scalarBetaSeq_eq_betaSeq (i : Fin (N + 1)) :
    scalarBetaSeq Φ F N x₀ z i =
      betaSeq (fun x (u : EuclideanSpace ℝ (Fin 1)) ↦ Φ x (u.ofLp 0))
        (fun x (u : EuclideanSpace ℝ (Fin 1)) ↦ F x (u.ofLp 0)) N x₀
        (scalarToMultiControl N z) (i, 0) := by
  let Φ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x u ↦ Φ x (u.ofLp 0)
  let F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n) :=
    fun x u ↦ F x (u.ofLp 0)
  refine funext fun j ↦ Fin.induction (by simp) (fun k ih ↦ ?_) j
  have hl : scalarBetaSeq Φ F N x₀ z i k.succ =
      ∇ (fun lam ↦ scalarSecondHamiltonian Φ F i k (scalarTrajectory F N x₀ z k.val) (z.ofLp k)
        lam 0 (scalarBetaSeq Φ F N x₀ z i k.castSucc)) (scalarCostate Φ F N x₀ z k.succ) :=
    Fin.induction_succ (motive := fun _ ↦ EuclideanSpace ℝ (Fin n)) _ _ k
  have hr : betaSeq Φ' F' N x₀ (scalarToMultiControl N z) (i, 0) k.succ =
      ∇ (fun lam ↦ secondHamiltonian Φ' F' (i, 0) k
        (stateTrajectory F' N x₀ (scalarToMultiControl N z) k.val)
        (controlAt (scalarToMultiControl N z) k) lam 0
        (betaSeq Φ' F' N x₀ (scalarToMultiControl N z) (i, 0) k.castSucc))
        (costate Φ' F' N x₀ (scalarToMultiControl N z) k.succ) :=
    Fin.induction_succ (motive := fun _ ↦ EuclideanSpace ℝ (Fin n)) _ _ k
  have hfun :
      (fun lam ↦ scalarSecondHamiltonian Φ F i k (scalarTrajectory F N x₀ z k.val) (z.ofLp k)
        lam 0 (scalarBetaSeq Φ F N x₀ z i k.castSucc)) =
      fun lam ↦ secondHamiltonian Φ' F' (i, 0) k
        (stateTrajectory F' N x₀ (scalarToMultiControl N z) k.val)
        (controlAt (scalarToMultiControl N z) k) lam 0
        (betaSeq Φ' F' N x₀ (scalarToMultiControl N z) (i, 0) k.castSucc) := by
    funext lam
    have hu : z.ofLp k = (controlAt (scalarToMultiControl N z) k).ofLp 0 := rfl
    rw [hu, scalarTrajectory_eq_stateTrajectory F N x₀ z (Nat.le_of_lt k.isLt), ih]
    exact scalarSecondHamiltonian_eq_secondHamiltonian Φ F i k _ _ lam 0 _
  rw [hl, hr, hfun, scalarCostate_eq_costate]

/-- Scalar-control backward multiplier $\alpha_{N+1} = 0$, $\alpha_k = \nabla_x H_i$. -/
noncomputable def scalarAlphaSeq (i : Fin (N + 1)) : Fin (N + 2) → EuclideanSpace ℝ (Fin n) :=
  Fin.reverseInduction 0 fun k alphaNext ↦
    ∇ (fun x ↦ scalarSecondHamiltonian Φ F i k x (z.ofLp k)
      (scalarCostate Φ F N x₀ z k.succ) alphaNext (scalarBetaSeq Φ F N x₀ z i k.castSucc))
      (scalarTrajectory F N x₀ z k.val)
/-- Definitional unfolding of `scalarAlphaSeq`. -/
theorem scalarAlphaSeq_def (i : Fin (N + 1)) :
    scalarAlphaSeq Φ F N x₀ z i = Fin.reverseInduction 0 fun k alphaNext ↦
      ∇ (fun x ↦ scalarSecondHamiltonian Φ F i k x (z.ofLp k)
        (scalarCostate Φ F N x₀ z k.succ) alphaNext (scalarBetaSeq Φ F N x₀ z i k.castSucc))
        (scalarTrajectory F N x₀ z k.val) := rfl
@[simp, grind =] lemma scalarAlphaSeq_last (i : Fin (N + 1)) :
    scalarAlphaSeq Φ F N x₀ z i (Fin.last (N + 1)) = 0 := Fin.reverseInduction_last
@[simp, grind =] lemma scalarAlphaSeq_castSucc (i k : Fin (N + 1)) :
    scalarAlphaSeq Φ F N x₀ z i k.castSucc =
      ∇ (fun x ↦ scalarSecondHamiltonian Φ F i k x (z.ofLp k)
        (scalarCostate Φ F N x₀ z k.succ) (scalarAlphaSeq Φ F N x₀ z i k.succ)
        (scalarBetaSeq Φ F N x₀ z i k.castSucc)) (scalarTrajectory F N x₀ z k.val) :=
  Fin.reverseInduction_castSucc k

/-- Bridge identifying `scalarAlphaSeq` with `alphaSeq` along `scalarToMultiControl`. -/
theorem scalarAlphaSeq_eq_alphaSeq (i : Fin (N + 1)) :
    scalarAlphaSeq Φ F N x₀ z i =
      alphaSeq (fun x (u : EuclideanSpace ℝ (Fin 1)) ↦ Φ x (u.ofLp 0))
        (fun x (u : EuclideanSpace ℝ (Fin 1)) ↦ F x (u.ofLp 0)) N x₀
        (scalarToMultiControl N z) (i, 0) := by
  let Φ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x u ↦ Φ x (u.ofLp 0)
  let F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n) :=
    fun x u ↦ F x (u.ofLp 0)
  refine funext fun j ↦ Fin.reverseInduction (by simp) (fun k ih ↦ ?_) j
  rw [scalarAlphaSeq_castSucc, alphaSeq_castSucc]
  have hfun :
      (fun x ↦ scalarSecondHamiltonian Φ F i k x (z.ofLp k)
        (scalarCostate Φ F N x₀ z k.succ) (scalarAlphaSeq Φ F N x₀ z i k.succ)
        (scalarBetaSeq Φ F N x₀ z i k.castSucc)) =
      fun x ↦ secondHamiltonian Φ' F' (i, 0) k x (controlAt (scalarToMultiControl N z) k)
        (costate Φ' F' N x₀ (scalarToMultiControl N z) k.succ)
        (alphaSeq Φ' F' N x₀ (scalarToMultiControl N z) (i, 0) k.succ)
        (betaSeq Φ' F' N x₀ (scalarToMultiControl N z) (i, 0) k.castSucc) := by
    funext x
    have hu : z.ofLp k = (controlAt (scalarToMultiControl N z) k).ofLp 0 := rfl
    rw [hu, scalarCostate_eq_costate, ih, scalarBetaSeq_eq_betaSeq]
    exact scalarSecondHamiltonian_eq_secondHamiltonian Φ F i k x _ _ _ _
  rw [hfun, scalarTrajectory_eq_stateTrajectory F N x₀ z (Nat.le_of_lt k.isLt)]

@[simp, grind =] lemma scalarBetaSeq_succ (i k : Fin (N + 1)) :
    scalarBetaSeq Φ F N x₀ z i k.succ =
      ∇ (fun lam ↦ scalarSecondHamiltonian Φ F i k (scalarTrajectory F N x₀ z k.val) (z.ofLp k)
        lam (scalarAlphaSeq Φ F N x₀ z i k.succ) (scalarBetaSeq Φ F N x₀ z i k.castSucc))
        (scalarCostate Φ F N x₀ z k.succ) := by
  let Φ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x u ↦ Φ x (u.ofLp 0)
  let F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n) :=
    fun x u ↦ F x (u.ofLp 0)
  rw [scalarBetaSeq_eq_betaSeq, betaSeq_succ]
  congr 1
  · funext lam
    have hlam : costate Φ' F' N x₀ (scalarToMultiControl N z) k.succ =
        scalarCostate Φ F N x₀ z k.succ :=
      (congr_fun (scalarCostate_eq_costate Φ F N x₀ z) k.succ).symm
    have hα : alphaSeq Φ' F' N x₀ (scalarToMultiControl N z) (i, 0) k.succ =
        scalarAlphaSeq Φ F N x₀ z i k.succ :=
      (congr_fun (scalarAlphaSeq_eq_alphaSeq Φ F N x₀ z i) k.succ).symm
    have hβ : betaSeq Φ' F' N x₀ (scalarToMultiControl N z) (i, 0) k.castSucc =
        scalarBetaSeq Φ F N x₀ z i k.castSucc :=
      (congr_fun (scalarBetaSeq_eq_betaSeq Φ F N x₀ z i) k.castSucc).symm
    have htraj : stateTrajectory F' N x₀ (scalarToMultiControl N z) k.val =
        scalarTrajectory F N x₀ z k.val :=
      (scalarTrajectory_eq_stateTrajectory F N x₀ z (Nat.le_of_lt k.isLt)).symm
    change secondHamiltonian Φ' F' (i, 0) k
        (stateTrajectory F' N x₀ (scalarToMultiControl N z) k.val)
        (controlAt (scalarToMultiControl N z) k) lam
        (alphaSeq Φ' F' N x₀ (scalarToMultiControl N z) (i, 0) k.succ)
        (betaSeq Φ' F' N x₀ (scalarToMultiControl N z) (i, 0) k.castSucc) = _
    rw [htraj, hα, hβ]
    exact (scalarSecondHamiltonian_eq_secondHamiltonian Φ F i k _ _ lam _ _).symm
  · exact (congr_fun (scalarCostate_eq_costate Φ F N x₀ z) k.succ).symm

/-- Scalar-control FBDE Hessian matrix of `scalarReducedCost Φ F N x₀` at `z`. -/
noncomputable def scalarFBDEHessianMatrix : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i k ↦
    deriv (fun u ↦ scalarSecondHamiltonian Φ F i k (scalarTrajectory F N x₀ z k.val) u
      (scalarCostate Φ F N x₀ z k.succ) (scalarAlphaSeq Φ F N x₀ z i k.succ)
      (scalarBetaSeq Φ F N x₀ z i k.castSucc)) (z.ofLp k)
/-- Definitional unfolding of `scalarFBDEHessianMatrix`. -/
theorem scalarFBDEHessianMatrix_def :
    scalarFBDEHessianMatrix Φ F N x₀ z = Matrix.of fun i k ↦
      deriv (fun u ↦ scalarSecondHamiltonian Φ F i k (scalarTrajectory F N x₀ z k.val) u
        (scalarCostate Φ F N x₀ z k.succ) (scalarAlphaSeq Φ F N x₀ z i k.succ)
        (scalarBetaSeq Φ F N x₀ z i k.castSucc)) (z.ofLp k) := rfl
@[simp, grind =] lemma scalarFBDEHessianMatrix_apply (i k : Fin (N + 1)) :
    scalarFBDEHessianMatrix Φ F N x₀ z i k =
      deriv (fun u ↦ scalarSecondHamiltonian Φ F i k (scalarTrajectory F N x₀ z k.val) u
        (scalarCostate Φ F N x₀ z k.succ) (scalarAlphaSeq Φ F N x₀ z i k.succ)
        (scalarBetaSeq Φ F N x₀ z i k.castSucc)) (z.ofLp k) := rfl

end ScalarHessianHorizon
end ScalarHessianDefs

/-- **FBDE Hessian Matrix Formula (`arXiv:2411.01484`, Section III-C)**: for
$C^2$ running cost $\Phi$ and transition map $F$, the Hessian matrix of
`scalarReducedCost Φ F N x₀` at $z$ equals `scalarFBDEHessianMatrix Φ F N x₀ z`. -/
theorem hessianMatrix_scalarReducedCost_eq {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (hF : ContDiff ℝ 2 (Function.uncurry F))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1))) :
    Optimization.hessianMatrix (scalarReducedCost Φ F N x₀) z =
      scalarFBDEHessianMatrix Φ F N x₀ z := by
  let Φ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x u ↦ Φ x (u.ofLp 0)
  let F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n) :=
    fun x u ↦ F x (u.ofLp 0)
  have hΦ' : ContDiff ℝ 2 (Function.uncurry Φ') := hΦ.comp contDiff_pair_fin1
  have hF' : ContDiff ℝ 2 (Function.uncurry F') := hF.comp contDiff_pair_fin1
  have hJ' : ContDiff ℝ 2 (reducedCost Φ' F' N x₀) := contDiff_reducedCost hΦ' hF' N x₀
  have hf : Differentiable ℝ (reducedCost Φ' F' N x₀) := hJ'.differentiable (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ (reducedCost Φ' F' N x₀)) (scalarToMultiControl N z) :=
    (hJ'.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _
  ext i k
  rw [scalarReducedCost_eq_reducedCost_comp, hessianMatrix_comp_scalarToMultiControl hf h2 i k,
    hessianMatrix_reducedCost_eq hΦ' hF' N x₀ (scalarToMultiControl N z), fbdeHessianMatrix_apply,
    scalarFBDEHessianMatrix_apply]
  dsimp only
  have hfun :
      (fun u : EuclideanSpace ℝ (Fin 1) ↦
        secondHamiltonian Φ' F' (i, 0) k
          (stateTrajectory F' N x₀ (scalarToMultiControl N z) k.val) u
          (costate Φ' F' N x₀ (scalarToMultiControl N z) k.succ)
          (alphaSeq Φ' F' N x₀ (scalarToMultiControl N z) (i, 0) k.succ)
          (betaSeq Φ' F' N x₀ (scalarToMultiControl N z) (i, 0) k.castSucc)) =
      fun u : EuclideanSpace ℝ (Fin 1) ↦
        scalarSecondHamiltonian Φ F i k (scalarTrajectory F N x₀ z k.val) (u.ofLp 0)
          (scalarCostate Φ F N x₀ z k.succ) (scalarAlphaSeq Φ F N x₀ z i k.succ)
          (scalarBetaSeq Φ F N x₀ z i k.castSucc) := by
    funext u
    rw [← scalarTrajectory_eq_stateTrajectory F N x₀ z (Nat.le_of_lt k.isLt),
      ← congr_fun (scalarCostate_eq_costate Φ F N x₀ z) k.succ,
      ← congr_fun (scalarAlphaSeq_eq_alphaSeq Φ F N x₀ z i) k.succ,
      ← congr_fun (scalarBetaSeq_eq_betaSeq Φ F N x₀ z i) k.castSucc]
    exact (scalarSecondHamiltonian_eq_secondHamiltonian Φ F i k _ u _ _ _).symm
  rw [hfun]
  exact gradient_fin1_ofLp_zero
    (fun u ↦ scalarSecondHamiltonian Φ F i k (scalarTrajectory F N x₀ z k.val) u
      (scalarCostate Φ F N x₀ z k.succ) (scalarAlphaSeq Φ F N x₀ z i k.succ)
      (scalarBetaSeq Φ F N x₀ z i k.castSucc))
    (controlAt (scalarToMultiControl N z) k)

/-- **FBDE Hessian Row Formula (`arXiv:2411.01484`, Section III-C)**: for $C^2$
running cost $\Phi$ and transition map $F$, the $i$-th row of the Hessian matrix of
`scalarReducedCost Φ F N x₀` at $z$ equals `fun k ↦ deriv_u H_i(...)`. -/
theorem hessianMatrix_scalarReducedCost_row {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (hF : ContDiff ℝ 2 (Function.uncurry F))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1)))
    (i : Fin (N + 1)) :
    Optimization.hessianMatrix (scalarReducedCost Φ F N x₀) z i =
      fun k : Fin (N + 1) ↦
        deriv (fun u ↦ scalarSecondHamiltonian Φ F i k (scalarTrajectory F N x₀ z k.val) u
          (scalarCostate Φ F N x₀ z k.succ) (scalarAlphaSeq Φ F N x₀ z i k.succ)
          (scalarBetaSeq Φ F N x₀ z i k.castSucc)) (z.ofLp k) := by
  rw [hessianMatrix_scalarReducedCost_eq hΦ hF N x₀ z]; rfl

end TimeInvariantAndScalarHessian

end Papers.arxiv_2411_01484

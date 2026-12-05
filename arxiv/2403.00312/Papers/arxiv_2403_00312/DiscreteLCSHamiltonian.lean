module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğul Esen, Ayten Gezici, Hasan Gümral,
   "Discrete Dynamics on Locally Conformal Framework", arXiv:2403.00312 (v1),
   https://arxiv.org/abs/2403.00312. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_00312/README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2403_00312.DiscreteClassical
public import Papers.arxiv_2403_00312.DiscreteLCEL

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Locally Conformally Discrete Hamiltonian Dynamics (Section 3.3)

Formalization of Section 3.3 of Oğul Esen, Ayten Gezici, and Hasan Gümral,
*Discrete Dynamics on Locally Conformal Framework* (`arXiv:2403.00312v1`, lines 773–866),
on real normed spaces under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Local discrete Hamiltonians ${H_\alpha^d}^\pm$ and
   local discrete Hamilton's equations.
2. Global discrete LCS Hamiltonians $H^{d\pm}$ (`\label{Fatih-discrete-r}`, line 845) and
   open-cover gluing (`\label{Fatih-d-local}`, `conformalDiscreteHamiltonian_overlap_eq`).
3. Repaired discrete LCS Hamilton's equations and reduction
   at constant $\sigma \equiv c$ (`Diagram \label{d-h}`).
4. Standard-Lean-axioms (`0 sorry`) refutation counterexamples (`counterexample_r_dLCH_literal`,
   `counterexample_l_dLCH_literal`) for literal printed `\label{r-dLCH}` and `\label{l-dLCH}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00312

open TopologicalSpace VariationalIntegrator
open scoped ContDiff

section Helpers

private lemma strongDual_real_apply (p : StrongDual ℝ ℝ) (v : ℝ) : p v = p 1 * v := by
  have h := p.map_smul v (1 : ℝ); simp only [smul_eq_mul, mul_one] at h; rw [h, mul_comm]

private lemma fderiv_real_apply_of_hasDerivAt {f : ℝ → ℝ} {x c : ℝ} (h : HasDerivAt f c x)
    (v : ℝ) : fderiv ℝ f x v = c * v := by
  rw [h.hasFDerivAt.fderiv]; simp [smul_eq_mul, mul_comm]

private lemma fderiv_comp_fst {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} {f' : E × F →L[ℝ] G} {a : E} {b : F} (hf : HasFDerivAt f f' (a, b)) :
    fderiv ℝ (fun x ↦ f (x, b)) a = f'.comp ((ContinuousLinearMap.id ℝ E).prod 0) :=
  (hf.comp a ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const b a))).fderiv

private lemma fderiv_comp_snd {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} {f' : E × F →L[ℝ] G} {a : E} {b : F} (hf : HasFDerivAt f f' (a, b)) :
    fderiv ℝ (fun y ↦ f (a, y)) b = f'.comp ((0 : F →L[ℝ] E).prod (ContinuousLinearMap.id ℝ F)) :=
  (hf.comp b ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id (𝕜 := ℝ) b))).fderiv

private lemma fderiv_uncurry_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E → ℝ} {x : E × E} (hf : DifferentiableAt ℝ (Function.uncurry f) x) (w : E × E) :
    fderiv ℝ (Function.uncurry f) x w =
      fderiv ℝ (fun q₀ ↦ f q₀ x.2) x.1 w.1 + fderiv ℝ (fun q₁ ↦ f x.1 q₁) x.2 w.2 := by
  have h1 := (by simpa using hf.hasFDerivAt : HasFDerivAt (Function.uncurry f) _ (x.1, x.2)).comp
    x.1 ((hasFDerivAt_id (𝕜 := ℝ) x.1).prodMk (hasFDerivAt_const x.2 x.1))
  have h2 := (by simpa using hf.hasFDerivAt : HasFDerivAt (Function.uncurry f) _ (x.1, x.2)).comp
    x.2 ((hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) x.2))
  rw [show fderiv ℝ (fun q₀ ↦ f q₀ x.2) x.1 = _ from h1.fderiv,
    show fderiv ℝ (fun q₁ ↦ f x.1 q₁) x.2 = _ from h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private lemma neg_exp_dual_isInvertible (c : ℝ) {T : ℝ →L[ℝ] StrongDual ℝ ℝ}
    (hT : ∀ u v : ℝ, (T u) v = -Real.exp c * u * v) : T.IsInvertible := by
  have hexp : Real.exp (-c) * Real.exp c = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine ⟨{
    toFun := T, invFun := fun φ ↦ -Real.exp (-c) * φ 1
    map_add' := T.map_add, map_smul' := T.map_smul
    left_inv := fun u ↦ by simp only [hT, mul_one]; linear_combination u * hexp
    right_inv := fun φ ↦ by
      apply ContinuousLinearMap.ext; intro w; rw [hT, strongDual_real_apply φ w]
      linear_combination φ 1 * w * hexp
    continuous_toFun := T.continuous, continuous_invFun :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.const_mul (-Real.exp (-c)) }, ?_⟩
  apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v; rfl

end Helpers

/-! ### 1. Local Discrete Hamiltonians and Equations in `r`-Momenta -/

section LocalDiscreteHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local right discrete Hamiltonian
${H_\alpha^d}^+(q_0, r_1) = r_1(q_1) - L^d_\alpha(q_0, q_1)$. -/
def discreteLCSLocalRightHamiltonian (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₁_loc : E × StrongDual ℝ E → E) (z : E × StrongDual ℝ E) : ℝ :=
  rightDiscreteHamiltonian (localConformalDiscreteLagrangian σ Ld) q₁_loc z

theorem discreteLCSLocalRightHamiltonian_def (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₁_loc : E × StrongDual ℝ E → E) : discreteLCSLocalRightHamiltonian σ Ld q₁_loc =
      rightDiscreteHamiltonian (localConformalDiscreteLagrangian σ Ld) q₁_loc := by rfl

@[simp, grind =] theorem discreteLCSLocalRightHamiltonian_apply (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₁_loc : E × StrongDual ℝ E → E) (z : E × StrongDual ℝ E) :
    discreteLCSLocalRightHamiltonian σ Ld q₁_loc z =
      z.2 (q₁_loc z) - Real.exp (-σ z.1) * Ld z.1 (q₁_loc z) := by
  rw [discreteLCSLocalRightHamiltonian_def, rightDiscreteHamiltonian_apply,
    localConformalDiscreteLagrangian_apply]

/-- Local left discrete Hamiltonian
${H_\alpha^d}^-(q_1, r_0) = -r_0(q_0) - L^d_\alpha(q_0, q_1)$. -/
def discreteLCSLocalLeftHamiltonian (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₀_loc : E × StrongDual ℝ E → E) (z : E × StrongDual ℝ E) : ℝ :=
  leftDiscreteHamiltonian (localConformalDiscreteLagrangian σ Ld) q₀_loc z

theorem discreteLCSLocalLeftHamiltonian_def (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₀_loc : E × StrongDual ℝ E → E) : discreteLCSLocalLeftHamiltonian σ Ld q₀_loc =
      leftDiscreteHamiltonian (localConformalDiscreteLagrangian σ Ld) q₀_loc := by rfl

@[simp, grind =] theorem discreteLCSLocalLeftHamiltonian_apply (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₀_loc : E × StrongDual ℝ E → E) (z : E × StrongDual ℝ E) :
    discreteLCSLocalLeftHamiltonian σ Ld q₀_loc z =
      -z.2 (q₀_loc z) - Real.exp (-σ (q₀_loc z)) * Ld (q₀_loc z) z.1 := by
  rw [discreteLCSLocalLeftHamiltonian_def, leftDiscreteHamiltonian_apply,
    localConformalDiscreteLagrangian_apply]

/-- Joint Fréchet derivative of `discreteLCSLocalRightHamiltonian` under $r_1 = r^+_{01}$. -/
theorem hasFDerivAt_discreteLCSLocalRightHamiltonian {σ : E → ℝ} {Ld : E → E → ℝ}
    {q₁_loc : E × StrongDual ℝ E → E} {q₀ : E} {r₁ : StrongDual ℝ E}
    (hq₁ : DifferentiableAt ℝ q₁_loc (q₀, r₁)) (hσ : DifferentiableAt ℝ σ q₀)
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁_loc (q₀, r₁)))
    (hr₁ : discreteLCSLocalMomentumPlus σ Ld q₀ (q₁_loc (q₀, r₁)) = r₁) :
    HasFDerivAt (discreteLCSLocalRightHamiltonian σ Ld q₁_loc)
      ((discreteLCSLocalMomentumMinus σ Ld q₀ (q₁_loc (q₀, r₁))).comp
        (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) + (ContinuousLinearMap.apply ℝ ℝ
        (q₁_loc (q₀, r₁))).comp (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))) (q₀, r₁) := by
  rw [discreteLCSLocalRightHamiltonian_def, discreteLCSLocalMomentumMinus_def]
  rw [discreteLCSLocalMomentumPlus_def] at hr₁; exact hasFDerivAt_rightDiscreteHamiltonian hq₁
    (differentiableAt_localConformalDiscreteLagrangian hσ hLd) hr₁

/-- Local right discrete Hamilton eq. 2: $D_2 {H_\alpha^d}^+ = q_1$. -/
theorem fderiv_discreteLCSLocalRightHamiltonian_snd {σ : E → ℝ} {Ld : E → E → ℝ}
    {q₁_loc : E × StrongDual ℝ E → E} {q₀ : E} {r₁ : StrongDual ℝ E}
    (hq₁ : DifferentiableAt ℝ q₁_loc (q₀, r₁)) (hσ : DifferentiableAt ℝ σ q₀)
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁_loc (q₀, r₁)))
    (hr₁ : discreteLCSLocalMomentumPlus σ Ld q₀ (q₁_loc (q₀, r₁)) = r₁) (δr₁ : StrongDual ℝ E) :
    fderiv ℝ (fun r ↦ discreteLCSLocalRightHamiltonian σ Ld q₁_loc (q₀, r)) r₁ δr₁ =
      δr₁ (q₁_loc (q₀, r₁)) := by
  simp_rw [discreteLCSLocalRightHamiltonian_def]; rw [discreteLCSLocalMomentumPlus_def] at hr₁
  exact fderiv_rightDiscreteHamiltonian_snd hq₁
    (differentiableAt_localConformalDiscreteLagrangian hσ hLd) hr₁ δr₁

/-- Local right discrete Hamilton eq. 1: $D_1 {H_\alpha^d}^+ = r^-_{01}$. -/
theorem fderiv_discreteLCSLocalRightHamiltonian_fst {σ : E → ℝ} {Ld : E → E → ℝ}
    {q₁_loc : E × StrongDual ℝ E → E} {q₀ : E} {r₁ : StrongDual ℝ E}
    (hq₁ : DifferentiableAt ℝ q₁_loc (q₀, r₁)) (hσ : DifferentiableAt ℝ σ q₀)
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁_loc (q₀, r₁)))
    (hr₁ : discreteLCSLocalMomentumPlus σ Ld q₀ (q₁_loc (q₀, r₁)) = r₁) :
    fderiv ℝ (fun q ↦ discreteLCSLocalRightHamiltonian σ Ld q₁_loc (q, r₁)) q₀ =
      discreteLCSLocalMomentumMinus σ Ld q₀ (q₁_loc (q₀, r₁)) := by
  simp_rw [discreteLCSLocalRightHamiltonian_def, discreteLCSLocalMomentumMinus_def]
  rw [discreteLCSLocalMomentumPlus_def] at hr₁; exact fderiv_rightDiscreteHamiltonian_fst hq₁
    (differentiableAt_localConformalDiscreteLagrangian hσ hLd) hr₁

/-- Joint Fréchet derivative of `discreteLCSLocalLeftHamiltonian` under $r_0 = r^-_{01}$. -/
theorem hasFDerivAt_discreteLCSLocalLeftHamiltonian {σ : E → ℝ} {Ld : E → E → ℝ}
    {q₀_loc : E × StrongDual ℝ E → E} {q₁ : E} {r₀ : StrongDual ℝ E}
    (hq₀ : DifferentiableAt ℝ q₀_loc (q₁, r₀)) (hσ : DifferentiableAt ℝ σ (q₀_loc (q₁, r₀)))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀_loc (q₁, r₀), q₁))
    (hr₀ : discreteLCSLocalMomentumMinus σ Ld (q₀_loc (q₁, r₀)) q₁ = r₀) :
    HasFDerivAt (discreteLCSLocalLeftHamiltonian σ Ld q₀_loc)
      (-(discreteLCSLocalMomentumPlus σ Ld (q₀_loc (q₁, r₀)) q₁).comp
        (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) - (ContinuousLinearMap.apply ℝ ℝ
        (q₀_loc (q₁, r₀))).comp (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))) (q₁, r₀) := by
  rw [discreteLCSLocalLeftHamiltonian_def, discreteLCSLocalMomentumPlus_def]
  rw [discreteLCSLocalMomentumMinus_def] at hr₀; exact hasFDerivAt_leftDiscreteHamiltonian hq₀
    (differentiableAt_localConformalDiscreteLagrangian hσ hLd) hr₀

/-- Local left discrete Hamilton eq. 1: $-D_2 {H_\alpha^d}^- = q_0$. -/
theorem neg_fderiv_discreteLCSLocalLeftHamiltonian_snd {σ : E → ℝ} {Ld : E → E → ℝ}
    {q₀_loc : E × StrongDual ℝ E → E} {q₁ : E} {r₀ : StrongDual ℝ E}
    (hq₀ : DifferentiableAt ℝ q₀_loc (q₁, r₀)) (hσ : DifferentiableAt ℝ σ (q₀_loc (q₁, r₀)))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀_loc (q₁, r₀), q₁))
    (hr₀ : discreteLCSLocalMomentumMinus σ Ld (q₀_loc (q₁, r₀)) q₁ = r₀) (δr₀ : StrongDual ℝ E) :
    -fderiv ℝ (fun r ↦ discreteLCSLocalLeftHamiltonian σ Ld q₀_loc (q₁, r)) r₀ δr₀ =
      δr₀ (q₀_loc (q₁, r₀)) := by
  simp_rw [discreteLCSLocalLeftHamiltonian_def]; rw [discreteLCSLocalMomentumMinus_def] at hr₀
  exact neg_fderiv_leftDiscreteHamiltonian_snd hq₀
    (differentiableAt_localConformalDiscreteLagrangian hσ hLd) hr₀ δr₀

/-- Local left discrete Hamilton eq. 2: $-D_1 {H_\alpha^d}^- = r^+_{01}$. -/
theorem neg_fderiv_discreteLCSLocalLeftHamiltonian_fst {σ : E → ℝ} {Ld : E → E → ℝ}
    {q₀_loc : E × StrongDual ℝ E → E} {q₁ : E} {r₀ : StrongDual ℝ E}
    (hq₀ : DifferentiableAt ℝ q₀_loc (q₁, r₀)) (hσ : DifferentiableAt ℝ σ (q₀_loc (q₁, r₀)))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀_loc (q₁, r₀), q₁))
    (hr₀ : discreteLCSLocalMomentumMinus σ Ld (q₀_loc (q₁, r₀)) q₁ = r₀) :
    -fderiv ℝ (fun q ↦ discreteLCSLocalLeftHamiltonian σ Ld q₀_loc (q, r₀)) q₁ =
      discreteLCSLocalMomentumPlus σ Ld (q₀_loc (q₁, r₀)) q₁ := by
  simp_rw [discreteLCSLocalLeftHamiltonian_def, discreteLCSLocalMomentumPlus_def]
  rw [discreteLCSLocalMomentumMinus_def] at hr₀; exact neg_fderiv_leftDiscreteHamiltonian_fst hq₀
    (differentiableAt_localConformalDiscreteLagrangian hσ hLd) hr₀

end LocalDiscreteHamiltonian

/-! ### 2. Global Discrete Hamiltonians in `p`-Momenta and Open-Cover Gluing -/

section GlobalDiscreteHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global right discrete LCS Hamiltonian
$H^{d+}(q_0, p_1) = e^{\sigma(q_0) - \sigma(q_1)} p_1(q_1) - L^d(q_0, q_1)$. -/
def discreteLCSRightHamiltonian (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₁_fn : E × StrongDual ℝ E → E) (z : E × StrongDual ℝ E) : ℝ :=
  Real.exp (σ z.1 - σ (q₁_fn z)) * z.2 (q₁_fn z) - Ld z.1 (q₁_fn z)

theorem discreteLCSRightHamiltonian_def (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₁_fn : E × StrongDual ℝ E → E) : discreteLCSRightHamiltonian σ Ld q₁_fn = fun z ↦
      Real.exp (σ z.1 - σ (q₁_fn z)) * z.2 (q₁_fn z) - Ld z.1 (q₁_fn z) := by rfl

@[simp, grind =] theorem discreteLCSRightHamiltonian_apply (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₁_fn : E × StrongDual ℝ E → E) (z : E × StrongDual ℝ E) :
    discreteLCSRightHamiltonian σ Ld q₁_fn z =
      Real.exp (σ z.1 - σ (q₁_fn z)) * z.2 (q₁_fn z) - Ld z.1 (q₁_fn z) := by rfl

/-- Local-to-global relation. -/
theorem discreteLCSRightHamiltonian_eq_exp_mul_local (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₁_fn q₁_loc : E × StrongDual ℝ E → E) (q₀ : E) (p₁ : StrongDual ℝ E)
    (hq₁ : q₁_loc (q₀, Real.exp (-σ (q₁_fn (q₀, p₁))) • p₁) = q₁_fn (q₀, p₁)) :
    discreteLCSRightHamiltonian σ Ld q₁_fn (q₀, p₁) = Real.exp (σ q₀) *
      discreteLCSLocalRightHamiltonian σ Ld q₁_loc (q₀, Real.exp (-σ (q₁_fn (q₀, p₁))) • p₁) := by
  rw [discreteLCSRightHamiltonian_apply, discreteLCSLocalRightHamiltonian_apply, hq₁]
  simp only [smul_apply, smul_eq_mul, mul_sub]; rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, ← sub_eq_add_neg]

/-- Identity:
$e^{-\sigma(q_0)} H^{d+}(q_0, p_1) = e^{-\sigma(q_1)} p_1(q_1) - e^{-\sigma(q_0)} L^d(q_0, q_1)$. -/
theorem exp_neg_mul_discreteLCSRightHamiltonian (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₁_fn : E × StrongDual ℝ E → E) (q₀ : E) (p₁ : StrongDual ℝ E) :
    Real.exp (-σ q₀) * discreteLCSRightHamiltonian σ Ld q₁_fn (q₀, p₁) =
      Real.exp (-σ (q₁_fn (q₀, p₁))) * p₁ (q₁_fn (q₀, p₁)) -
        Real.exp (-σ q₀) * Ld q₀ (q₁_fn (q₀, p₁)) := by
  rw [discreteLCSRightHamiltonian_apply, mul_sub, ← mul_assoc, ← Real.exp_add,
    show -σ q₀ + (σ q₀ - σ (q₁_fn (q₀, p₁))) = -σ (q₁_fn (q₀, p₁)) by ring]

/-- Global left discrete LCS Hamiltonian
$H^{d-}(q_1, p_0) = e^{\sigma(q_1) - \sigma(q_0)} (-p_0(q_0) - L^d(q_0, q_1))$. -/
def discreteLCSLeftHamiltonian (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₀_fn : E × StrongDual ℝ E → E) (z : E × StrongDual ℝ E) : ℝ :=
  Real.exp (σ z.1 - σ (q₀_fn z)) * (-z.2 (q₀_fn z) - Ld (q₀_fn z) z.1)

theorem discreteLCSLeftHamiltonian_def (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₀_fn : E × StrongDual ℝ E → E) : discreteLCSLeftHamiltonian σ Ld q₀_fn = fun z ↦
      Real.exp (σ z.1 - σ (q₀_fn z)) * (-z.2 (q₀_fn z) - Ld (q₀_fn z) z.1) := by rfl

@[simp, grind =] theorem discreteLCSLeftHamiltonian_apply (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₀_fn : E × StrongDual ℝ E → E) (z : E × StrongDual ℝ E) :
    discreteLCSLeftHamiltonian σ Ld q₀_fn z =
      Real.exp (σ z.1 - σ (q₀_fn z)) * (-z.2 (q₀_fn z) - Ld (q₀_fn z) z.1) := by rfl

/-- Local-to-global relation. -/
theorem discreteLCSLeftHamiltonian_eq_exp_mul_local (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₀_fn q₀_loc : E × StrongDual ℝ E → E) (q₁ : E) (p₀ : StrongDual ℝ E)
    (hq₀ : q₀_loc (q₁, Real.exp (-σ (q₀_fn (q₁, p₀))) • p₀) = q₀_fn (q₁, p₀)) :
    discreteLCSLeftHamiltonian σ Ld q₀_fn (q₁, p₀) = Real.exp (σ q₁) *
      discreteLCSLocalLeftHamiltonian σ Ld q₀_loc (q₁, Real.exp (-σ (q₀_fn (q₁, p₀))) • p₀) := by
  rw [discreteLCSLeftHamiltonian_apply, discreteLCSLocalLeftHamiltonian_apply, hq₀]
  simp only [smul_apply, smul_eq_mul]
  have h1 := (Real.exp_add (σ q₁) (-σ (q₀_fn (q₁, p₀)))).symm; rw [← sub_eq_add_neg] at h1
  linear_combination (p₀ (q₀_fn (q₁, p₀)) + Ld (q₀_fn (q₁, p₀)) q₁) * h1

/-- Identity (line 845): $e^{-\sigma(q_1)} H^{d-}(q_1, p_0) = -e^{-\sigma(q_0)} (p_0(q_0) + L^d)$.
-/
theorem exp_neg_mul_discreteLCSLeftHamiltonian (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₀_fn : E × StrongDual ℝ E → E) (q₁ : E) (p₀ : StrongDual ℝ E) :
    Real.exp (-σ q₁) * discreteLCSLeftHamiltonian σ Ld q₀_fn (q₁, p₀) =
      -Real.exp (-σ (q₀_fn (q₁, p₀))) * p₀ (q₀_fn (q₁, p₀)) -
        Real.exp (-σ (q₀_fn (q₁, p₀))) * Ld (q₀_fn (q₁, p₀)) q₁ := by
  rw [discreteLCSLeftHamiltonian_apply, ← mul_assoc, ← Real.exp_add,
    show -σ q₁ + (σ q₁ - σ (q₀_fn (q₁, p₀))) = -σ (q₀_fn (q₁, p₀)) by ring]; ring

/-- Glued global discrete Hamiltonian over an open cover `{V α}`. -/
def conformalDiscreteHamiltonianGlue {ι : Type*} (V : ι → Opens E) (σ : ι → E → ℝ)
    (HLoc : ι → E × StrongDual ℝ E → ℝ) (z : E × StrongDual ℝ E) : ℝ :=
  @dite ℝ (∃ α, z.1 ∈ V α) (Classical.propDecidable _)
    (fun h ↦ let α := Classical.choose h; Real.exp (σ α z.1) * HLoc α z) (fun _ ↦ 0)

theorem conformalDiscreteHamiltonianGlue_def {ι : Type*} (V : ι → Opens E) (σ : ι → E → ℝ)
    (HLoc : ι → E × StrongDual ℝ E → ℝ) (z : E × StrongDual ℝ E) :
    conformalDiscreteHamiltonianGlue V σ HLoc z = @dite ℝ (∃ α, z.1 ∈ V α)
      (Classical.propDecidable _) (fun h ↦ let α := Classical.choose h;
        Real.exp (σ α z.1) * HLoc α z) (fun _ ↦ 0) := by rfl

/-- Local realization $H^d|_\alpha = e^{\sigma_\alpha} H^d_\alpha$ on every chart `V α`. -/
theorem conformalDiscreteHamiltonianGlue_eq_of_mem {ι : Type*} {V : ι → Opens E}
    {σ : ι → E → ℝ} {HLoc : ι → E × StrongDual ℝ E → ℝ}
    (hagree : ∀ α β (z : E × StrongDual ℝ E), z.1 ∈ V α ⊓ V β →
      Real.exp (σ α z.1) * HLoc α z = Real.exp (σ β z.1) * HLoc β z)
    {α : ι} {z : E × StrongDual ℝ E} (hz : z.1 ∈ V α) :
    conformalDiscreteHamiltonianGlue V σ HLoc z = Real.exp (σ α z.1) * HLoc α z := by
  have hex : ∃ β, z.1 ∈ V β := ⟨α, hz⟩
  rw [conformalDiscreteHamiltonianGlue_def, dite_eq_left hex]
  exact hagree (Classical.choose hex) α z ⟨Classical.choose_spec hex, hz⟩

/-- General overlap compatibility on `V α ∩ V β`. -/
theorem conformalDiscreteHamiltonian_overlap_eq {ι : Type*} (V : ι → Opens E) (σ : ι → E → ℝ)
    (HLoc : ι → E × StrongDual ℝ E → ℝ) (H : E × StrongDual ℝ E → ℝ)
    (hH : ∀ α (z : E × StrongDual ℝ E), z.1 ∈ V α → H z = Real.exp (σ α z.1) * HLoc α z)
    (α β : ι) {z : E × StrongDual ℝ E} (hz : z.1 ∈ V α ⊓ V β) :
    Real.exp (σ α z.1) * HLoc α z = Real.exp (σ β z.1) * HLoc β z := by
  rw [← hH α z hz.1, ← hH β z hz.2]

/-- Overlap gluing for the local right discrete Hamiltonians. -/
theorem conformalRightDiscreteHamiltonian_overlap_eq {ι : Type*} {V : ι → Opens E}
    {σ : ι → E → ℝ} {LdLoc : ι → E → E → ℝ}
    (hagree : ∀ α β q₀ q₁, q₀ ∈ V α ⊓ V β → q₁ ∈ V α ⊓ V β →
      Real.exp (σ α q₀) * LdLoc α q₀ q₁ = Real.exp (σ β q₀) * LdLoc β q₀ q₁)
    (hσ : ∀ α β q₀ q₁, q₀ ∈ V α ⊓ V β → q₁ ∈ V α ⊓ V β → σ α q₀ - σ α q₁ = σ β q₀ - σ β q₁)
    (q₁_loc : ι → E × StrongDual ℝ E → E) (q₁_fn : E × StrongDual ℝ E → E) (α β : ι) {q₀ : E}
    {p₁ : StrongDual ℝ E} (hq₀ : q₀ ∈ V α ⊓ V β) (hq₁ : q₁_fn (q₀, p₁) ∈ V α ⊓ V β)
    (hmatchα : q₁_loc α (q₀, Real.exp (-σ α (q₁_fn (q₀, p₁))) • p₁) = q₁_fn (q₀, p₁))
    (hmatchβ : q₁_loc β (q₀, Real.exp (-σ β (q₁_fn (q₀, p₁))) • p₁) = q₁_fn (q₀, p₁)) :
    Real.exp (σ α q₀) * rightDiscreteHamiltonian (LdLoc α) (q₁_loc α)
        (q₀, Real.exp (-σ α (q₁_fn (q₀, p₁))) • p₁) =
      Real.exp (σ β q₀) * rightDiscreteHamiltonian (LdLoc β) (q₁_loc β)
        (q₀, Real.exp (-σ β (q₁_fn (q₀, p₁))) • p₁) ∧
    Real.exp (σ α q₀) * rightDiscreteHamiltonian (LdLoc α) (q₁_loc α)
        (q₀, Real.exp (-σ α (q₁_fn (q₀, p₁))) • p₁) =
      discreteLCSRightHamiltonian (σ α) (conformalDiscreteLagrangianGlue V σ LdLoc) q₁_fn
        (q₀, p₁) := by
  let q₁ := q₁_fn (q₀, p₁)
  have expand : ∀ γ, q₁_loc γ (q₀, Real.exp (-σ γ q₁) • p₁) = q₁ → Real.exp (σ γ q₀) *
      rightDiscreteHamiltonian (LdLoc γ) (q₁_loc γ) (q₀, Real.exp (-σ γ q₁) • p₁) =
      Real.exp (σ γ q₀ - σ γ q₁) * p₁ q₁ - Real.exp (σ γ q₀) * LdLoc γ q₀ q₁ := fun γ hm ↦ by
    rw [rightDiscreteHamiltonian_apply, hm]; simp only [smul_apply, smul_eq_mul, mul_sub,
      ← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
  have hα := expand α hmatchα; have hβ := expand β hmatchβ
  exact ⟨by rw [hα, hβ, hσ α β q₀ q₁ hq₀ hq₁, hagree α β q₀ q₁ hq₀ hq₁], by
    rw [hα, discreteLCSRightHamiltonian_apply,
      conformalDiscreteLagrangianGlue_eq_of_mem hagree hq₀.1 hq₁.1]⟩

/-- Overlap gluing for the local left discrete Hamiltonians. -/
theorem conformalLeftDiscreteHamiltonian_overlap_eq {ι : Type*} {V : ι → Opens E}
    {σ : ι → E → ℝ} {LdLoc : ι → E → E → ℝ}
    (hagree : ∀ α β q₀ q₁, q₀ ∈ V α ⊓ V β → q₁ ∈ V α ⊓ V β →
      Real.exp (σ α q₀) * LdLoc α q₀ q₁ = Real.exp (σ β q₀) * LdLoc β q₀ q₁)
    (hσ : ∀ α β q₀ q₁, q₀ ∈ V α ⊓ V β → q₁ ∈ V α ⊓ V β → σ α q₀ - σ α q₁ = σ β q₀ - σ β q₁)
    (q₀_loc : ι → E × StrongDual ℝ E → E) (q₀_fn : E × StrongDual ℝ E → E) (α β : ι) {q₁ : E}
    {p₀ : StrongDual ℝ E} (hq₀ : q₀_fn (q₁, p₀) ∈ V α ⊓ V β) (hq₁ : q₁ ∈ V α ⊓ V β)
    (hmatchα : q₀_loc α (q₁, Real.exp (-σ α (q₀_fn (q₁, p₀))) • p₀) = q₀_fn (q₁, p₀))
    (hmatchβ : q₀_loc β (q₁, Real.exp (-σ β (q₀_fn (q₁, p₀))) • p₀) = q₀_fn (q₁, p₀)) :
    Real.exp (σ α q₁) * leftDiscreteHamiltonian (LdLoc α) (q₀_loc α)
        (q₁, Real.exp (-σ α (q₀_fn (q₁, p₀))) • p₀) =
      Real.exp (σ β q₁) * leftDiscreteHamiltonian (LdLoc β) (q₀_loc β)
        (q₁, Real.exp (-σ β (q₀_fn (q₁, p₀))) • p₀) ∧
    Real.exp (σ α q₁) * leftDiscreteHamiltonian (LdLoc α) (q₀_loc α)
        (q₁, Real.exp (-σ α (q₀_fn (q₁, p₀))) • p₀) =
      discreteLCSLeftHamiltonian (σ α) (conformalDiscreteLagrangianGlue V σ LdLoc) q₀_fn
        (q₁, p₀) := by
  let q₀ := q₀_fn (q₁, p₀)
  have expand : ∀ γ, q₀_loc γ (q₁, Real.exp (-σ γ q₀) • p₀) = q₀ → Real.exp (σ γ q₁) *
      leftDiscreteHamiltonian (LdLoc γ) (q₀_loc γ) (q₁, Real.exp (-σ γ q₀) • p₀) =
      Real.exp (σ γ q₁ - σ γ q₀) * (-p₀ q₀ - Real.exp (σ γ q₀) * LdLoc γ q₀ q₁) := fun γ hm ↦ by
    rw [leftDiscreteHamiltonian_apply, hm]; simp only [smul_apply, smul_eq_mul]
    have h1 := (Real.exp_add (σ γ q₁) (-σ γ q₀)).symm; rw [← sub_eq_add_neg] at h1
    have h2 := (Real.exp_add (σ γ q₁ - σ γ q₀) (σ γ q₀)).symm; rw [sub_add_cancel] at h2
    rw [mul_sub, mul_neg, ← mul_assoc, h1, mul_sub, ← mul_assoc, h2]; ring
  have hα := expand α hmatchα; have hβ := expand β hmatchβ
  have hσswap : σ α q₁ - σ α q₀ = σ β q₁ - σ β q₀ := by linarith [hσ α β q₀ q₁ hq₀ hq₁]
  exact ⟨by rw [hα, hβ, hσswap, hagree α β q₀ q₁ hq₀ hq₁], by
    rw [hα, discreteLCSLeftHamiltonian_apply,
      conformalDiscreteLagrangianGlue_eq_of_mem hagree hq₀.1 hq₁.1]⟩

end GlobalDiscreteHamiltonian

/-! ### 3. Repaired Right and Left Discrete LCS Hamilton's Equations and Diagram `\label{d-h}` -/

section DiscreteLCSHamiltonEquations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equivalence between $r^+_{01} = e^{-\sigma(q_1)} p_1$ and
$p^+_{01} = e^{\sigma(q_0) - \sigma(q_1)} p_1$. -/
theorem discreteMomentumPlus_localConformal_eq_exp_neg_iff {σ : E → ℝ} {Ld : E → E → ℝ}
    {q₀ q₁ : E} {p₁ : StrongDual ℝ E} (hLd : DifferentiableAt ℝ (fun y ↦ Ld q₀ y) q₁) :
    discreteMomentumPlus (localConformalDiscreteLagrangian σ Ld) q₀ q₁ = Real.exp (-σ q₁) • p₁ ↔
      discreteLCSMomentumPlus Ld q₀ q₁ = Real.exp (σ q₀ - σ q₁) • p₁ := by
  rw [discreteMomentumPlus_localConformalDiscreteLagrangian hLd]; constructor
  · intro h; have hs := congrArg (Real.exp (σ q₀) • ·) h
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul,
      smul_smul, ← Real.exp_add, ← sub_eq_add_neg] at hs; exact hs
  · intro h; rw [h, smul_smul, ← Real.exp_add, show -σ q₀ + (σ q₀ - σ q₁) = -σ q₁ by ring]

/-- Joint Fréchet derivative of `discreteLCSRightHamiltonian` under
$p^+_{01} = e^{\sigma(q_0) - \sigma(q_1)} p_1$. -/
theorem hasFDerivAt_discreteLCSRightHamiltonian {σ : E → ℝ} {Ld : E → E → ℝ}
    {q₁_fn : E × StrongDual ℝ E → E} {q₀ : E} {p₁ : StrongDual ℝ E}
    (hq₁ : DifferentiableAt ℝ q₁_fn (q₀, p₁)) (hσ₀ : DifferentiableAt ℝ σ q₀)
    (hσ₁ : DifferentiableAt ℝ σ (q₁_fn (q₀, p₁)))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁_fn (q₀, p₁)))
    (hp₁ : discreteLCSMomentumPlus Ld q₀ (q₁_fn (q₀, p₁)) =
      Real.exp (σ q₀ - σ (q₁_fn (q₀, p₁))) • p₁) :
    HasFDerivAt (discreteLCSRightHamiltonian σ Ld q₁_fn)
      ((discreteLCSMomentumMinus σ Ld q₀ (q₁_fn (q₀, p₁)) +
          discreteLCSRightHamiltonian σ Ld q₁_fn (q₀, p₁) • fderiv ℝ σ q₀).comp
          (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) +
        (Real.exp (σ q₀ - σ (q₁_fn (q₀, p₁))) •
          ContinuousLinearMap.apply ℝ ℝ (q₁_fn (q₀, p₁))).comp
          (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)) -
        ((Real.exp (σ q₀ - σ (q₁_fn (q₀, p₁))) * p₁ (q₁_fn (q₀, p₁))) •
          fderiv ℝ σ (q₁_fn (q₀, p₁))).comp (fderiv ℝ q₁_fn (q₀, p₁))) (q₀, p₁) := by
  let z₀ : E × StrongDual ℝ E := (q₀, p₁); let q₁ : E := q₁_fn z₀
  have hσdiff : HasFDerivAt (fun z : E × StrongDual ℝ E ↦ σ z.1 - σ (q₁_fn z))
      ((fderiv ℝ σ q₀).comp (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) -
        (fderiv ℝ σ q₁).comp (fderiv ℝ q₁_fn z₀)) z₀ :=
    (hσ₀.hasFDerivAt.comp z₀ (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).hasFDerivAt).sub
      (hσ₁.hasFDerivAt.comp z₀ hq₁.hasFDerivAt)
  have hpair := (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).hasFDerivAt.clm_apply hq₁.hasFDerivAt
  have hLcomp := (by simpa [z₀] using hLd.hasFDerivAt : HasFDerivAt (Function.uncurry Ld) _
      ((fun z : E × StrongDual ℝ E ↦ (z.1, q₁_fn z)) z₀)).comp z₀
      ((ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).hasFDerivAt.prodMk hq₁.hasFDerivAt)
  have hsub : HasFDerivAt (fun z : E × StrongDual ℝ E ↦
      Real.exp (σ z.1 - σ (q₁_fn z)) * z.2 (q₁_fn z) - Ld z.1 (q₁_fn z)) _ z₀ :=
    (hσdiff.exp.mul hpair).sub hLcomp
  rw [discreteLCSRightHamiltonian_def]; convert hsub using 1
  apply ContinuousLinearMap.ext; rintro ⟨δq₀, δp₁⟩
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply]
  rw [fderiv_uncurry_split hLd (δq₀, fderiv ℝ q₁_fn z₀ (δq₀, δp₁))]
  have hp₁' := DFunLike.congr_fun hp₁ (fderiv ℝ q₁_fn z₀ (δq₀, δp₁))
  rw [discreteLCSMomentumPlus_apply, discreteMomentumPlus_apply, smul_apply, smul_eq_mul] at hp₁'
  rw [hp₁', discreteLCSMomentumMinus_apply]; dsimp only [z₀, q₁]; ring

/-- Local-momentum variant of `hasFDerivAt_discreteLCSRightHamiltonian`. -/
theorem hasFDerivAt_discreteLCSRightHamiltonian_of_local {σ : E → ℝ} {Ld : E → E → ℝ}
    {q₁_fn : E × StrongDual ℝ E → E} {q₀ : E} {p₁ : StrongDual ℝ E}
    (hq₁ : DifferentiableAt ℝ q₁_fn (q₀, p₁)) (hσ₀ : DifferentiableAt ℝ σ q₀)
    (hσ₁ : DifferentiableAt ℝ σ (q₁_fn (q₀, p₁)))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁_fn (q₀, p₁)))
    (hr₁ : discreteMomentumPlus (localConformalDiscreteLagrangian σ Ld) q₀ (q₁_fn (q₀, p₁)) =
      Real.exp (-σ (q₁_fn (q₀, p₁))) • p₁) :
    HasFDerivAt (discreteLCSRightHamiltonian σ Ld q₁_fn)
      ((discreteLCSMomentumMinus σ Ld q₀ (q₁_fn (q₀, p₁)) +
          discreteLCSRightHamiltonian σ Ld q₁_fn (q₀, p₁) • fderiv ℝ σ q₀).comp
          (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) +
        (Real.exp (σ q₀ - σ (q₁_fn (q₀, p₁))) •
          ContinuousLinearMap.apply ℝ ℝ (q₁_fn (q₀, p₁))).comp
          (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)) -
        ((Real.exp (σ q₀ - σ (q₁_fn (q₀, p₁))) * p₁ (q₁_fn (q₀, p₁))) •
          fderiv ℝ σ (q₁_fn (q₀, p₁))).comp (fderiv ℝ q₁_fn (q₀, p₁))) (q₀, p₁) :=
  hasFDerivAt_discreteLCSRightHamiltonian hq₁ hσ₀ hσ₁ hLd
    ((discreteMomentumPlus_localConformal_eq_exp_neg_iff
      (hLd.comp (q₁_fn (q₀, p₁)) ((differentiableAt_const q₀).prodMk differentiableAt_id))).mp hr₁)

/-- **Repaired right discrete LCS Hamilton's second eq. (`\label{r-dLCH}`, eq. 1)**. -/
theorem fderiv_discreteLCSRightHamiltonian_snd {σ : E → ℝ} {Ld : E → E → ℝ}
    {q₁_fn : E × StrongDual ℝ E → E} {q₀ : E} {p₁ : StrongDual ℝ E}
    (hq₁ : DifferentiableAt ℝ q₁_fn (q₀, p₁)) (hσ₀ : DifferentiableAt ℝ σ q₀)
    (hσ₁ : DifferentiableAt ℝ σ (q₁_fn (q₀, p₁)))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁_fn (q₀, p₁)))
    (hp₁ : discreteLCSMomentumPlus Ld q₀ (q₁_fn (q₀, p₁)) =
      Real.exp (σ q₀ - σ (q₁_fn (q₀, p₁))) • p₁) (δp₁ : StrongDual ℝ E) :
    δp₁ (q₁_fn (q₀, p₁)) =
      Real.exp (σ (q₁_fn (q₀, p₁)) - σ q₀) *
          fderiv ℝ (fun p ↦ discreteLCSRightHamiltonian σ Ld q₁_fn (q₀, p)) p₁ δp₁ +
        p₁ (q₁_fn (q₀, p₁)) *
          fderiv ℝ σ (q₁_fn (q₀, p₁)) (fderiv ℝ (fun p ↦ q₁_fn (q₀, p)) p₁ δp₁) := by
  rw [fderiv_comp_snd (hasFDerivAt_discreteLCSRightHamiltonian hq₁ hσ₀ hσ₁ hLd hp₁),
    fderiv_comp_snd hq₁.hasFDerivAt]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply, ContinuousLinearMap.id_apply,
    map_zero, zero_add]
  have hexp := (Real.exp_add (σ (q₁_fn (q₀, p₁)) - σ q₀) (σ q₀ - σ (q₁_fn (q₀, p₁)))).symm
  rw [sub_add_sub_cancel, sub_self, Real.exp_zero] at hexp
  rw [mul_sub, ← mul_assoc, hexp, one_mul, ← mul_assoc, ← mul_assoc, hexp, one_mul]; ring

/-- **Repaired right discrete LCS Hamilton's first eq. (`\label{r-dLCH}`, eq. 2)**. -/
theorem fderiv_discreteLCSRightHamiltonian_fst {σ : E → ℝ} {Ld : E → E → ℝ}
    {q₁_fn : E × StrongDual ℝ E → E} {q₀ : E} {p₁ : StrongDual ℝ E}
    (hq₁ : DifferentiableAt ℝ q₁_fn (q₀, p₁)) (hσ₀ : DifferentiableAt ℝ σ q₀)
    (hσ₁ : DifferentiableAt ℝ σ (q₁_fn (q₀, p₁)))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁_fn (q₀, p₁)))
    (hp₁ : discreteLCSMomentumPlus Ld q₀ (q₁_fn (q₀, p₁)) =
      Real.exp (σ q₀ - σ (q₁_fn (q₀, p₁))) • p₁) :
    discreteLCSMomentumMinus σ Ld q₀ (q₁_fn (q₀, p₁)) =
      fderiv ℝ (fun q ↦ discreteLCSRightHamiltonian σ Ld q₁_fn (q, p₁)) q₀ -
        discreteLCSRightHamiltonian σ Ld q₁_fn (q₀, p₁) • fderiv ℝ σ q₀ +
        (Real.exp (σ q₀ - σ (q₁_fn (q₀, p₁))) * p₁ (q₁_fn (q₀, p₁))) •
          (fderiv ℝ σ (q₁_fn (q₀, p₁))).comp (fderiv ℝ (fun q ↦ q₁_fn (q, p₁)) q₀) := by
  apply ContinuousLinearMap.ext; intro δq₀
  rw [fderiv_comp_fst (hasFDerivAt_discreteLCSRightHamiltonian hq₁ hσ₀ hσ₁ hLd hp₁),
    fderiv_comp_fst hq₁.hasFDerivAt]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply, map_zero, add_zero]; ring

/-- Joint Fréchet derivative of `discreteLCSLeftHamiltonian` under $p^-_{01} = p_0$. -/
theorem hasFDerivAt_discreteLCSLeftHamiltonian {σ : E → ℝ} {Ld : E → E → ℝ}
    {q₀_fn : E × StrongDual ℝ E → E} {q₁ : E} {p₀ : StrongDual ℝ E}
    (hq₀ : DifferentiableAt ℝ q₀_fn (q₁, p₀))
    (hσ₀ : DifferentiableAt ℝ σ (q₀_fn (q₁, p₀))) (hσ₁ : DifferentiableAt ℝ σ q₁)
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀_fn (q₁, p₀), q₁))
    (hp₀ : discreteLCSMomentumMinus σ Ld (q₀_fn (q₁, p₀)) q₁ = p₀) :
    HasFDerivAt (discreteLCSLeftHamiltonian σ Ld q₀_fn)
      ((discreteLCSLeftHamiltonian σ Ld q₀_fn (q₁, p₀) • fderiv ℝ σ q₁ -
          Real.exp (σ q₁ - σ (q₀_fn (q₁, p₀))) •
            discreteLCSMomentumPlus Ld (q₀_fn (q₁, p₀)) q₁).comp
          (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) -
        (Real.exp (σ q₁ - σ (q₀_fn (q₁, p₀))) •
          ContinuousLinearMap.apply ℝ ℝ (q₀_fn (q₁, p₀))).comp
          (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)) +
        ((Real.exp (σ q₁ - σ (q₀_fn (q₁, p₀))) * p₀ (q₀_fn (q₁, p₀))) •
          fderiv ℝ σ (q₀_fn (q₁, p₀))).comp (fderiv ℝ q₀_fn (q₁, p₀))) (q₁, p₀) := by
  let z₀ : E × StrongDual ℝ E := (q₁, p₀); let q₀ : E := q₀_fn z₀
  have hσdiff : HasFDerivAt (fun z : E × StrongDual ℝ E ↦ σ z.1 - σ (q₀_fn z))
      ((fderiv ℝ σ q₁).comp (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) -
        (fderiv ℝ σ q₀).comp (fderiv ℝ q₀_fn z₀)) z₀ :=
    (hσ₁.hasFDerivAt.comp z₀ (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).hasFDerivAt).sub
      (hσ₀.hasFDerivAt.comp z₀ hq₀.hasFDerivAt)
  have hpair := (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).hasFDerivAt.clm_apply hq₀.hasFDerivAt
  have hLcomp := (by simpa [z₀] using hLd.hasFDerivAt : HasFDerivAt (Function.uncurry Ld) _
      ((fun z : E × StrongDual ℝ E ↦ (q₀_fn z, z.1)) z₀)).comp z₀
      (hq₀.hasFDerivAt.prodMk (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).hasFDerivAt)
  have hprod : HasFDerivAt (fun z : E × StrongDual ℝ E ↦
      Real.exp (σ z.1 - σ (q₀_fn z)) * (-z.2 (q₀_fn z) - Ld (q₀_fn z) z.1)) _ z₀ :=
    hσdiff.exp.mul (hpair.neg.sub hLcomp)
  rw [discreteLCSLeftHamiltonian_def]; convert hprod using 1
  apply ContinuousLinearMap.ext; rintro ⟨δq₁, δp₀⟩
  simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.prod_apply]
  rw [fderiv_uncurry_split hLd (fderiv ℝ q₀_fn z₀ (δq₁, δp₀), δq₁)]
  have hp₀' := DFunLike.congr_fun hp₀ (fderiv ℝ q₀_fn z₀ (δq₁, δp₀))
  rw [discreteLCSMomentumMinus_apply] at hp₀'; rw [discreteLCSMomentumPlus_apply,
    discreteMomentumPlus_apply]; dsimp only [z₀, q₀] at hp₀' ⊢
  linear_combination -(Real.exp (σ q₁ - σ q₀)) * hp₀'

/-- **Repaired left discrete LCS Hamilton's first eq. (`\label{l-dLCH}`, eq. 1)**. -/
theorem neg_fderiv_discreteLCSLeftHamiltonian_snd {σ : E → ℝ} {Ld : E → E → ℝ}
    {q₀_fn : E × StrongDual ℝ E → E} {q₁ : E} {p₀ : StrongDual ℝ E}
    (hq₀ : DifferentiableAt ℝ q₀_fn (q₁, p₀))
    (hσ₀ : DifferentiableAt ℝ σ (q₀_fn (q₁, p₀))) (hσ₁ : DifferentiableAt ℝ σ q₁)
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀_fn (q₁, p₀), q₁))
    (hp₀ : discreteLCSMomentumMinus σ Ld (q₀_fn (q₁, p₀)) q₁ = p₀) (δp₀ : StrongDual ℝ E) :
    δp₀ (q₀_fn (q₁, p₀)) =
      -Real.exp (σ (q₀_fn (q₁, p₀)) - σ q₁) *
          fderiv ℝ (fun p ↦ discreteLCSLeftHamiltonian σ Ld q₀_fn (q₁, p)) p₀ δp₀ +
        p₀ (q₀_fn (q₁, p₀)) *
          fderiv ℝ σ (q₀_fn (q₁, p₀)) (fderiv ℝ (fun p ↦ q₀_fn (q₁, p)) p₀ δp₀) := by
  rw [fderiv_comp_snd (hasFDerivAt_discreteLCSLeftHamiltonian hq₀ hσ₀ hσ₁ hLd hp₀),
    fderiv_comp_snd hq₀.hasFDerivAt]
  simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply, ContinuousLinearMap.id_apply,
    map_zero, zero_sub]
  have hexp := (Real.exp_add (σ (q₀_fn (q₁, p₀)) - σ q₁) (σ q₁ - σ (q₀_fn (q₁, p₀)))).symm
  rw [sub_add_sub_cancel, sub_self, Real.exp_zero] at hexp
  rw [neg_mul, mul_add, mul_neg, ← mul_assoc, hexp, one_mul, ← mul_assoc, ← mul_assoc, hexp,
    one_mul]; ring

/-- **Repaired left discrete LCS Hamilton's second eq. (`\label{l-dLCH}`, eq. 2)**. -/
theorem neg_fderiv_discreteLCSLeftHamiltonian_fst {σ : E → ℝ} {Ld : E → E → ℝ}
    {q₀_fn : E × StrongDual ℝ E → E} {q₁ : E} {p₀ : StrongDual ℝ E}
    (hq₀ : DifferentiableAt ℝ q₀_fn (q₁, p₀))
    (hσ₀ : DifferentiableAt ℝ σ (q₀_fn (q₁, p₀))) (hσ₁ : DifferentiableAt ℝ σ q₁)
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀_fn (q₁, p₀), q₁))
    (hp₀ : discreteLCSMomentumMinus σ Ld (q₀_fn (q₁, p₀)) q₁ = p₀) :
    Real.exp (σ q₁ - σ (q₀_fn (q₁, p₀))) • discreteLCSMomentumPlus Ld (q₀_fn (q₁, p₀)) q₁ =
      discreteLCSLeftHamiltonian σ Ld q₀_fn (q₁, p₀) • fderiv ℝ σ q₁ -
        fderiv ℝ (fun q ↦ discreteLCSLeftHamiltonian σ Ld q₀_fn (q, p₀)) q₁ +
        (Real.exp (σ q₁ - σ (q₀_fn (q₁, p₀))) * p₀ (q₀_fn (q₁, p₀))) •
          (fderiv ℝ σ (q₀_fn (q₁, p₀))).comp (fderiv ℝ (fun q ↦ q₀_fn (q, p₀)) q₁) := by
  apply ContinuousLinearMap.ext; intro δq₁
  rw [fderiv_comp_fst (hasFDerivAt_discreteLCSLeftHamiltonian hq₀ hσ₀ hσ₁ hLd hp₀),
    fderiv_comp_fst hq₀.hasFDerivAt]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply, map_zero, sub_zero]; ring

/-- Constant-$\sigma$ reduction of `discreteLCSRightHamiltonian`. -/
theorem discreteLCSRightHamiltonian_const (c : ℝ) (Ld : E → E → ℝ)
    (q₁_fn : E × StrongDual ℝ E → E) :
    discreteLCSRightHamiltonian (fun _ ↦ c) Ld q₁_fn = rightDiscreteHamiltonian Ld q₁_fn := by
  funext z; rw [discreteLCSRightHamiltonian_apply, rightDiscreteHamiltonian_apply, sub_self,
    Real.exp_zero, one_mul]

/-- Constant-$\sigma$ reduction of `discreteLCSLeftHamiltonian`. -/
theorem discreteLCSLeftHamiltonian_const (c : ℝ) (Ld : E → E → ℝ)
    (q₀_fn : E × StrongDual ℝ E → E) :
    discreteLCSLeftHamiltonian (fun _ ↦ c) Ld q₀_fn = leftDiscreteHamiltonian Ld q₀_fn := by
  funext z; rw [discreteLCSLeftHamiltonian_apply, leftDiscreteHamiltonian_apply, sub_self,
    Real.exp_zero, one_mul]

/-- Bottom $\varphi = 0$ arrow of Diagram `\label{d-h}`: constant-$\sigma$ reduction to
`\label{rd-Hameq}` and `\label{ld-Hameq}`. -/
theorem discreteLCSHamiltonian_const_reduction (c : ℝ) (Ld : E → E → ℝ)
    (q₁_fn q₀_fn : E × StrongDual ℝ E → E) (q₀ q₁ : E) (p₀ p₁ δp₀ δp₁ : StrongDual ℝ E)
    (hq₁ : DifferentiableAt ℝ q₁_fn (q₀, p₁))
    (hLd₁ : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁_fn (q₀, p₁)))
    (hp₁ : discreteMomentumPlus Ld q₀ (q₁_fn (q₀, p₁)) = p₁)
    (hq₀ : DifferentiableAt ℝ q₀_fn (q₁, p₀))
    (hLd₀ : DifferentiableAt ℝ (Function.uncurry Ld) (q₀_fn (q₁, p₀), q₁))
    (hp₀ : discreteMomentumMinus Ld (q₀_fn (q₁, p₀)) q₁ = p₀) :
    discreteLCSRightHamiltonian (fun _ ↦ c) Ld q₁_fn = rightDiscreteHamiltonian Ld q₁_fn ∧
    discreteLCSLeftHamiltonian (fun _ ↦ c) Ld q₀_fn = leftDiscreteHamiltonian Ld q₀_fn ∧
    (Real.exp (c - c) * fderiv ℝ (fun p ↦ discreteLCSRightHamiltonian (fun _ ↦ c) Ld q₁_fn
        (q₀, p)) p₁ δp₁ + p₁ (q₁_fn (q₀, p₁)) * fderiv ℝ (fun _ : E ↦ c) (q₁_fn (q₀, p₁))
        (fderiv ℝ (fun p ↦ q₁_fn (q₀, p)) p₁ δp₁) = δp₁ (q₁_fn (q₀, p₁))) ∧
    (fderiv ℝ (fun q ↦ discreteLCSRightHamiltonian (fun _ ↦ c) Ld q₁_fn (q, p₁)) q₀ -
      discreteLCSRightHamiltonian (fun _ ↦ c) Ld q₁_fn (q₀, p₁) • fderiv ℝ (fun _ : E ↦ c) q₀ +
      (Real.exp (c - c) * p₁ (q₁_fn (q₀, p₁))) • (fderiv ℝ (fun _ : E ↦ c)
        (q₁_fn (q₀, p₁))).comp (fderiv ℝ (fun q ↦ q₁_fn (q, p₁)) q₀) =
      discreteMomentumMinus Ld q₀ (q₁_fn (q₀, p₁))) ∧
    (-(Real.exp (c - c) * fderiv ℝ (fun p ↦ discreteLCSLeftHamiltonian (fun _ ↦ c) Ld q₀_fn
        (q₁, p)) p₀ δp₀) + p₀ (q₀_fn (q₁, p₀)) * fderiv ℝ (fun _ : E ↦ c) (q₀_fn (q₁, p₀))
        (fderiv ℝ (fun p ↦ q₀_fn (q₁, p)) p₀ δp₀) = δp₀ (q₀_fn (q₁, p₀))) ∧
    (discreteLCSLeftHamiltonian (fun _ ↦ c) Ld q₀_fn (q₁, p₀) • fderiv ℝ (fun _ : E ↦ c) q₁ -
      fderiv ℝ (fun q ↦ discreteLCSLeftHamiltonian (fun _ ↦ c) Ld q₀_fn (q, p₀)) q₁ +
      (Real.exp (c - c) * p₀ (q₀_fn (q₁, p₀))) • (fderiv ℝ (fun _ : E ↦ c)
        (q₀_fn (q₁, p₀))).comp (fderiv ℝ (fun q ↦ q₀_fn (q, p₀)) q₁) =
      discreteMomentumPlus Ld (q₀_fn (q₁, p₀)) q₁) := by
  have hc : ∀ x : E, fderiv ℝ (fun _ : E ↦ c) x = 0 := fun _ ↦ by simp
  simp only [discreteLCSRightHamiltonian_const, discreteLCSLeftHamiltonian_const, hc, sub_self,
    Real.exp_zero, one_mul, zero_apply, mul_zero, smul_zero, ContinuousLinearMap.zero_comp,
    sub_zero, zero_sub, add_zero]
  exact ⟨trivial, trivial, fderiv_rightDiscreteHamiltonian_snd hq₁ hLd₁ hp₁ δp₁,
    fderiv_rightDiscreteHamiltonian_fst hq₁ hLd₁ hp₁,
    neg_fderiv_leftDiscreteHamiltonian_snd hq₀ hLd₀ hp₀ δp₀,
    neg_fderiv_leftDiscreteHamiltonian_fst hq₀ hLd₀ hp₀⟩

end DiscreteLCSHamiltonEquations

/-! ### 4. Refutation Counterexamples for Literal Printed `\label{r-dLCH}` and `\label{l-dLCH}` -/

section RefutationCounterexamples

private lemma counterexampleRight_smooth : ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦
    Real.exp (x.1 - x.2) * (x.1 - x.2 - 1)) := (Real.contDiff_exp.comp
  (contDiff_fst.sub contDiff_snd)).mul ((contDiff_fst.sub contDiff_snd).sub contDiff_const)

private lemma counterexampleRight_momentumPlus (q₀ q₁ v : ℝ) :
    discreteLCSMomentumPlus (fun a b : ℝ ↦ Real.exp (a - b) * (a - b - 1)) q₀ q₁ v =
      Real.exp (q₀ - q₁) * (q₁ - q₀) * v := by
  have hsub := (hasDerivAt_id' q₁).const_sub q₀
  have hmul : HasDerivAt (fun y : ℝ ↦ Real.exp (q₀ - y) * (q₀ - y - 1))
      (Real.exp (q₀ - q₁) * (q₁ - q₀)) q₁ := by
    convert hsub.exp.mul (hsub.sub_const (1 : ℝ)) using 1; ring
  rw [discreteLCSMomentumPlus_apply, discreteMomentumPlus_apply,
    fderiv_real_apply_of_hasDerivAt hmul]

private lemma counterexampleRight_momentumMinus (q₀ q₁ v : ℝ) :
    discreteLCSMomentumMinus id (fun a b : ℝ ↦ Real.exp (a - b) * (a - b - 1)) q₀ q₁ v =
      -Real.exp (q₀ - q₁) * v := by
  have hsub := (hasDerivAt_id' q₀).sub_const q₁
  have hmul : HasDerivAt (fun x : ℝ ↦ Real.exp (x - q₁) * (x - q₁ - 1))
      (Real.exp (q₀ - q₁) * (q₀ - q₁)) q₀ := by
    convert hsub.exp.mul (hsub.sub_const (1 : ℝ)) using 1; ring
  have hid : fderiv ℝ (id : ℝ → ℝ) q₀ v = v := by simp
  rw [discreteLCSMomentumMinus_apply, fderiv_real_apply_of_hasDerivAt hmul, hid]; ring

private lemma counterexampleRight_isRegular :
    IsRegularDiscreteLagrangian
      (localConformalDiscreteLagrangian id (fun a b : ℝ ↦ Real.exp (a - b) * (a - b - 1))) := by
  let Ld : ℝ → ℝ → ℝ := fun a b ↦ Real.exp (a - b) * (a - b - 1)
  rw [isRegularDiscreteLagrangian_iff]; intro q₀ q₁
  let L : ℝ →L[ℝ] StrongDual ℝ ℝ :=
    Real.exp (-q₁) • ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
  have hL : ∀ c v : ℝ, (L c) v = Real.exp (-q₁) * c * v := fun c v ↦ by
    change Real.exp (-q₁) * ((ContinuousLinearMap.id ℝ ℝ).smulRight c) v = _
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
  have hfun : (fun x : ℝ ↦ discreteMomentumPlus (localConformalDiscreteLagrangian id Ld) x q₁) =
      fun x : ℝ ↦ L q₁ - L x := funext fun x ↦ by
    apply ContinuousLinearMap.ext; intro v
    have hd₂ : DifferentiableAt ℝ (fun y ↦ Ld x y) q₁ := (counterexampleRight_smooth.comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q₁
    rw [discreteMomentumPlus_localConformalDiscreteLagrangian hd₂, smul_apply, smul_eq_mul,
      counterexampleRight_momentumPlus, sub_apply, hL, hL, id_eq, ← mul_assoc, ← mul_assoc,
      ← Real.exp_add, show -x + (x - q₁) = -q₁ by ring]; ring
  have hd : HasFDerivAt (fun x : ℝ ↦ L q₁ - L x) (-L) q₀ := by
    refine ((hasFDerivAt_const (L q₁) q₀).sub L.hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro u; rw [neg_apply, sub_apply, zero_apply, zero_sub]
  rw [discreteMixedHessian_def, hfun, hd.fderiv]
  exact neg_exp_dual_isInvertible (-q₁) fun u v ↦ by rw [neg_apply, neg_apply, hL]; ring

/-- **Standard-axioms refutation of the literal printed right discrete LCS Hamilton's equations**:
on $E = \mathbb{R}$ with $\sigma = \mathrm{id}$,
$L^d(q_0, q_1) = e^{q_0 - q_1}(q_0 - q_1 - 1)$, $q_1(q_0, p_1) = q_0 + p_1(1)$, both literal
equations fail at $(0, 2\,\mathrm{id})$ while both repaired equations hold. -/
theorem counterexample_r_dLCH_literal :
    let σ : ℝ → ℝ := id
    let Ld : ℝ → ℝ → ℝ := fun q₀ q₁ ↦ Real.exp (q₀ - q₁) * (q₀ - q₁ - 1)
    let q₁_fn : ℝ × StrongDual ℝ ℝ → ℝ := fun z ↦ z.1 + z.2 1
    let q₀ : ℝ := 0; let p₁ : StrongDual ℝ ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let q₁ : ℝ := q₁_fn (q₀, p₁); let δp₁ : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ (Function.uncurry Ld) ∧
    IsRegularDiscreteLagrangian (localConformalDiscreteLagrangian σ Ld) ∧
    (∀ (x : ℝ) (p : StrongDual ℝ ℝ),
      discreteLCSMomentumPlus Ld x (q₁_fn (x, p)) = Real.exp (σ x - σ (q₁_fn (x, p))) • p) ∧
    fderiv ℝ (fun y ↦ discreteLCSLocalMomentumPlus σ Ld q₀ y 1) q₁ 1 ≠ 0 ∧ q₁ = 2 ∧
    fderiv ℝ (fun p ↦ discreteLCSRightHamiltonian σ Ld q₁_fn (q₀, p)) p₁ δp₁ =
      -2 * Real.exp (-2) ∧
    Real.exp (σ q₁ - σ q₀) *
        fderiv ℝ (fun p ↦ discreteLCSRightHamiltonian σ Ld q₁_fn (q₀, p)) p₁ δp₁ ≠ δp₁ q₁ ∧
    fderiv ℝ (fun q ↦ discreteLCSRightHamiltonian σ Ld q₁_fn (q, p₁)) q₀ -
        discreteLCSRightHamiltonian σ Ld q₁_fn (q₀, p₁) • fderiv ℝ σ q₀ ≠
      discreteLCSMomentumMinus σ Ld q₀ q₁ ∧
    (δp₁ q₁ = Real.exp (σ q₁ - σ q₀) *
          fderiv ℝ (fun p ↦ discreteLCSRightHamiltonian σ Ld q₁_fn (q₀, p)) p₁ δp₁ +
        p₁ q₁ * fderiv ℝ σ q₁ (fderiv ℝ (fun p ↦ q₁_fn (q₀, p)) p₁ δp₁) ∧
     discreteLCSMomentumMinus σ Ld q₀ q₁ =
      fderiv ℝ (fun q ↦ discreteLCSRightHamiltonian σ Ld q₁_fn (q, p₁)) q₀ -
        discreteLCSRightHamiltonian σ Ld q₁_fn (q₀, p₁) • fderiv ℝ σ q₀ +
        (Real.exp (σ q₀ - σ q₁) * p₁ q₁) •
          (fderiv ℝ σ q₁).comp (fderiv ℝ (fun q ↦ q₁_fn (q, p₁)) q₀)) := by
  intro σ Ld q₁_fn q₀ p₁ q₁ δp₁
  have hLd_cd : ContDiff ℝ ∞ (Function.uncurry Ld) := counterexampleRight_smooth
  have hmatch : ∀ (x : ℝ) (p : StrongDual ℝ ℝ),
      discreteLCSMomentumPlus Ld x (q₁_fn (x, p)) = Real.exp (σ x - σ (q₁_fn (x, p))) • p :=
    fun x p ↦ by
      apply ContinuousLinearMap.ext; intro v
      rw [counterexampleRight_momentumPlus, smul_apply, smul_eq_mul, strongDual_real_apply p v]
      simp only [q₁_fn, σ, id_eq]; ring
  have hq₁_val : q₁ = 2 := by simp [q₁, q₁_fn, q₀, p₁]
  have hr_deriv : fderiv ℝ (fun y ↦ discreteLCSLocalMomentumPlus σ Ld q₀ y 1) q₁ 1 ≠ 0 := by
    have hfun : (fun y : ℝ ↦ discreteLCSLocalMomentumPlus σ Ld q₀ y 1) =
        fun y ↦ Real.exp (-y) * y := funext fun y ↦ by
      have hd₂ : DifferentiableAt ℝ (fun t ↦ Ld q₀ t) y :=
        (hLd_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y
      rw [discreteLCSLocalMomentumPlus_apply, discreteMomentumPlus_localConformalDiscreteLagrangian
        hd₂, smul_apply, smul_eq_mul, counterexampleRight_momentumPlus]; simp [σ, q₀]
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-q₁)) q₁ :=
      by simpa using (hasDerivAt_id' q₁).neg.exp
    have hm : HasDerivAt (fun y : ℝ ↦ Real.exp (-y) * y)
        ((-Real.exp (-q₁)) * q₁ + Real.exp (-q₁) * 1) q₁ := hexp.mul (hasDerivAt_id' q₁)
    rw [hfun, fderiv_real_apply_of_hasDerivAt hm, hq₁_val]; linarith [Real.exp_pos (-2)]
  have hq₁_diff : DifferentiableAt ℝ q₁_fn (q₀, p₁) := differentiableAt_fst.add
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp (q₀, p₁) differentiableAt_snd)
  have hLd_diff := hLd_cd.differentiable (by simp) (q₀, q₁)
  have hrep₁ := fderiv_discreteLCSRightHamiltonian_snd hq₁_diff differentiableAt_id
    differentiableAt_id hLd_diff (hmatch q₀ p₁) δp₁
  have hrep₂ := fderiv_discreteLCSRightHamiltonian_fst hq₁_diff differentiableAt_id
    differentiableAt_id hLd_diff (hmatch q₀ p₁)
  have hq₁p : fderiv ℝ (fun p ↦ q₁_fn (q₀, p)) p₁ δp₁ = 1 := by
    rw [show (fun p ↦ q₁_fn (q₀, p)) = fun p ↦ q₀ + ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) p
      from rfl, ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.const_add q₀).fderiv]
    simp [δp₁]
  have hq₁q : fderiv ℝ (fun q ↦ q₁_fn (q, p₁)) q₀ 1 = 1 := by
    rw [show (fun q ↦ q₁_fn (q, p₁)) = fun q ↦ id q + p₁ 1 from rfl,
      ((hasFDerivAt_id (𝕜 := ℝ) q₀).add_const (p₁ 1)).fderiv]; simp
  have hσ_1 : fderiv ℝ σ q₁ 1 = 1 := by simp [σ]
  have hp₁q₁ : p₁ q₁ = 4 := by simp [p₁, hq₁_val]; norm_num
  have hd2_eq : fderiv ℝ (fun p ↦ discreteLCSRightHamiltonian σ Ld q₁_fn (q₀, p)) p₁ δp₁ =
      -2 * Real.exp (-2) := by
    have h1 := hrep₁; rw [hq₁p, hσ_1, hp₁q₁, show δp₁ q₁ = 2 by simp [δp₁, hq₁_val],
      show σ q₁ - σ q₀ = 2 by simp [σ, hq₁_val, q₀]] at h1
    have hmul := congrArg (Real.exp (-2) * ·) (by linarith : Real.exp 2 *
      fderiv ℝ (fun p ↦ discreteLCSRightHamiltonian σ Ld q₁_fn (q₀, p)) p₁ δp₁ = -2)
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul; linarith
  refine ⟨contDiff_id, hLd_cd, counterexampleRight_isRegular, hmatch, hr_deriv, hq₁_val,
    hd2_eq, ?_, ?_, hrep₁, hrep₂⟩
  · rw [hd2_eq, show σ q₁ - σ q₀ = 2 by simp [σ, hq₁_val, q₀],
      show δp₁ q₁ = 2 by simp [δp₁, hq₁_val], mul_comm (-2), ← mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]; norm_num
  · intro heq
    have hev := DFunLike.congr_fun ((congrArg (· + (Real.exp (σ q₀ - σ q₁) * p₁ q₁) •
      (fderiv ℝ σ q₁).comp (fderiv ℝ (fun q ↦ q₁_fn (q, p₁)) q₀)) heq).symm.trans hrep₂.symm) 1
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      hq₁q, hσ_1, hp₁q₁, show σ q₀ - σ q₁ = -2 by simp [σ, q₀, hq₁_val]] at hev
    linarith [Real.exp_pos (-2)]

private lemma counterexampleLeft_smooth : ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ x.2 - x.1 - 1) :=
  (contDiff_snd.sub contDiff_fst).sub contDiff_const

private lemma counterexampleLeft_momentumPlus (q₀ q₁ v : ℝ) :
    discreteLCSMomentumPlus (fun a b : ℝ ↦ b - a - 1) q₀ q₁ v = v := by
  have hd := ((hasDerivAt_id' q₁).sub_const q₀).sub_const (1 : ℝ)
  rw [discreteLCSMomentumPlus_apply, discreteMomentumPlus_apply,
    fderiv_real_apply_of_hasDerivAt hd]; simp

private lemma counterexampleLeft_momentumMinus (q₀ q₁ v : ℝ) :
    discreteLCSMomentumMinus id (fun a b : ℝ ↦ b - a - 1) q₀ q₁ v = (q₁ - q₀) * v := by
  have hd := ((hasDerivAt_id' q₀).const_sub q₁).sub_const (1 : ℝ)
  have hid : fderiv ℝ (id : ℝ → ℝ) q₀ v = v := by simp
  rw [discreteLCSMomentumMinus_apply, fderiv_real_apply_of_hasDerivAt hd, hid]; ring

private lemma counterexampleLeft_isRegular :
    IsRegularDiscreteLagrangian
      (localConformalDiscreteLagrangian id (fun a b : ℝ ↦ b - a - 1)) := by
  let Ld : ℝ → ℝ → ℝ := fun a b ↦ b - a - 1; rw [isRegularDiscreteLagrangian_iff]; intro q₀ q₁
  have hfun : (fun x : ℝ ↦ discreteMomentumPlus (localConformalDiscreteLagrangian id Ld) x q₁) =
      fun x : ℝ ↦ Real.exp (-x) • ContinuousLinearMap.id ℝ ℝ := funext fun x ↦ by
    apply ContinuousLinearMap.ext; intro v
    have hd₂ : DifferentiableAt ℝ (fun y ↦ Ld x y) q₁ := (counterexampleLeft_smooth.comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q₁
    rw [discreteMomentumPlus_localConformalDiscreteLagrangian hd₂, smul_apply, smul_eq_mul,
      counterexampleLeft_momentumPlus, id_eq]; simp
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-q₀)) q₀ :=
    by simpa using (hasDerivAt_id' q₀).neg.exp
  rw [discreteMixedHessian_def, hfun,
    (hexp.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℝ)).fderiv]
  exact neg_exp_dual_isInvertible (-q₀) fun u v ↦ by
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul]; ring

/-- **Standard-axioms refutation of the literal printed left discrete LCS Hamilton's equations**:
on $E = \mathbb{R}$ with $\sigma = \mathrm{id}$,
$L^d(q_0, q_1) = q_1 - q_0 - 1$, $q_0(q_1, p_0) = q_1 - p_0(1)$, literal eq. 2 fails at
$(1, \mathrm{id})$ and both literal eqs. 1 and 2 fail at $(2, \mathrm{id})$, while all repaired
equations hold. -/
theorem counterexample_l_dLCH_literal :
    let σ : ℝ → ℝ := id
    let Ld : ℝ → ℝ → ℝ := fun q₀ q₁ ↦ q₁ - q₀ - 1
    let q₀_fn : ℝ × StrongDual ℝ ℝ → ℝ := fun z ↦ z.1 - z.2 1
    let p₀ : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    let δp₀ : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ (Function.uncurry Ld) ∧
    IsRegularDiscreteLagrangian (localConformalDiscreteLagrangian σ Ld) ∧
    (∀ (y : ℝ) (p : StrongDual ℝ ℝ), discreteLCSMomentumMinus σ Ld (q₀_fn (y, p)) y = p) ∧
    fderiv ℝ (fun x ↦ discreteLCSLocalMomentumMinus σ Ld x 1 1) (q₀_fn (1, p₀)) 1 ≠ 0 ∧
    fderiv ℝ (fun x ↦ discreteLCSLocalMomentumMinus σ Ld x 2 1) (q₀_fn (2, p₀)) 1 ≠ 0 ∧
    (Real.exp (σ (q₀_fn (1, p₀)) - σ 1) •
        (discreteLCSLeftHamiltonian σ Ld q₀_fn (1, p₀) • fderiv ℝ σ 1 -
          fderiv ℝ (fun q ↦ discreteLCSLeftHamiltonian σ Ld q₀_fn (q, p₀)) 1) ≠
      Real.exp (σ 1 - σ (q₀_fn (1, p₀))) • discreteLCSMomentumPlus Ld (q₀_fn (1, p₀)) 1) ∧
    (Real.exp (σ 1 - σ (q₀_fn (1, p₀))) • discreteLCSMomentumPlus Ld (q₀_fn (1, p₀)) 1 =
      discreteLCSLeftHamiltonian σ Ld q₀_fn (1, p₀) • fderiv ℝ σ 1 -
        fderiv ℝ (fun q ↦ discreteLCSLeftHamiltonian σ Ld q₀_fn (q, p₀)) 1 +
        (Real.exp (σ 1 - σ (q₀_fn (1, p₀))) * p₀ (q₀_fn (1, p₀))) •
          (fderiv ℝ σ (q₀_fn (1, p₀))).comp (fderiv ℝ (fun q ↦ q₀_fn (q, p₀)) 1)) ∧
    (-Real.exp (σ (q₀_fn (2, p₀)) - σ 2) *
        fderiv ℝ (fun p ↦ discreteLCSLeftHamiltonian σ Ld q₀_fn (2, p)) p₀ δp₀ ≠
      δp₀ (q₀_fn (2, p₀))) ∧
    (Real.exp (σ (q₀_fn (2, p₀)) - σ 2) •
        (discreteLCSLeftHamiltonian σ Ld q₀_fn (2, p₀) • fderiv ℝ σ 2 -
          fderiv ℝ (fun q ↦ discreteLCSLeftHamiltonian σ Ld q₀_fn (q, p₀)) 2) ≠
      Real.exp (σ 2 - σ (q₀_fn (2, p₀))) • discreteLCSMomentumPlus Ld (q₀_fn (2, p₀)) 2) ∧
    (δp₀ (q₀_fn (2, p₀)) =
      -Real.exp (σ (q₀_fn (2, p₀)) - σ 2) *
          fderiv ℝ (fun p ↦ discreteLCSLeftHamiltonian σ Ld q₀_fn (2, p)) p₀ δp₀ +
        p₀ (q₀_fn (2, p₀)) *
          fderiv ℝ σ (q₀_fn (2, p₀)) (fderiv ℝ (fun p ↦ q₀_fn (2, p)) p₀ δp₀) ∧
     Real.exp (σ 2 - σ (q₀_fn (2, p₀))) • discreteLCSMomentumPlus Ld (q₀_fn (2, p₀)) 2 =
      discreteLCSLeftHamiltonian σ Ld q₀_fn (2, p₀) • fderiv ℝ σ 2 -
        fderiv ℝ (fun q ↦ discreteLCSLeftHamiltonian σ Ld q₀_fn (q, p₀)) 2 +
        (Real.exp (σ 2 - σ (q₀_fn (2, p₀))) * p₀ (q₀_fn (2, p₀))) •
          (fderiv ℝ σ (q₀_fn (2, p₀))).comp (fderiv ℝ (fun q ↦ q₀_fn (q, p₀)) 2)) := by
  intro σ Ld q₀_fn p₀ δp₀
  have hLd_cd : ContDiff ℝ ∞ (Function.uncurry Ld) := counterexampleLeft_smooth
  have hmatch : ∀ (y : ℝ) (p : StrongDual ℝ ℝ),
      discreteLCSMomentumMinus σ Ld (q₀_fn (y, p)) y = p := fun y p ↦ by
    apply ContinuousLinearMap.ext; intro v
    rw [counterexampleLeft_momentumMinus, strongDual_real_apply p v]; simp only [q₀_fn]; ring
  have hσ_d : ∀ x : ℝ, fderiv ℝ (id : ℝ → ℝ) x = ContinuousLinearMap.id ℝ ℝ :=
    fun x ↦ (hasFDerivAt_id (𝕜 := ℝ) x).fderiv
  have hr_deriv : ∀ q₁ : ℝ,
      fderiv ℝ (fun x ↦ discreteLCSLocalMomentumMinus σ Ld x q₁ 1) (q₀_fn (q₁, p₀)) 1 ≠ 0 := by
    intro q₁; let x₀ := q₀_fn (q₁, p₀)
    have hfun : (fun x : ℝ ↦ discreteLCSLocalMomentumMinus σ Ld x q₁ 1) =
        fun x ↦ Real.exp (-x) * (q₁ - x) := funext fun x ↦ by
      have hd₁ : DifferentiableAt ℝ (fun t ↦ Ld t q₁) x :=
        (hLd_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
      rw [discreteLCSLocalMomentumMinus_apply,
        discreteMomentumMinus_localConformalDiscreteLagrangian differentiableAt_id hd₁,
        smul_apply, smul_eq_mul, counterexampleLeft_momentumMinus, id_eq, mul_one]
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-x₀)) x₀ :=
      by simpa using (hasDerivAt_id' x₀).neg.exp
    have hm : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) * (q₁ - x))
        ((-Real.exp (-x₀)) * (q₁ - x₀ + 1)) x₀ := by
      convert hexp.mul ((hasDerivAt_id' x₀).const_sub q₁) using 1; ring
    rw [hfun, fderiv_real_apply_of_hasDerivAt hm, mul_one, show q₁ - x₀ = 1 by simp [x₀, q₀_fn, p₀]]
    exact mul_ne_zero (neg_ne_zero.mpr (Real.exp_pos _).ne') (by norm_num)
  have hq₀_diff : ∀ q₁ : ℝ, DifferentiableAt ℝ q₀_fn (q₁, p₀) := fun q₁ ↦ differentiableAt_fst.sub
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp (q₁, p₀) differentiableAt_snd)
  have hLd_diff : ∀ q₁ : ℝ, DifferentiableAt ℝ (Function.uncurry Ld) (q₀_fn (q₁, p₀), q₁) :=
    fun q₁ ↦ hLd_cd.differentiable (by simp) (q₀_fn (q₁, p₀), q₁)
  have hq₀p : ∀ q₁ : ℝ, fderiv ℝ (fun p ↦ q₀_fn (q₁, p)) p₀ δp₀ = -1 := fun q₁ ↦ by
    rw [show (fun p ↦ q₀_fn (q₁, p)) = fun p ↦ q₁ - ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) p
      from rfl, ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.const_sub q₁).fderiv]
    simp [δp₀]
  have hq₀q : ∀ q₁ : ℝ, fderiv ℝ (fun q ↦ q₀_fn (q, p₀)) q₁ 1 = 1 := fun q₁ ↦ by
    rw [show (fun q ↦ q₀_fn (q, p₀)) = fun q ↦ id q - p₀ 1 from rfl,
      ((hasFDerivAt_id (𝕜 := ℝ) q₁).sub_const (p₀ 1)).fderiv]; simp
  have hrep2 := fun k ↦ neg_fderiv_discreteLCSLeftHamiltonian_fst (hq₀_diff k)
    differentiableAt_id differentiableAt_id (hLd_diff k) (hmatch k p₀)
  have hrep1_2 := neg_fderiv_discreteLCSLeftHamiltonian_snd (hq₀_diff 2) differentiableAt_id
    differentiableAt_id (hLd_diff 2) (hmatch 2 p₀) δp₀
  refine ⟨contDiff_id, hLd_cd, counterexampleLeft_isRegular, hmatch, hr_deriv 1, hr_deriv 2,
    ?_, hrep2 1, ?_, ?_, hrep1_2, hrep2 2⟩
  · intro heq; dsimp only [σ, Ld] at heq; have h2 := hrep2 1; dsimp only [σ, Ld] at h2
    have h0_eq : q₀_fn (1, p₀) = 0 := by simp [q₀_fn, p₀]
    have hEv := DFunLike.congr_fun h2 1
    simp only [smul_apply, smul_eq_mul, sub_apply, add_apply, h0_eq, id_eq,
      show p₀ (0 : ℝ) = 0 by simp [p₀], mul_zero, zero_mul, add_zero, sub_zero,
      counterexampleLeft_momentumPlus, mul_one] at hEv
    have hL := DFunLike.congr_fun heq 1
    simp only [smul_apply, smul_eq_mul, sub_apply, h0_eq, id_eq, counterexampleLeft_momentumPlus,
      mul_one, sub_zero, zero_sub, ← hEv, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hL
    linarith [Real.add_one_lt_exp (one_ne_zero)]
  · dsimp only [σ]; have h1_eq : q₀_fn (2, p₀) = 1 := by simp [q₀_fn, p₀]; norm_num
    have hEv := hrep1_2; rw [hq₀p 2, h1_eq, show δp₀ 1 = 1 by simp [δp₀], hσ_d] at hEv
    rw [h1_eq, show δp₀ 1 = 1 by simp [δp₀]]
    simp only [ContinuousLinearMap.id_apply, id_eq] at hEv ⊢; linarith
  · intro heq; dsimp only [σ, Ld] at heq; have h2 := hrep2 2; dsimp only [σ, Ld] at h2
    have h1_eq : q₀_fn (2, p₀) = 1 := by simp [q₀_fn, p₀]; norm_num
    have hEv := DFunLike.congr_fun h2 1
    simp only [smul_apply, smul_eq_mul, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      h1_eq, id_eq, show p₀ 1 = 1 by simp [p₀], hq₀q 2, hσ_d, ContinuousLinearMap.id_apply,
      counterexampleLeft_momentumPlus, mul_one, show (2 : ℝ) - 1 = 1 by norm_num] at hEv
    have hL := DFunLike.congr_fun heq 1
    simp only [smul_apply, smul_eq_mul, sub_apply, h1_eq, id_eq, hσ_d,
      ContinuousLinearMap.id_apply, counterexampleLeft_momentumPlus, mul_one,
      show (1 : ℝ) - 2 = -1 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num] at hL
    have hz : discreteLCSLeftHamiltonian id (fun q₀ q₁ ↦ q₁ - q₀ - 1) q₀_fn (2, p₀) -
        fderiv ℝ (fun q ↦ discreteLCSLeftHamiltonian id (fun q₀ q₁ ↦ q₁ - q₀ - 1)
          q₀_fn (q, p₀)) 2 1 = 0 := by linarith
    rw [hz, mul_zero] at hL; linarith [Real.exp_pos 1]

end RefutationCounterexamples

end Papers.arxiv_2403_00312

end

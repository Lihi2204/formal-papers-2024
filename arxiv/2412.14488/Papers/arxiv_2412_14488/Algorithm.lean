module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, "A stochastic first-order method
   with multi-extrapolated momentum for highly smooth unconstrained optimization",
   arXiv:2412.14488, https://arxiv.org/abs/2412.14488. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.HighOrder.Taylor
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation

/-!
# Higher-Order Taylor Gradient Bound, SFOM Iterates, and Conditional Variance Tools

This module formalizes the foundational objects and lemmas for the stochastic first-order method
with multi-extrapolated momentum (`arXiv:2412.14488`, Sections 2, 3, and 5):

- Higher-order gradient representation `iteratedGrad` (`∇^r f(x)(h)^{r-1}`) on a real Hilbert
  space, its joint continuity under `ContDiff` (`continuous_iteratedGrad`), and the `p`-th order
  Taylor gradient remainder bound (`norm_grad_sub_taylor_le`, corresponding to `lem:pth-desc`, and
  its `p = 3` specialization `norm_grad_sub_taylor3_le`).
- Stochastic gradient oracle assumptions (`IsUnbiasedBoundedVar`, `IsMeanSquaredSmooth`).
- The concrete multi-extrapolated momentum algorithm iterates (`sfomIter`, `sfomX`, `sfomM`,
  `sfomZ`) from `alg:unf-sfom`, together with step-norm bounds, boundedness, adapted measurability
  wrt `sfomFiltration`, `L^2` integrability, and the one-step descent inequality
  (`sfom_descent_step`, corresponding to `lem:1-desc`).
- Conditional expectation Fubini lemmas for evaluating a stochastic gradient oracle at a
  filtration-measurable point with an independent next sample (`condExp_comp_indep_ae_eq`,
  `condExp_oracle_sub_grad_ae_eq`, `condExp_weighted_oracle_noise_sq_ae_le`).

## Main declarations

- `Papers.«arxiv-2412.14488».iteratedGrad`
- `Papers.«arxiv-2412.14488».continuous_iteratedGrad`
- `Papers.«arxiv-2412.14488».norm_grad_sub_taylor_le`
- `Papers.«arxiv-2412.14488».norm_grad_sub_taylor3_le`
- `Papers.«arxiv-2412.14488».IsUnbiasedBoundedVar`
- `Papers.«arxiv-2412.14488».IsMeanSquaredSmooth`
- `Papers.«arxiv-2412.14488».sfomIter`, `sfomX`, `sfomM`, `sfomZ`, `sfomFiltration`
- `Papers.«arxiv-2412.14488».sfom_descent_step`
- `Papers.«arxiv-2412.14488».condExp_comp_indep_ae_eq`
- `Papers.«arxiv-2412.14488».condExp_oracle_sub_grad_ae_eq`
- `Papers.«arxiv-2412.14488».condExp_weighted_oracle_noise_sq_ae_le`

## Source correspondence

- `\label{asp:basic}`, `\label{est-unbias-varbd}`: `IsUnbiasedBoundedVar` (together with
  `TauCeti.HasLipschitzGrad` for gradient Lipschitzness).
- `\label{asp:ave-smt}`: `IsMeanSquaredSmooth`.
- `\label{asp:pth-smth}`, `\label{lem:pth-desc}` (`\label{ineq:pth-desc}`, `\label{ineq:3rd-desc}`):
  `iteratedGrad`, `norm_grad_sub_taylor_le`, `norm_grad_sub_taylor3_le`.
- `\label{alg:unf-sfom}` (`\label{update-zk}`, `\label{update-mk}`, `\label{update-xk}`):
  `sfomIter`, `sfomX`, `sfomM`, `sfomZ`, `sfomFiltration`.
- `\label{lem:1-desc}` (`\label{ineq:1st-desc-1}`): `sfom_descent_step`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_14488

/-! ### Section 1: Higher-Order Gradient Representation and `lem:pth-desc` -/

section HigherOrderGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Higher-order gradient vector `∇^r f(x)(h)^{r-1}` defined by Riesz representation of
`u ↦ D^r f(x)[u, h, …, h]` on a real Hilbert space (and `0` for `r = 0`). -/
noncomputable def iteratedGrad (f : E → ℝ) (r : ℕ) (x h : E) : E :=
  match r with
  | 0 => 0
  | m + 1 =>
    (InnerProductSpace.toDual ℝ E).symm
      ((iteratedFDeriv ℝ (m + 1) f x).toContinuousLinearMap (fun _ : Fin (m + 1) ↦ h) 0)

/-- Zero-th order `iteratedGrad` is identically `0`. -/
theorem iteratedGrad_zero (f : E → ℝ) (x h : E) : iteratedGrad f 0 x h = 0 := rfl

/-- Defining inner-product identity for `iteratedGrad f r x h` when `1 ≤ r`. -/
theorem inner_iteratedGrad (f : E → ℝ) {r : ℕ} (hr : 1 ≤ r) (x h u : E) :
    ⟪iteratedGrad f r x h, u⟫ =
      iteratedFDeriv ℝ r f x (Function.update (fun _ : Fin r ↦ h) ⟨0, hr⟩ u) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  simp only [iteratedGrad, InnerProductSpace.toDual_symm_apply]
  rfl

/-- For a differentiable function with gradient `gradf x`, `iteratedGrad f 1 x h = gradf x`. -/
theorem iteratedGrad_one_eq {f : E → ℝ} {gradf : E → E} {x : E}
    (hf : HasFDerivAt f (innerSL ℝ (gradf x)) x) (h : E) :
    iteratedGrad f 1 x h = gradf x := by
  apply ext_inner_right ℝ
  intro u
  rw [inner_iteratedGrad f le_rfl x h u, iteratedFDeriv_one_apply, hf.fderiv, innerSL_apply_apply]
  have hfun : Function.update (fun _ : Fin 1 ↦ h) ⟨0, Nat.zero_lt_one⟩ u = fun _ : Fin 1 ↦ u := by
    ext i; fin_cases i; simp
  rw [hfun]

/-- Taylor gradient remainder bound (`lem:pth-desc`): if `f` is `C^p` (`p ≥ 2`) with
`L_p`-Lipschitz `p`-th iterated Fréchet derivative and gradient `gradf`, then
`‖gradf y - ∑ r ∈ Icc 1 p, (1 / (r - 1)!) • ∇^r f(x)(y - x)^{r-1}‖ ≤ (L_p / p!) * ‖y - x‖^p`. -/
theorem norm_grad_sub_taylor_le {f : E → ℝ} {gradf : E → E} {p : ℕ} (hp : 2 ≤ p) {L_p : ℝ}
    (hcd : ContDiff ℝ p f) (hlip : Optimization.HasLipschitzIteratedFDeriv f p L_p)
    (hgrad : ∀ z : E, HasFDerivAt f (innerSL ℝ (gradf z)) z) (x y : E) :
    ‖gradf y -
        ∑ r ∈ Finset.Icc 1 p,
          (1 / (((r - 1).factorial : ℕ) : ℝ)) • iteratedGrad f r x (y - x)‖ ≤
      (L_p / (p.factorial : ℝ)) * ‖y - x‖ ^ p := by
  let gPhi : E := ∑ r ∈ Finset.Icc 1 p,
    (1 / (((r - 1).factorial : ℕ) : ℝ)) • iteratedGrad f r x (y - x)
  have hhasPhi : HasFDerivAt (fun w ↦ Optimization.highOrderTaylorPoly f p x w)
      (innerSL ℝ gPhi) y := by
    have hraw := Optimization.hasFDerivAt_highOrderTaylorPoly (g := f) (p := p) (z := x)
      hcd.contDiffAt y
    have hlin : (∑ j ∈ Finset.range p, (1 / (j.factorial : ℝ)) •
        ((iteratedFDeriv ℝ (j + 1) f x).toContinuousLinearMap
          (fun _ : Fin (j + 1) ↦ y - x) 0)) = innerSL ℝ gPhi := by
      ext u
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply, smul_eq_mul,
        innerSL_apply_apply, gPhi]
      rw [sum_inner]
      refine Finset.sum_nbij' (· + 1) (· - 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact Finset.mem_range.mpr (by omega))
        (fun j _ ↦ by omega)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hr; omega)
        (fun j _ ↦ by
          rw [Nat.add_sub_cancel, inner_smul_left, RCLike.conj_to_real,
            inner_iteratedGrad f (Nat.succ_pos j) x (y - x) u]
          rfl)
    rwa [hlin] at hraw
  exact hlip.norm_sub_grad_le (by omega) hcd (hgrad y) hhasPhi

/-- Third-order specialization of `norm_grad_sub_taylor_le` (`ineq:3rd-desc`). -/
theorem norm_grad_sub_taylor3_le {f : E → ℝ} {gradf : E → E} {L_3 : ℝ}
    (hcd : ContDiff ℝ 3 f) (hlip : Optimization.HasLipschitzIteratedFDeriv f 3 L_3)
    (hgrad : ∀ z : E, HasFDerivAt f (innerSL ℝ (gradf z)) z) (x y : E) :
    ‖gradf y - gradf x - iteratedGrad f 2 x (y - x) -
        (1 / 2 : ℝ) • iteratedGrad f 3 x (y - x)‖ ≤
      (L_3 / 6) * ‖y - x‖ ^ 3 := by
  have h := norm_grad_sub_taylor_le (by norm_num : 2 ≤ 3) hcd hlip hgrad x y
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have h1 : iteratedGrad f 1 x (y - x) = gradf x := iteratedGrad_one_eq (hgrad x) (y - x)
  have hsum : ∑ r ∈ Finset.Icc 1 3,
      (1 / (((r - 1).factorial : ℕ) : ℝ)) • iteratedGrad f r x (y - x) =
      gradf x + iteratedGrad f 2 x (y - x) + (1 / 2 : ℝ) • iteratedGrad f 3 x (y - x) := by
    rw [hIcc]
    simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
      div_one, one_smul, Nat.reduceEqDiff, Finset.sum_singleton, Nat.reduceSub, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, h1]
    abel
  rw [hsum, show gradf y - (gradf x + iteratedGrad f 2 x (y - x) +
      (1 / 2 : ℝ) • iteratedGrad f 3 x (y - x)) =
      gradf y - gradf x - iteratedGrad f 2 x (y - x) -
      (1 / 2 : ℝ) • iteratedGrad f 3 x (y - x) by abel] at h
  simpa [Nat.factorial] using h

/-- For a `C^r` function `f` (`1 ≤ r`), `(x, h) ↦ iteratedGrad f r x h` is jointly continuous on
`E × E`. -/
theorem continuous_iteratedGrad {f : E → ℝ} {r : ℕ} (hr : 1 ≤ r) (hcd : ContDiff ℝ r f) :
    Continuous (fun p : E × E ↦ iteratedGrad f r p.1 p.2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  simp only [iteratedGrad]
  refine (InnerProductSpace.toDual ℝ E).symm.continuous.comp ?_
  have hcont_df : Continuous (fun x : E ↦ iteratedFDeriv ℝ (m + 1) f x) :=
    hcd.continuous_iteratedFDeriv le_rfl
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, h₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let L : E → ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ E) ℝ :=
    fun x ↦ iteratedFDeriv ℝ (m + 1) f x
  let C₀ : ℝ := max (‖h₀‖ + 1) 1
  have hC₀ : 1 ≤ C₀ := le_max_right _ _
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  let K : ℝ := (‖L x₀‖ + 1) * ((m : ℝ) + 1) * C₀ ^ m
  have hK : 0 < K := by positivity
  let δ₂ : ℝ := min 1 (ε / (2 * K))
  have hδ₂ : 0 < δ₂ := by positivity
  have hcontL := Metric.continuousAt_iff.mp (hcont_df.continuousAt (x := x₀))
    (ε / (3 * C₀ ^ m)) (by positivity)
  obtain ⟨δ₁, hδ₁, hL⟩ := hcontL
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨x, h⟩ hp
  rw [Prod.dist_eq, max_lt_iff] at hp
  have hx : dist x x₀ < δ₁ := lt_of_lt_of_le hp.1 (min_le_left _ _)
  have hh : dist h h₀ < δ₂ := lt_of_lt_of_le hp.2 (min_le_right _ _)
  have hh1 : ‖h - h₀‖ < 1 := (dist_eq_norm h h₀ ▸ hh).trans_le (min_le_left _ _)
  have hhC : ‖h‖ ≤ C₀ := by
    calc ‖h‖ = ‖(h - h₀) + h₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖h - h₀‖ + ‖h₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖h₀‖ := add_le_add hh1.le le_rfl
      _ ≤ C₀ := by rw [add_comm]; exact le_max_left _ _
  have hh₀C : ‖h₀‖ ≤ C₀ := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have hLdiff : ‖L x - L x₀‖ < ε / (3 * C₀ ^ m) := by
    simpa [dist_eq_norm] using hL hx
  have h1 : ‖L x - L x₀‖ * C₀ ^ m < ε / 3 := by
    calc ‖L x - L x₀‖ * C₀ ^ m
        < (ε / (3 * C₀ ^ m)) * C₀ ^ m := mul_lt_mul_of_pos_right hLdiff (by positivity)
      _ = ε / 3 := by field_simp [(pow_pos hC₀_pos m).ne']
  have h2 : K * ‖h - h₀‖ < ε / 2 := by
    have hh' : ‖h - h₀‖ < ε / (2 * K) :=
      (dist_eq_norm h h₀ ▸ hh).trans_le (min_le_right _ _)
    calc K * ‖h - h₀‖ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hh' hK
      _ = ε / 2 := by field_simp [hK.ne']
  let M : ℝ := ‖L x - L x₀‖ * C₀ ^ m + K * ‖h - h₀‖
  have hM_nonneg : 0 ≤ M := by positivity
  have hM_lt : M < ε := by dsimp [M]; linarith
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ hM_nonneg fun u ↦ ?_) hM_lt
  simp only [sub_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply]
  have hsplit : (L x) (Function.update (fun _ ↦ h) 0 u) -
      (L x₀) (Function.update (fun _ ↦ h₀) 0 u) =
      ((L x - L x₀) (Function.update (fun _ ↦ h) 0 u)) +
        ((L x₀).curryLeft u (fun _ ↦ h) - (L x₀).curryLeft u (fun _ ↦ h₀)) := by
    simp only [sub_apply, ContinuousMultilinearMap.curryLeft_apply]
    have hupd : ∀ v : E, Function.update (fun _ : Fin (m + 1) ↦ v) 0 u =
        Fin.cons u (fun _ : Fin m ↦ v) := fun v ↦ by
      ext i; refine Fin.cases (by simp) (fun j ↦ by simp [Fin.cons_succ]) i
    rw [hupd h, hupd h₀]
    ring
  rw [hsplit]
  have hterm1 : ‖(L x - L x₀) (Function.update (fun _ ↦ h) 0 u)‖ ≤
      ‖L x - L x₀‖ * C₀ ^ m * ‖u‖ := by
    refine ((L x - L x₀).le_opNorm _).trans ?_
    rw [Fin.prod_univ_succ, Function.update_self]
    have hprod : ∏ i : Fin m, ‖Function.update (fun _ : Fin (m + 1) ↦ h) 0 u i.succ‖ ≤
        C₀ ^ m := by
      calc ∏ i : Fin m, ‖Function.update (fun _ : Fin (m + 1) ↦ h) 0 u i.succ‖
          = ∏ _i : Fin m, ‖h‖ := Finset.prod_congr rfl fun i _ ↦ by simp
        _ = ‖h‖ ^ m := by simp
        _ ≤ C₀ ^ m := pow_le_pow_left₀ (norm_nonneg _) hhC m
    calc ‖L x - L x₀‖ * (‖u‖ * ∏ i : Fin m, ‖Function.update (fun _ ↦ h) 0 u i.succ‖)
        ≤ ‖L x - L x₀‖ * (‖u‖ * C₀ ^ m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖L x - L x₀‖ * C₀ ^ m * ‖u‖ := by ring
  have hterm2 : ‖(L x₀).curryLeft u (fun _ ↦ h) - (L x₀).curryLeft u (fun _ ↦ h₀)‖ ≤
      K * ‖h - h₀‖ * ‖u‖ := by
    by_cases hm0 : m = 0
    · subst hm0
      rw [Subsingleton.elim (fun _ : Fin 0 ↦ h) (fun _ : Fin 0 ↦ h₀), sub_self, norm_zero]
      positivity
    · have hdiff := ((L x₀).curryLeft u).norm_image_sub_le (fun _ ↦ h) (fun _ ↦ h₀)
      have hcur : ‖(L x₀).curryLeft u‖ ≤ ‖L x₀‖ * ‖u‖ := by
        simpa using ((L x₀).curryLeft).le_opNorm u
      have hmax : max ‖fun _ : Fin m ↦ h‖ ‖fun _ : Fin m ↦ h₀‖ ≤ C₀ := by
        refine max_le ((pi_norm_le_iff_of_nonneg hC₀_pos.le).mpr fun _ ↦ hhC)
          ((pi_norm_le_iff_of_nonneg hC₀_pos.le).mpr fun _ ↦ hh₀C)
      have hpi : ‖(fun _ : Fin m ↦ h) - (fun _ : Fin m ↦ h₀)‖ ≤ ‖h - h₀‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ ↦ le_rfl
      have hpow_le : max ‖fun _ : Fin m ↦ h‖ ‖fun _ : Fin m ↦ h₀‖ ^ (m - 1) ≤ C₀ ^ m :=
        (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax _).trans
          (pow_le_pow_right₀ hC₀ (Nat.sub_le m 1))
      calc ‖(L x₀).curryLeft u (fun _ ↦ h) - (L x₀).curryLeft u (fun _ ↦ h₀)‖
          ≤ ‖(L x₀).curryLeft u‖ * Fintype.card (Fin m) *
              max ‖fun _ : Fin m ↦ h‖ ‖fun _ : Fin m ↦ h₀‖ ^ (Fintype.card (Fin m) - 1) *
              ‖(fun _ : Fin m ↦ h) - (fun _ : Fin m ↦ h₀)‖ := hdiff
        _ ≤ (‖L x₀‖ * ‖u‖) * (m : ℝ) * C₀ ^ m * ‖h - h₀‖ := by
            rw [Fintype.card_fin]
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hcur (by positivity))
              hpow_le (by positivity) (by positivity)) hpi (norm_nonneg _) (by positivity)
        _ ≤ K * ‖h - h₀‖ * ‖u‖ := by
            have : ‖L x₀‖ * (m : ℝ) ≤ (‖L x₀‖ + 1) * ((m : ℝ) + 1) := by
              nlinarith [norm_nonneg (L x₀)]
            calc (‖L x₀‖ * ‖u‖) * (m : ℝ) * C₀ ^ m * ‖h - h₀‖
                = (‖L x₀‖ * (m : ℝ)) * (C₀ ^ m * ‖h - h₀‖ * ‖u‖) := by ring
              _ ≤ ((‖L x₀‖ + 1) * ((m : ℝ) + 1)) * (C₀ ^ m * ‖h - h₀‖ * ‖u‖) :=
                  mul_le_mul_of_nonneg_right this (by positivity)
              _ = K * ‖h - h₀‖ * ‖u‖ := by dsimp [K]; ring
  calc ‖((L x - L x₀) (Function.update (fun _ ↦ h) 0 u)) +
          ((L x₀).curryLeft u (fun _ ↦ h) - (L x₀).curryLeft u (fun _ ↦ h₀))‖
      ≤ ‖(L x - L x₀) (Function.update (fun _ ↦ h) 0 u)‖ +
          ‖(L x₀).curryLeft u (fun _ ↦ h) - (L x₀).curryLeft u (fun _ ↦ h₀)‖ := norm_add_le _ _
    _ ≤ ‖L x - L x₀‖ * C₀ ^ m * ‖u‖ + K * ‖h - h₀‖ * ‖u‖ := add_le_add hterm1 hterm2
    _ = M * ‖u‖ := by dsimp [M]; ring

end HigherOrderGrad

/-! ### Section 2: Stochastic Gradient Oracle Assumptions -/

section OracleAssumptions

variable {E Ξ : Type*} [NormedAddCommGroup E] [MeasurableSpace Ξ]

/-- Assumption `asp:basic`(c): `G : E → Ξ → E` is an unbiased stochastic gradient estimator for
`gradf` under `ν` with second-moment variance bounded by `σ ^ 2` (`0 < σ`), and `G x ∈ L^2(ν)` for
every `x`. -/
def IsUnbiasedBoundedVar [NormedSpace ℝ E] (G : E → Ξ → E) (gradf : E → E) (ν : Measure Ξ)
    (σ : ℝ) : Prop :=
  0 < σ ∧ (∀ x, MemLp (G x) 2 ν) ∧ (∀ x, ∫ s, G x s ∂ν = gradf x) ∧
    (∀ x, ∫ s, ‖G x s - gradf x‖ ^ 2 ∂ν ≤ σ ^ 2)

/-- Definitional equality for `IsUnbiasedBoundedVar`. -/
theorem isUnbiasedBoundedVar_def [NormedSpace ℝ E] (G : E → Ξ → E) (gradf : E → E) (ν : Measure Ξ)
    (σ : ℝ) :
    IsUnbiasedBoundedVar G gradf ν σ =
      (0 < σ ∧ (∀ x, MemLp (G x) 2 ν) ∧ (∀ x, ∫ s, G x s ∂ν = gradf x) ∧
        (∀ x, ∫ s, ‖G x s - gradf x‖ ^ 2 ∂ν ≤ σ ^ 2)) := rfl

@[simp, grind =]
theorem isUnbiasedBoundedVar_iff [NormedSpace ℝ E] (G : E → Ξ → E) (gradf : E → E) (ν : Measure Ξ)
    (σ : ℝ) :
    IsUnbiasedBoundedVar G gradf ν σ ↔
      0 < σ ∧ (∀ x, MemLp (G x) 2 ν) ∧ (∀ x, ∫ s, G x s ∂ν = gradf x) ∧
        (∀ x, ∫ s, ‖G x s - gradf x‖ ^ 2 ∂ν ≤ σ ^ 2) := Iff.rfl

/-- Positivity of the variance bound `σ` in `IsUnbiasedBoundedVar`. -/
theorem IsUnbiasedBoundedVar.sigma_pos [NormedSpace ℝ E] {G : E → Ξ → E} {gradf : E → E}
    {ν : Measure Ξ} {σ : ℝ} (h : IsUnbiasedBoundedVar G gradf ν σ) : 0 < σ := h.1

/-- Square-integrability `G x ∈ L^2(ν)` in `IsUnbiasedBoundedVar`. -/
theorem IsUnbiasedBoundedVar.memLp [NormedSpace ℝ E] {G : E → Ξ → E} {gradf : E → E}
    {ν : Measure Ξ} {σ : ℝ} (h : IsUnbiasedBoundedVar G gradf ν σ) (x : E) : MemLp (G x) 2 ν :=
  h.2.1 x

/-- Bochner integrability of `G x` under a probability measure `ν`. -/
theorem IsUnbiasedBoundedVar.integrable [NormedSpace ℝ E] {G : E → Ξ → E} {gradf : E → E}
    {ν : Measure Ξ} {σ : ℝ} [IsProbabilityMeasure ν] (h : IsUnbiasedBoundedVar G gradf ν σ)
    (x : E) : Integrable (G x) ν :=
  (h.memLp x).integrable one_le_two

/-- Unbiasedness `∫ s, G x s ∂ν = gradf x` in `IsUnbiasedBoundedVar`. -/
theorem IsUnbiasedBoundedVar.integral_eq [NormedSpace ℝ E] {G : E → Ξ → E} {gradf : E → E}
    {ν : Measure Ξ} {σ : ℝ} (h : IsUnbiasedBoundedVar G gradf ν σ) (x : E) :
    ∫ s, G x s ∂ν = gradf x := h.2.2.1 x

/-- Second-moment variance bound in `IsUnbiasedBoundedVar`. -/
theorem IsUnbiasedBoundedVar.variance_le [NormedSpace ℝ E] {G : E → Ξ → E} {gradf : E → E}
    {ν : Measure Ξ} {σ : ℝ} (h : IsUnbiasedBoundedVar G gradf ν σ) (x : E) :
    ∫ s, ‖G x s - gradf x‖ ^ 2 ∂ν ≤ σ ^ 2 := h.2.2.2 x

/-- Mean-squared smoothness condition `asp:ave-smt`: `0 < L`, `G y - G x ∈ L^2(ν)`, and
`∫ s, ‖G y s - G x s‖ ^ 2 ∂ν ≤ L ^ 2 * ‖y - x‖ ^ 2` for all `x, y : E`. -/
def IsMeanSquaredSmooth (G : E → Ξ → E) (ν : Measure Ξ) (L : ℝ) : Prop :=
  0 < L ∧ ∀ x y : E, Integrable (fun s ↦ ‖G y s - G x s‖ ^ 2) ν ∧
    ∫ s, ‖G y s - G x s‖ ^ 2 ∂ν ≤ L ^ 2 * ‖y - x‖ ^ 2

/-- Definitional equality for `IsMeanSquaredSmooth`. -/
theorem isMeanSquaredSmooth_def (G : E → Ξ → E) (ν : Measure Ξ) (L : ℝ) :
    IsMeanSquaredSmooth G ν L =
      (0 < L ∧ ∀ x y : E, Integrable (fun s ↦ ‖G y s - G x s‖ ^ 2) ν ∧
        ∫ s, ‖G y s - G x s‖ ^ 2 ∂ν ≤ L ^ 2 * ‖y - x‖ ^ 2) := rfl

@[simp, grind =]
theorem isMeanSquaredSmooth_iff (G : E → Ξ → E) (ν : Measure Ξ) (L : ℝ) :
    IsMeanSquaredSmooth G ν L ↔
      0 < L ∧ ∀ x y : E, Integrable (fun s ↦ ‖G y s - G x s‖ ^ 2) ν ∧
        ∫ s, ‖G y s - G x s‖ ^ 2 ∂ν ≤ L ^ 2 * ‖y - x‖ ^ 2 := Iff.rfl

end OracleAssumptions

/-! ### Section 3: Multi-Extrapolated Momentum (`alg:unf-sfom`) and Descent (`lem:1-desc`) -/

section AlgorithmIterates

variable {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Joint recursion producing `(x^k(ω), m^k(ω))` for the multi-extrapolated momentum algorithm
(`alg:unf-sfom`). At `k = 0`, `x^0 = x0` and `m^0 = ∑ t : Fin q, (1 / q) • G x0 (ξ 0 ω)` (which
equals `G x0 (ξ 0 ω)` when `0 < q`). At step `k + 1`, `x^{k+1} = x^k - η_k • (‖m^k‖⁻¹ • m^k)`,
`z^{k+1,t} = x^{k+1} + ((1 - γ_{k,t}) / γ_{k,t}) • (x^{k+1} - x^k)`, and
`m^{k+1} = (1 - ∑ t, θ_{k,t}) • m^k + ∑ t, θ_{k,t} • G z^{k+1,t} (ξ (k + 1) ω)`. -/
noncomputable def sfomIter (G : E → Ξ → E) (x0 : E) (q : ℕ) (η : ℕ → ℝ)
    (γ θ : ℕ → Fin q → ℝ) (ξ : ℕ → Ω → Ξ) : ℕ → Ω → E × E
  | 0, ω => (x0, ∑ _t : Fin q, (1 / (q : ℝ)) • G x0 (ξ 0 ω))
  | k + 1, ω =>
    let prev := sfomIter G x0 q η γ θ ξ k ω
    let xNext : E := prev.1 - η k • (‖prev.2‖⁻¹ • prev.2)
    let zNext : Fin q → E := fun t ↦ xNext + ((1 - γ k t) / γ k t) • (xNext - prev.1)
    let mNext : E :=
      (1 - ∑ t : Fin q, θ k t) • prev.2 + ∑ t : Fin q, θ k t • G (zNext t) (ξ (k + 1) ω)
    (xNext, mNext)

/-- Iterate sequence `x^k` of the multi-extrapolated momentum algorithm (`alg:unf-sfom`). -/
noncomputable def sfomX (G : E → Ξ → E) (x0 : E) (q : ℕ) (η : ℕ → ℝ)
    (γ θ : ℕ → Fin q → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) : E :=
  (sfomIter G x0 q η γ θ ξ k ω).1

/-- Momentum estimator sequence `m^k` of the multi-extrapolated momentum algorithm
(`alg:unf-sfom`). -/
noncomputable def sfomM (G : E → Ξ → E) (x0 : E) (q : ℕ) (η : ℕ → ℝ)
    (γ θ : ℕ → Fin q → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) : E :=
  (sfomIter G x0 q η γ θ ξ k ω).2

/-- Extrapolated evaluation points `z^{k,t}` of the multi-extrapolated momentum algorithm
(`alg:unf-sfom`). -/
noncomputable def sfomZ (G : E → Ξ → E) (x0 : E) (q : ℕ) (η : ℕ → ℝ)
    (γ θ : ℕ → Fin q → ℝ) (ξ : ℕ → Ω → Ξ) : ℕ → Fin q → Ω → E
  | 0, _, _ => x0
  | k + 1, t, ω =>
    sfomX G x0 q η γ θ ξ (k + 1) ω +
      ((1 - γ k t) / γ k t) • (sfomX G x0 q η γ θ ξ (k + 1) ω - sfomX G x0 q η γ θ ξ k ω)

@[simp]
theorem sfomX_zero (G : E → Ξ → E) (x0 : E) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → Fin q → ℝ)
    (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    sfomX G x0 q η γ θ ξ 0 ω = x0 := rfl

/-- At `k = 0` with `0 < q`, `sfomM` reduces to `G x0 (ξ 0 ω)`. -/
theorem sfomM_zero {G : E → Ξ → E} {x0 : E} {q : ℕ} (hq : 0 < q) (η : ℕ → ℝ)
    (γ θ : ℕ → Fin q → ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    sfomM G x0 q η γ θ ξ 0 ω = G x0 (ξ 0 ω) := by
  simp only [sfomM, sfomIter, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div, mul_inv_cancel₀ hq_ne, one_smul]

/-- Normalized momentum update formula for `sfomX` at step `k + 1` (`update-xk`). -/
theorem sfomX_succ (G : E → Ξ → E) (x0 : E) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → Fin q → ℝ)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    sfomX G x0 q η γ θ ξ (k + 1) ω =
      sfomX G x0 q η γ θ ξ k ω - η k • (‖sfomM G x0 q η γ θ ξ k ω‖⁻¹ •
        sfomM G x0 q η γ θ ξ k ω) := rfl

/-- Multi-extrapolated momentum update formula for `sfomM` at step `k + 1` (`update-mk`). -/
theorem sfomM_succ (G : E → Ξ → E) (x0 : E) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → Fin q → ℝ)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    sfomM G x0 q η γ θ ξ (k + 1) ω =
      (1 - ∑ t : Fin q, θ k t) • sfomM G x0 q η γ θ ξ k ω +
        ∑ t : Fin q, θ k t • G (sfomZ G x0 q η γ θ ξ (k + 1) t ω) (ξ (k + 1) ω) := rfl

/-- Extrapolation relation `z^{k+1,t} - x^k = (γ_{k,t})⁻¹ • (x^{k+1} - x^k)`. -/
theorem sfomZ_succ_sub_eq {G : E → Ξ → E} {x0 : E} {q : ℕ} {η : ℕ → ℝ}
    {γ θ : ℕ → Fin q → ℝ} {ξ : ℕ → Ω → Ξ} (k : ℕ) {t : Fin q} (hγ : γ k t ≠ 0) (ω : Ω) :
    sfomZ G x0 q η γ θ ξ (k + 1) t ω - sfomX G x0 q η γ θ ξ k ω =
      (γ k t)⁻¹ • (sfomX G x0 q η γ θ ξ (k + 1) ω - sfomX G x0 q η γ θ ξ k ω) := by
  simp only [sfomZ]
  have heq : sfomX G x0 q η γ θ ξ (k + 1) ω +
      ((1 - γ k t) / γ k t) • (sfomX G x0 q η γ θ ξ (k + 1) ω - sfomX G x0 q η γ θ ξ k ω) -
      sfomX G x0 q η γ θ ξ k ω =
      (1 + (1 - γ k t) / γ k t) •
        (sfomX G x0 q η γ θ ξ (k + 1) ω - sfomX G x0 q η γ θ ξ k ω) := by
    rw [add_smul, one_smul]; abel
  rw [heq]
  congr 1
  field_simp [hγ]
  ring

/-- One-step iterate displacement bound `‖x^{k+1} - x^k‖ ≤ η_k`. -/
theorem norm_sfomX_succ_sub_le (G : E → Ξ → E) (x0 : E) (q : ℕ) {η : ℕ → ℝ}
    (hη : ∀ k, 0 < η k) (γ θ : ℕ → Fin q → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    ‖sfomX G x0 q η γ θ ξ (k + 1) ω - sfomX G x0 q η γ θ ξ k ω‖ ≤ η k := by
  rw [sfomX_succ, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (hη k).le]
  by_cases hm : sfomM G x0 q η γ θ ξ k ω = 0
  · simp [hm, (hη k).le]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm), mul_one]

/-- Extrapolated step displacement bound `‖z^{k+1,t} - x^k‖ ≤ η_k / γ_{k,t}`. -/
theorem norm_sfomZ_succ_sub_le (G : E → Ξ → E) (x0 : E) (q : ℕ) {η : ℕ → ℝ}
    (hη : ∀ k, 0 < η k) {γ : ℕ → Fin q → ℝ} (hγ : ∀ k t, 0 < γ k t) (θ : ℕ → Fin q → ℝ)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (t : Fin q) (ω : Ω) :
    ‖sfomZ G x0 q η γ θ ξ (k + 1) t ω - sfomX G x0 q η γ θ ξ k ω‖ ≤ η k / γ k t := by
  rw [sfomZ_succ_sub_eq k (hγ k t).ne' ω, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
    (hγ k t).le), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_sfomX_succ_sub_le G x0 q hη γ θ ξ k ω) (hγ k t).le

/-- Deterministic cumulative bound `‖x^k - x^0‖ ≤ ∑_{j < k} η_j`. -/
theorem norm_sfomX_sub_x0_le (G : E → Ξ → E) (x0 : E) (q : ℕ) {η : ℕ → ℝ}
    (hη : ∀ k, 0 < η k) (γ θ : ℕ → Fin q → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    ‖sfomX G x0 q η γ θ ξ k ω - x0‖ ≤ ∑ j ∈ Finset.range k, η j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    calc ‖sfomX G x0 q η γ θ ξ (k + 1) ω - x0‖
        = ‖(sfomX G x0 q η γ θ ξ (k + 1) ω - sfomX G x0 q η γ θ ξ k ω) +
            (sfomX G x0 q η γ θ ξ k ω - x0)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖sfomX G x0 q η γ θ ξ (k + 1) ω - sfomX G x0 q η γ θ ξ k ω‖ +
            ‖sfomX G x0 q η γ θ ξ k ω - x0‖ := norm_add_le _ _
      _ ≤ η k + ∑ j ∈ Finset.range k, η j :=
          add_le_add (norm_sfomX_succ_sub_le G x0 q hη γ θ ξ k ω) ih
      _ = ∑ j ∈ Finset.range k, η j + η k := add_comm _ _

/-- One-step descent inequality for the multi-extrapolated momentum algorithm
(`lem:1-desc`, `ineq:1st-desc-1`). -/
theorem sfom_descent_step {f : E → ℝ} {gradf : E → E} {L_1 : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_1 f gradf) (G : E → Ξ → E) (x0 : E) (q : ℕ)
    {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (γ θ : ℕ → Fin q → ℝ) (ξ : ℕ → Ω → Ξ)
    (k : ℕ) (ω : Ω) :
    f (sfomX G x0 q η γ θ ξ (k + 1) ω) ≤
      f (sfomX G x0 q η γ θ ξ k ω) - η k * ‖gradf (sfomX G x0 q η γ θ ξ k ω)‖ +
        2 * η k * ‖gradf (sfomX G x0 q η γ θ ξ k ω) - sfomM G x0 q η γ θ ξ k ω‖ +
        (L_1 / 2) * (η k) ^ 2 := by
  set xk := sfomX G x0 q η γ θ ξ k ω
  set xk1 := sfomX G x0 q η γ θ ξ (k + 1) ω
  set mk := sfomM G x0 q η γ θ ξ k ω
  have h1 := hf.apply_le_add_inner_add_div_norm_sq xk xk1
  have hdiff_norm : ‖xk1 - xk‖ ≤ η k := norm_sfomX_succ_sub_le G x0 q hη γ θ ξ k ω
  have hnorm_sq : (L_1 / 2) * ‖xk1 - xk‖ ^ 2 ≤ (L_1 / 2) * (η k) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2)
      (div_nonneg hf.nonneg (by norm_num))
  have hinner_mk : ⟪mk, xk1 - xk⟫ = -η k * ‖mk‖ := by
    have hx : xk1 - xk = -η k • (‖mk‖⁻¹ • mk) := by
      simp only [xk1, xk, mk, sfomX_succ, sub_sub_cancel_left, neg_smul]
    rw [hx, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    by_cases hm : mk = 0
    · simp [hm]
    · have hmn : ‖mk‖ ≠ 0 := norm_ne_zero_iff.mpr hm
      field_simp [hmn]
  have hcs : ⟪gradf xk - mk, xk1 - xk⟫ ≤ η k * ‖gradf xk - mk‖ := by
    calc ⟪gradf xk - mk, xk1 - xk⟫
        ≤ ‖gradf xk - mk‖ * ‖xk1 - xk‖ := real_inner_le_norm _ _
      _ ≤ ‖gradf xk - mk‖ * η k := mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg _)
      _ = η k * ‖gradf xk - mk‖ := mul_comm _ _
  have htri : ‖gradf xk‖ ≤ ‖mk‖ + ‖gradf xk - mk‖ := by
    calc ‖gradf xk‖ = ‖mk + (gradf xk - mk)‖ := by rw [add_sub_cancel]
      _ ≤ ‖mk‖ + ‖gradf xk - mk‖ := norm_add_le _ _
  have hsplit : ⟪gradf xk, xk1 - xk⟫ = ⟪mk, xk1 - xk⟫ + ⟪gradf xk - mk, xk1 - xk⟫ := by
    rw [← inner_add_left, add_sub_cancel]
  have hneg_mk : -η k * ‖mk‖ ≤ -η k * ‖gradf xk‖ + η k * ‖gradf xk - mk‖ := by
    nlinarith [(hη k).le]
  linarith

end AlgorithmIterates

/-! ### Section 4: Adapted Measurability, `L^2` Bounds, and Conditional Expectation Fubini -/

section CondExpIndep

/-- Conditional expectation Fubini identity: if `Z` is `m`-measurable, `X` is independent of `m`
with law `ν`, and `F : E → Ξ → β` is jointly measurable and `μ`-integrable on `ω ↦ F (Z ω) (X ω)`,
then `μ[fun ω ↦ F (Z ω) (X ω) | m] =ᵐ[μ] fun ω ↦ ∫ s, F (Z ω) s ∂ν`. -/
theorem condExp_comp_indep_ae_eq {E Ω Ξ β : Type*} [MeasurableSpace E] [MeasurableSpace Ξ]
    [NormedAddCommGroup β] [NormedSpace ℝ β] [CompleteSpace β]
    [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] (hm : m ≤ mΩ) {Z : Ω → E} {X : Ω → Ξ}
    (hZ : Measurable[m] Z) (hX : Measurable X) (hX_law : Measure.map X μ = ν)
    (hind : Indep m (MeasurableSpace.comap X inferInstance) μ) {F : E → Ξ → β}
    (hF_meas : Measurable (Function.uncurry F)) (hF_int : Integrable (fun ω ↦ F (Z ω) (X ω)) μ) :
    μ[fun ω ↦ F (Z ω) (X ω) | m] =ᵐ[μ] fun ω ↦ ∫ s, F (Z ω) s ∂ν := by
  have hZ_mΩ : Measurable Z := hZ.mono hm le_rfl
  have hRHS_meas : StronglyMeasurable[m] (fun ω ↦ ∫ s, F (Z ω) s ∂ν) := by
    have hsm : StronglyMeasurable (fun x : E ↦ ∫ s, F x s ∂ν) :=
      MeasureTheory.StronglyMeasurable.integral_prod_right' (f := Function.uncurry F)
        hF_meas.stronglyMeasurable
    exact hsm.comp_measurable hZ
  have hRHS_aesm : AEStronglyMeasurable[m] (fun ω ↦ ∫ s, F (Z ω) s ∂ν) μ :=
    hRHS_meas.aestronglyMeasurable
  have hZX_indep : IndepFun Z X μ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    exact (Indep_iff m (MeasurableSpace.comap X inferInstance) μ).mp hind (Z ⁻¹' s) (X ⁻¹' t)
      (hZ hs) (Measurable.of_comap_le le_rfl ht)
  have hjoint_law : Measure.map (fun ω ↦ (Z ω, X ω)) μ = (Measure.map Z μ).prod ν := by
    rw [hZX_indep.map_prod_eq_prod_map_map hZ_mΩ.aemeasurable hX.aemeasurable, hX_law]
  have hint_RHS : Integrable (fun ω ↦ ∫ s, F (Z ω) s ∂ν) μ := by
    have hF_map : Integrable (Function.uncurry F) (Measure.map (fun ω ↦ (Z ω, X ω)) μ) := by
      rw [integrable_map_measure hF_meas.aestronglyMeasurable (hZ_mΩ.prodMk hX).aemeasurable]
      exact hF_int
    have hF_prod : Integrable (Function.uncurry F) ((Measure.map Z μ).prod ν) := by
      rwa [← hjoint_law]
    have h_left : Integrable (fun x : E ↦ ∫ s : Ξ, F x s ∂ν) (Measure.map Z μ) :=
      hF_prod.integral_prod_left
    exact (integrable_map_measure h_left.aestronglyMeasurable hZ_mΩ.aemeasurable).mp h_left
  have hLHS_eq : ∀ {A : Set Ω}, MeasurableSet[m] A →
      ∫ ω in A, F (Z ω) (X ω) ∂μ = ∫ ω in A, (∫ s, F (Z ω) s ∂ν) ∂μ := by
    intro A hA
    let W : Ω → ℝ × E := fun ω ↦ (A.indicator (fun _ ↦ (1 : ℝ)) ω, Z ω)
    have hW_meas : Measurable[m] W := by
      have hind_meas : Measurable[m] (A.indicator (fun _ : Ω ↦ (1 : ℝ))) :=
        @Measurable.indicator Ω ℝ A (fun _ : Ω ↦ (1 : ℝ)) m _ _
          (@measurable_const ℝ Ω _ m (1 : ℝ)) hA
      exact hind_meas.prodMk hZ
    have hW_mΩ : Measurable W := hW_meas.mono hm le_rfl
    have hWX_indep : IndepFun W X μ := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t hs ht
      exact (Indep_iff m (MeasurableSpace.comap X inferInstance) μ).mp hind (W ⁻¹' s) (X ⁻¹' t)
        (hW_meas hs) (Measurable.of_comap_le le_rfl ht)
    have hW_law : Measure.map (fun ω ↦ (W ω, X ω)) μ = (Measure.map W μ).prod ν := by
      rw [hWX_indep.map_prod_eq_prod_map_map hW_mΩ.aemeasurable hX.aemeasurable, hX_law]
    have hInd_eq : ∫ ω in A, F (Z ω) (X ω) ∂μ =
        ∫ ω, (A.indicator (fun _ ↦ (1 : ℝ)) ω) • F (Z ω) (X ω) ∂μ := by
      rw [← integral_indicator (hm A hA)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : ω ∈ A <;> simp [hω]
    have hInd_eq2 : ∫ ω in A, (∫ s, F (Z ω) s ∂ν) ∂μ =
        ∫ ω, (A.indicator (fun _ ↦ (1 : ℝ)) ω) • (∫ s, F (Z ω) s ∂ν) ∂μ := by
      rw [← integral_indicator (hm A hA)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : ω ∈ A <;> simp [hω]
    let H : (ℝ × E) × Ξ → β := fun p ↦ p.1.1 • F p.1.2 p.2
    have hH_meas : Measurable H :=
      (measurable_fst.comp measurable_fst).smul
        (hF_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hH_int_map : Integrable H (Measure.map (fun ω ↦ (W ω, X ω)) μ) := by
      rw [integrable_map_measure hH_meas.aestronglyMeasurable (hW_mΩ.prodMk hX).aemeasurable]
      have h_eq : (H ∘ fun a ↦ (W a, X a)) = A.indicator (fun ω ↦ F (Z ω) (X ω)) := by
        ext ω
        change H (W ω, X ω) = A.indicator (fun ω ↦ F (Z ω) (X ω)) ω
        by_cases hω : ω ∈ A <;> simp [H, W, hω]
      rw [h_eq]
      exact hF_int.indicator (hm A hA)
    have hH_int_prod : Integrable H ((Measure.map W μ).prod ν) := by
      rwa [← hW_law]
    rw [hInd_eq, hInd_eq2]
    have h1 : ∫ ω, (A.indicator (fun _ ↦ (1 : ℝ)) ω) • F (Z ω) (X ω) ∂μ =
        ∫ p : (ℝ × E) × Ξ, H p ∂((Measure.map W μ).prod ν) := by
      rw [← hW_law, integral_map (hW_mΩ.prodMk hX).aemeasurable hH_meas.aestronglyMeasurable]
    have h2 : ∫ p : (ℝ × E) × Ξ, H p ∂((Measure.map W μ).prod ν) =
        ∫ x : ℝ × E, (∫ s : Ξ, H (x, s) ∂ν) ∂(Measure.map W μ) :=
      integral_prod H hH_int_prod
    have h3 : ∫ x : ℝ × E, (∫ s : Ξ, H (x, s) ∂ν) ∂(Measure.map W μ) =
        ∫ ω, (A.indicator (fun _ ↦ (1 : ℝ)) ω) • (∫ s, F (Z ω) s ∂ν) ∂μ := by
      have hint_w : AEStronglyMeasurable (fun x : ℝ × E ↦ ∫ s : Ξ, H (x, s) ∂ν)
          (Measure.map W μ) :=
        (hH_int_prod.integral_prod_left).aestronglyMeasurable
      rw [integral_map hW_mΩ.aemeasurable hint_w]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [H, W]
      exact integral_smul _ _
    exact h1.trans (h2.trans h3)
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm hF_int
    (fun _ _ _ ↦ hint_RHS.integrableOn)
    (fun A hA _ ↦ (hLHS_eq hA).symm) hRHS_aesm).symm

/-- Tonelli square-integrability helper for `ω ↦ G (Z ω) (X ω)`: if `Z` is `m`-measurable, `X` is
independent of `m` with law `ν`, `gradf (Z ·) ∈ L^2(μ)`, and `G` has bounded conditional
second moment `∫ s, ‖G x s - gradf x‖ ^ 2 ∂ν ≤ σ ^ 2`, then `ω ↦ G (Z ω) (X ω)` is in `L^2(μ)`. -/
theorem memLp_comp_indep {E Ω Ξ : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ξ]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] (hm : m ≤ mΩ) {Z : Ω → E} {X : Ω → Ξ}
    (hZ : Measurable[m] Z) (hX : Measurable X) (hX_law : Measure.map X μ = ν)
    (hind : Indep m (MeasurableSpace.comap X inferInstance) μ)
    {G : E → Ξ → E} {gradf : E → E} {σ : ℝ}
    (hG_meas : Measurable (Function.uncurry G))
    (hvar : ∀ x, ∫ s, ‖G x s - gradf x‖ ^ 2 ∂ν ≤ σ ^ 2)
    (hgrad_meas : Measurable gradf)
    (hG_int2 : ∀ x, Integrable (fun s ↦ ‖G x s - gradf x‖ ^ 2) ν)
    (hgradZ_memLp : MemLp (fun ω ↦ gradf (Z ω)) 2 μ) :
    MemLp (fun ω ↦ G (Z ω) (X ω)) 2 μ := by
  have hZ_mΩ : Measurable Z := hZ.mono hm le_rfl
  have hZX_indep : IndepFun Z X μ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    exact (Indep_iff m (MeasurableSpace.comap X inferInstance) μ).mp hind (Z ⁻¹' s) (X ⁻¹' t)
      (hZ hs) (Measurable.of_comap_le le_rfl ht)
  have hjoint : Measure.map (fun ω ↦ (Z ω, X ω)) μ = (Measure.map Z μ).prod ν := by
    rw [hZX_indep.map_prod_eq_prod_map_map hZ_mΩ.aemeasurable hX.aemeasurable, hX_law]
  let F : E × Ξ → ℝ := fun p ↦ ‖G p.1 p.2 - gradf p.1‖ ^ 2
  have hF_meas : Measurable F := ((hG_meas.sub (hgrad_meas.comp measurable_fst)).norm).pow_const 2
  have hF_prod : Integrable F ((Measure.map Z μ).prod ν) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ hG_int2, ?_⟩
    refine (integrable_const (σ ^ 2)).mono'
      ((hF_meas.norm.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have hnn : ∀ y, 0 ≤ ‖G x y - gradf x‖ ^ 2 := fun _ ↦ sq_nonneg _
    have hnorm : ∀ y, ‖F (x, y)‖ = ‖G x y - gradf x‖ ^ 2 := fun y ↦
      Real.norm_of_nonneg (hnn y)
    simp_rw [hnorm]
    rw [Real.norm_of_nonneg (integral_nonneg hnn)]
    exact hvar x
  have hF_int : Integrable (fun ω ↦ ‖G (Z ω) (X ω) - gradf (Z ω)‖ ^ 2) μ := by
    have hF_map : Integrable F (Measure.map (fun ω ↦ (Z ω, X ω)) μ) := by rwa [hjoint]
    exact (integrable_map_measure hF_meas.aestronglyMeasurable (hZ_mΩ.prodMk hX).aemeasurable).mp
      hF_map
  have hsub_meas : AEStronglyMeasurable (fun ω ↦ G (Z ω) (X ω) - gradf (Z ω)) μ :=
    ((hG_meas.comp (hZ_mΩ.prodMk hX)).sub (hgrad_meas.comp hZ_mΩ)).aestronglyMeasurable
  have hsub_memLp : MemLp (fun ω ↦ G (Z ω) (X ω) - gradf (Z ω)) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hsub_meas).2 hF_int
  have hadd : (fun ω ↦ (G (Z ω) (X ω) - gradf (Z ω)) + gradf (Z ω)) =
      fun ω ↦ G (Z ω) (X ω) := by
    ext ω; exact sub_add_cancel _ _
  rw [← hadd]
  exact hsub_memLp.add hgradZ_memLp

end CondExpIndep

section FiltrationAndIntegrability

variable {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Canonical filtration `ℱ k = σ(ξ 0, …, ξ k)` generated by the sample process `ξ`. -/
def sfomFiltration (ξ : ℕ → Ω → Ξ) (hξ : ∀ k, Measurable (ξ k)) :
    Filtration ℕ ‹MeasurableSpace Ω› where
  seq k := TauCeti.Probability.blockSigma ξ (Set.Iic k)
  mono' _ _ hij := TauCeti.Probability.blockSigma_mono (Set.Iic_subset_Iic.mpr hij)
  le' k := TauCeti.Probability.blockSigma_le (Set.Iic k) fun i _ ↦ hξ i

/-- Definitional equality for `sfomFiltration`. -/
theorem sfomFiltration_def (ξ : ℕ → Ω → Ξ) (hξ : ∀ k, Measurable (ξ k)) :
    sfomFiltration ξ hξ =
      { seq := fun k ↦ TauCeti.Probability.blockSigma ξ (Set.Iic k)
        mono' := fun _ _ hij ↦ TauCeti.Probability.blockSigma_mono (Set.Iic_subset_Iic.mpr hij)
        le' := fun k ↦ TauCeti.Probability.blockSigma_le (Set.Iic k) fun i _ ↦ hξ i } := rfl

@[simp]
theorem sfomFiltration_apply (ξ : ℕ → Ω → Ξ) (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    (sfomFiltration ξ hξ) k = TauCeti.Probability.blockSigma ξ (Set.Iic k) := rfl

/-- The future sample `ξ (k + 1)` is independent of `sfomFiltration ξ hξ k`. -/
theorem indep_sfomFiltration_next {μ : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_ind : iIndepFun ξ μ) (k : ℕ) :
    Indep (sfomFiltration ξ hξ_meas k) (MeasurableSpace.comap (ξ (k + 1)) inferInstance) μ := by
  have hdisj : Disjoint (Set.Iic k) {k + 1} := by
    rw [Set.disjoint_singleton_right, Set.mem_Iic]; omega
  have h := TauCeti.Probability.indep_blockSigma_of_disjoint hξ_ind hξ_meas hdisj
  have hcomap : TauCeti.Probability.blockSigma ξ {k + 1} =
      MeasurableSpace.comap (ξ (k + 1)) inferInstance := by
    simp [TauCeti.Probability.blockSigma_def]
  simpa only [sfomFiltration_apply, hcomap] using h

private lemma measurable_sfomStep {G : E → Ξ → E} (hG_meas : Measurable (Function.uncurry G))
    {q : ℕ} {ηk : ℝ} {γk θk : Fin q → ℝ} :
    Measurable (fun p : (E × E) × Ξ ↦
      let xNext : E := p.1.1 - ηk • (‖p.1.2‖⁻¹ • p.1.2)
      let zNext : Fin q → E := fun t ↦ xNext + ((1 - γk t) / γk t) • (xNext - p.1.1)
      let mNext : E :=
        (1 - ∑ t : Fin q, θk t) • p.1.2 + ∑ t : Fin q, θk t • G (zNext t) p.2
      (xNext, mNext)) := by
  have hp11 : Measurable (fun p : (E × E) × Ξ ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hp12 : Measurable (fun p : (E × E) × Ξ ↦ p.1.2) := measurable_snd.comp measurable_fst
  have hx : Measurable (fun p : (E × E) × Ξ ↦ p.1.1 - ηk • (‖p.1.2‖⁻¹ • p.1.2)) :=
    hp11.sub (((hp12.norm.inv).smul hp12).const_smul ηk)
  have hz : ∀ t : Fin q, Measurable (fun p : (E × E) × Ξ ↦
      (p.1.1 - ηk • (‖p.1.2‖⁻¹ • p.1.2)) +
        ((1 - γk t) / γk t) • ((p.1.1 - ηk • (‖p.1.2‖⁻¹ • p.1.2)) - p.1.1)) := fun t ↦
    hx.add ((hx.sub hp11).const_smul ((1 - γk t) / γk t))
  have hm : Measurable (fun p : (E × E) × Ξ ↦
      (1 - ∑ t : Fin q, θk t) • p.1.2 +
        ∑ t : Fin q, θk t • G ((p.1.1 - ηk • (‖p.1.2‖⁻¹ • p.1.2)) +
          ((1 - γk t) / γk t) • ((p.1.1 - ηk • (‖p.1.2‖⁻¹ • p.1.2)) - p.1.1)) p.2) := by
    refine (hp12.const_smul (1 - ∑ t : Fin q, θk t)).add ?_
    refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
    exact (hG_meas.comp ((hz t).prodMk measurable_snd)).const_smul (θk t)
  exact hx.prodMk hm

/-- The joint iterate pair `(x^k, m^k)` is `sfomFiltration ξ hξ k`-measurable for every `k`. -/
theorem measurable_sfomIter {G : E → Ξ → E} (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → Fin q → ℝ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    Measurable[sfomFiltration ξ hξ k] (sfomIter G x0 q η γ θ ξ k) := by
  induction k with
  | zero =>
    have hξ0 : Measurable[sfomFiltration ξ hξ 0] (ξ 0) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_Iic.mpr le_rfl)
    refine (@measurable_const E Ω _ (sfomFiltration ξ hξ 0) x0).prodMk ?_
    refine @Finset.measurable_sum E (Fin q) Ω _ _ _ (sfomFiltration ξ hξ 0) _ Finset.univ
      fun _ _ ↦ ?_
    have hGx : Measurable (fun s : Ξ ↦ G x0 s) :=
      hG_meas.comp (measurable_const.prodMk measurable_id)
    have hGξ : Measurable[sfomFiltration ξ hξ 0] (fun ω ↦ G x0 (ξ 0 ω)) := hGx.comp hξ0
    exact @Measurable.const_smul ℝ E Ω _ _ (sfomFiltration ξ hξ 0) (fun ω ↦ G x0 (ξ 0 ω)) _ hGξ
      (1 / (q : ℝ))
  | succ k ih =>
    have hm_le : sfomFiltration ξ hξ k ≤ sfomFiltration ξ hξ (k + 1) :=
      (sfomFiltration ξ hξ).mono (Nat.le_succ k)
    have hprev : Measurable[sfomFiltration ξ hξ (k + 1)] (sfomIter G x0 q η γ θ ξ k) :=
      ih.mono hm_le le_rfl
    have hξk1 : Measurable[sfomFiltration ξ hξ (k + 1)] (ξ (k + 1)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_Iic.mpr le_rfl)
    exact (measurable_sfomStep hG_meas).comp (hprev.prodMk hξk1)

/-- The iterate `x^k` is `sfomFiltration ξ hξ k`-measurable for every `k`. -/
theorem measurable_sfomX {G : E → Ξ → E} (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → Fin q → ℝ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    Measurable[sfomFiltration ξ hξ k] (sfomX G x0 q η γ θ ξ k) :=
  measurable_fst.comp (measurable_sfomIter hG_meas x0 q η γ θ hξ k)

/-- The momentum estimator `m^k` is `sfomFiltration ξ hξ k`-measurable for every `k`. -/
theorem measurable_sfomM {G : E → Ξ → E} (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → Fin q → ℝ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    Measurable[sfomFiltration ξ hξ k] (sfomM G x0 q η γ θ ξ k) :=
  measurable_snd.comp (measurable_sfomIter hG_meas x0 q η γ θ hξ k)

/-- The momentum estimator `m^k` is `sfomFiltration ξ hξ k`-strongly measurable for every `k`. -/
theorem stronglyMeasurable_sfomM {G : E → Ξ → E} (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → Fin q → ℝ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    StronglyMeasurable[sfomFiltration ξ hξ k] (sfomM G x0 q η γ θ ξ k) :=
  (measurable_sfomM hG_meas x0 q η γ θ hξ k).stronglyMeasurable

/-- The updated iterate `x^{k+1}` is predictable (`sfomFiltration ξ hξ k`-measurable). -/
theorem measurable_sfomX_succ {G : E → Ξ → E} (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → Fin q → ℝ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    Measurable[sfomFiltration ξ hξ k] (sfomX G x0 q η γ θ ξ (k + 1)) := by
  have hx := measurable_sfomX hG_meas x0 q η γ θ hξ k
  have hm := measurable_sfomM hG_meas x0 q η γ θ hξ k
  have hnorm : @Measurable Ω ℝ (sfomFiltration ξ hξ k) _ (fun ω ↦ ‖sfomM G x0 q η γ θ ξ k ω‖) :=
    @Measurable.norm E Ω _ _ _ (sfomFiltration ξ hξ k) (sfomM G x0 q η γ θ ξ k) hm
  have hunit : @Measurable Ω E (sfomFiltration ξ hξ k) _
      (fun ω ↦ ‖sfomM G x0 q η γ θ ξ k ω‖⁻¹ • sfomM G x0 q η γ θ ξ k ω) :=
    @Measurable.smul ℝ E Ω _ _ (sfomFiltration ξ hξ k) _ _ _ _ hnorm.inv hm
  change @Measurable Ω E (sfomFiltration ξ hξ k) _ (fun ω ↦
    sfomX G x0 q η γ θ ξ k ω - η k • (‖sfomM G x0 q η γ θ ξ k ω‖⁻¹ • sfomM G x0 q η γ θ ξ k ω))
  exact hx.sub (hunit.const_smul (η k))

/-- Each extrapolated evaluation point `z^{k+1,t}` is predictable
(`sfomFiltration ξ hξ k`-measurable). -/
theorem measurable_sfomZ_succ {G : E → Ξ → E} (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → Fin q → ℝ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) (t : Fin q) :
    Measurable[sfomFiltration ξ hξ k] (sfomZ G x0 q η γ θ ξ (k + 1) t) := by
  have hx := measurable_sfomX hG_meas x0 q η γ θ hξ k
  have hx1 := measurable_sfomX_succ hG_meas x0 q η γ θ hξ k
  change @Measurable Ω E (sfomFiltration ξ hξ k) _ (fun ω ↦
    sfomX G x0 q η γ θ ξ (k + 1) ω +
      ((1 - γ k t) / γ k t) • (sfomX G x0 q η γ θ ξ (k + 1) ω - sfomX G x0 q η γ θ ξ k ω))
  exact hx1.add ((hx1.sub hx).const_smul ((1 - γ k t) / γ k t))

omit [InnerProductSpace ℝ E] in
/-- A bounded measurable process composed with a Lipschitz gradient lies in `L^2(μ)`. -/
theorem memLp_gradf_of_bounded {gradf : E → E} {L_1 : ℝ}
    (hgrad_lip : ∀ x y : E, ‖gradf x - gradf y‖ ≤ L_1 * ‖x - y‖)
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → E} (hZ_meas : Measurable Z) {x0 : E} {R : ℝ} (hZ_bdd : ∀ ω, ‖Z ω - x0‖ ≤ R) :
    MemLp (fun ω ↦ gradf (Z ω)) 2 μ := by
  let L_1' : ℝ := max L_1 0
  have hL1_nn : 0 ≤ L_1' := le_max_right L_1 0
  have hlip' : ∀ x y : E, ‖gradf x - gradf y‖ ≤ L_1' * ‖x - y‖ := fun x y ↦
    (hgrad_lip x y).trans (mul_le_mul_of_nonneg_right (le_max_left L_1 0) (norm_nonneg _))
  have hcont : Continuous gradf :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_1') fun x y ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L_1' hL1_nn] using hlip' x y).continuous
  refine MemLp.of_bound (hcont.measurable.comp hZ_meas).aestronglyMeasurable
    (‖gradf x0‖ + L_1' * R) (ae_of_all _ fun ω ↦ ?_)
  calc ‖gradf (Z ω)‖ = ‖(gradf (Z ω) - gradf x0) + gradf x0‖ := by rw [sub_add_cancel]
    _ ≤ ‖gradf (Z ω) - gradf x0‖ + ‖gradf x0‖ := norm_add_le _ _
    _ ≤ L_1' * ‖Z ω - x0‖ + ‖gradf x0‖ := add_le_add (hlip' _ _) le_rfl
    _ ≤ L_1' * R + ‖gradf x0‖ := add_le_add (mul_le_mul_of_nonneg_left (hZ_bdd ω) hL1_nn) le_rfl
    _ = ‖gradf x0‖ + L_1' * R := add_comm _ _

/-- Deterministic boundedness and measurability of `f (sfomX k)` yields `Integrable`. -/
theorem integrable_f_sfomX {f : E → ℝ} {gradf : E → E} {L_1 : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_1 f gradf)
    (G : E → Ξ → E) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) (q : ℕ) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (γ θ : ℕ → Fin q → ℝ)
    {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k))
    (k : ℕ) :
    Integrable (fun ω ↦ f (sfomX G x0 q η γ θ ξ k ω)) μ := by
  have hx_meas : Measurable (sfomX G x0 q η γ θ ξ k) :=
    (measurable_sfomX hG_meas x0 q η γ θ hξ k).mono ((sfomFiltration ξ hξ).le k) le_rfl
  let R : ℝ := ∑ j ∈ Finset.range k, η j
  have hbound : ∀ ω, ‖f (sfomX G x0 q η γ θ ξ k ω)‖ ≤
      ‖f x0‖ + ‖gradf x0‖ * R + (L_1 / 2) * R ^ 2 := by
    intro ω
    set x := sfomX G x0 q η γ θ ξ k ω
    have hx_bdd : ‖x - x0‖ ≤ R := norm_sfomX_sub_x0_le G x0 q hη γ θ ξ k ω
    have hsand := hf.abs_sub_sub_inner_le x0 x
    have hcs : |⟪gradf x0, x - x0⟫| ≤ ‖gradf x0‖ * ‖x - x0‖ := abs_real_inner_le_norm _ _
    have hR0 : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ (hη j).le
    have hx_sq : ‖x - x0‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_bdd 2
    rw [Real.norm_eq_abs]
    calc |f x| = |(f x - f x0 - ⟪gradf x0, x - x0⟫) + ⟪gradf x0, x - x0⟫ + f x0| := by ring_nf
      _ ≤ |f x - f x0 - ⟪gradf x0, x - x0⟫| + |⟪gradf x0, x - x0⟫| + |f x0| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (L_1 / 2) * ‖x - x0‖ ^ 2 + ‖gradf x0‖ * ‖x - x0‖ + |f x0| :=
          add_le_add (add_le_add hsand hcs) le_rfl
      _ ≤ (L_1 / 2) * R ^ 2 + ‖gradf x0‖ * R + ‖f x0‖ := by
          refine add_le_add (add_le_add ?_ ?_) (by rw [Real.norm_eq_abs])
          · exact mul_le_mul_of_nonneg_left hx_sq (div_nonneg hf.nonneg (by norm_num))
          · exact mul_le_mul_of_nonneg_left hx_bdd (norm_nonneg _)
      _ = ‖f x0‖ + ‖gradf x0‖ * R + (L_1 / 2) * R ^ 2 := by ring
  exact Integrable.of_bound (hf.continuous.measurable.comp hx_meas).aestronglyMeasurable
    (‖f x0‖ + ‖gradf x0‖ * R + (L_1 / 2) * R ^ 2) (ae_of_all _ hbound)

/-- `ω ↦ gradf (sfomX k ω)` is in `L^2(μ)` for every `k`. -/
theorem memLp_gradf_sfomX {f : E → ℝ} {gradf : E → E} {L_1 : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_1 f gradf)
    (G : E → Ξ → E) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) (q : ℕ) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (γ θ : ℕ → Fin q → ℝ)
    {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k))
    (k : ℕ) :
    MemLp (fun ω ↦ gradf (sfomX G x0 q η γ θ ξ k ω)) 2 μ :=
  memLp_gradf_of_bounded hf.lipschitz
    ((measurable_sfomX hG_meas x0 q η γ θ hξ k).mono ((sfomFiltration ξ hξ).le k) le_rfl)
    (norm_sfomX_sub_x0_le G x0 q hη γ θ ξ k)

/-- `ω ↦ gradf (sfomZ (k + 1) t ω)` is in `L^2(μ)` for every `k` and `t : Fin q`. -/
theorem memLp_gradf_sfomZ_succ {f : E → ℝ} {gradf : E → E} {L_1 : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_1 f gradf)
    (G : E → Ξ → E) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) (q : ℕ) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ : ℕ → Fin q → ℝ} (hγ : ∀ k t, 0 < γ k t) (θ : ℕ → Fin q → ℝ)
    {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k))
    (k : ℕ) (t : Fin q) :
    MemLp (fun ω ↦ gradf (sfomZ G x0 q η γ θ ξ (k + 1) t ω)) 2 μ := by
  refine memLp_gradf_of_bounded hf.lipschitz (x0 := x0)
    (R := η k / γ k t + ∑ j ∈ Finset.range k, η j)
    ((measurable_sfomZ_succ hG_meas x0 q η γ θ hξ k t).mono ((sfomFiltration ξ hξ).le k) le_rfl)
    fun ω ↦ ?_
  calc ‖sfomZ G x0 q η γ θ ξ (k + 1) t ω - x0‖
      = ‖(sfomZ G x0 q η γ θ ξ (k + 1) t ω - sfomX G x0 q η γ θ ξ k ω) +
          (sfomX G x0 q η γ θ ξ k ω - x0)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖sfomZ G x0 q η γ θ ξ (k + 1) t ω - sfomX G x0 q η γ θ ξ k ω‖ +
          ‖sfomX G x0 q η γ θ ξ k ω - x0‖ := norm_add_le _ _
    _ ≤ η k / γ k t + ∑ j ∈ Finset.range k, η j :=
        add_le_add (norm_sfomZ_succ_sub_le G x0 q hη hγ θ ξ k t ω)
          (norm_sfomX_sub_x0_le G x0 q hη γ θ ξ k ω)

/-- `ω ↦ sfomM k ω` is in `L^2(μ)` for every `k`. -/
theorem memLp_sfomM {f : E → ℝ} {gradf : E → E} {L_1 σ : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_1 f gradf)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) (q : ℕ) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ : ℕ → Fin q → ℝ} (hγ : ∀ k t, 0 < γ k t) (θ : ℕ → Fin q → ℝ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν)
    (hξ_ind : iIndepFun ξ μ) (k : ℕ) :
    MemLp (sfomM G x0 q η γ θ ξ k) 2 μ := by
  have hgrad_meas : Measurable gradf := hf.continuous_grad.measurable
  have hG_int2 : ∀ x, Integrable (fun s ↦ ‖G x s - gradf x‖ ^ 2) ν := fun x ↦
    ((hG.memLp x).sub (memLp_const (gradf x))).integrable_norm_pow (by norm_num)
  induction k with
  | zero =>
    have h0 : MemLp (fun ω ↦ G x0 (ξ 0 ω)) 2 μ := by
      have hG0 : MemLp (G x0) 2 (Measure.map (ξ 0) μ) := by rw [hξ_law 0]; exact hG.memLp x0
      exact (memLp_map_measure_iff hG0.aestronglyMeasurable
        (hξ_meas 0).aemeasurable).mp hG0
    have heq : sfomM G x0 q η γ θ ξ 0 = fun ω ↦ ∑ _t : Fin q, (1 / (q : ℝ)) • G x0 (ξ 0 ω) := rfl
    rw [heq]
    exact memLp_finsetSum Finset.univ fun _ _ ↦ h0.const_smul (1 / (q : ℝ))
  | succ k ih =>
    have hm_succ : sfomM G x0 q η γ θ ξ (k + 1) =
        (fun ω ↦ (1 - ∑ t : Fin q, θ k t) • sfomM G x0 q η γ θ ξ k ω) +
          fun ω ↦ ∑ t : Fin q, θ k t • G (sfomZ G x0 q η γ θ ξ (k + 1) t ω) (ξ (k + 1) ω) := by
      ext ω; exact sfomM_succ G x0 q η γ θ ξ k ω
    rw [hm_succ]
    refine (ih.const_smul _).add ?_
    refine memLp_finsetSum Finset.univ fun t _ ↦ ?_
    refine MemLp.const_smul ?_ (θ k t)
    exact memLp_comp_indep ((sfomFiltration ξ hξ_meas).le k)
      (measurable_sfomZ_succ hG_meas x0 q η γ θ hξ_meas k t) (hξ_meas (k + 1)) (hξ_law (k + 1))
      (indep_sfomFiltration_next hξ_meas hξ_ind k) hG_meas hG.variance_le hgrad_meas hG_int2
      (memLp_gradf_sfomZ_succ hf G hG_meas x0 q hη hγ θ hξ_meas k t)

/-- `ω ↦ sfomM k ω - gradf (sfomX k ω)` is in `L^2(μ)`. -/
theorem memLp_sfomM_sub_gradf {f : E → ℝ} {gradf : E → E} {L_1 σ : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_1 f gradf)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) (q : ℕ) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ : ℕ → Fin q → ℝ} (hγ : ∀ k t, 0 < γ k t) (θ : ℕ → Fin q → ℝ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν)
    (hξ_ind : iIndepFun ξ μ) (k : ℕ) :
    MemLp (fun ω ↦ sfomM G x0 q η γ θ ξ k ω - gradf (sfomX G x0 q η γ θ ξ k ω)) 2 μ :=
  (memLp_sfomM hf hG hG_meas x0 q hη hγ θ hξ_meas hξ_law hξ_ind k).sub
    (memLp_gradf_sfomX hf G hG_meas x0 q hη γ θ hξ_meas k)

/-- `ω ↦ ‖sfomM k ω - gradf (sfomX k ω)‖ ^ 2` is `μ`-integrable for every `k`. -/
theorem integrable_sfomM_sub_gradf_sq {f : E → ℝ} {gradf : E → E} {L_1 σ : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_1 f gradf)
    {G : E → Ξ → E} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hG : IsUnbiasedBoundedVar G gradf ν σ) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) (q : ℕ) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    {γ : ℕ → Fin q → ℝ} (hγ : ∀ k t, 0 < γ k t) (θ : ℕ → Fin q → ℝ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν)
    (hξ_ind : iIndepFun ξ μ) (k : ℕ) :
    Integrable (fun ω ↦ ‖sfomM G x0 q η γ θ ξ k ω - gradf (sfomX G x0 q η γ θ ξ k ω)‖ ^ 2) μ :=
  (memLp_sfomM_sub_gradf hf hG hG_meas x0 q hη hγ θ hξ_meas hξ_law hξ_ind k).integrable_norm_pow
    (by norm_num)

/-- `ω ↦ ‖gradf (sfomX k ω)‖` is `μ`-integrable for every `k`. -/
theorem integrable_gradf_sfomX_norm {f : E → ℝ} {gradf : E → E} {L_1 : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_1 f gradf)
    (G : E → Ξ → E) (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) (q : ℕ) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (γ θ : ℕ → Fin q → ℝ)
    {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k))
    (k : ℕ) :
    Integrable (fun ω ↦ ‖gradf (sfomX G x0 q η γ θ ξ k ω)‖) μ :=
  ((memLp_gradf_sfomX hf G hG_meas x0 q hη γ θ hξ k).integrable one_le_two).norm

/-- Initial expected squared gradient error `∫ ω, ‖m^0(ω) - gradf x0‖ ^ 2 ∂μ ≤ σ ^ 2`. -/
theorem integral_sfomM_zero_sub_grad_sq_le {gradf : E → E} {G : E → Ξ → E} {ν : Measure Ξ}
    {σ : ℝ} (hG : IsUnbiasedBoundedVar G gradf ν σ)
    (hG_meas : Measurable (Function.uncurry G))
    (x0 : E) {q : ℕ} (hq : 0 < q) (η : ℕ → ℝ) (γ θ : ℕ → Fin q → ℝ)
    {μ : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν) :
    ∫ ω, ‖sfomM G x0 q η γ θ ξ 0 ω - gradf x0‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  have heq : (fun ω ↦ ‖sfomM G x0 q η γ θ ξ 0 ω - gradf x0‖ ^ 2) =
      fun ω ↦ ‖G x0 (ξ 0 ω) - gradf x0‖ ^ 2 := by
    ext ω; rw [sfomM_zero hq]
  rw [heq]
  have hf_meas : Measurable (fun s : Ξ ↦ ‖G x0 s - gradf x0‖ ^ 2) :=
    ((hG_meas.comp (measurable_const.prodMk measurable_id)).sub measurable_const).norm.pow_const 2
  calc ∫ ω, ‖G x0 (ξ 0 ω) - gradf x0‖ ^ 2 ∂μ
      = ∫ s, ‖G x0 s - gradf x0‖ ^ 2 ∂(Measure.map (ξ 0) μ) := by
          rw [integral_map (hξ_meas 0).aemeasurable hf_meas.aestronglyMeasurable]
    _ = ∫ s, ‖G x0 s - gradf x0‖ ^ 2 ∂ν := by rw [hξ_law 0]
    _ ≤ σ ^ 2 := hG.variance_le x0

/-- Conditional zero-mean property of the oracle noise `G (Z ω) (ξ (k + 1) ω) - gradf (Z ω)`
given `sfomFiltration ξ hξ_meas k`. -/
theorem condExp_oracle_sub_grad_ae_eq [CompleteSpace E] {G : E → Ξ → E} {gradf : E → E}
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {σ : ℝ} (hG : IsUnbiasedBoundedVar G gradf ν σ)
    (hG_meas : Measurable (Function.uncurry G)) (hgrad_meas : Measurable gradf)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν)
    (hξ_ind : iIndepFun ξ μ) {k : ℕ} {Z : Ω → E}
    (hZ_meas : Measurable[sfomFiltration ξ hξ_meas k] Z)
    (hgradZ_memLp : MemLp (fun ω ↦ gradf (Z ω)) 2 μ) :
    μ[fun ω ↦ G (Z ω) (ξ (k + 1) ω) - gradf (Z ω) | sfomFiltration ξ hξ_meas k] =ᵐ[μ] 0 := by
  have hm_le : sfomFiltration ξ hξ_meas k ≤ (inferInstance : MeasurableSpace Ω) :=
    (sfomFiltration ξ hξ_meas).le k
  have hG_int2 : ∀ x, Integrable (fun s ↦ ‖G x s - gradf x‖ ^ 2) ν := fun x ↦
    ((hG.memLp x).sub (memLp_const (gradf x))).integrable_norm_pow (by norm_num)
  have hmemLp_G : MemLp (fun ω ↦ G (Z ω) (ξ (k + 1) ω)) 2 μ :=
    memLp_comp_indep hm_le hZ_meas (hξ_meas (k + 1)) (hξ_law (k + 1))
      (indep_sfomFiltration_next hξ_meas hξ_ind k) hG_meas hG.variance_le hgrad_meas hG_int2
      hgradZ_memLp
  have hF_int : Integrable (fun ω ↦ G (Z ω) (ξ (k + 1) ω) - gradf (Z ω)) μ :=
    (hmemLp_G.sub hgradZ_memLp).integrable one_le_two
  have hF_meas : Measurable (Function.uncurry fun x s ↦ G x s - gradf x) :=
    hG_meas.sub (hgrad_meas.comp measurable_fst)
  have hcond := condExp_comp_indep_ae_eq hm_le hZ_meas (hξ_meas (k + 1)) (hξ_law (k + 1))
    (indep_sfomFiltration_next hξ_meas hξ_ind k) hF_meas hF_int
  refine hcond.trans (ae_of_all _ fun ω ↦ ?_)
  change ∫ s, (G (Z ω) s - gradf (Z ω)) ∂ν = 0
  rw [integral_sub (hG.integrable (Z ω)) (integrable_const (gradf (Z ω))),
    hG.integral_eq (Z ω), integral_const, probReal_univ, one_smul, sub_self]

private lemma condExp_finset_sum_ae {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, μ[f i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_a : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finsetSum s hf_s
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    have hadd := condExp_add hf_a hsum_int m
    filter_upwards [hadd, ih hf_s] with ω h1 h2
    rw [hfun, Finset.sum_insert ha]
    simpa [Pi.add_apply, h2] using h1

/-- Conditional variance bound for a weighted sum of stochastic gradient oracle noises evaluated at
`sfomFiltration ξ hξ_meas k`-measurable points `Z : Fin q → Ω → E`:
`μ[fun ω ↦ ‖∑ t, θ t • (G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω))‖ ^ 2 | ℱ k]` is a.e. at most
`(q * σ^2 * ∑ t, (θ t)^2)`. -/
theorem condExp_weighted_oracle_noise_sq_ae_le {G : E → Ξ → E} {gradf : E → E} {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {σ : ℝ} (hG : IsUnbiasedBoundedVar G gradf ν σ)
    (hG_meas : Measurable (Function.uncurry G)) (hgrad_meas : Measurable gradf)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_law : ∀ k, Measure.map (ξ k) μ = ν)
    (hξ_ind : iIndepFun ξ μ) {k q : ℕ} (Z : Fin q → Ω → E)
    (hZ_meas : ∀ t : Fin q, Measurable[sfomFiltration ξ hξ_meas k] (Z t))
    (hgradZ_memLp : ∀ t : Fin q, MemLp (fun ω ↦ gradf (Z t ω)) 2 μ) (θ : Fin q → ℝ) :
    μ[fun ω ↦ ‖∑ t : Fin q, θ t • (G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω))‖ ^ 2 |
        sfomFiltration ξ hξ_meas k] ≤ᵐ[μ]
      fun _ ↦ (q : ℝ) * σ ^ 2 * ∑ t : Fin q, (θ t) ^ 2 := by
  have hm_le : sfomFiltration ξ hξ_meas k ≤ (inferInstance : MeasurableSpace Ω) :=
    (sfomFiltration ξ hξ_meas).le k
  have hG_int2 : ∀ x, Integrable (fun s ↦ ‖G x s - gradf x‖ ^ 2) ν := fun x ↦
    ((hG.memLp x).sub (memLp_const (gradf x))).integrable_norm_pow (by norm_num)
  have hterm_memLp : ∀ t : Fin q,
      MemLp (fun ω ↦ G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)) 2 μ := fun t ↦
    (memLp_comp_indep hm_le (hZ_meas t) (hξ_meas (k + 1)) (hξ_law (k + 1))
      (indep_sfomFiltration_next hξ_meas hξ_ind k) hG_meas hG.variance_le hgrad_meas hG_int2
      (hgradZ_memLp t)).sub (hgradZ_memLp t)
  have hsum_memLp : MemLp (fun ω ↦
      ∑ t : Fin q, θ t • (G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω))) 2 μ :=
    memLp_finsetSum Finset.univ fun t _ ↦ (hterm_memLp t).const_smul (θ t)
  have hsum_sq_int : Integrable (fun ω ↦
      ‖∑ t : Fin q, θ t • (G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω))‖ ^ 2) μ :=
    hsum_memLp.integrable_norm_pow (by norm_num)
  have hterm_sq_int : ∀ t : Fin q, Integrable (fun ω ↦
      (θ t) ^ 2 * ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2) μ := fun t ↦
    ((hterm_memLp t).integrable_norm_pow (by norm_num)).const_mul _
  have hrhs_int : Integrable (fun ω ↦
      (q : ℝ) * ∑ t : Fin q, (θ t) ^ 2 * ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2) μ :=
    (integrable_finsetSum Finset.univ fun t _ ↦ hterm_sq_int t).const_mul (q : ℝ)
  have hpt : ∀ ω, ‖∑ t : Fin q, θ t • (G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω))‖ ^ 2 ≤
      (q : ℝ) * ∑ t : Fin q, (θ t) ^ 2 * ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2 := by
    intro ω
    calc ‖∑ t : Fin q, θ t • (G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω))‖ ^ 2
        ≤ (∑ t : Fin q, ‖θ t • (G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((Finset.univ : Finset (Fin q)).card : ℝ) *
            ∑ t : Fin q, ‖θ t • (G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω))‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (q : ℝ) * ∑ t : Fin q, (θ t) ^ 2 * ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2 := by
          simp only [Finset.card_univ, Fintype.card_fin, norm_smul, Real.norm_eq_abs, mul_pow,
            sq_abs]
  have hmono : μ[fun ω ↦ ‖∑ t : Fin q, θ t • (G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω))‖ ^ 2 |
        sfomFiltration ξ hξ_meas k] ≤ᵐ[μ]
      μ[fun ω ↦ (q : ℝ) * ∑ t : Fin q,
          (θ t) ^ 2 * ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2 |
        sfomFiltration ξ hξ_meas k] :=
    condExp_mono hsum_sq_int hrhs_int (ae_of_all _ hpt)
  have hrhs_cond : μ[fun ω ↦ (q : ℝ) * ∑ t : Fin q,
        (θ t) ^ 2 * ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2 |
      sfomFiltration ξ hξ_meas k] =ᵐ[μ]
      fun ω ↦ (q : ℝ) * ∑ t : Fin q,
        (θ t) ^ 2 * (μ[fun ω ↦ ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2 |
          sfomFiltration ξ hξ_meas k] ω) := by
    have hsmul_q : μ[fun ω ↦ (q : ℝ) * ∑ t : Fin q,
          (θ t) ^ 2 * ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2 |
        sfomFiltration ξ hξ_meas k] =ᵐ[μ] fun ω ↦
        (q : ℝ) * μ[fun ω ↦ ∑ t : Fin q,
          (θ t) ^ 2 * ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2 |
          sfomFiltration ξ hξ_meas k] ω :=
      condExp_smul (μ := μ) (q : ℝ) (fun ω ↦
        ∑ t : Fin q, (θ t) ^ 2 * ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2)
        (sfomFiltration ξ hξ_meas k)
    have hsum_ce := condExp_finset_sum_ae (m := sfomFiltration ξ hξ_meas k) (μ := μ)
      (Finset.univ : Finset (Fin q))
      (f := fun t ω ↦ (θ t) ^ 2 * ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2)
      (fun t _ ↦ hterm_sq_int t)
    have hterm_smul : ∀ᵐ ω ∂μ, ∀ t : Fin q,
        μ[fun ω ↦ (θ t) ^ 2 * ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2 |
          sfomFiltration ξ hξ_meas k] ω =
        (θ t) ^ 2 * μ[fun ω ↦ ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2 |
          sfomFiltration ξ hξ_meas k] ω :=
      ae_all_iff.mpr fun t ↦ condExp_smul (μ := μ) ((θ t) ^ 2)
        (fun ω ↦ ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2) (sfomFiltration ξ hξ_meas k)
    filter_upwards [hsmul_q, hsum_ce, hterm_smul] with ω hq_eq hsum_eq ht_eq
    calc μ[fun ω ↦ (q : ℝ) * ∑ t : Fin q,
              (θ t) ^ 2 * ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2 |
            sfomFiltration ξ hξ_meas k] ω
        = (q : ℝ) * μ[fun ω ↦ ∑ t : Fin q,
              (θ t) ^ 2 * ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2 |
            sfomFiltration ξ hξ_meas k] ω := hq_eq
      _ = (q : ℝ) * ∑ t : Fin q,
              μ[fun ω ↦ (θ t) ^ 2 * ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2 |
                sfomFiltration ξ hξ_meas k] ω := by rw [hsum_eq]
      _ = (q : ℝ) * ∑ t : Fin q, (θ t) ^ 2 *
              (μ[fun ω ↦ ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2 |
                sfomFiltration ξ hξ_meas k] ω) := by
            congr 1; exact Finset.sum_congr rfl fun t _ ↦ ht_eq t
  have hterm_le : ∀ t : Fin q,
      μ[fun ω ↦ ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2 |
          sfomFiltration ξ hξ_meas k] ≤ᵐ[μ] fun _ ↦ σ ^ 2 := by
    intro t
    have hF_meas : Measurable (Function.uncurry fun x s ↦ ‖G x s - gradf x‖ ^ 2) :=
      ((hG_meas.sub (hgrad_meas.comp measurable_fst)).norm).pow_const 2
    have hF_int : Integrable (fun ω ↦ ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2) μ :=
      (hterm_memLp t).integrable_norm_pow (by norm_num)
    have hce := condExp_comp_indep_ae_eq hm_le (hZ_meas t) (hξ_meas (k + 1)) (hξ_law (k + 1))
      (indep_sfomFiltration_next hξ_meas hξ_ind k) hF_meas hF_int
    filter_upwards [hce] with ω hω
    rw [hω]
    exact hG.variance_le (Z t ω)
  have hall : ∀ᵐ ω ∂μ, ∀ t : Fin q,
      μ[fun ω ↦ ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2 |
        sfomFiltration ξ hξ_meas k] ω ≤ σ ^ 2 :=
    ae_all_iff.mpr hterm_le
  filter_upwards [hmono, hrhs_cond, hall] with ω h1 h2 h3
  refine h1.trans (h2 ▸ ?_)
  calc (q : ℝ) * ∑ t : Fin q, (θ t) ^ 2 *
          (μ[fun ω ↦ ‖G (Z t ω) (ξ (k + 1) ω) - gradf (Z t ω)‖ ^ 2 |
            sfomFiltration ξ hξ_meas k] ω)
      ≤ (q : ℝ) * ∑ t : Fin q, (θ t) ^ 2 * σ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (Nat.cast_nonneg q)
        exact mul_le_mul_of_nonneg_left (h3 t) (sq_nonneg _)
    _ = (q : ℝ) * σ ^ 2 * ∑ t : Fin q, (θ t) ^ 2 := by
        rw [← Finset.sum_mul]; ring

end FiltrationAndIntegrability

end Papers.arxiv_2412_14488

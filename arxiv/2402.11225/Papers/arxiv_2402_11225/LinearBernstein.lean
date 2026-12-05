module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "Variants
   of Bernstein's theorem for variational integrals with linear and nearly linear growth",
   arXiv:2402.11225v1, https://arxiv.org/abs/2402.11225. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.DirectionalCaccioppoli.VariationalPDE
public import PaperLib.Analysis.PDE.DirectionalCaccioppoli.WeightedCaccioppoli
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2402_11225.Assumptions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.Gradient

/-!
# Linear-Growth Variational Bernstein Theorems

Weighted directional Caccioppoli estimates and Bernstein-type affine rigidity theorems for entire
`C²` solutions `u : ℝ² → ℝ` of divergence-form Euler–Lagrange equations `div[Df(∇ u)] = 0` under
linear Hessian decay `‖D²f(p)‖ ≤ Λ / (1 + ‖p‖)` (`\eqref{in 9}`), for Bildhauer and Fuchs,
*"Variants of Bernstein's theorem for variational integrals with linear and nearly linear growth"*
(`arXiv:2402.11225v1`).

## Main declarations

* `Papers.arxiv_2402_11225.bernstein_linear_weight_dir`: directional weighted Bernstein theorem
  for any coordinate pair `i ≠ j : Fin 2` and general `C¹` weight `ρ : [1, ∞) → (0, ∞)` satisfying
  `ρ'(t) > 0` and `(t ^ (-1 / 2) * ρ(t))' ≤ 0`.
* `Papers.arxiv_2402_11225.bernstein_linear_weight`: general weighted Bernstein theorem
  (`\ref{pr 2 theo 1}`) for coordinate directions `(0, 1)`.
* `Papers.arxiv_2402_11225.bernstein_linear_of_dir`: directional log-linear Bernstein theorem
  under `HasLogLinearSlopeBound u i j` (`i ≠ j`), instantiating the logarithmic weight
  `ρ(t) = log(e² - 1 + t)`.
* `Papers.arxiv_2402_11225.bernstein_linear`: main linear-growth Bernstein theorem
  (`\ref{in theo 2}`) under `HasLogLinearSlopeBound u 0 1 ∨ HasLogLinearSlopeBound u 1 0`.
* `Papers.arxiv_2402_11225.bernstein_minimalSurfaceDensity`: specialization of
  `bernstein_linear` to the non-parametric minimal surface integrand `minimalSurfaceDensity`.

## Source correspondence

Corresponds to Section 3 (`\eqref{pr 2 1}`–`\eqref{pr 2 10}`, Theorem 3.1 `\ref{pr 2 theo 1}`) and
Section 1 Theorem 1.2 (`\ref{in theo 2}`) of `bernsteinvariante.tex` (`arXiv:2402.11225v1`).

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2402_11225

/-! ### Part 1: `C¹` weight extension on `[1, ∞)` and Caccioppoli test weights -/

private noncomputable def rhoExt (ρ ρ' : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 1 ≤ t then ρ t else ρ 1 + ρ' 1 * (t - 1)

private noncomputable def rhoDerivExt (ρ' : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 1 ≤ t then ρ' t else ρ' 1

private lemma rhoExt_of_one_le {ρ ρ' : ℝ → ℝ} {t : ℝ} (ht : 1 ≤ t) :
    rhoExt ρ ρ' t = ρ t := by
  dsimp [rhoExt]
  split_ifs
  rfl

private lemma rhoDerivExt_of_one_le {ρ' : ℝ → ℝ} {t : ℝ} (ht : 1 ≤ t) :
    rhoDerivExt ρ' t = ρ' t := by
  dsimp [rhoDerivExt]
  split_ifs
  rfl

private lemma rpow_neg_three_halves_mul_self {t : ℝ} (ht : 0 < t) :
    t ^ (-(3 / 2 : ℝ)) * t = t ^ (-(1 / 2 : ℝ)) := by
  calc t ^ (-(3 / 2 : ℝ)) * t
      = t ^ (-(3 / 2 : ℝ)) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = t ^ (-(3 / 2 : ℝ) + 1) := (Real.rpow_add ht _ _).symm
    _ = t ^ (-(1 / 2 : ℝ)) := by norm_num

private lemma rpow_neg_half_mul_self {t : ℝ} (ht : 0 < t) :
    t ^ (-(1 / 2 : ℝ)) * t = t ^ (1 / 2 : ℝ) := by
  calc t ^ (-(1 / 2 : ℝ)) * t
      = t ^ (-(1 / 2 : ℝ)) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = t ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add ht _ _).symm
    _ = t ^ (1 / 2 : ℝ) := by norm_num

private lemma hasDerivAt_rhoExt {ρ ρ' : ℝ → ℝ}
    (hρ : ∀ t ≥ 1, HasDerivWithinAt ρ (ρ' t) (Set.Ici 1) t) (t : ℝ) :
    HasDerivAt (rhoExt ρ ρ') (rhoDerivExt ρ' t) t := by
  have hlin : ∀ s : ℝ, HasDerivAt (fun y : ℝ ↦ ρ 1 + ρ' 1 * (y - 1)) (ρ' 1) s := fun s ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ ρ' 1 * (y - 1)) (ρ' 1 * 1) s :=
      ((hasDerivAt_id s).sub_const 1).const_mul (ρ' 1)
    simpa only [mul_one] using h1.const_add (ρ 1)
  rcases lt_trichotomy t 1 with ht_lt | rfl | ht_gt
  · have h_ev : rhoExt ρ ρ' =ᶠ[𝓝 t] fun y : ℝ ↦ ρ 1 + ρ' 1 * (y - 1) := by
      filter_upwards [isOpen_Iio.mem_nhds ht_lt] with y (hy : y < 1)
      dsimp [rhoExt]
      split_ifs
      · linarith
      · rfl
    have hd_eq : rhoDerivExt ρ' t = ρ' 1 := by
      dsimp [rhoDerivExt]
      split_ifs
      · linarith
      · rfl
    rw [hd_eq]
    exact (hlin t).congr_of_eventuallyEq h_ev
  · have hIci : HasDerivWithinAt (rhoExt ρ ρ') (ρ' 1) (Set.Ici 1) 1 := by
      refine (hρ 1 le_rfl).congr
        (fun y (hy : 1 ≤ y) ↦ by dsimp [rhoExt]; split_ifs; rfl)
        (by dsimp [rhoExt]; split_ifs <;> [rfl; linarith])
    have hIic : HasDerivWithinAt (rhoExt ρ ρ') (ρ' 1) (Set.Iic 1) 1 := by
      refine (hlin 1).hasDerivWithinAt.congr (fun y (hy : y ≤ 1) ↦ ?_)
        (by dsimp [rhoExt]; split_ifs <;> [ring; linarith])
      dsimp [rhoExt]
      split_ifs with h
      · obtain rfl : y = 1 := le_antisymm hy h
        ring
      · rfl
    have hunion := hIci.union hIic
    rw [Set.Ici_union_Iic, hasDerivWithinAt_univ] at hunion
    simpa [rhoDerivExt] using hunion
  · have h_ev : rhoExt ρ ρ' =ᶠ[𝓝 t] ρ := by
      filter_upwards [isOpen_Ioi.mem_nhds ht_gt] with y (hy : 1 < y)
      dsimp [rhoExt]
      split_ifs
      · rfl
      · linarith
    have hd_eq : rhoDerivExt ρ' t = ρ' t := by
      dsimp [rhoDerivExt]
      split_ifs
      · rfl
      · linarith
    rw [hd_eq]
    exact ((hρ t ht_gt.le).hasDerivAt (Ici_mem_nhds ht_gt)).congr_of_eventuallyEq h_ev

private noncomputable def phiWeight (ρ ρ' : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ (-(1 / 2 : ℝ)) * rhoExt ρ ρ' t

private noncomputable def phiDerivWeight (ρ ρ' : ℝ → ℝ) (t : ℝ) : ℝ :=
  -((1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * rhoExt ρ ρ' t) +
    t ^ (-(1 / 2 : ℝ)) * rhoDerivExt ρ' t

private lemma hasDerivAt_phiWeight {ρ ρ' : ℝ → ℝ}
    (hρ : ∀ t ≥ 1, HasDerivWithinAt ρ (ρ' t) (Set.Ici 1) t) :
    ∀ t ≥ 1, HasDerivAt (phiWeight ρ ρ') (phiDerivWeight ρ ρ' t) t := by
  intro t ht
  have ht_ne : t ≠ 0 := by linarith
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ))) t := by
    have h := Real.hasDerivAt_rpow_const (Or.inl ht_ne) (p := -(1 / 2 : ℝ))
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rwa [hexp] at h
  have hmul := hpow.mul (hasDerivAt_rhoExt hρ t)
  refine hmul.congr_deriv ?_
  dsimp [phiDerivWeight]
  ring

private lemma continuousOn_phiDerivWeight {ρ ρ' : ℝ → ℝ}
    (hρ : ∀ t ≥ 1, HasDerivWithinAt ρ (ρ' t) (Set.Ici 1) t)
    (hρDeriv_cont : ContinuousOn ρ' (Set.Ici 1)) :
    ContinuousOn (phiDerivWeight ρ ρ') (Set.Ici 1) := by
  have hρ_cont : ContinuousOn ρ (Set.Ici 1) := fun t ht ↦ (hρ t ht).continuousWithinAt
  have hρExt_cont : ContinuousOn (rhoExt ρ ρ') (Set.Ici 1) :=
    hρ_cont.congr fun t ht ↦ rhoExt_of_one_le ht
  have hρ'Ext_cont : ContinuousOn (rhoDerivExt ρ') (Set.Ici 1) :=
    hρDeriv_cont.congr fun t ht ↦ rhoDerivExt_of_one_le ht
  have hp1 : ContinuousOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ))) (Set.Ici 1) :=
    continuousOn_id.rpow_const fun t ht ↦ Or.inl (by linarith [Set.mem_Ici.mp ht] : t ≠ 0)
  have hp2 : ContinuousOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Set.Ici 1) :=
    continuousOn_id.rpow_const fun t ht ↦ Or.inl (by linarith [Set.mem_Ici.mp ht] : t ≠ 0)
  exact (((continuousOn_const.mul hp1).mul hρExt_cont).neg).add (hp2.mul hρ'Ext_cont)

private noncomputable def omegaWeight (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (i : Fin 2) (ρ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * (DirectionalCaccioppoli.directionalWeight u i x) ^ (1 / 2 : ℝ) *
    ρ' (DirectionalCaccioppoli.directionalWeight u i x)

private lemma continuous_directionalWeight {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (i : Fin 2) :
    Continuous (DirectionalCaccioppoli.directionalWeight u i) := by
  rw [DirectionalCaccioppoli.directionalWeight_def]
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∇ u x i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      (hu.continuous_gradient two_ne_zero)
  exact continuous_const.add (hcoord.pow 2)

private lemma continuous_omegaWeight {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (i : Fin 2) {ρ' : ℝ → ℝ}
    (hρDeriv_cont : ContinuousOn ρ' (Set.Ici 1)) :
    Continuous (omegaWeight u i ρ') := by
  have h_on : ContinuousOn (fun t : ℝ ↦ 2 * t ^ (1 / 2 : ℝ) * ρ' t) (Set.Ici 1) := by
    have hp : ContinuousOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (Set.Ici 1) :=
      continuousOn_id.rpow_const fun t ht ↦ Or.inl (by linarith [Set.mem_Ici.mp ht] : t ≠ 0)
    exact (continuousOn_const.mul hp).mul hρDeriv_cont
  exact h_on.comp_continuous (continuous_directionalWeight hu i)
    (DirectionalCaccioppoli.one_le_directionalWeight u i)

private lemma omegaWeight_pos (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 2)
    {ρ' : ℝ → ℝ} (hρDeriv_pos : ∀ t ≥ 1, 0 < ρ' t) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < omegaWeight u i ρ' x := by
  have ht1 : 1 ≤ DirectionalCaccioppoli.directionalWeight u i x :=
    DirectionalCaccioppoli.one_le_directionalWeight u i x
  have ht_pos : 0 < DirectionalCaccioppoli.directionalWeight u i x := by linarith
  have h1 : 0 < (DirectionalCaccioppoli.directionalWeight u i x) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos ht_pos (1 / 2 : ℝ)
  have h2 : 0 < ρ' (DirectionalCaccioppoli.directionalWeight u i x) := hρDeriv_pos _ ht1
  dsimp [omegaWeight]
  positivity

private lemma omegaWeight_le_caccioppoli (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 2)
    {ρ ρ' : ℝ → ℝ}
    (hPhi_nonpos : ∀ t ≥ 1,
      -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * ρ t + t ^ (-(1 / 2 : ℝ)) * ρ' t ≤ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    omegaWeight u i ρ' x ≤
      phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) +
        2 * (∇ u x i) ^ 2 *
          phiDerivWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) := by
  set t : ℝ := DirectionalCaccioppoli.directionalWeight u i x
  have ht1 : 1 ≤ t := DirectionalCaccioppoli.one_le_directionalWeight u i x
  have ht_pos : 0 < t := by linarith
  have hw2 : (∇ u x i) ^ 2 = t - 1 := by
    dsimp [t]
    rw [DirectionalCaccioppoli.directionalWeight_apply]
    ring
  have hΦ_eq : phiWeight ρ ρ' t = t ^ (-(1 / 2 : ℝ)) * ρ t := by
    dsimp [phiWeight]
    rw [rhoExt_of_one_le ht1]
  have hΦ'_eq : phiDerivWeight ρ ρ' t =
      -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * ρ t + t ^ (-(1 / 2 : ℝ)) * ρ' t := by
    dsimp [phiDerivWeight]
    rw [rhoExt_of_one_le ht1, rhoDerivExt_of_one_le ht1]
    ring
  have hΦ'_le : phiDerivWeight ρ ρ' t ≤ 0 := hΦ'_eq ▸ hPhi_nonpos t ht1
  have hmono : phiWeight ρ ρ' t + 2 * t * phiDerivWeight ρ ρ' t ≤
      phiWeight ρ ρ' t + 2 * (t - 1) * phiDerivWeight ρ ρ' t := by
    nlinarith
  have hp1 : t * t ^ (-(3 / 2 : ℝ)) = t ^ (-(1 / 2 : ℝ)) := by
    rw [mul_comm]
    exact rpow_neg_three_halves_mul_self ht_pos
  have hp2 : t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
    rw [mul_comm]
    exact rpow_neg_half_mul_self ht_pos
  have hid : phiWeight ρ ρ' t + 2 * t * phiDerivWeight ρ ρ' t = omegaWeight u i ρ' x := by
    rw [hΦ_eq, hΦ'_eq]
    calc t ^ (-(1 / 2 : ℝ)) * ρ t +
          2 * t * (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * ρ t + t ^ (-(1 / 2 : ℝ)) * ρ' t)
        = (t ^ (-(1 / 2 : ℝ)) - t * t ^ (-(3 / 2 : ℝ))) * ρ t +
            2 * (t * t ^ (-(1 / 2 : ℝ))) * ρ' t := by ring
      _ = 2 * t ^ (1 / 2 : ℝ) * ρ' t := by rw [hp1, hp2]; ring
      _ = omegaWeight u i ρ' x := rfl
  rw [hw2]
  exact hid ▸ hmono

private lemma rhs_weight_le (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 2)
    {ρ ρ' : ℝ → ℝ} (hρDeriv_pos : ∀ t ≥ 1, 0 < ρ' t) (x : EuclideanSpace ℝ (Fin 2)) :
    (∇ u x i) ^ 2 *
        (phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
          omegaWeight u i ρ' x) ≤
      (1 / 2 : ℝ) * DirectionalCaccioppoli.directionalWeight u i x ^ (-(1 / 2 : ℝ)) *
        (ρ (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
          ρ' (DirectionalCaccioppoli.directionalWeight u i x)) := by
  set t : ℝ := DirectionalCaccioppoli.directionalWeight u i x
  have ht1 : 1 ≤ t := DirectionalCaccioppoli.one_le_directionalWeight u i x
  have ht_pos : 0 < t := by linarith
  have hρ't : 0 < ρ' t := hρDeriv_pos t ht1
  have hpow1 : (t ^ (-(1 / 2 : ℝ))) ^ 2 / t ^ (1 / 2 : ℝ) = t ^ (-(3 / 2 : ℝ)) := by
    rw [sq, ← Real.rpow_add ht_pos, ← Real.rpow_sub ht_pos]
    norm_num
  have hdiv_eq : phiWeight ρ ρ' t ^ 2 / omegaWeight u i ρ' x =
      (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * (ρ t ^ 2 / ρ' t) := by
    dsimp [phiWeight, omegaWeight]
    rw [rhoExt_of_one_le ht1]
    have ht12_ne : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht_pos (1 / 2 : ℝ)).ne'
    calc (t ^ (-(1 / 2 : ℝ)) * ρ t) ^ 2 / (2 * t ^ (1 / 2 : ℝ) * ρ' t)
        = (1 / 2 : ℝ) * ((t ^ (-(1 / 2 : ℝ))) ^ 2 / t ^ (1 / 2 : ℝ)) * (ρ t ^ 2 / ρ' t) := by
          field_simp [ht12_ne, hρ't.ne']
      _ = (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * (ρ t ^ 2 / ρ' t) := by rw [hpow1]
  have hw2_le : (∇ u x i) ^ 2 ≤ t := by
    dsimp [t]
    rw [DirectionalCaccioppoli.directionalWeight_apply]
    linarith
  have hfac_nn : 0 ≤ (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * (ρ t ^ 2 / ρ' t) := by
    have hp : 0 ≤ t ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg ht_pos.le _
    positivity
  have hpow2 : t * t ^ (-(3 / 2 : ℝ)) = t ^ (-(1 / 2 : ℝ)) := by
    rw [mul_comm]
    exact rpow_neg_three_halves_mul_self ht_pos
  rw [hdiv_eq]
  calc (∇ u x i) ^ 2 * ((1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * (ρ t ^ 2 / ρ' t))
      ≤ t * ((1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * (ρ t ^ 2 / ρ' t)) :=
        mul_le_mul_of_nonneg_right hw2_le hfac_nn
    _ = (1 / 2 : ℝ) * (t * t ^ (-(3 / 2 : ℝ))) * (ρ t ^ 2 / ρ' t) := by ring
    _ = (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) * (ρ t ^ 2 / ρ' t) := by rw [hpow2]

/-! ### Part 2: Uniform Caccioppoli integral bounds under Conditions (A) and (B) -/

private lemma directionalWeight_rpow_half_le_one_add_abs
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    DirectionalCaccioppoli.directionalWeight u k x ^ (1 / 2 : ℝ) ≤ 1 + |∇ u x k| := by
  rw [DirectionalCaccioppoli.directionalWeight_apply, ← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [sq_abs (∇ u x k), abs_nonneg (∇ u x k)]⟩

private lemma directionalWeight_rpow_half_le (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    DirectionalCaccioppoli.directionalWeight u k x ^ (1 / 2 : ℝ) ≤ 1 + ‖∇ u x‖ :=
  (directionalWeight_rpow_half_le_one_add_abs u k x).trans
    (add_le_add_right (PiLp.norm_apply_le (∇ u x) k) 1)

private lemma volume_real_closedBall_fin2_le {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) ≤ (2 * r) ^ 2 := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
    WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-r) r
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ Q := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    simp only [Q, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
    intro k
    exact abs_le.mp ((PiLp.norm_apply_le x k).trans hx)
  have hQ_meas : MeasurableSet Q :=
    (MeasurableSet.univ_pi fun _ : Fin 2 ↦ measurableSet_Icc).preimage
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹' Q =
      Set.Icc (fun _ : Fin 2 ↦ -r) (fun _ : Fin 2 ↦ r) := by
    ext x
    simp [Q, Set.mem_Icc]
  have hQ_vol : volume Q = ENNReal.ofReal ((2 * r) ^ 2) := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hQ_meas.nullMeasurableSet,
      hpre, Real.volume_Icc_pi]
    simp only [Fin.prod_univ_two, sub_neg_eq_add, two_mul, sq]
    rw [← ENNReal.ofReal_mul (by linarith)]
  have hQ_ne_top : volume Q ≠ ⊤ := by rw [hQ_vol]; exact ENNReal.ofReal_ne_top
  have hQ_real : volume.real Q = (2 * r) ^ 2 := by
    rw [Measure.real_def, hQ_vol, ENNReal.toReal_ofReal (by positivity)]
  rw [← hQ_real]
  exact measureReal_mono hsub hQ_ne_top

private lemma integrable_caccioppoli_rhs
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    {ρ ρ' : ℝ → ℝ}
    (hρ : ∀ t ≥ 1, HasDerivWithinAt ρ (ρ' t) (Set.Ici 1) t)
    (hρDeriv_cont : ContinuousOn ρ' (Set.Ici 1))
    (hρDeriv_pos : ∀ t ≥ 1, 0 < ρ' t)
    (i : Fin 2) {R : ℝ} (hR : 0 < R) :
    Integrable (fun x ↦ (∇ u x i) ^ 2 *
      (phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 / omegaWeight u i ρ' x) *
      fderiv ℝ (fderiv ℝ f) (∇ u x)
        (∇ (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R) x)
        (∇ (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R) x)) := by
  let η : EuclideanSpace ℝ (Fin 2) → ℝ := DirectionalCaccioppoli.radialBumpCutoff (n := 2) R
  have hη_cd : ContDiff ℝ 1 η := DirectionalCaccioppoli.contDiff_radialBumpCutoff R
  have hη_supp : HasCompactSupport η := DirectionalCaccioppoli.hasCompactSupport_radialBumpCutoff hR
  have hΦ : ∀ t ≥ 1, HasDerivAt (phiWeight ρ ρ') (phiDerivWeight ρ ρ' t) t :=
    hasDerivAt_phiWeight hρ
  have hω_cont : Continuous (omegaWeight u i ρ') := continuous_omegaWeight hu i hρDeriv_cont
  have hω_pos : ∀ x, 0 < omegaWeight u i ρ' x := omegaWeight_pos u i hρDeriv_pos
  have h1 := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
    (hu.continuous_gradient two_ne_zero)
  have hΓ_cont : Continuous (DirectionalCaccioppoli.directionalWeight u i) :=
    continuous_directionalWeight hu i
  have hΦ_cont :
      Continuous (fun x ↦ phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x)) := by
    have h_on : ContinuousOn (phiWeight ρ ρ') (Set.Ici 1) :=
      fun t ht ↦ (hΦ t ht).continuousAt.continuousWithinAt
    exact h_on.comp_continuous hΓ_cont (DirectionalCaccioppoli.one_le_directionalWeight u i)
  have hhess_cont : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)) := by
    have hfd2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
      (hf.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
    exact ((hfd2.comp (hu.continuous_gradient two_ne_zero)).clm_apply
      (hη_cd.continuous_gradient one_ne_zero)).clm_apply
      (hη_cd.continuous_gradient one_ne_zero)
  have hsupp_F : HasCompactSupport (fun x ↦ (∇ u x i) ^ 2 *
      (phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 / omegaWeight u i ρ' x) *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)) := by
    refine HasCompactSupport.of_support_subset_isCompact hη_supp.gradient.isCompact fun x hx ↦ ?_
    exact subset_tsupport (∇ η) fun h0 ↦ hx (by simp [h0])
  exact (((h1.pow 2).mul ((hΦ_cont.pow 2).div hω_cont fun x ↦ (hω_pos x).ne')).mul
    hhess_cont).integrable_of_hasCompactSupport hsupp_F

private lemma caccioppoli_rhs_integral_le_of_condA
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hpos : IsStrictlyConvexHessian f)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hdec_pt : ∀ p q, fderiv ℝ (fderiv ℝ f) p q q ≤ (Λ / (1 + ‖p‖)) * ‖q‖ ^ 2)
    (hu : ContDiff ℝ 2 u)
    {ρ ρ' : ℝ → ℝ}
    (hρ : ∀ t ≥ 1, HasDerivWithinAt ρ (ρ' t) (Set.Ici 1) t)
    (hρDeriv_cont : ContinuousOn ρ' (Set.Ici 1))
    (hρDeriv_pos : ∀ t ≥ 1, 0 < ρ' t)
    (i j : Fin 2)
    {c : ℝ} (hc : 0 < c)
    (hcondA : ∀ x, DirectionalCaccioppoli.directionalWeight u i x ^ (-(1 / 2 : ℝ)) *
      (ρ (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
        ρ' (DirectionalCaccioppoli.directionalWeight u i x)) ≤
      c * DirectionalCaccioppoli.directionalWeight u j x ^ (1 / 2 : ℝ)) :
    ∃ C_rhs : ℝ, 0 ≤ C_rhs ∧ ∀ R : ℝ, 1 ≤ R →
      (∫ x, (∇ u x i) ^ 2 *
        (phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
          omegaWeight u i ρ' x) *
        fderiv ℝ (fderiv ℝ f) (∇ u x)
          (∇ (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R) x)
          (∇ (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R) x)) ≤ C_rhs := by
  obtain ⟨Cη, hCη_nn, hCη_bound⟩ :=
    DirectionalCaccioppoli.exists_bound_norm_gradient_radialBumpCutoff (n := 2)
  refine ⟨8 * c * Λ * Cη ^ 2, by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  let η : EuclideanSpace ℝ (Fin 2) → ℝ := DirectionalCaccioppoli.radialBumpCutoff (n := 2) R
  have hnonneg : ∀ p q, 0 ≤ fderiv ℝ (fderiv ℝ f) p q q :=
    hessian_nonneg_of_strictlyConvex hpos
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (∇ u x i) ^ 2 *
      (phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 / omegaWeight u i ρ' x) *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)
  let G : EuclideanSpace ℝ (Fin 2) → ℝ :=
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)).indicator
      (fun _ ↦ (1 / 2 : ℝ) * c * Λ * (Cη ^ 2 / R ^ 2))
  have hF_int : Integrable F :=
    integrable_caccioppoli_rhs hf hu hρ hρDeriv_cont hρDeriv_pos i hR_pos
  have hG_int : Integrable G :=
    (integrableOn_const
      (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin 2)))
        (r := 2 * R)).ne).integrable_indicator measurableSet_closedBall
  have hpt : ∀ x, F x ≤ G x := fun x ↦ by
    dsimp [G]
    by_cases hx : x ∈ Function.support (∇ η)
    · have hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) :=
        (DirectionalCaccioppoli.support_gradient_radialBumpCutoff_subset hR_pos hx).1
      rw [Set.indicator_of_mem hx_ball]
      have h1 : (∇ u x i) ^ 2 *
          (phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
            omegaWeight u i ρ' x) ≤
          (1 / 2 : ℝ) * c * DirectionalCaccioppoli.directionalWeight u j x ^ (1 / 2 : ℝ) := by
        have h_rw := rhs_weight_le u i (ρ := ρ) hρDeriv_pos x
        have h_ca := mul_le_mul_of_nonneg_left (hcondA x) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        linarith
      have h2 : fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x) ≤
          (Λ / (1 + ‖∇ u x‖)) * (Cη ^ 2 / R ^ 2) := by
        have hdec_x := hdec_pt (∇ u x) (∇ η x)
        have hnorm_sq : ‖∇ η x‖ ^ 2 ≤ Cη ^ 2 / R ^ 2 := by
          have hb := hCη_bound R hR_pos x
          rw [← div_pow]
          exact sq_le_sq' (by linarith [norm_nonneg (∇ η x), div_nonneg hCη_nn hR_pos.le]) hb
        exact hdec_x.trans (mul_le_mul_of_nonneg_left hnorm_sq (by positivity))
      have h2_nn : 0 ≤ fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x) :=
        hnonneg (∇ u x) (∇ η x)
      have hΓj : DirectionalCaccioppoli.directionalWeight u j x ^ (1 / 2 : ℝ) ≤ 1 + ‖∇ u x‖ :=
        directionalWeight_rpow_half_le u j x
      have h1p_pos : 0 < 1 + ‖∇ u x‖ := by positivity
      have hΓj_nn :
          0 ≤ (1 / 2 : ℝ) * c * DirectionalCaccioppoli.directionalWeight u j x ^ (1 / 2 : ℝ) := by
        have hpow : 0 ≤ DirectionalCaccioppoli.directionalWeight u j x ^ (1 / 2 : ℝ) :=
          Real.rpow_nonneg (DirectionalCaccioppoli.directionalWeight_pos u j x).le _
        positivity
      calc F x
          ≤ ((1 / 2 : ℝ) * c * DirectionalCaccioppoli.directionalWeight u j x ^ (1 / 2 : ℝ)) *
              ((Λ / (1 + ‖∇ u x‖)) * (Cη ^ 2 / R ^ 2)) :=
            mul_le_mul h1 h2 h2_nn hΓj_nn
        _ = (1 / 2 : ℝ) * c * Λ * (Cη ^ 2 / R ^ 2) *
              (DirectionalCaccioppoli.directionalWeight u j x ^ (1 / 2 : ℝ) /
                (1 + ‖∇ u x‖)) := by ring
        _ ≤ (1 / 2 : ℝ) * c * Λ * (Cη ^ 2 / R ^ 2) * 1 := by
            gcongr
            exact (div_le_one h1p_pos).mpr hΓj
        _ = (1 / 2 : ℝ) * c * Λ * (Cη ^ 2 / R ^ 2) := by ring
    · have h0 : ∇ η x = 0 := Function.notMem_support.mp hx
      have hF0 : F x = 0 := by simp [F, h0]
      rw [hF0]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) x
  have hint_le := integral_mono hF_int hG_int hpt
  have hG_eq : (∫ x, G x) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)) *
        ((1 / 2 : ℝ) * c * Λ * (Cη ^ 2 / R ^ 2)) := by
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
  have hvol_le : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)) *
      ((1 / 2 : ℝ) * c * Λ * (Cη ^ 2 / R ^ 2)) ≤ 8 * c * Λ * Cη ^ 2 := by
    have hv := volume_real_closedBall_fin2_le (by linarith : 0 ≤ 2 * R)
    calc volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)) *
          ((1 / 2 : ℝ) * c * Λ * (Cη ^ 2 / R ^ 2))
        ≤ (2 * (2 * R)) ^ 2 * ((1 / 2 : ℝ) * c * Λ * (Cη ^ 2 / R ^ 2)) :=
          mul_le_mul_of_nonneg_right hv (by positivity)
      _ = 8 * c * Λ * Cη ^ 2 := by field_simp [hR_pos.ne']; ring
  exact hint_le.trans (hG_eq ▸ hvol_le)

private lemma caccioppoli_rhs_integral_le_of_condB
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hpos : IsStrictlyConvexHessian f)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hdec_pt : ∀ p q, fderiv ℝ (fderiv ℝ f) p q q ≤ (Λ / (1 + ‖p‖)) * ‖q‖ ^ 2)
    (hu : ContDiff ℝ 2 u)
    {ρ ρ' : ℝ → ℝ}
    (hρ : ∀ t ≥ 1, HasDerivWithinAt ρ (ρ' t) (Set.Ici 1) t)
    (hρDeriv_cont : ContinuousOn ρ' (Set.Ici 1))
    (hρDeriv_pos : ∀ t ≥ 1, 0 < ρ' t)
    (i : Fin 2)
    {M : ℝ}
    (hcondB : ∀ R > 0, R ^ (-2 : ℝ) * ∫ x in Metric.ball 0 R,
      DirectionalCaccioppoli.directionalWeight u i x ^ (-1 : ℝ) *
        (ρ (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
          ρ' (DirectionalCaccioppoli.directionalWeight u i x)) ≤ M) :
    ∃ C_rhs : ℝ, 0 ≤ C_rhs ∧ ∀ R : ℝ, 1 ≤ R →
      (∫ x, (∇ u x i) ^ 2 *
        (phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
          omegaWeight u i ρ' x) *
        fderiv ℝ (fderiv ℝ f) (∇ u x)
          (∇ (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R) x)
          (∇ (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R) x)) ≤ C_rhs := by
  obtain ⟨Cη, hCη_nn, hCη_bound⟩ :=
    DirectionalCaccioppoli.exists_bound_norm_gradient_radialBumpCutoff (n := 2)
  have hM_nn : 0 ≤ M := by
    have h1 := hcondB 1 zero_lt_one
    have hint_nn : 0 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        DirectionalCaccioppoli.directionalWeight u i x ^ (-1 : ℝ) *
          (ρ (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
            ρ' (DirectionalCaccioppoli.directionalWeight u i x)) := by
      refine setIntegral_nonneg measurableSet_ball fun x _ ↦ ?_
      have ht_pos : 0 < DirectionalCaccioppoli.directionalWeight u i x :=
        DirectionalCaccioppoli.directionalWeight_pos u i x
      have hρ' := hρDeriv_pos _ (DirectionalCaccioppoli.one_le_directionalWeight u i x)
      positivity
    rw [Real.one_rpow, one_mul] at h1
    exact hint_nn.trans h1
  refine ⟨(9 / 2 : ℝ) * Λ * Cη ^ 2 * M, by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have h3R_pos : 0 < 3 * R := by linarith
  let η : EuclideanSpace ℝ (Fin 2) → ℝ := DirectionalCaccioppoli.radialBumpCutoff (n := 2) R
  have hnonneg : ∀ p q, 0 ≤ fderiv ℝ (fderiv ℝ f) p q q :=
    hessian_nonneg_of_strictlyConvex hpos
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (∇ u x i) ^ 2 *
      (phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 / omegaWeight u i ρ' x) *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)
  let Bfn : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    DirectionalCaccioppoli.directionalWeight u i x ^ (-1 : ℝ) *
      (ρ (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
        ρ' (DirectionalCaccioppoli.directionalWeight u i x))
  let G : EuclideanSpace ℝ (Fin 2) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 * R)).indicator
      (fun x ↦ ((9 / 2 : ℝ) * Λ * Cη ^ 2) * (3 * R) ^ (-2 : ℝ) * Bfn x)
  have hΓ_cont : Continuous (DirectionalCaccioppoli.directionalWeight u i) :=
    continuous_directionalWeight hu i
  have hρ_cont : ContinuousOn ρ (Set.Ici 1) := fun t ht ↦ (hρ t ht).continuousWithinAt
  have hF_int : Integrable F :=
    integrable_caccioppoli_rhs hf hu hρ hρDeriv_cont hρDeriv_pos i hR_pos
  have hBfn_cont : Continuous Bfn := by
    have hp : Continuous (fun x ↦ DirectionalCaccioppoli.directionalWeight u i x ^ (-1 : ℝ)) :=
      hΓ_cont.rpow_const fun x ↦ Or.inl (DirectionalCaccioppoli.directionalWeight_pos u i x).ne'
    have hnum : Continuous (fun x ↦ ρ (DirectionalCaccioppoli.directionalWeight u i x) ^ 2) :=
      (hρ_cont.comp_continuous hΓ_cont (DirectionalCaccioppoli.one_le_directionalWeight u i)).pow 2
    have hden : Continuous (fun x ↦ ρ' (DirectionalCaccioppoli.directionalWeight u i x)) :=
      hρDeriv_cont.comp_continuous hΓ_cont (DirectionalCaccioppoli.one_le_directionalWeight u i)
    exact hp.mul
      (hnum.div hden fun x ↦
        (hρDeriv_pos _ (DirectionalCaccioppoli.one_le_directionalWeight u i x)).ne')
  have hBfn_intOn : IntegrableOn Bfn (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 * R)) :=
    (hBfn_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (3 * R))).mono_set Metric.ball_subset_closedBall
  have hG_intOn : IntegrableOn (fun x ↦ ((9 / 2 : ℝ) * Λ * Cη ^ 2) * (3 * R) ^ (-2 : ℝ) * Bfn x)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 * R)) :=
    hBfn_intOn.const_mul (((9 / 2 : ℝ) * Λ * Cη ^ 2) * (3 * R) ^ (-2 : ℝ))
  have hG_int : Integrable G := hG_intOn.integrable_indicator measurableSet_ball
  have hpt : ∀ x, F x ≤ G x := fun x ↦ by
    dsimp [G]
    by_cases hx : x ∈ Function.support (∇ η)
    · have hx_cball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) :=
        (DirectionalCaccioppoli.support_gradient_radialBumpCutoff_subset hR_pos hx).1
      have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 * R) := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx_cball
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      rw [Set.indicator_of_mem hx_ball]
      have h1 : (∇ u x i) ^ 2 *
          (phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
            omegaWeight u i ρ' x) ≤
          (1 / 2 : ℝ) * DirectionalCaccioppoli.directionalWeight u i x ^ (-(1 / 2 : ℝ)) *
            (ρ (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
              ρ' (DirectionalCaccioppoli.directionalWeight u i x)) :=
        rhs_weight_le u i hρDeriv_pos x
      have h2 : fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x) ≤
          (Λ / (1 + ‖∇ u x‖)) * (Cη ^ 2 / R ^ 2) := by
        have hdec_x := hdec_pt (∇ u x) (∇ η x)
        have hnorm_sq : ‖∇ η x‖ ^ 2 ≤ Cη ^ 2 / R ^ 2 := by
          have hb := hCη_bound R hR_pos x
          rw [← div_pow]
          exact sq_le_sq' (by linarith [norm_nonneg (∇ η x), div_nonneg hCη_nn hR_pos.le]) hb
        exact hdec_x.trans (mul_le_mul_of_nonneg_left hnorm_sq (by positivity))
      have h2_nn : 0 ≤ fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x) :=
        hnonneg (∇ u x) (∇ η x)
      set t : ℝ := DirectionalCaccioppoli.directionalWeight u i x
      have ht_pos : 0 < t := DirectionalCaccioppoli.directionalWeight_pos u i x
      have hΓi_half : t ^ (1 / 2 : ℝ) ≤ 1 + ‖∇ u x‖ :=
        directionalWeight_rpow_half_le u i x
      have hinv_le : (1 + ‖∇ u x‖)⁻¹ ≤ t ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg ht_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos (1 / 2 : ℝ)) hΓi_half
      have hpow_neg1 : t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) = t ^ (-1 : ℝ) := by
        rw [← Real.rpow_add ht_pos]
        norm_num
      have hR_pow : Cη ^ 2 / R ^ 2 = (9 * Cη ^ 2) * (3 * R) ^ (-2 : ℝ) := by
        have hr2 : (3 * R) ^ (-2 : ℝ) = ((3 * R) ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h3R_pos.le,
            Real.rpow_natCast]
        rw [hr2]
        field_simp [hR_pos.ne']
        ring
      have hρ't : 0 < ρ' t := hρDeriv_pos t (DirectionalCaccioppoli.one_le_directionalWeight u i x)
      have hrhs_nn : 0 ≤ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) * (ρ t ^ 2 / ρ' t) := by
        have hp : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht_pos.le _
        positivity
      calc F x
          ≤ ((1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) * (ρ t ^ 2 / ρ' t)) *
              ((Λ / (1 + ‖∇ u x‖)) * (Cη ^ 2 / R ^ 2)) :=
            mul_le_mul h1 h2 h2_nn hrhs_nn
        _ = ((1 / 2 : ℝ) * Λ * (Cη ^ 2 / R ^ 2)) *
              (t ^ (-(1 / 2 : ℝ)) * (1 + ‖∇ u x‖)⁻¹) * (ρ t ^ 2 / ρ' t) := by
            rw [div_eq_mul_inv Λ (1 + ‖∇ u x‖)]; ring
        _ ≤ ((1 / 2 : ℝ) * Λ * (Cη ^ 2 / R ^ 2)) *
              (t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) * (ρ t ^ 2 / ρ' t) := by
            gcongr
        _ = ((1 / 2 : ℝ) * Λ * ((9 * Cη ^ 2) * (3 * R) ^ (-2 : ℝ))) *
              t ^ (-1 : ℝ) * (ρ t ^ 2 / ρ' t) := by
            rw [hpow_neg1, hR_pow]
        _ = ((9 / 2 : ℝ) * Λ * Cη ^ 2) * (3 * R) ^ (-2 : ℝ) * Bfn x := by
            dsimp [Bfn, t]; ring
    · have h0 : ∇ η x = 0 := Function.notMem_support.mp hx
      have hF0 : F x = 0 := by simp [F, h0]
      rw [hF0]
      refine Set.indicator_nonneg (fun y _ ↦ ?_) x
      have ht_pos : 0 < DirectionalCaccioppoli.directionalWeight u i y :=
        DirectionalCaccioppoli.directionalWeight_pos u i y
      have hρ' := hρDeriv_pos _ (DirectionalCaccioppoli.one_le_directionalWeight u i y)
      have hrp1 : 0 ≤ (3 * R) ^ (-2 : ℝ) := Real.rpow_nonneg h3R_pos.le _
      have hrp2 : 0 ≤ DirectionalCaccioppoli.directionalWeight u i y ^ (-1 : ℝ) :=
        Real.rpow_nonneg ht_pos.le _
      dsimp [Bfn]
      positivity
  have hint_le := integral_mono hF_int hG_int hpt
  have hG_eq : (∫ x, G x) = ((9 / 2 : ℝ) * Λ * Cη ^ 2) *
      ((3 * R) ^ (-2 : ℝ) * ∫ x in Metric.ball 0 (3 * R), Bfn x) := by
    rw [integral_indicator measurableSet_ball, integral_const_mul]
    ring
  rw [hG_eq] at hint_le
  exact hint_le.trans (mul_le_mul_of_nonneg_left (hcondB (3 * R) h3R_pos) (by positivity))

/-! ### Part 3: General weighted Bernstein theorems (`\ref{pr 2 theo 1}`) -/

private lemma continuous_nonneg_eq_zero_of_ball_integral_zero
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    (hint0 : ∀ R : ℝ, 0 < R → (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, g x) = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    g x = 0 := by
  by_contra hne
  have hgx_pos : 0 < g x := lt_of_le_of_ne (hg_nn x) (Ne.symm hne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g x / 2)
    (half_pos hgx_pos)
  let r : ℝ := min δ 1
  have hr_pos : 0 < r := lt_min hδ_pos zero_lt_one
  let R₀ : ℝ := ‖x‖ + 1
  have hR₀_pos : 0 < R₀ := by positivity
  have hsub : Metric.ball x r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    calc ‖y‖ = ‖x + (y - x)‖ := by simp
      _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
      _ < R₀ := by dsimp [R₀, r]; linarith [min_le_right δ 1]
  have hlow : ∀ y ∈ Metric.ball x r, g x / 2 ≤ g y := fun y hy ↦ by
    rw [Metric.mem_ball] at hy
    have hdist : dist (g y) (g x) < g x / 2 := hδ (hy.trans_le (min_le_left δ 1))
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    linarith
  have hg_int_R₀ : IntegrableOn g (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀) :=
    (hg_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R₀)).mono_set Metric.ball_subset_closedBall
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ g x / 2) (Metric.ball x r) :=
    integrableOn_const (measure_ball_lt_top (x := x) (r := r)).ne
  have h1 : (g x / 2) * volume.real (Metric.ball x r) ≤ ∫ y in Metric.ball x r, g y := by
    have hm := setIntegral_mono_on hconst_int (hg_int_R₀.mono_set hsub) measurableSet_ball hlow
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at hm
  have h2 : (∫ y in Metric.ball x r, g y) ≤
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, g y :=
    setIntegral_mono_set hg_int_R₀ (Eventually.of_forall hg_nn) hsub.eventuallySubset
  rw [hint0 R₀ hR₀_pos] at h2
  have hvol_pos : 0 < volume.real (Metric.ball x r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr_pos).ne'
      (measure_ball_lt_top (x := x) (r := r)).ne
  have hprod_pos : 0 < (g x / 2) * volume.real (Metric.ball x r) :=
    mul_pos (half_pos hgx_pos) hvol_pos
  linarith

private lemma ball_integral_zero_of_caccioppoli_bound
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hnonneg : ∀ p q, 0 ≤ fderiv ℝ (fderiv ℝ f) p q q)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp f u x = 0)
    (i : Fin 2) {ρ ρ' : ℝ → ℝ}
    (hΦ : ∀ t ≥ 1, HasDerivAt (phiWeight ρ ρ') (phiDerivWeight ρ ρ' t) t)
    (hΦ' : ContinuousOn (phiDerivWeight ρ ρ') (Set.Ici 1))
    (hΦ_nn : ∀ x, 0 ≤ phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x))
    (hω_cont : Continuous (omegaWeight u i ρ'))
    (hω_pos : ∀ x, 0 < omegaWeight u i ρ' x)
    (hω_le : ∀ x, omegaWeight u i ρ' x ≤
      phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) +
        2 * (∇ u x i) ^ 2 * phiDerivWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x))
    {C_rhs : ℝ} (hC_rhs_nn : 0 ≤ C_rhs)
    (hC_rhs_bound : ∀ R : ℝ, 1 ≤ R →
      (∫ x, (∇ u x i) ^ 2 *
        (phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
          omegaWeight u i ρ' x) *
        fderiv ℝ (fderiv ℝ f) (∇ u x)
          (∇ (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R) x)
          (∇ (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R) x)) ≤ C_rhs)
    (hg_cont : Continuous (fun x ↦ omegaWeight u i ρ' x *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x)))
    (hg_nn : ∀ x, 0 ≤ omegaWeight u i ρ' x *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x))
    (hg_int : Integrable (fun x ↦ omegaWeight u i ρ' x *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x)) volume)
    (hball_le_η : ∀ R₀ R : ℝ, 0 < R → R₀ ≤ R →
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
        omegaWeight u i ρ' x *
          fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x)) ≤
        ∫ x, DirectionalCaccioppoli.radialBumpCutoff (n := 2) R x ^ 2 * (omegaWeight u i ρ' x *
          fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x)))
    (R₀ : ℝ) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
      omegaWeight u i ρ' x *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x)) = 0 := by
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∇ u y i
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    omegaWeight u i ρ' x * fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)
  let I_R₀ : ℝ := ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, g x
  have hI_nn : 0 ≤ I_R₀ := setIntegral_nonneg measurableSet_ball fun x _ ↦ hg_nn x
  have hcs_bound : ∀ R : ℝ, max R₀ 1 ≤ R →
      I_R₀ ^ 2 ≤ 4 * C_rhs *
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) \ Metric.ball 0 R,
          g x := by
    intro R hR
    have hR1 : 1 ≤ R := (le_max_right R₀ 1).trans hR
    have hRR₀ : R₀ ≤ R := (le_max_left R₀ 1).trans hR
    have hR_pos : 0 < R := by linarith
    let η : EuclideanSpace ℝ (Fin 2) → ℝ := DirectionalCaccioppoli.radialBumpCutoff (n := 2) R
    have hη_grad_meas : Measurable (∇ η) :=
      ((DirectionalCaccioppoli.contDiff_radialBumpCutoff (n := 2) (m := 1) R).continuous_gradient
        one_ne_zero).measurable
    have hcs := DirectionalCaccioppoli.caccioppoli_directional_cauchy_schwarz_le
      hf hu hnonneg hsol i hΦ hΦ'
      hΦ_nn (DirectionalCaccioppoli.contDiff_radialBumpCutoff R)
      (DirectionalCaccioppoli.hasCompactSupport_radialBumpCutoff hR_pos) hω_cont hω_pos hω_le
    have h_ann : (∫ x in Function.support (∇ η), η x ^ 2 * g x) ≤
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) \ Metric.ball 0 R,
          g x := by
      have hsub_ann :=
        DirectionalCaccioppoli.support_gradient_radialBumpCutoff_subset (n := 2) hR_pos
      have hη_sq_int : Integrable (fun x ↦ η x ^ 2 * g x) := by
        have hcont : Continuous (fun x ↦ η x ^ 2 * g x) :=
          ((DirectionalCaccioppoli.contDiff_radialBumpCutoff (m := 1) R).continuous.pow 2).mul
            hg_cont
        have hsupp : HasCompactSupport (fun x ↦ η x ^ 2 * g x) := by
          refine HasCompactSupport.of_support_subset_isCompact
            (DirectionalCaccioppoli.hasCompactSupport_radialBumpCutoff hR_pos).isCompact
            fun x hx ↦ ?_
          exact subset_tsupport η fun h0 ↦ by
            simp only [Function.mem_support, ne_eq, mul_eq_zero, sq_eq_zero_iff] at hx
            exact hx (Or.inl h0)
        exact hcont.integrable_of_hasCompactSupport hsupp
      have h_le_g : (∫ x in Function.support (∇ η), η x ^ 2 * g x) ≤
          ∫ x in Function.support (∇ η), g x := by
        refine setIntegral_mono_on hη_sq_int.integrableOn hg_int.integrableOn
          (measurableSet_support hη_grad_meas) fun x _ ↦ ?_
        have hη0 : 0 ≤ η x := DirectionalCaccioppoli.radialBumpCutoff_nonneg R x
        have hη1 : η x ≤ 1 := DirectionalCaccioppoli.radialBumpCutoff_le_one R x
        have hη_sq1 : η x ^ 2 ≤ 1 := by nlinarith
        exact mul_le_of_le_one_left (hg_nn x) hη_sq1
      exact h_le_g.trans (setIntegral_mono_set hg_int.integrableOn (Eventually.of_forall hg_nn)
        hsub_ann.eventuallySubset)
    have h_rhs_supp : (∫ x in Function.support (∇ η), (∇ u x i) ^ 2 *
        (phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
          omegaWeight u i ρ' x) *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)) ≤ C_rhs := by
      have heq_full : (∫ x in Function.support (∇ η), (∇ u x i) ^ 2 *
          (phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
            omegaWeight u i ρ' x) *
          fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)) =
          ∫ x, (∇ u x i) ^ 2 *
            (phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
              omegaWeight u i ρ' x) *
            fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        simp [Function.notMem_support.mp hx]
      rw [heq_full]
      exact hC_rhs_bound R hR1
    have h_ann_nn : 0 ≤ ∫ x in Function.support (∇ η), η x ^ 2 * g x :=
      setIntegral_nonneg (measurableSet_support hη_grad_meas)
        fun x _ ↦ mul_nonneg (sq_nonneg _) (hg_nn x)
    have heq_lhs : (∫ x, η x ^ 2 * omegaWeight u i ρ' x *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)) = ∫ x, η x ^ 2 * g x := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp [g, w]; ring
    have heq_supp : (∫ x in Function.support (∇ η), η x ^ 2 * omegaWeight u i ρ' x *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)) =
        ∫ x in Function.support (∇ η), η x ^ 2 * g x := by
      refine setIntegral_congr_fun (measurableSet_support hη_grad_meas) fun x _ ↦ ?_
      dsimp [g, w]; ring
    rw [heq_lhs, heq_supp] at hcs
    have hI_sq : I_R₀ ^ 2 ≤ (∫ x, η x ^ 2 * g x) ^ 2 :=
      pow_le_pow_left₀ hI_nn (hball_le_η R₀ R hR_pos hRR₀) 2
    calc I_R₀ ^ 2
        ≤ (∫ x, η x ^ 2 * g x) ^ 2 := hI_sq
      _ ≤ 4 * (∫ x in Function.support (∇ η), η x ^ 2 * g x) *
            (∫ x in Function.support (∇ η), (∇ u x i) ^ 2 *
              (phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
                omegaWeight u i ρ' x) *
              fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)) := hcs
      _ ≤ 4 * (∫ x in Function.support (∇ η), η x ^ 2 * g x) * C_rhs :=
          mul_le_mul_of_nonneg_left h_rhs_supp (mul_nonneg (by norm_num) h_ann_nn)
      _ = 4 * C_rhs * (∫ x in Function.support (∇ η), η x ^ 2 * g x) := by ring
      _ ≤ 4 * C_rhs *
            ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) \ Metric.ball 0 R,
              g x :=
          mul_le_mul_of_nonneg_left h_ann (mul_nonneg (by norm_num) hC_rhs_nn)
  have htend0 : Tendsto (fun R : ℝ ↦ 4 * C_rhs *
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) \ Metric.ball 0 R, g x)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (DirectionalCaccioppoli.tendsto_annulus_integral_zero_of_integrable hg_int).const_mul
        (4 * C_rhs)
  have hI_sq_le : I_R₀ ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend0
      ((eventually_ge_atTop (max R₀ 1)).mono fun R hR ↦ hcs_bound R hR)
  exact sq_eq_zero_iff.mp (le_antisymm hI_sq_le (sq_nonneg I_R₀))

private lemma bernstein_linear_weight_aux
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hpos : IsStrictlyConvexHessian f)
    (hdec : HasLinearHessianDecay f)
    (hu : ContDiff ℝ 2 u)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp f u x = 0)
    {ρ ρ' : ℝ → ℝ}
    (hρ : ∀ t ≥ 1, HasDerivWithinAt ρ (ρ' t) (Set.Ici 1) t)
    (hρDeriv_cont : ContinuousOn ρ' (Set.Ici 1))
    (hρ_pos : ∀ t ≥ 1, 0 < ρ t)
    (hρDeriv_pos : ∀ t ≥ 1, 0 < ρ' t)
    (hPhi_nonpos : ∀ t ≥ 1,
      -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * ρ t + t ^ (-(1 / 2 : ℝ)) * ρ' t ≤ 0)
    (i j : Fin 2)
    (hcond :
      (∃ c : ℝ, 0 < c ∧ ∀ x,
        DirectionalCaccioppoli.directionalWeight u i x ^ (-(1 / 2 : ℝ)) *
          (ρ (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
            ρ' (DirectionalCaccioppoli.directionalWeight u i x)) ≤
          c * DirectionalCaccioppoli.directionalWeight u j x ^ (1 / 2 : ℝ)) ∨
      (∃ M : ℝ, ∀ R > 0,
        R ^ (-2 : ℝ) * ∫ x in Metric.ball 0 R,
          DirectionalCaccioppoli.directionalWeight u i x ^ (-1 : ℝ) *
            (ρ (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
              ρ' (DirectionalCaccioppoli.directionalWeight u i x)) ≤ M)) :
    DirectionalCaccioppoli.IsAffinePlanarFun u := by
  obtain ⟨Λ, hΛ, hdec_pt⟩ := hessian_apply_le_of_linearHessianDecay hdec
  have hnonneg : ∀ p q, 0 ≤ fderiv ℝ (fderiv ℝ f) p q q :=
    hessian_nonneg_of_strictlyConvex hpos
  have hΦ : ∀ t ≥ 1, HasDerivAt (phiWeight ρ ρ') (phiDerivWeight ρ ρ' t) t :=
    hasDerivAt_phiWeight hρ
  have hΦ' : ContinuousOn (phiDerivWeight ρ ρ') (Set.Ici 1) :=
    continuousOn_phiDerivWeight hρ hρDeriv_cont
  have hΦ_nn :
      ∀ x, 0 ≤ phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) := fun x ↦ by
    have ht1 : 1 ≤ DirectionalCaccioppoli.directionalWeight u i x :=
      DirectionalCaccioppoli.one_le_directionalWeight u i x
    dsimp [phiWeight]
    rw [rhoExt_of_one_le ht1]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (hρ_pos _ ht1).le
  have hω_cont : Continuous (omegaWeight u i ρ') := continuous_omegaWeight hu i hρDeriv_cont
  have hω_pos : ∀ x, 0 < omegaWeight u i ρ' x := omegaWeight_pos u i hρDeriv_pos
  have hω_le : ∀ x, omegaWeight u i ρ' x ≤
      phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) +
        2 * (∇ u x i) ^ 2 * phiDerivWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) :=
    omegaWeight_le_caccioppoli u i hPhi_nonpos
  obtain ⟨C_rhs, hC_rhs_nn, hC_rhs_bound⟩ : ∃ C_rhs : ℝ, 0 ≤ C_rhs ∧ ∀ R : ℝ, 1 ≤ R →
      (∫ x, (∇ u x i) ^ 2 *
        (phiWeight ρ ρ' (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
          omegaWeight u i ρ' x) *
        fderiv ℝ (fderiv ℝ f) (∇ u x)
          (∇ (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R) x)
          (∇ (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R) x)) ≤ C_rhs := by
    rcases hcond with ⟨c, hc, hcondA⟩ | ⟨M, hcondB⟩
    · exact caccioppoli_rhs_integral_le_of_condA hf hpos hΛ hdec_pt hu hρ hρDeriv_cont hρDeriv_pos
        i j hc hcondA
    · exact caccioppoli_rhs_integral_le_of_condB hf hpos hΛ hdec_pt hu hρ hρDeriv_cont hρDeriv_pos
        i hcondB
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∇ u y i
  have hw_cd : ContDiff ℝ 1 w :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
      (hu.gradient_right (m := 1) le_rfl)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    omegaWeight u i ρ' x * fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)
  have hg_cont : Continuous g := by
    have hfd2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
      (hf.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
    have hhess : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)) :=
      ((hfd2.comp (hu.continuous_gradient two_ne_zero)).clm_apply
        (hw_cd.continuous_gradient one_ne_zero)).clm_apply
        (hw_cd.continuous_gradient one_ne_zero)
    exact hω_cont.mul hhess
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦
    mul_nonneg (hω_pos x).le (hnonneg (∇ u x) (∇ w x))
  have hball_le_η : ∀ R₀ R : ℝ, 0 < R → R₀ ≤ R →
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, g x) ≤
        ∫ x, DirectionalCaccioppoli.radialBumpCutoff (n := 2) R x ^ 2 * g x := by
    intro R₀ R hR hR₀R
    have h1 : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, g x) =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
          DirectionalCaccioppoli.radialBumpCutoff (n := 2) R x ^ 2 * g x := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hx
      rw [DirectionalCaccioppoli.radialBumpCutoff_eq_one_of_norm_lt (hx.trans_le hR₀R),
        one_pow, one_mul]
    have hint :
        Integrable (fun x ↦ DirectionalCaccioppoli.radialBumpCutoff (n := 2) R x ^ 2 * g x) := by
      have hcont :
          Continuous (fun x ↦ DirectionalCaccioppoli.radialBumpCutoff (n := 2) R x ^ 2 * g x) :=
        ((DirectionalCaccioppoli.contDiff_radialBumpCutoff (m := 1) R).continuous.pow 2).mul hg_cont
      have hsupp : HasCompactSupport
          (fun x ↦ DirectionalCaccioppoli.radialBumpCutoff (n := 2) R x ^ 2 * g x) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (DirectionalCaccioppoli.hasCompactSupport_radialBumpCutoff hR).isCompact fun x hx ↦ ?_
        exact subset_tsupport (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R) fun h0 ↦ by
          simp only [Function.mem_support, ne_eq, mul_eq_zero, sq_eq_zero_iff] at hx
          exact hx (Or.inl h0)
      exact hcont.integrable_of_hasCompactSupport hsupp
    rw [h1]
    exact setIntegral_le_integral hint
      (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (hg_nn x))
  have hg_int : Integrable g volume := by
    refine DirectionalCaccioppoli.integrable_of_ball_integral_le
      hg_cont.locallyIntegrable hg_nn (R₀ := 1)
      (C := 4 * C_rhs) fun R hR ↦ ?_
    have hR_pos : 0 < R := by linarith
    have hquad := DirectionalCaccioppoli.caccioppoli_directional_quadratic_le
      hf hu hnonneg hsol i hΦ hΦ'
      (DirectionalCaccioppoli.contDiff_radialBumpCutoff R)
      (DirectionalCaccioppoli.hasCompactSupport_radialBumpCutoff hR_pos)
      hω_cont hω_pos hω_le
    have hquad' :
        (∫ x, DirectionalCaccioppoli.radialBumpCutoff (n := 2) R x ^ 2 * g x) ≤ 4 * C_rhs := by
      have heq : (fun x ↦
          DirectionalCaccioppoli.radialBumpCutoff (n := 2) R x ^ 2 * omegaWeight u i ρ' x *
          fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)) =
          fun x ↦ DirectionalCaccioppoli.radialBumpCutoff (n := 2) R x ^ 2 * g x := by
        ext x; dsimp [g]; ring
      rw [heq] at hquad
      exact hquad.trans (mul_le_mul_of_nonneg_left (hC_rhs_bound R hR) (by norm_num))
    exact (hball_le_η R R hR_pos le_rfl).trans hquad'
  have hint_ball_zero : ∀ R₀ : ℝ, 0 < R₀ →
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, g x) = 0 := fun R₀ _ ↦
    ball_integral_zero_of_caccioppoli_bound hf hu hnonneg hsol i hΦ hΦ' hΦ_nn hω_cont hω_pos
      hω_le hC_rhs_nn hC_rhs_bound hg_cont hg_nn hg_int hball_le_η R₀
  have hg_zero : ∀ x, g x = 0 :=
    continuous_nonneg_eq_zero_of_ball_integral_zero hg_cont hg_nn hint_ball_zero
  rw [isStrictlyConvexHessian_def] at hpos
  have hgrad_zero : ∀ x, ∇ (fun y ↦ ∇ u y i) x = 0 := fun x ↦ by
    by_contra hne
    have hgx : omegaWeight u i ρ' x * fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x) = 0 :=
      hg_zero x
    have hhess_pos : 0 < fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x) :=
      hpos (∇ u x) (∇ w x) hne
    have hprod_pos : 0 < omegaWeight u i ρ' x * fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x) :=
      mul_pos (hω_pos x) hhess_pos
    linarith
  exact DirectionalCaccioppoli.isAffinePlanarFun_of_gradient_partial_eq_zero
    hf hu hpos hsol ⟨i, hgrad_zero⟩

/-- Directional weighted Bernstein theorem for divergence-form variational equations
`DirectionalCaccioppoli.variationalDivOp f u = 0` on `ℝ²` under linear Hessian decay
`HasLinearHessianDecay f` and any admissible `C¹` weight `ρ : [1, ∞) → (0, ∞)` satisfying
`ρ'(t) > 0` and `(t ^ (-1 / 2) * ρ(t))' ≤ 0`. -/
theorem bernstein_linear_weight_dir
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hpos : IsStrictlyConvexHessian f)
    (hdec : HasLinearHessianDecay f)
    (hu : ContDiff ℝ 2 u)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp f u x = 0)
    {ρ ρ' : ℝ → ℝ}
    (hρ : ∀ t ≥ 1, HasDerivWithinAt ρ (ρ' t) (Set.Ici 1) t)
    (hρDeriv_cont : ContinuousOn ρ' (Set.Ici 1))
    (hρ_pos : ∀ t ≥ 1, 0 < ρ t)
    (hρDeriv_pos : ∀ t ≥ 1, 0 < ρ' t)
    (hPhi_nonpos : ∀ t ≥ 1,
      -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * ρ t + t ^ (-(1 / 2 : ℝ)) * ρ' t ≤ 0)
    {i j : Fin 2} (hij : i ≠ j)
    (hcond :
      (∃ c : ℝ, 0 < c ∧ ∀ x,
        DirectionalCaccioppoli.directionalWeight u i x ^ (-(1 / 2 : ℝ)) *
          (ρ (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
            ρ' (DirectionalCaccioppoli.directionalWeight u i x)) ≤
          c * DirectionalCaccioppoli.directionalWeight u j x ^ (1 / 2 : ℝ)) ∨
      (∃ M : ℝ, ∀ R > 0,
        R ^ (-2 : ℝ) * ∫ x in Metric.ball 0 R,
          DirectionalCaccioppoli.directionalWeight u i x ^ (-1 : ℝ) *
            (ρ (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 /
              ρ' (DirectionalCaccioppoli.directionalWeight u i x)) ≤ M)) :
    DirectionalCaccioppoli.IsAffinePlanarFun u := by
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact bernstein_linear_weight_aux hf hpos hdec hu hsol hρ hρDeriv_cont hρ_pos hρDeriv_pos
      hPhi_nonpos 0 1 hcond
  · exact bernstein_linear_weight_aux hf hpos hdec hu hsol hρ hρDeriv_cont hρ_pos hρDeriv_pos
      hPhi_nonpos 1 0 hcond
  · exact False.elim (hij rfl)

/-- General weighted Bernstein theorem for divergence-form variational equations
`DirectionalCaccioppoli.variationalDivOp f u = 0` on `ℝ²` under linear Hessian decay
`HasLinearHessianDecay f` and an admissible `C¹` weight `ρ : [1, ∞) → (0, ∞)` on coordinate
directions `(0, 1)`. -/
theorem bernstein_linear_weight
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hpos : IsStrictlyConvexHessian f)
    (hdec : HasLinearHessianDecay f)
    (hu : ContDiff ℝ 2 u)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp f u x = 0)
    {ρ ρ' : ℝ → ℝ}
    (hρ : ∀ t ≥ 1, HasDerivWithinAt ρ (ρ' t) (Set.Ici 1) t)
    (hρDeriv_cont : ContinuousOn ρ' (Set.Ici 1))
    (hρ_pos : ∀ t ≥ 1, 0 < ρ t)
    (hρDeriv_pos : ∀ t ≥ 1, 0 < ρ' t)
    (hPhi_nonpos : ∀ t ≥ 1,
      -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * ρ t + t ^ (-(1 / 2 : ℝ)) * ρ' t ≤ 0)
    (hcond :
      (∃ c : ℝ, 0 < c ∧ ∀ x,
        DirectionalCaccioppoli.directionalWeight u 0 x ^ (-(1 / 2 : ℝ)) *
          (ρ (DirectionalCaccioppoli.directionalWeight u 0 x) ^ 2 /
            ρ' (DirectionalCaccioppoli.directionalWeight u 0 x)) ≤
          c * DirectionalCaccioppoli.directionalWeight u 1 x ^ (1 / 2 : ℝ)) ∨
      (∃ M : ℝ, ∀ R > 0,
        R ^ (-2 : ℝ) * ∫ x in Metric.ball 0 R,
          DirectionalCaccioppoli.directionalWeight u 0 x ^ (-1 : ℝ) *
            (ρ (DirectionalCaccioppoli.directionalWeight u 0 x) ^ 2 /
              ρ' (DirectionalCaccioppoli.directionalWeight u 0 x)) ≤ M)) :
    DirectionalCaccioppoli.IsAffinePlanarFun u :=
  bernstein_linear_weight_dir hf hpos hdec hu hsol hρ hρDeriv_cont hρ_pos hρDeriv_pos hPhi_nonpos
    (by decide : (0 : Fin 2) ≠ 1) hcond

/-! ### Part 4: Log-linear Bernstein theorems (`\ref{in theo 2}`) and minimal surface case -/

private lemma one_add_mul_two_add_two_log_sq_le {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) * (2 + 2 * Real.log (1 + r)) ^ 2 ≤ 108 * (r * Real.log (1 + r) ^ 2 + 1) := by
  have hlog_nn : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  by_cases hr2 : r ≤ 2
  · have hlog_le : Real.log (1 + r) ≤ r :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)
    have hsum : 2 + 2 * Real.log (1 + r) ≤ 6 := by linarith
    have hsq : (2 + 2 * Real.log (1 + r)) ^ 2 ≤ 6 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum 2
    have hmul : (1 + r) * (2 + 2 * Real.log (1 + r)) ^ 2 ≤ 3 * 6 ^ 2 :=
      mul_le_mul (by linarith) hsq (sq_nonneg _) (by norm_num)
    nlinarith [sq_nonneg (Real.log (1 + r))]
  · push Not at hr2
    have hexp1 : Real.exp 1 ≤ 1 + r := by linarith [Real.exp_one_lt_d9]
    have h1_le : 1 ≤ Real.log (1 + r) :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp1)
    have hsum : 2 + 2 * Real.log (1 + r) ≤ 4 * Real.log (1 + r) := by linarith
    have hsq : (2 + 2 * Real.log (1 + r)) ^ 2 ≤ (4 * Real.log (1 + r)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum 2
    have h1r : 1 + r ≤ 2 * r := by linarith
    have hmul : (1 + r) * (2 + 2 * Real.log (1 + r)) ^ 2 ≤
        (2 * r) * (4 * Real.log (1 + r)) ^ 2 :=
      mul_le_mul h1r hsq (sq_nonneg _) (by positivity)
    nlinarith

/-- Directional Bernstein theorem under linear Hessian decay `HasLinearHessianDecay f` and the
log-squared directional slope bound `HasLogLinearSlopeBound u i j` (`i ≠ j`). -/
theorem bernstein_linear_of_dir
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hpos : IsStrictlyConvexHessian f)
    (hdec : HasLinearHessianDecay f)
    (hu : ContDiff ℝ 2 u)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp f u x = 0)
    {i j : Fin 2} (hij : i ≠ j)
    (hslope : HasLogLinearSlopeBound u i j) :
    DirectionalCaccioppoli.IsAffinePlanarFun u := by
  let ρ : ℝ → ℝ := fun t ↦ Real.log (Real.exp 2 - 1 + t)
  let ρ' : ℝ → ℝ := fun t ↦ (Real.exp 2 - 1 + t)⁻¹
  have hexp2 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)
  have hρ_deriv : ∀ t ≥ 1, HasDerivWithinAt ρ (ρ' t) (Set.Ici 1) t := fun t ht ↦ by
    have hpos_arg : 0 < Real.exp 2 - 1 + t := by linarith
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp 2 - 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (Real.exp 2 - 1)
    have hd2 : HasDerivAt ρ (ρ' t) t := by
      simpa [ρ, ρ'] using hd1.log hpos_arg.ne'
    exact hd2.hasDerivWithinAt
  have hρDeriv_cont : ContinuousOn ρ' (Set.Ici 1) := by
    refine ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun t ht ↦ ?_
    have hmem : 1 ≤ t := Set.mem_Ici.mp ht
    change Real.exp 2 - 1 + t ≠ 0
    linarith
  have hρ_pos : ∀ t ≥ 1, 0 < ρ t := fun t ht ↦ by
    have hle : Real.exp 2 ≤ Real.exp 2 - 1 + t := by linarith
    have hlog : 2 ≤ ρ t := calc
      2 = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (Real.exp 2 - 1 + t) := Real.log_le_log (Real.exp_pos 2) hle
    linarith
  have hρDeriv_pos : ∀ t ≥ 1, 0 < ρ' t := fun t ht ↦ by
    dsimp [ρ']
    positivity
  have hPhi_nonpos : ∀ t ≥ 1,
      -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * ρ t + t ^ (-(1 / 2 : ℝ)) * ρ' t ≤ 0 := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith
    have hle : Real.exp 2 ≤ Real.exp 2 - 1 + t := by linarith
    have hlog : 2 ≤ ρ t := calc
      2 = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (Real.exp 2 - 1 + t) := Real.log_le_log (Real.exp_pos 2) hle
    have htr : t * ρ' t ≤ 1 := by
      dsimp [ρ']
      rw [← div_eq_mul_inv]
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    have hlin : -(1 / 2 : ℝ) * ρ t + t * ρ' t ≤ 0 := by linarith
    have hpow_eq : t ^ (-(3 / 2 : ℝ)) * t = t ^ (-(1 / 2 : ℝ)) :=
      rpow_neg_three_halves_mul_self ht_pos
    have hfac : -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * ρ t + t ^ (-(1 / 2 : ℝ)) * ρ' t =
        t ^ (-(3 / 2 : ℝ)) * (-(1 / 2 : ℝ) * ρ t + t * ρ' t) := by
      rw [← hpow_eq]
      ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht_pos.le _) hlin
  rw [hasLogLinearSlopeBound_def] at hslope
  simp_rw [partialDeriv_eq_gradient] at hslope
  obtain ⟨K, hK, hbound⟩ := hslope
  refine bernstein_linear_weight_dir hf hpos hdec hu hsol hρ_deriv hρDeriv_cont hρ_pos hρDeriv_pos
    hPhi_nonpos hij (Or.inl ⟨108 * Real.exp 2 * (2 * K + 1), by positivity, fun x ↦ ?_⟩)
  set Γ₁ : ℝ := DirectionalCaccioppoli.directionalWeight u i x
  set Γ₂ : ℝ := DirectionalCaccioppoli.directionalWeight u j x
  have hΓ₁_ge : 1 ≤ Γ₁ := DirectionalCaccioppoli.one_le_directionalWeight u i x
  have hΓ₁_pos : 0 < Γ₁ := by linarith
  have hΓ₂_ge : 1 ≤ Γ₂ := DirectionalCaccioppoli.one_le_directionalWeight u j x
  have harg_pos : 0 < Real.exp 2 - 1 + Γ₁ := by linarith
  have hdiv_eq : Γ₁ ^ (-(1 / 2 : ℝ)) * (ρ Γ₁ ^ 2 / ρ' Γ₁) =
      Γ₁ ^ (-(1 / 2 : ℝ)) * (Real.exp 2 - 1 + Γ₁) *
        (Real.log (Real.exp 2 - 1 + Γ₁)) ^ 2 := by
    dsimp [ρ, ρ']
    rw [div_inv_eq_mul]
    ring
  have hfront : Γ₁ ^ (-(1 / 2 : ℝ)) * (Real.exp 2 - 1 + Γ₁) ≤
      Real.exp 2 * (1 + |∇ u x i|) := by
    have hlin : Real.exp 2 - 1 + Γ₁ ≤ Real.exp 2 * Γ₁ := by nlinarith
    have hpow : Γ₁ ^ (-(1 / 2 : ℝ)) * Γ₁ = Γ₁ ^ (1 / 2 : ℝ) :=
      rpow_neg_half_mul_self hΓ₁_pos
    have hΓ₁_half : Γ₁ ^ (1 / 2 : ℝ) ≤ 1 + |∇ u x i| :=
      directionalWeight_rpow_half_le_one_add_abs u i x
    calc Γ₁ ^ (-(1 / 2 : ℝ)) * (Real.exp 2 - 1 + Γ₁)
        ≤ Γ₁ ^ (-(1 / 2 : ℝ)) * (Real.exp 2 * Γ₁) :=
          mul_le_mul_of_nonneg_left hlin (Real.rpow_nonneg hΓ₁_pos.le _)
      _ = Real.exp 2 * (Γ₁ ^ (-(1 / 2 : ℝ)) * Γ₁) := by ring
      _ = Real.exp 2 * Γ₁ ^ (1 / 2 : ℝ) := by rw [hpow]
      _ ≤ Real.exp 2 * (1 + |∇ u x i|) :=
          mul_le_mul_of_nonneg_left hΓ₁_half (Real.exp_pos 2).le
  have hlog_sq : (Real.log (Real.exp 2 - 1 + Γ₁)) ^ 2 ≤
      (2 + 2 * Real.log (1 + |∇ u x i|)) ^ 2 := by
    have harg_eq : Real.exp 2 - 1 + Γ₁ = Real.exp 2 + (∇ u x i) ^ 2 := by
      dsimp [Γ₁]
      rw [DirectionalCaccioppoli.directionalWeight_apply]
      ring
    have harg_le : Real.exp 2 - 1 + Γ₁ ≤ Real.exp 2 * (1 + |∇ u x i|) ^ 2 := by
      rw [harg_eq]
      nlinarith [sq_abs (∇ u x i), abs_nonneg (∇ u x i)]
    have hlog_le : Real.log (Real.exp 2 - 1 + Γ₁) ≤ 2 + 2 * Real.log (1 + |∇ u x i|) := by
      have hl := Real.log_le_log harg_pos harg_le
      rw [Real.log_mul (Real.exp_pos 2).ne' (by positivity), Real.log_exp, Real.log_pow] at hl
      norm_num at hl
      exact hl
    have hlog_nn : 0 ≤ Real.log (Real.exp 2 - 1 + Γ₁) := Real.log_nonneg (by linarith)
    exact pow_le_pow_left₀ hlog_nn hlog_le 2
  have hpoly_log : (1 + |∇ u x i|) * (2 + 2 * Real.log (1 + |∇ u x i|)) ^ 2 ≤
      108 * (|∇ u x i| * Real.log (1 + |∇ u x i|) ^ 2 + 1) :=
    one_add_mul_two_add_two_log_sq_le (abs_nonneg (∇ u x i))
  have hrhs_Γ₂ : K * (|∇ u x j| + 1) + 1 ≤ (2 * K + 1) * Γ₂ ^ (1 / 2 : ℝ) := by
    have hj_le : |∇ u x j| ≤ Γ₂ ^ (1 / 2 : ℝ) := by
      dsimp [Γ₂]
      rw [DirectionalCaccioppoli.directionalWeight_apply, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_sq (abs_nonneg (∇ u x j)), sq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have h1_le : 1 ≤ Γ₂ ^ (1 / 2 : ℝ) := Real.one_le_rpow hΓ₂_ge (by norm_num)
    nlinarith
  have hstep1 : Γ₁ ^ (-(1 / 2 : ℝ)) * (Real.exp 2 - 1 + Γ₁) *
      (Real.log (Real.exp 2 - 1 + Γ₁)) ^ 2 ≤
      (Real.exp 2 * (1 + |∇ u x i|)) * (2 + 2 * Real.log (1 + |∇ u x i|)) ^ 2 :=
    mul_le_mul hfront hlog_sq (sq_nonneg _) (by positivity)
  have hstep2 : 108 * (|∇ u x i| * Real.log (1 + |∇ u x i|) ^ 2 + 1) ≤
      108 * (K * (|∇ u x j| + 1) + 1) :=
    mul_le_mul_of_nonneg_left (add_le_add_left (hbound x) 1) (by norm_num)
  have hstep3 : 108 * (K * (|∇ u x j| + 1) + 1) ≤ 108 * ((2 * K + 1) * Γ₂ ^ (1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hrhs_Γ₂ (by norm_num)
  rw [hdiv_eq]
  calc Γ₁ ^ (-(1 / 2 : ℝ)) * (Real.exp 2 - 1 + Γ₁) * (Real.log (Real.exp 2 - 1 + Γ₁)) ^ 2
      ≤ (Real.exp 2 * (1 + |∇ u x i|)) * (2 + 2 * Real.log (1 + |∇ u x i|)) ^ 2 := hstep1
    _ = Real.exp 2 * ((1 + |∇ u x i|) * (2 + 2 * Real.log (1 + |∇ u x i|)) ^ 2) := by ring
    _ ≤ Real.exp 2 * (108 * (|∇ u x i| * Real.log (1 + |∇ u x i|) ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left hpoly_log (Real.exp_pos 2).le
    _ ≤ Real.exp 2 * (108 * (K * (|∇ u x j| + 1) + 1)) :=
        mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos 2).le
    _ ≤ Real.exp 2 * (108 * ((2 * K + 1) * Γ₂ ^ (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hstep3 (Real.exp_pos 2).le
    _ = 108 * Real.exp 2 * (2 * K + 1) * Γ₂ ^ (1 / 2 : ℝ) := by ring

/-- Bernstein-type rigidity theorem for divergence-form variational equations
`DirectionalCaccioppoli.variationalDivOp f u = 0` on `ℝ²` under linear Hessian decay
`HasLinearHessianDecay f` and a log-squared directional slope bound. -/
theorem bernstein_linear
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hpos : IsStrictlyConvexHessian f)
    (hdec : HasLinearHessianDecay f)
    (hu : ContDiff ℝ 2 u)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp f u x = 0)
    (hslope : HasLogLinearSlopeBound u 0 1 ∨ HasLogLinearSlopeBound u 1 0) :
    DirectionalCaccioppoli.IsAffinePlanarFun u := by
  rcases hslope with h01 | h10
  · exact bernstein_linear_of_dir hf hpos hdec hu hsol (by decide : (0 : Fin 2) ≠ 1) h01
  · exact bernstein_linear_of_dir hf hpos hdec hu hsol (by decide : (1 : Fin 2) ≠ 0) h10

/-- Bernstein-type rigidity for entire `C²` solutions of the non-parametric minimal surface
equation `DirectionalCaccioppoli.variationalDivOp minimalSurfaceDensity u = 0` with a log-squared
directional slope bound. -/
theorem bernstein_minimalSurfaceDensity
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp minimalSurfaceDensity u x = 0)
    (hslope : HasLogLinearSlopeBound u 0 1 ∨ HasLogLinearSlopeBound u 1 0) :
    DirectionalCaccioppoli.IsAffinePlanarFun u :=
  bernstein_linear contDiff_minimalSurfaceDensity strictlyConvexHessian_minimalSurfaceDensity
    linearHessianDecay_minimalSurfaceDensity hu hsol hslope

end Papers.arxiv_2402_11225

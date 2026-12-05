module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Sławińska, "Kink-kink solutions
   in BPS impurity models", arXiv:2406.18296 (v1), https://arxiv.org/abs/2406.18296. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.LeftRightNhds
public import Papers.arxiv_2406_18296.BpsFramework

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# $\phi^6$ BPS-Impurity Two-Kink Solutions and Christ–Lee Equivalence

Formalizes the $\phi^6$ model, two-kink decomposition, asymptotic separated-kink and
compressed-branch limits, and Christ–Lee equivalence of Katarzyna Sławińska, *"Kink-kink
solutions in BPS impurity models"* (`arXiv:2406.18296v1`), under standard Lean axioms:
1. The $\phi^6$ superpotential $W(\phi) = \phi(1 - \phi^2)$, two-kink family
   `phi6Solution a x = sinh x / √(a + cosh^2 x)` (`-1 < a`, `add_cosh_sq_pos`), Bogomolny
   saturation, two-kink decomposition (`phi6SingleKink`, `phi6Solution_eq_two_kink`), separated-kink
   limits (`tendsto_phi6Solution_add_log_atTop`, `tendsto_phi6Solution_sub_log_atTop`), and
   compressed-branch step-function limit (`tendsto_phi6Solution_nhdsGT_neg_one_of_pos`,
   `tendsto_phi6Solution_nhdsGT_neg_one_of_neg`).
2. Equivalence with the single-kink Christ–Lee potential `christLeePotential`.
-/

public section

namespace Papers.arxiv_2406_18296

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Model & Two-Kink Solutions -/

/-- The $\phi^6$ superpotential $W(\phi) = \phi (1 - \phi^2)$. -/
noncomputable def phi6Superpotential (φ : ℝ) : ℝ := φ * (1 - φ ^ 2)

/-- Definitional formula for `phi6Superpotential`. -/
theorem phi6Superpotential_def : phi6Superpotential = fun φ ↦ φ * (1 - φ ^ 2) := by rfl

/-- Pointwise evaluation of `phi6Superpotential`. -/
@[simp] theorem phi6Superpotential_apply (φ : ℝ) :
    phi6Superpotential φ = φ * (1 - φ ^ 2) := by rfl

/-- Smoothness of `phi6Superpotential`. -/
theorem contDiff_phi6Superpotential {n : ℕ∞ω} : ContDiff ℝ n phi6Superpotential := by
  rw [phi6Superpotential_def]
  exact contDiff_id.mul (contDiff_const.sub (contDiff_id.pow 2))

/-- Zeros of `phi6Superpotential` are precisely the three vacua `{-1, 0, 1}`. -/
theorem phi6Superpotential_eq_zero_iff (φ : ℝ) :
    phi6Superpotential φ = 0 ↔ φ = -1 ∨ φ = 0 ∨ φ = 1 := by
  rw [phi6Superpotential_apply, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)), sq_eq_one_iff]
  tauto

/-- Isolated zero at `0`: `phi6Superpotential y ≠ 0` whenever `0 < |y| < 1`. -/
theorem phi6Superpotential_ne_zero_of_abs_lt_one {y : ℝ} (hy0 : 0 < |y|) (hy1 : |y| < 1) :
    phi6Superpotential y ≠ 0 := by
  intro h
  rw [phi6Superpotential_eq_zero_iff] at h
  have hy_ne : y ≠ 0 := abs_pos.mp hy0
  obtain ⟨h1, h2⟩ := abs_lt.mp hy1
  rcases h with rfl | rfl | rfl
  · linarith
  · exact hy_ne rfl
  · linarith

/-- Dropped BPS-impurity Lagrangian for the $\phi^6$ model with singular `coth` impurity. -/
noncomputable def phi6Lagrangian (φt φx φ x : ℝ) : ℝ :=
  bpsDroppedLagrangian phi6Superpotential singularImpurity φt φx φ x

/-- Definitional formula for `phi6Lagrangian`. -/
theorem phi6Lagrangian_def : phi6Lagrangian =
    bpsDroppedLagrangian phi6Superpotential singularImpurity := by rfl

/-- Relation between `phi6Lagrangian` and `bpsDroppedLagrangian`. -/
theorem phi6Lagrangian_eq_bpsDroppedLagrangian (φt φx φ x : ℝ) :
    phi6Lagrangian φt φx φ x =
      bpsDroppedLagrangian phi6Superpotential singularImpurity φt φx φ x := by rfl

/-- Pointwise evaluation of `phi6Lagrangian`. -/
@[simp] theorem phi6Lagrangian_apply (φt φx φ x : ℝ) :
    phi6Lagrangian φt φx φ x =
      (1 / 2) * φt ^ 2 - (1 / 2) * (φx - Real.coth x * (φ * (1 - φ ^ 2))) ^ 2 := by
  rw [phi6Lagrangian_eq_bpsDroppedLagrangian, bpsDroppedLagrangian_apply,
    phi6Superpotential_apply, singularImpurity_apply]

/-- Two-kink BPS family $\Phi(x; a) = \sinh x / \sqrt{a + \cosh^2 x}$ (`-1 < a`). -/
noncomputable def phi6Solution (a x : ℝ) : ℝ :=
  Real.sinh x / Real.sqrt (a + Real.cosh x ^ 2)

/-- Definitional formula for `phi6Solution`. -/
theorem phi6Solution_def (a : ℝ) :
    phi6Solution a = fun x ↦ Real.sinh x / Real.sqrt (a + Real.cosh x ^ 2) := by rfl

/-- Pointwise evaluation of `phi6Solution`. -/
@[simp] theorem phi6Solution_apply (a x : ℝ) :
    phi6Solution a x = Real.sinh x / Real.sqrt (a + Real.cosh x ^ 2) := by rfl

/-- Positivity of `a + Real.cosh x ^ 2` for `-1 < a`. -/
theorem add_cosh_sq_pos {a : ℝ} (ha : -1 < a) (x : ℝ) : 0 < a + Real.cosh x ^ 2 := by
  nlinarith [Real.one_le_cosh x]

/-- Smoothness of `phi6Solution a` on `ℝ` for `-1 < a`. -/
theorem contDiff_phi6Solution {n : ℕ∞ω} {a : ℝ} (ha : -1 < a) :
    ContDiff ℝ n (phi6Solution a) := by
  rw [phi6Solution_def]
  exact Real.contDiff_sinh.div
    ((contDiff_const.add (Real.contDiff_cosh.pow 2)).sqrt fun x ↦ (add_cosh_sq_pos ha x).ne')
    fun x ↦ (Real.sqrt_pos.mpr (add_cosh_sq_pos ha x)).ne'

/-- At the origin, `phi6Solution a 0 = 0`. -/
theorem phi6Solution_zero (a : ℝ) : phi6Solution a 0 = 0 := by
  simp [phi6Solution_apply]

/-- Odd symmetry of `phi6Solution a`. -/
theorem phi6Solution_neg (a x : ℝ) : phi6Solution a (-x) = -phi6Solution a x := by
  simp [phi6Solution_apply, neg_div]

/-- At `a = 0`, `phi6Solution 0` reduces to the $\phi^4$ kink `Real.tanh`. -/
theorem phi6Solution_zero_param (x : ℝ) : phi6Solution 0 x = Real.tanh x := by
  rw [phi6Solution_apply, zero_add, Real.sqrt_sq (Real.cosh_pos x).le, Real.tanh_eq_sinh_div_cosh]

private lemma one_sub_phi6Solution_sq {a : ℝ} (ha : -1 < a) (x : ℝ) :
    1 - phi6Solution a x ^ 2 = (a + 1) / (a + Real.cosh x ^ 2) := by
  have hpos := add_cosh_sq_pos ha x
  rw [phi6Solution_apply, div_pow, Real.sq_sqrt hpos.le, one_sub_div hpos.ne']
  congr 1; linarith [Real.cosh_sq_sub_sinh_sq x]

/-- For `-1 < a`, `phi6Solution a` takes values strictly in `(-1, 1)`. -/
theorem abs_phi6Solution_lt_one {a : ℝ} (ha : -1 < a) (x : ℝ) : |phi6Solution a x| < 1 := by
  have hlt : phi6Solution a x ^ 2 < 1 := by
    have hpos : 0 < 1 - phi6Solution a x ^ 2 := by
      rw [one_sub_phi6Solution_sq ha x]
      exact div_pos (by linarith) (add_cosh_sq_pos ha x)
    linarith
  rw [abs_lt]; constructor <;> nlinarith

private lemma hasDerivAt_phi6Solution {a : ℝ} (ha : -1 < a) (x : ℝ) :
    HasDerivAt (phi6Solution a)
      ((a + 1) * Real.cosh x / ((a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2))) x := by
  have hpos := add_cosh_sq_pos ha x
  have hden : HasDerivAt (fun t ↦ a + Real.cosh t ^ 2) (2 * Real.cosh x * Real.sinh x) x :=
    (((Real.hasDerivAt_cosh x).pow 2).const_add a).congr_deriv (by ring)
  have hsq : HasDerivAt (fun t ↦ Real.sqrt (a + Real.cosh t ^ 2))
      (Real.cosh x * Real.sinh x / Real.sqrt (a + Real.cosh x ^ 2)) x :=
    (hden.sqrt hpos.ne').congr_deriv (by field_simp [(Real.sqrt_pos.mpr hpos).ne'])
  refine (((Real.hasDerivAt_sinh x).fun_div hsq
    (Real.sqrt_pos.mpr hpos).ne').congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (phi6Solution_apply a t).symm)).congr_deriv ?_
  have hsq2 : Real.sqrt (a + Real.cosh x ^ 2) ^ 2 = a + Real.cosh x ^ 2 := Real.sq_sqrt hpos.le
  field_simp [(Real.sqrt_pos.mpr hpos).ne', hpos.ne']
  rw [hsq2]; nlinarith [Real.cosh_sq_sub_sinh_sq x]

/-- Asymptotic vacuum limit `phi6Solution a x → 1` as `x → +∞`. -/
theorem tendsto_phi6Solution_atTop (a : ℝ) :
    Tendsto (phi6Solution a) atTop (𝓝 1) := by
  have hch_sq : Tendsto (fun x ↦ Real.cosh x ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_cosh_atTop
  have hch_inv : Tendsto (fun x ↦ a / Real.cosh x ^ 2 + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using (tendsto_const_nhds.div_atTop hch_sq).add tendsto_const_nhds
  have hlim : Tendsto (fun x ↦ Real.tanh x / Real.sqrt (a / Real.cosh x ^ 2 + 1))
      atTop (𝓝 (1 / Real.sqrt 1)) :=
    Real.tendsto_tanh_atTop.div hch_inv.sqrt (by norm_num)
  rw [Real.sqrt_one, div_one] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨0, fun x _ ↦ ?_⟩)
  have hch : 0 < Real.cosh x := Real.cosh_pos x
  have hden : Real.cosh x ^ 2 * (a / Real.cosh x ^ 2 + 1) = a + Real.cosh x ^ 2 := by
    field_simp [hch.ne']
  have heq : Real.sqrt (a + Real.cosh x ^ 2) =
      Real.cosh x * Real.sqrt (a / Real.cosh x ^ 2 + 1) := by
    rw [← hden, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hch.le]
  rw [phi6Solution_apply, heq, Real.tanh_eq_sinh_div_cosh]
  field_simp [hch.ne']

/-- Asymptotic vacuum limit `phi6Solution a x → -1` as `x → -∞`. -/
theorem tendsto_phi6Solution_atBot (a : ℝ) :
    Tendsto (phi6Solution a) atBot (𝓝 (-1)) := by
  have h := (tendsto_phi6Solution_atTop a).comp tendsto_neg_atBot_atTop |>.neg
  have heq : (fun x ↦ -(phi6Solution a ∘ Neg.neg) x) = phi6Solution a :=
    funext fun x ↦ by simp only [Function.comp_def, phi6Solution_neg, neg_neg]
  rwa [heq] at h

/-- `phi6Solution a` solves the $\phi^6$ Bogomolny equation on `{0}ᶜ` (`-1 < a`). -/
theorem isBogomolnySolOn_phi6Solution {a : ℝ} (ha : -1 < a) :
    IsBogomolnySolOn phi6Superpotential singularImpurity (phi6Solution a) {0}ᶜ := by
  rw [isBogomolnySolOn_iff]; intro x hx
  have hsh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  have hpos := add_cosh_sq_pos ha x
  have h1m := one_sub_phi6Solution_sq ha x
  rw [phi6Solution_apply] at h1m
  rw [(hasDerivAt_phi6Solution ha x).deriv, singularImpurity_apply, Real.coth_def,
    phi6Superpotential_apply, phi6Solution_apply, h1m]
  field_simp [hsh, hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
  ring

/-- `phi6Solution a` solves the second-order Euler–Lagrange equation away from `0` (`-1 < a`). -/
theorem bpsEomResidual_phi6Solution {a x : ℝ} (ha : -1 < a) (hx : x ≠ 0) :
    bpsEomResidual phi6Superpotential singularImpurity
      0 (deriv (deriv (phi6Solution a)) x) (phi6Solution a x) x = 0 :=
  bpsEomResidual_eq_zero_of_isBogomolnySolOn isOpen_compl_singleton hx
    ((contDiff_phi6Solution (n := 1) ha).differentiable (by norm_num) x)
    (singularImpurity_def.symm ▸ (Real.hasDerivAt_coth hx).differentiableAt)
    ((contDiff_phi6Superpotential (n := 1)).differentiable (by norm_num) _)
    (isBogomolnySolOn_phi6Solution ha)

/-- Dropped static BPS energy of `phi6Solution a` vanishes (`-1 < a`). -/
theorem bpsDroppedEnergy_phi6Solution {a : ℝ} (ha : -1 < a) :
    bpsDroppedEnergy phi6Superpotential singularImpurity (phi6Solution a) = 0 := by
  rw [bpsDroppedEnergy_apply]
  refine integral_eq_zero_of_ae ?_
  have hae : ∀ᵐ x ∂volume, x ∈ ({0}ᶜ : Set ℝ) := by rw [ae_iff]; simp
  filter_upwards [hae] with x hx
  have h0 := (isBogomolnySolOn_iff _ _ _ _).mp (isBogomolnySolOn_phi6Solution ha) x hx
  rw [bpsDroppedStaticEnergyDensity_apply, h0]; norm_num

/-- Total topological charge integral across `[-1, 1]` vanishes by antisymmetry of `W`. -/
theorem phi6_topological_integral_eq_zero :
    ∫ u in (-1 : ℝ)..1, phi6Superpotential u = 0 := by
  let F : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - u ^ 4 / 4
  have hd : ∀ u ∈ uIcc (-1 : ℝ) 1, HasDerivAt F (phi6Superpotential u) u := fun u _ ↦
    ((((hasDerivAt_id' u).pow 2).div_const 2).fun_sub
      (((hasDerivAt_id' u).pow 4).div_const 4)).congr_deriv
      (by rw [phi6Superpotential_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((contDiff_phi6Superpotential (n := 0)).continuous.intervalIntegrable _ _)]
  norm_num [F]

private lemma integrable_inv_cosh_sq : Integrable (fun x ↦ 1 / Real.cosh x ^ 2) volume := by
  refine integrable_of_intervalIntegral_norm_bounded (2 : ℝ)
    (fun R ↦ ((continuous_const.div (Real.continuous_cosh.pow 2) fun x ↦
      pow_ne_zero 2 (Real.cosh_pos x).ne').continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self))
    tendsto_neg_atTop_atBot tendsto_id (eventually_atTop.mpr ⟨0, fun R _ ↦ ?_⟩)
  have hnorm : ∫ x in (-R)..id R, ‖1 / Real.cosh x ^ 2‖ = ∫ x in (-R)..R, 1 / Real.cosh x ^ 2 :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
    (fun x _ ↦ Real.hasDerivAt_tanh x)
    ((continuous_const.div (Real.continuous_cosh.pow 2) fun x ↦
      pow_ne_zero 2 (Real.cosh_pos x).ne').intervalIntegrable _ _)
  have htb : ∀ t : ℝ, |Real.tanh t| < 1 := fun t ↦ by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos t),
      div_lt_one (Real.cosh_pos t), abs_lt]
    have := Real.cosh_sq_sub_sinh_sq t
    exact ⟨by nlinarith [Real.cosh_pos t], by nlinarith [Real.cosh_pos t]⟩
  rw [hnorm, hftc]
  linarith [(abs_lt.mp (htb R)).2, (abs_lt.mp (htb (-R))).1]

/-- Total static BPS energy of `phi6Solution a` vanishes identically (`-1 < a`). -/
theorem bpsEnergy_phi6Solution {a : ℝ} (ha : -1 < a) :
    bpsEnergy phi6Superpotential singularImpurity (phi6Solution a) = 0 := by
  let g : ℝ → ℝ := fun x ↦ deriv (phi6Solution a) x * phi6Superpotential (phi6Solution a x)
  have hg_cont : Continuous g := by
    rw [show g = fun x ↦ ((a + 1) * Real.cosh x /
        ((a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2))) *
        phi6Superpotential (phi6Solution a x) from funext fun x ↦ by
      dsimp only [g]; rw [(hasDerivAt_phi6Solution ha x).deriv]]
    exact (((continuous_const.mul Real.continuous_cosh).div
      ((continuous_const.add (Real.continuous_cosh.pow 2)).mul
        ((continuous_const.add (Real.continuous_cosh.pow 2)).sqrt))
      fun x ↦ mul_ne_zero (add_cosh_sq_pos ha x).ne'
        (Real.sqrt_pos.mpr (add_cosh_sq_pos ha x)).ne')).mul
      ((contDiff_phi6Superpotential (n := 0)).continuous.comp
        (contDiff_phi6Solution (n := 0) ha).continuous)
  let c : ℝ := min 1 (a + 1)
  have ha1 : 0 < a + 1 := by linarith
  have hc_pos : 0 < c := lt_min zero_lt_one ha1
  have hg_int : Integrable g volume := by
    refine (integrable_inv_cosh_sq.const_mul ((a + 1) / (c * Real.sqrt c))).mono'
      hg_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hpos := add_cosh_sq_pos ha x
    have hch : 0 < Real.cosh x := Real.cosh_pos x
    have hden_ge : c * Real.cosh x ^ 2 ≤ a + Real.cosh x ^ 2 := by
      rcases le_total 0 a with ha0 | ha0
      · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) (by linarith)
      · have hch1 : 0 ≤ Real.cosh x ^ 2 - 1 := by nlinarith [Real.one_le_cosh x]
        have h2 : (a + 1) * Real.cosh x ^ 2 ≤ a + Real.cosh x ^ 2 := by
          nlinarith [mul_nonpos_of_nonpos_of_nonneg ha0 hch1]
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans h2
    have hsq_ge : Real.sqrt c * Real.cosh x ≤ Real.sqrt (a + Real.cosh x ^ 2) := by
      have h := Real.sqrt_le_sqrt hden_ge
      rwa [Real.sqrt_mul hc_pos.le, Real.sqrt_sq hch.le] at h
    have hden_prod : c * Real.sqrt c * Real.cosh x ^ 3 ≤
        (a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2) := by
      calc c * Real.sqrt c * Real.cosh x ^ 3
          = (c * Real.cosh x ^ 2) * (Real.sqrt c * Real.cosh x) := by ring
        _ ≤ (a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2) :=
            mul_le_mul hden_ge hsq_ge (by positivity) hpos.le
    have hφ_lt : |phi6Solution a x| < 1 := abs_phi6Solution_lt_one ha x
    have hW_le : |phi6Superpotential (phi6Solution a x)| ≤ 1 := by
      rw [phi6Superpotential_apply, abs_mul]
      have hsq : phi6Solution a x ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hφ_lt]
      have h1m : |1 - phi6Solution a x ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg (phi6Solution a x)]
      calc |phi6Solution a x| * |1 - phi6Solution a x ^ 2| ≤ 1 * 1 :=
            mul_le_mul hφ_lt.le h1m (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [Real.norm_eq_abs]; dsimp only [g]; rw [abs_mul, (hasDerivAt_phi6Solution ha x).deriv]
    have hd_le : |(a + 1) * Real.cosh x /
        ((a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2))| ≤
        (a + 1) / (c * Real.sqrt c) * (1 / Real.cosh x ^ 2) := by
      rw [abs_of_pos (div_pos (mul_pos ha1 hch) (mul_pos hpos (Real.sqrt_pos.mpr hpos)))]
      calc (a + 1) * Real.cosh x / ((a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2))
          ≤ (a + 1) * Real.cosh x / (c * Real.sqrt c * Real.cosh x ^ 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_prod
        _ = (a + 1) / (c * Real.sqrt c) * (1 / Real.cosh x ^ 2) := by
            field_simp [hch.ne', hc_pos.ne', (Real.sqrt_pos.mpr hc_pos).ne']
    calc |((a + 1) * Real.cosh x /
            ((a + Real.cosh x ^ 2) * Real.sqrt (a + Real.cosh x ^ 2)))| *
          |phi6Superpotential (phi6Solution a x)|
        ≤ ((a + 1) / (c * Real.sqrt c) * (1 / Real.cosh x ^ 2)) * 1 :=
          mul_le_mul hd_le hW_le (abs_nonneg _) (by positivity)
      _ = (a + 1) / (c * Real.sqrt c) * (1 / Real.cosh x ^ 2) := mul_one _
  have hE_ae :
      bpsStaticEnergyDensity phi6Superpotential singularImpurity (phi6Solution a) =ᵐ[volume] g := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    have hbog := (isBogomolnySolOn_iff _ _ _ _).mp (isBogomolnySolOn_phi6Solution ha) x hx
    simp only [bpsStaticEnergyDensity_apply, hbog, g]; ring
  have hE_int : Integrable
      (bpsStaticEnergyDensity phi6Superpotential singularImpurity (phi6Solution a)) volume :=
    hg_int.congr hE_ae.symm
  rw [bpsEnergy_eq_bpsDroppedEnergy_add hE_int
      ((contDiff_phi6Solution (n := 1) ha).differentiable (by norm_num))
      (contDiff_phi6Superpotential (n := 0)).continuous hg_int
      (tendsto_phi6Solution_atBot a) (tendsto_phi6Solution_atTop a),
    bpsDroppedEnergy_phi6Solution ha, phi6_topological_integral_eq_zero, add_zero]

/-- Single-kink profile $\Phi_R(x) = ((1 + e^{-2R} e^{-2x})^2 + e^{-2x})^{-1/2}$. -/
noncomputable def phi6SingleKink (R x : ℝ) : ℝ :=
  1 / Real.sqrt ((1 + Real.exp (-2 * R) * Real.exp (-2 * x)) ^ 2 + Real.exp (-2 * x))

/-- Definitional formula for `phi6SingleKink`. -/
theorem phi6SingleKink_def (R : ℝ) : phi6SingleKink R = fun x ↦
    1 / Real.sqrt ((1 + Real.exp (-2 * R) * Real.exp (-2 * x)) ^ 2 + Real.exp (-2 * x)) := by rfl

/-- Pointwise evaluation of `phi6SingleKink`. -/
@[simp] theorem phi6SingleKink_apply (R x : ℝ) : phi6SingleKink R x =
    1 / Real.sqrt ((1 + Real.exp (-2 * R) * Real.exp (-2 * x)) ^ 2 + Real.exp (-2 * x)) := by rfl

private lemma phi6SingleKink_sub_eq {a R x : ℝ} (ha : 0 < a)
    (hR : R = Real.log (2 * Real.sqrt a)) :
    phi6SingleKink R (x - R) = Real.exp x / (2 * Real.sqrt (a + Real.cosh x ^ 2)) := by
  have heR : Real.exp R = 2 * Real.sqrt a := by rw [hR, Real.exp_log (by positivity)]
  have he2R_pos : Real.exp (2 * R) = 4 * a := by
    rw [show (2 : ℝ) * R = (2 : ℕ) * R by norm_num, Real.exp_nat_mul, heR, mul_pow,
      Real.sq_sqrt ha.le]
    norm_num
  have he2R : Real.exp (-2 * R) = (4 * a)⁻¹ := by
    rw [show (-2 * R) = -(2 * R) by ring, Real.exp_neg, he2R_pos]
  have he_xr : Real.exp (-2 * (x - R)) = 4 * a * Real.exp (-2 * x) := by
    rw [show -2 * (x - R) = 2 * R + -2 * x by ring, Real.exp_add, he2R_pos]
  have he_prod : Real.exp (-2 * R) * Real.exp (-2 * (x - R)) = Real.exp (-2 * x) := by
    rw [he2R, he_xr]; field_simp [ha.ne']
  have hch : 4 * Real.cosh x ^ 2 = Real.exp (2 * x) + 2 + Real.exp (-2 * x) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp x ^ 2 = Real.exp (2 * x) := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp (-x) ^ 2 = Real.exp (-2 * x) := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [show (Real.exp x + Real.exp (-x)) ^ 2 =
      Real.exp x ^ 2 + 2 * (Real.exp x * Real.exp (-x)) + Real.exp (-x) ^ 2 by ring]
  have hins : (1 + Real.exp (-2 * R) * Real.exp (-2 * (x - R))) ^ 2 + Real.exp (-2 * (x - R)) =
      (2 * Real.exp (-x)) ^ 2 * (a + Real.cosh x ^ 2) := by
    rw [he_prod, he_xr]
    have h1 : Real.exp (-2 * x) ^ 2 = Real.exp (-2 * x) * Real.exp (-2 * x) := sq _
    have h2 : Real.exp (-x) ^ 2 = Real.exp (-2 * x) := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : 1 = Real.exp (-2 * x) * Real.exp (2 * x) := by
      rw [← Real.exp_add, show -2 * x + 2 * x = 0 by ring, Real.exp_zero]
    rw [mul_pow, h2, mul_add, show (2 : ℝ) ^ 2 * Real.exp (-2 * x) * Real.cosh x ^ 2 =
      Real.exp (-2 * x) * (4 * Real.cosh x ^ 2) by ring, hch]
    rw [show (1 + Real.exp (-2 * x)) ^ 2 + 4 * a * Real.exp (-2 * x) =
      1 + 2 * Real.exp (-2 * x) + Real.exp (-2 * x) ^ 2 + 4 * a * Real.exp (-2 * x) by ring,
      h1, h3]
    ring
  rw [phi6SingleKink_apply, hins, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    one_div, mul_inv, mul_inv, ← Real.exp_neg, neg_neg, div_eq_mul_inv]
  ring

/-- Two-kink decomposition: for `a > 0` and `R = ln(2 √a)`,
`phi6Solution a x = phi6SingleKink R (x - R) - phi6SingleKink R (-(x + R))`. -/
theorem phi6Solution_eq_two_kink {a R : ℝ} (ha : 0 < a) (hR : R = Real.log (2 * Real.sqrt a))
    (x : ℝ) : phi6Solution a x = phi6SingleKink R (x - R) - phi6SingleKink R (-(x + R)) := by
  have h1 := phi6SingleKink_sub_eq ha hR (x := x)
  have h2 := phi6SingleKink_sub_eq ha hR (x := -x)
  rw [show -x - R = -(x + R) by ring, Real.cosh_neg] at h2
  rw [h1, h2, phi6Solution_apply, Real.sinh_eq]
  ring

/-- Single-kink asymptotic limit as `R → +∞`: `phi6SingleKink R x → (1 + e^{-2x})^{-1/2}`. -/
theorem tendsto_phi6SingleKink_atTop (x : ℝ) :
    Tendsto (fun R ↦ phi6SingleKink R x) atTop (𝓝 (1 / Real.sqrt (1 + Real.exp (-2 * x)))) := by
  have hR : Tendsto (fun R : ℝ ↦ Real.exp (-2 * R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
  have hins : Tendsto (fun R ↦
      (1 + Real.exp (-2 * R) * Real.exp (-2 * x)) ^ 2 + Real.exp (-2 * x))
      atTop (𝓝 (1 + Real.exp (-2 * x))) := by
    simpa only [zero_mul, add_zero, one_pow] using
      (((tendsto_const_nhds (x := (1 : ℝ))).add
        (hR.mul_const (Real.exp (-2 * x)))).pow 2).add
        (tendsto_const_nhds (x := Real.exp (-2 * x)))
  exact tendsto_const_nhds.div hins.sqrt (Real.sqrt_pos.mpr (by positivity)).ne'

/-- The asymptotic single-kink profile `(1 + e^{-2x})^{-1/2}` solves `φ' = W(φ)` on `ℝ`. -/
theorem hasDerivAt_phi6AsymptoticKink (x : ℝ) :
    HasDerivAt (fun t ↦ 1 / Real.sqrt (1 + Real.exp (-2 * t)))
      (phi6Superpotential (1 / Real.sqrt (1 + Real.exp (-2 * x)))) x := by
  let g : ℝ → ℝ := fun t ↦ 1 + Real.exp (-2 * t)
  have hg_pos : ∀ t, 0 < g t := fun t ↦ by dsimp [g]; positivity
  have hg_d : HasDerivAt g (-2 * Real.exp (-2 * x)) x := by
    have h := (Real.hasDerivAt_exp (-2 * x)).comp x ((hasDerivAt_id' x).const_mul (-2))
    simpa [g, mul_comm] using h.const_add (1 : ℝ)
  have hsq : HasDerivAt (fun t ↦ Real.sqrt (g t))
      (-Real.exp (-2 * x) / Real.sqrt (g x)) x :=
    (hg_d.sqrt (hg_pos x).ne').congr_deriv (by field_simp [(Real.sqrt_pos.mpr (hg_pos x)).ne'])
  refine ((hasDerivAt_const x (1 : ℝ)).fun_div hsq
    (Real.sqrt_pos.mpr (hg_pos x)).ne').congr_deriv ?_
  rw [phi6Superpotential_apply, div_pow, one_pow, Real.sq_sqrt (hg_pos x).le]
  have hsq2 : Real.sqrt (1 + Real.exp (-(2 * x))) ^ 2 = 1 + Real.exp (-(2 * x)) :=
    Real.sq_sqrt (by positivity)
  have h2x : Real.exp (-2 * x) = Real.exp (-(2 * x)) := by congr 1; ring
  dsimp only [g]; rw [h2x]
  field_simp [(by positivity : 1 + Real.exp (-(2 * x)) ≠ 0),
    (Real.sqrt_pos.mpr (by positivity : 0 < 1 + Real.exp (-(2 * x)))).ne']
  rw [hsq2]; ring

/-- Separated right-kink limit (`main.tex:227`): as `a → +∞` with $R = \ln(2\sqrt{a})$,
$\Phi(x + R; a) \to (1 + e^{-2x})^{-1/2}$ (kink interpolating `0 → 1`). -/
theorem tendsto_phi6Solution_add_log_atTop (x : ℝ) :
    Tendsto (fun a ↦ phi6Solution a (x + Real.log (2 * Real.sqrt a))) atTop
      (𝓝 (1 / Real.sqrt (1 + Real.exp (-2 * x)))) := by
  let R : ℝ → ℝ := fun a ↦ Real.log (2 * Real.sqrt a)
  have hR_top : Tendsto R atTop atTop :=
    Real.tendsto_log_atTop.comp (Tendsto.const_mul_atTop zero_lt_two Real.tendsto_sqrt_atTop)
  have h1 : Tendsto (fun a ↦ phi6SingleKink (R a) x) atTop
      (𝓝 (1 / Real.sqrt (1 + Real.exp (-2 * x)))) :=
    (tendsto_phi6SingleKink_atTop x).comp hR_top
  have h2_top : Tendsto (fun a ↦ Real.sqrt (Real.exp (2 * x + 4 * R a))) atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp (Real.tendsto_exp_atTop.comp ?_)
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨A, hA⟩ := tendsto_atTop_atTop.mp hR_top ((B - 2 * x) / 4)
    exact ⟨A, fun a ha ↦ by linarith [hA a ha]⟩
  have h2 : Tendsto (fun a ↦ phi6SingleKink (R a) (-(x + 2 * R a))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h2_top) (fun a ↦ ?_) (fun a ↦ ?_)
    · rw [phi6SingleKink_apply]; positivity
    · rw [phi6SingleKink_apply]
      refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (Real.exp_pos _)) (Real.sqrt_le_sqrt ?_)
      rw [show (-2 : ℝ) * -(x + 2 * R a) = 2 * x + 4 * R a by ring]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have heq : (fun a ↦ phi6Solution a (x + R a)) =ᶠ[atTop]
      fun a ↦ phi6SingleKink (R a) x - phi6SingleKink (R a) (-(x + 2 * R a)) := by
    refine eventually_atTop.mpr ⟨1, fun a ha ↦ ?_⟩
    dsimp only
    rw [phi6Solution_eq_two_kink (by linarith : 0 < a) rfl (x + R a),
      add_sub_cancel_right, show x + R a + R a = x + 2 * R a by ring]
  have hsub : Tendsto (fun a ↦ phi6SingleKink (R a) x - phi6SingleKink (R a) (-(x + 2 * R a)))
      atTop (𝓝 (1 / Real.sqrt (1 + Real.exp (-2 * x)) - 0)) := h1.sub h2
  rw [sub_zero] at hsub
  exact hsub.congr' heq.symm

/-- Separated left-kink limit (`main.tex:227`): as `a → +∞` with $R = \ln(2\sqrt{a})$,
$\Phi(x - R; a) \to -(1 + e^{2x})^{-1/2}$ (kink interpolating `-1 → 0`). -/
theorem tendsto_phi6Solution_sub_log_atTop (x : ℝ) :
    Tendsto (fun a ↦ phi6Solution a (x - Real.log (2 * Real.sqrt a))) atTop
      (𝓝 (-(1 / Real.sqrt (1 + Real.exp (2 * x))))) := by
  have h := (tendsto_phi6Solution_add_log_atTop (-x)).neg
  have heq : (fun a ↦ -phi6Solution a (-x + Real.log (2 * Real.sqrt a))) =
      fun a ↦ phi6Solution a (x - Real.log (2 * Real.sqrt a)) := by
    ext a
    rw [← phi6Solution_neg, show -(-x + Real.log (2 * Real.sqrt a)) =
      x - Real.log (2 * Real.sqrt a) by ring]
  rwa [heq, show (-2 : ℝ) * -x = 2 * x by ring] at h

/-- Compressed-branch step-function limit (`main.tex:227`): as `a → (-1)⁺`,
`phi6Solution a x → 1` for `x > 0` and `-1` for `x < 0`. -/
theorem tendsto_phi6Solution_nhdsGT_neg_one_of_pos {x : ℝ} (hx : 0 < x) :
    Tendsto (fun a ↦ phi6Solution a x) (𝓝[>] (-1)) (𝓝 1) := by
  have hsh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hden : Tendsto (fun a ↦ Real.sqrt (a + Real.cosh x ^ 2)) (𝓝 (-1))
      (𝓝 (Real.sqrt (-1 + Real.cosh x ^ 2))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      ((continuous_id.add continuous_const).continuousAt.tendsto)
  have hsq : Real.sqrt (-1 + Real.cosh x ^ 2) = Real.sinh x := by
    rw [show -1 + Real.cosh x ^ 2 = Real.sinh x ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq x],
      Real.sqrt_sq hsh_pos.le]
  rw [hsq] at hden
  have hlim : Tendsto (fun a ↦ phi6Solution a x) (𝓝 (-1)) (𝓝 1) := by
    simp_rw [phi6Solution_apply]
    rw [show (𝓝 (1 : ℝ)) = 𝓝 (Real.sinh x / Real.sinh x) by rw [div_self hsh_pos.ne']]
    exact tendsto_const_nhds.div hden hsh_pos.ne'
  exact hlim.mono_left nhdsWithin_le_nhds

/-- Compressed-branch step-function limit for `x < 0` (`main.tex:227`): as `a → (-1)⁺`,
`phi6Solution a x → -1`. -/
theorem tendsto_phi6Solution_nhdsGT_neg_one_of_neg {x : ℝ} (hx : x < 0) :
    Tendsto (fun a ↦ phi6Solution a x) (𝓝[>] (-1)) (𝓝 (-1)) := by
  have h := (tendsto_phi6Solution_nhdsGT_neg_one_of_pos (neg_pos.mpr hx)).neg
  have heq : (fun a ↦ -phi6Solution a (-x)) = fun a ↦ phi6Solution a x := by
    ext a; rw [phi6Solution_neg, neg_neg]
  rwa [heq] at h

/-! ### 2. Christ–Lee Equivalence -/

/-- The Christ–Lee field-theoretic potential
`U_{CL}(a, φ) = (1 + a φ^2)(1 - φ^2)^2 / (2(a + 1))`. -/
noncomputable def christLeePotential (a φ : ℝ) : ℝ :=
  (1 / (2 * (a + 1))) * (1 + a * φ ^ 2) * (1 - φ ^ 2) ^ 2

/-- Definitional formula for `christLeePotential`. -/
theorem christLeePotential_def (a : ℝ) : christLeePotential a =
    fun φ ↦ (1 / (2 * (a + 1))) * (1 + a * φ ^ 2) * (1 - φ ^ 2) ^ 2 := by rfl

/-- Pointwise evaluation of `christLeePotential`. -/
@[simp] theorem christLeePotential_apply (a φ : ℝ) : christLeePotential a φ =
    (1 / (2 * (a + 1))) * (1 + a * φ ^ 2) * (1 - φ ^ 2) ^ 2 := by rfl

/-- Nonnegativity of `christLeePotential a φ` on `|φ| ≤ 1` for `-1 < a`. -/
theorem christLeePotential_nonneg_of_abs_le_one {a φ : ℝ} (ha : -1 < a) (hφ : |φ| ≤ 1) :
    0 ≤ christLeePotential a φ := by
  have h1 : φ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hφ]
  have h2 : 0 ≤ 1 + a * φ ^ 2 := by
    have : 1 + a * φ ^ 2 = (1 - φ ^ 2) + (a + 1) * φ ^ 2 := by ring
    nlinarith [sq_nonneg φ]
  rw [christLeePotential_apply]
  exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one (by linarith)) h2) (sq_nonneg _)

/-- `christLeePotential a` vanishes at the vacua `±1`. -/
theorem christLeePotential_eq_zero_at_pm_one (a : ℝ) :
    christLeePotential a 1 = 0 ∧ christLeePotential a (-1) = 0 := by
  simp [christLeePotential_apply]

/-- First-order Bogomolny–Christ–Lee identity `(1/2) (Φ')^2 = U_{CL}(a, Φ)` (`-1 < a`). -/
theorem half_deriv_sq_phi6Solution_eq_christLeePotential {a : ℝ} (ha : -1 < a) (x : ℝ) :
    (1 / 2) * deriv (phi6Solution a) x ^ 2 = christLeePotential a (phi6Solution a x) := by
  have hpos := add_cosh_sq_pos ha x
  have hspos : 0 < Real.sqrt (a + Real.cosh x ^ 2) := Real.sqrt_pos.mpr hpos
  have h1p :
      1 + a * phi6Solution a x ^ 2 = (a + 1) * Real.cosh x ^ 2 / (a + Real.cosh x ^ 2) := by
    rw [phi6Solution_apply, div_pow, Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']; nlinarith [Real.cosh_sq_sub_sinh_sq x]
  rw [(hasDerivAt_phi6Solution ha x).deriv, christLeePotential_apply, h1p,
    one_sub_phi6Solution_sq ha x]
  have hsq2 : Real.sqrt (a + Real.cosh x ^ 2) ^ 2 = a + Real.cosh x ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hpos.ne', (by linarith : a + 1 ≠ 0), hspos.ne']
  rw [hsq2]

/-- Second-order Christ–Lee Euler–Lagrange identity `Φ''(x; a) = U_{CL}'(a, Φ(x; a))`. -/
theorem deriv_deriv_phi6Solution_eq_deriv_christLeePotential {a : ℝ} (ha : -1 < a) (x : ℝ) :
    deriv (deriv (phi6Solution a)) x = deriv (christLeePotential a) (phi6Solution a x) := by
  have hcd := contDiff_phi6Solution (n := 2) ha
  have hd1 := hasDerivAt_phi6Solution ha x
  have hd2 : HasDerivAt (deriv (phi6Solution a)) (deriv (deriv (phi6Solution a)) x) x :=
    ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (phi6Solution a) by
      norm_num; exact hcd)).2.2.differentiable (by norm_num) x).hasDerivAt
  have hL : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * deriv (phi6Solution a) t ^ 2)
      (deriv (phi6Solution a) x * deriv (deriv (phi6Solution a)) x) x :=
    ((hd2.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hU_cd : ContDiff ℝ 1 (christLeePotential a) := by
    rw [christLeePotential_def]
    exact ((contDiff_const.mul (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))).mul
      ((contDiff_const.sub (contDiff_id.pow 2)).pow 2))
  have hR : HasDerivAt (fun t ↦ christLeePotential a (phi6Solution a t))
      (deriv (christLeePotential a) (phi6Solution a x) * deriv (phi6Solution a) x) x :=
    ((hU_cd.differentiable (by norm_num) _).hasDerivAt.comp x hd1).congr_deriv
      (by rw [hd1.deriv])
  have heq : (fun t ↦ (1 / 2 : ℝ) * deriv (phi6Solution a) t ^ 2) =
      fun t ↦ christLeePotential a (phi6Solution a t) :=
    funext (half_deriv_sq_phi6Solution_eq_christLeePotential ha)
  have hd_eq : deriv (phi6Solution a) x * deriv (deriv (phi6Solution a)) x =
      deriv (christLeePotential a) (phi6Solution a x) * deriv (phi6Solution a) x :=
    hL.unique (heq ▸ hR)
  have hpos_d : deriv (phi6Solution a) x ≠ 0 := by
    rw [hd1.deriv]
    exact div_ne_zero (mul_ne_zero (by linarith) (Real.cosh_pos x).ne')
      (mul_ne_zero (add_cosh_sq_pos ha x).ne' (Real.sqrt_pos.mpr (add_cosh_sq_pos ha x)).ne')
  exact mul_right_cancel₀ hpos_d (by linarith)

/-- Complexified kink-separation identity (`main.tex:227`): for `a < 0` and
$R = \ln(2\sqrt{-a}) + i\pi/2$, $e^{-2R} = 1/(4a)$. -/
theorem phi6_complex_modulus_exp {a : ℝ} (ha : a < 0) :
    Complex.exp (-2 * ((Real.log (2 * Real.sqrt (-a)) : ℂ) +
      (Real.pi / 2 : ℝ) * Complex.I)) = (1 / (4 * a) : ℝ) := by
  have hna : 0 < -a := neg_pos.mpr ha
  have hexp_re : Complex.exp (-2 * (Real.log (2 * Real.sqrt (-a)) : ℂ)) =
      (-(1 / (4 * a)) : ℝ) := by
    rw [show (-2 : ℂ) * (Real.log (2 * Real.sqrt (-a)) : ℂ) =
        -((2 : ℕ) * (Real.log (2 * Real.sqrt (-a)) : ℂ)) by push_cast; ring,
      Complex.exp_neg, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log (by positivity),
      ← Complex.ofReal_pow, mul_pow, Real.sq_sqrt hna.le, ← Complex.ofReal_inv]
    congr 1; field_simp [ha.ne']; ring
  have hexp_im : Complex.exp (-2 * ((Real.pi / 2 : ℝ) * Complex.I)) = -1 := by
    rw [show (-2 : ℂ) * ((Real.pi / 2 : ℝ) * Complex.I) =
        -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
  rw [mul_add, Complex.exp_add, hexp_re, hexp_im]; push_cast; ring

/-- Vacuum mass thresholds of $U(\phi) = \frac{1}{2} W(\phi)^2$ (`main.tex:263`):
$U''(0) = 1$ at the false vacuum and $U''(\pm 1) = 4$ at the true vacua. -/
theorem phi6_vacuum_mass_sq :
    deriv (deriv (bpsPotential phi6Superpotential)) 0 = 1 ∧
      deriv (deriv (bpsPotential phi6Superpotential)) 1 = 4 ∧
      deriv (deriv (bpsPotential phi6Superpotential)) (-1) = 4 := by
  have hd1 : deriv (bpsPotential phi6Superpotential) = fun φ ↦ φ - 4 * φ ^ 3 + 3 * φ ^ 5 :=
    funext fun φ ↦
      ((((((hasDerivAt_id' φ).pow 2).fun_sub (((hasDerivAt_id' φ).pow 4).const_mul 2)).fun_add
        ((hasDerivAt_id' φ).pow 6)).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦
            (by simp [bpsPotential_apply, phi6Superpotential_apply]; ring))
        |>.congr_deriv (by simp; ring)).deriv
  have hd2 : ∀ φ : ℝ,
      deriv (deriv (bpsPotential phi6Superpotential)) φ = 1 - 12 * φ ^ 2 + 15 * φ ^ 4 := fun φ ↦ by
    rw [hd1]
    exact (((hasDerivAt_id' φ).fun_sub (((hasDerivAt_id' φ).pow 3).const_mul 4)).fun_add
      (((hasDerivAt_id' φ).pow 5).const_mul 3)).congr_deriv (by simp; ring) |>.deriv
  refine ⟨?_, ?_, ?_⟩ <;> rw [hd2] <;> norm_num

end Papers.arxiv_2406_18296


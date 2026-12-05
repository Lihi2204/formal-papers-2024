module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondrej Maxian, Aleksandar Donev, "A
   simulation platform for slender, semiflexible, and inextensible fibers with Brownian
   hydrodynamics and steric repulsion", arXiv:2408.15913 (v2; initial submission v1),
   https://arxiv.org/abs/2408.15913v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15913.RPYMobility.Tensor
public import Papers.arxiv_2408_15913.ContinuumKinematics

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Special Quadrature: Domain Decomposition and Divided-Difference Taylor Engine

This module formalizes the continuum RPY far/near domain decomposition (`eq:transmob`, `eq:Ddom`)
and the shared $C^2$ divided-difference Taylor engine underlying both the Stokeslet and potential
doublet removable-singularity limits in Appendix A.1 (`\label{sec:SQ}`, lines 921--1039) of Maxian
and Donev (`arXiv:2408.15913v2`) under standard Lean axioms.

## Main declarations

- Domain decomposition (`eq:transmob`, `eq:Ddom`): `farDomain`, `nearDomain`,
  `farDomain_eq_union`, `measurableSet_farDomain`, `measurableSet_nearDomain`,
  `farDomain_subset_Ioo`, `abs_sub_gt_of_mem_farDomain`, `abs_sub_le_of_mem_nearDomain`,
  `farDomain_disjoint_nearDomain`, `farDomain_union_nearDomain`,
  `rpyTensor_eq_stokeslet_add_doublet_on_far`, `selfMobility_split_far_near`.
- Shared domain integral & $C^2$ divided-difference engine:
  `integrableOn_inv_abs_sub_pow_farDomain`, `setIntegral_Ioo_eq_intervalIntegral`,
  `setIntegral_farDomain_split`, `unitDirOuter_smul`, `dividedDiff`, `hasDerivAt_dividedDiff`,
  `radialKernel_tendsto_of_contDiff`.

## Source correspondence

Corresponds to `NonLocalHydroTemporal.tex` (`arXiv:2408.15913v2`),
Appendix A.1 (`\label{sec:SQ}`, lines 921--1039).

## Formalization notes

None in this module (see `Papers.arxiv-2408.15913.SpecialQuadrature.Stokeslet` for Eq. `eq:qRPY`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Matrix
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2408_15913

/-! ### 1. Integration Domain Decomposition $D(s)$ and $D^c(s)$ -/

/-- Far-field integration domain $D(s) \subset (0, L)$ at fiber arclength $s$ for fiber length
`L` and hydrodynamic radius `a`, as defined in Eq. (`eq:Ddom`) of Appendix A.1. -/
def farDomain (L a s : ℝ) : Set ℝ :=
  if 2 * a ≤ s ∧ s ≤ L - 2 * a then
    Ioo 0 (s - 2 * a) ∪ Ioo (s + 2 * a) L
  else if s < 2 * a then
    Ioo (s + 2 * a) L
  else
    Ioo 0 (s - 2 * a)

/-- Definitional unfolding of `farDomain`. -/
theorem farDomain_def (L a s : ℝ) :
    farDomain L a s =
      if 2 * a ≤ s ∧ s ≤ L - 2 * a then
        Ioo 0 (s - 2 * a) ∪ Ioo (s + 2 * a) L
      else if s < 2 * a then
        Ioo (s + 2 * a) L
      else
        Ioo 0 (s - 2 * a) := by
  rfl

/-- Near-field integration domain $D^c(s) = [0, L] \setminus D(s)$ for the overlap branch of the
RPY mobility kernel. -/
def nearDomain (L a s : ℝ) : Set ℝ :=
  Icc 0 L \ farDomain L a s

/-- Definitional unfolding of `nearDomain`. -/
theorem nearDomain_def (L a s : ℝ) :
    nearDomain L a s = Icc 0 L \ farDomain L a s := by
  rfl

/-- Unconditional representation of `farDomain` as the union of `(0, s - 2 * a)` and
`(s + 2 * a, L)`. -/
theorem farDomain_eq_union (L a s : ℝ) :
    farDomain L a s = Ioo 0 (s - 2 * a) ∪ Ioo (s + 2 * a) L := by
  rw [farDomain_def]
  split_ifs with h1 h2
  · rfl
  · have hleft : Ioo 0 (s - 2 * a) = ∅ := Ioo_eq_empty (by linarith)
    rw [hleft, empty_union]
  · have hge : 2 * a ≤ s := not_lt.mp h2
    have hgt : L - 2 * a < s := lt_of_not_ge fun hle ↦ h1 ⟨hge, hle⟩
    have hright : Ioo (s + 2 * a) L = ∅ := Ioo_eq_empty (by linarith)
    rw [hright, union_empty]

/-- `farDomain L a s` is measurable as a union of two open intervals. -/
theorem measurableSet_farDomain (L a s : ℝ) : MeasurableSet (farDomain L a s) := by
  rw [farDomain_eq_union]
  exact measurableSet_Ioo.union measurableSet_Ioo

/-- `nearDomain L a s` is measurable. -/
theorem measurableSet_nearDomain (L a s : ℝ) : MeasurableSet (nearDomain L a s) :=
  measurableSet_Icc.diff (measurableSet_farDomain L a s)

/-- Every point of `farDomain L a s` lies in `(0, L)` when `0 ≤ a` and `s ∈ [0, L]`. -/
theorem farDomain_subset_Ioo {L a s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc 0 L) :
    farDomain L a s ⊆ Ioo 0 L := by
  rw [farDomain_eq_union]
  rintro x (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩)
  · exact ⟨hx0, by linarith [hs.2]⟩
  · exact ⟨by linarith [hs.1], hx1⟩

/-- Every point `s' ∈ farDomain L a s` satisfies `2 * a < |s' - s|`. -/
theorem abs_sub_gt_of_mem_farDomain {L a s s' : ℝ} (hs' : s' ∈ farDomain L a s) :
    2 * a < |s' - s| := by
  rw [farDomain_eq_union] at hs'
  rcases hs' with ⟨_, hx1⟩ | ⟨hx0, _⟩
  · exact lt_of_lt_of_le (by linarith) (neg_le_abs (s' - s))
  · exact lt_of_lt_of_le (by linarith) (le_abs_self (s' - s))

/-- Every interior point `s' ∈ nearDomain L a s ∩ (0, L)` satisfies `|s' - s| ≤ 2 * a`. -/
theorem abs_sub_le_of_mem_nearDomain {L a s s' : ℝ} (hs' : s' ∈ nearDomain L a s)
    (hIoo : s' ∈ Ioo 0 L) : |s' - s| ≤ 2 * a := by
  have hnot : s' ∉ Ioo 0 (s - 2 * a) ∪ Ioo (s + 2 * a) L := by
    rw [← farDomain_eq_union]; exact hs'.2
  have h1 : s - 2 * a ≤ s' := by
    by_contra hlt; exact hnot (Or.inl ⟨hIoo.1, lt_of_not_ge hlt⟩)
  have h2 : s' ≤ s + 2 * a := by
    by_contra hlt; exact hnot (Or.inr ⟨lt_of_not_ge hlt, hIoo.2⟩)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `farDomain L a s` and `nearDomain L a s` are disjoint. -/
theorem farDomain_disjoint_nearDomain (L a s : ℝ) :
    Disjoint (farDomain L a s) (nearDomain L a s) :=
  disjoint_sdiff_self_right

/-- `farDomain L a s` and `nearDomain L a s` partition `[0, L]` when `0 ≤ a` and `s ∈ [0, L]`. -/
theorem farDomain_union_nearDomain {L a s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc 0 L) :
    farDomain L a s ∪ nearDomain L a s = Icc 0 L :=
  Set.union_sdiff_cancel ((farDomain_subset_Ioo ha hs).trans Ioo_subset_Icc_self)

/-- On pairs with separation `2 * a < ‖X s - X s'‖`, the RPY tensor equals the Stokeslet plus
`(2 * a ^ 2 / 3)` times the potential doublet (Eq. `eq:transmob`). -/
theorem rpyTensor_eq_stokeslet_add_doublet_on_far (μ a : ℝ) {X : ℝ → Vec3} {s s' : ℝ}
    (hR : 2 * a < ‖X s - X s'‖) :
    rpyTensor μ a (X s) (X s') =
      stokesletTensor μ (X s) (X s') + ((2 * a ^ 2) / 3) • doubletTensor μ (X s) (X s') :=
  rpyTensor_farField μ a hR

/-- Exact far/near splitting of the continuum self RPY mobility integral over `[0, L]`
(Eq. `eq:transmob`, lines 928--929). -/
theorem selfMobility_split_far_near {μ L a s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc 0 L)
    {X f : ℝ → Vec3}
    (hfar : ∀ s' ∈ farDomain L a s, 2 * a < ‖X s - X s'‖)
    (hS : IntegrableOn (fun s' ↦ stokesletTensor μ (X s) (X s') *ᵥ (f s').ofLp)
      (farDomain L a s))
    (hD : IntegrableOn (fun s' ↦ doubletTensor μ (X s) (X s') *ᵥ (f s').ofLp)
      (farDomain L a s))
    (hNear : IntegrableOn (fun s' ↦ rpyTensor μ a (X s) (X s') *ᵥ (f s').ofLp)
      (nearDomain L a s)) :
    (∫ s' in Icc 0 L, rpyTensor μ a (X s) (X s') *ᵥ (f s').ofLp) =
      (∫ s' in farDomain L a s, stokesletTensor μ (X s) (X s') *ᵥ (f s').ofLp) +
        ((2 * a ^ 2) / 3) •
          (∫ s' in farDomain L a s, doubletTensor μ (X s) (X s') *ᵥ (f s').ofLp) +
        ∫ s' in nearDomain L a s, rpyTensor μ a (X s) (X s') *ᵥ (f s').ofLp := by
  have heq_far : EqOn (fun s' ↦ rpyTensor μ a (X s) (X s') *ᵥ (f s').ofLp)
      (fun s' ↦ stokesletTensor μ (X s) (X s') *ᵥ (f s').ofLp +
        ((2 * a ^ 2) / 3) • (doubletTensor μ (X s) (X s') *ᵥ (f s').ofLp))
      (farDomain L a s) := fun s' hs' ↦ by
    dsimp only
    rw [rpyTensor_eq_stokeslet_add_doublet_on_far μ a (hfar s' hs'), add_mulVec, smul_mulVec]
  have hDsmul : IntegrableOn
      (fun s' ↦ ((2 * a ^ 2) / 3) • (doubletTensor μ (X s) (X s') *ᵥ (f s').ofLp))
      (farDomain L a s) :=
    (hD.smul ((2 * a ^ 2) / 3)).congr (Eventually.of_forall fun _ ↦ rfl)
  have hFar_int : IntegrableOn (fun s' ↦ rpyTensor μ a (X s) (X s') *ᵥ (f s').ofLp)
      (farDomain L a s) :=
    (hS.add hDsmul).congr_fun heq_far.symm (measurableSet_farDomain L a s)
  rw [← farDomain_union_nearDomain ha hs,
    setIntegral_union (farDomain_disjoint_nearDomain L a s) (measurableSet_nearDomain L a s)
      hFar_int hNear,
    setIntegral_congr_fun (measurableSet_farDomain L a s) heq_far,
    integral_add hS hDsmul, integral_smul]

/-! ### 2. Shared Far-Domain Integrability, Interval Splitting, and Divided-Difference Engine -/

/-- Integrability of `s' ↦ (|s - s'| ^ n)⁻¹` on `farDomain L a s` for `0 < a` and `s ∈ [0, L]`. -/
theorem integrableOn_inv_abs_sub_pow_farDomain {L a s : ℝ} (ha : 0 < a) (hs : s ∈ Icc 0 L)
    (n : ℕ) : IntegrableOn (fun s' ↦ (|s - s'| ^ n)⁻¹) (farDomain L a s) := by
  have hbound : ∀ s' ∈ farDomain L a s, ‖(|s - s'| ^ n)⁻¹‖ ≤ ((2 * a) ^ n)⁻¹ := fun s' hs' ↦ by
    have hgt : 2 * a < |s - s'| := by rw [abs_sub_comm]; exact abs_sub_gt_of_mem_farDomain hs'
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hgt.le n)
  have hcont : ContinuousOn (fun s' ↦ (|s - s'| ^ n)⁻¹) (farDomain L a s) := by
    refine ContinuousOn.inv₀
      (ContinuousOn.pow (continuous_const.sub continuous_id).abs.continuousOn n) fun s' hs' ↦ ?_
    have hgt : 2 * a < |s - s'| := by rw [abs_sub_comm]; exact abs_sub_gt_of_mem_farDomain hs'
    exact pow_ne_zero n (by linarith)
  have hfin : volume (farDomain L a s) < ⊤ :=
    lt_of_le_of_lt (measure_mono (farDomain_subset_Ioo ha.le hs)) measure_Ioo_lt_top
  exact IntegrableOn.of_bound hfin (hcont.aestronglyMeasurable (measurableSet_farDomain L a s))
    ((2 * a) ^ n)⁻¹ ((ae_restrict_iff' (measurableSet_farDomain L a s)).mpr
      (Eventually.of_forall hbound))

/-- Equivalence between the Bochner set integral over `Ioo u v` and the interval integral
`∫ x in u..v, g x` when `u ≤ v`. -/
theorem setIntegral_Ioo_eq_intervalIntegral {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {u v : ℝ} (huv : u ≤ v) (g : ℝ → α) :
    (∫ x in Ioo u v, g x) = ∫ x in u..v, g x := by
  rw [intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]

/-- Three-branch interval-integral splitting of any integrable function over `farDomain L a s`. -/
theorem setIntegral_farDomain_split {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {L a s : ℝ} (ha : 0 < a) (hL : 4 * a < L) {g : ℝ → α}
    (hg : IntegrableOn g (farDomain L a s)) :
    (∫ s' in farDomain L a s, g s') =
      if 2 * a < s ∧ s < L - 2 * a then
        (∫ s' in (0 : ℝ)..(s - 2 * a), g s') + ∫ s' in (s + 2 * a)..L, g s'
      else if s ≤ 2 * a then
        ∫ s' in (s + 2 * a)..L, g s'
      else
        ∫ s' in (0 : ℝ)..(s - 2 * a), g s' := by
  rw [farDomain_eq_union] at hg ⊢
  split_ifs with h1 h2
  · have hdisj : Disjoint (Ioo 0 (s - 2 * a)) (Ioo (s + 2 * a) L) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
    rw [setIntegral_union hdisj measurableSet_Ioo (hg.mono_set subset_union_left)
        (hg.mono_set subset_union_right),
      setIntegral_Ioo_eq_intervalIntegral (by linarith : (0 : ℝ) ≤ s - 2 * a),
      setIntegral_Ioo_eq_intervalIntegral (by linarith : s + 2 * a ≤ L)]
  · rw [Ioo_eq_empty (by linarith : ¬(0 : ℝ) < s - 2 * a), empty_union,
      setIntegral_Ioo_eq_intervalIntegral (by linarith : s + 2 * a ≤ L)]
  · have hge : L - 2 * a ≤ s := by
      by_contra hlt; exact h1 ⟨lt_of_not_ge h2, lt_of_not_ge hlt⟩
    rw [Ioo_eq_empty (by linarith : ¬s + 2 * a < L), union_empty,
      setIntegral_Ioo_eq_intervalIntegral (by linarith : (0 : ℝ) ≤ s - 2 * a)]

/-- Scale invariance of `unitDirOuter` under nonzero scalar multiplication. -/
theorem unitDirOuter_smul {c : ℝ} (hc : c ≠ 0) (v : Vec3) :
    unitDirOuter (c • v) = unitDirOuter v := by
  rw [unitDirOuter_def, unitDirOuter_def, norm_smul, Real.norm_eq_abs]
  have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 ((mul_eq_zero.mp h1).resolve_left habs)
  · exfalso; exact h1 (by rw [h2, mul_zero])
  · ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, mul_pow, sq_abs]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    field_simp

/-- First-order divided difference of `X` at `s` with step `h`, extended by `deriv X s` at `0`. -/
def dividedDiff (X : ℝ → Vec3) (s h : ℝ) : Vec3 :=
  if h = 0 then deriv X s else h⁻¹ • (X (s + h) - X s)

/-- Definitional unfolding of `dividedDiff`. -/
theorem dividedDiff_def (X : ℝ → Vec3) (s h : ℝ) :
    dividedDiff X s h = if h = 0 then deriv X s else h⁻¹ • (X (s + h) - X s) := by
  rfl

/-- Evaluation of `dividedDiff` at `h = 0`. -/
@[simp] theorem dividedDiff_zero (X : ℝ → Vec3) (s : ℝ) :
    dividedDiff X s 0 = deriv X s := by
  simp [dividedDiff_def]

/-- Evaluation of `dividedDiff` at `h ≠ 0`. -/
@[simp] theorem dividedDiff_of_ne (X : ℝ → Vec3) (s : ℝ) {h : ℝ} (hh : h ≠ 0) :
    dividedDiff X s h = h⁻¹ • (X (s + h) - X s) := by
  simp [dividedDiff_def, hh]

/-- Derivative of `dividedDiff X s` at `0` equals `(1 / 2) • iteratedDeriv 2 X s` for $C^2$ `X`. -/
theorem hasDerivAt_dividedDiff {X : ℝ → Vec3} {s : ℝ} (hX : ContDiffAt ℝ 2 X s) :
    HasDerivAt (dividedDiff X s) ((1 / 2 : ℝ) • iteratedDeriv 2 X s) 0 := by
  obtain ⟨u, hu, hXu⟩ := hX.contDiffOn le_rfl (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
  have htay := taylor_isLittleO (convex_ball s ε) (Metric.mem_ball_self hε) (hXu.mono hball)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds s hε)] at htay
  have hd1 : iteratedDerivWithin 1 X (Metric.ball s ε) s = deriv X s := by
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hε),
      iteratedDeriv_one]
  have hd2 : iteratedDerivWithin 2 X (Metric.ball s ε) s = iteratedDeriv 2 X s :=
    iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hε)
  have htay_eval : ∀ x, taylorWithinEval X 2 (Metric.ball s ε) s x =
      X s + (x - s) • deriv X s + ((x - s) ^ 2 / 2) • iteratedDeriv 2 X s := fun x ↦ by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial, pow_zero, mul_one, inv_one, one_smul, one_mul,
      iteratedDerivWithin_zero, pow_one, hd1, hd2, Nat.cast_one, Nat.cast_mul]
    congr 2; ring
  have hshift : Tendsto (fun h : ℝ ↦ s + h) (𝓝 0) (𝓝 s) := by
    have hc : Continuous (fun h : ℝ ↦ s + h) := continuous_const.add continuous_id
    simpa using hc.tendsto (0 : ℝ)
  have hcomp := htay.comp_tendsto hshift
  have hlo : (fun h : ℝ ↦ X (s + h) - X s - h • deriv X s -
        (h ^ 2 / 2) • iteratedDeriv 2 X s) =o[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
    refine hcomp.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun h ↦ ?_)
    · dsimp only [Function.comp_apply]; rw [htay_eval (s + h), add_sub_cancel_left]; abel
    · dsimp only [Function.comp_apply]; rw [add_sub_cancel_left]
  rw [hasDerivAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff] at hlo ⊢
  intro c hc
  filter_upwards [hlo hc] with h hh
  by_cases h0 : h = 0
  · subst h0; simp
  · have hrew : dividedDiff X s h - dividedDiff X s 0 -
        (h - 0) • ((1 / 2 : ℝ) • iteratedDeriv 2 X s) =
        h⁻¹ • (X (s + h) - X s - h • deriv X s - (h ^ 2 / 2) • iteratedDeriv 2 X s) := by
      simp only [dividedDiff_of_ne X s h0, dividedDiff_zero, sub_zero, smul_sub, smul_smul]
      have h1 : h⁻¹ * h = 1 := inv_mul_cancel₀ h0
      have h2 : h⁻¹ * (h ^ 2 / 2) = h * (1 / 2) := by field_simp
      rw [h1, one_smul, h2]
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_inv, sub_zero, Real.norm_eq_abs]
    rw [Real.norm_eq_abs, abs_pow] at hh
    have hpos : 0 < |h| := abs_pos.mpr h0
    calc |h|⁻¹ * ‖X (s + h) - X s - h • deriv X s - (h ^ 2 / 2) • iteratedDeriv 2 X s‖
        ≤ |h|⁻¹ * (c * |h| ^ 2) := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hpos.le)
      _ = c * |h| := by field_simp [hpos.ne']

private lemma hasDerivAt_norm_pow_inv {q : ℝ → Vec3} {q' : Vec3} (hq : HasDerivAt q q' 0)
    (hq0 : q 0 ≠ 0) (p : ℕ) :
    HasDerivAt (fun h ↦ (‖q h‖ ^ p)⁻¹)
      (-(p : ℝ) * ⟪q 0, q'⟫_ℝ / ‖q 0‖ ^ (p + 2)) 0 := by
  have hnorm : HasDerivAt (fun h ↦ ‖q h‖) (⟪q 0, q'⟫_ℝ / ‖q 0‖) 0 := by
    have hsq : HasDerivAt (fun h ↦ ‖q h‖ ^ 2) (2 * ⟪q 0, q'⟫_ℝ) 0 := by
      have hi := hq.inner ℝ hq
      have heq : (fun h ↦ ‖q h‖ ^ 2) = fun h ↦ ⟪q h, q h⟫_ℝ :=
        funext fun h ↦ (real_inner_self_eq_norm_sq (q h)).symm
      rw [heq]; convert hi using 1; rw [real_inner_comm]; ring
    have hsqrt := hsq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq0))
    have hrew : (fun h ↦ Real.sqrt (‖q h‖ ^ 2)) = fun h ↦ ‖q h‖ :=
      funext fun h ↦ Real.sqrt_sq (norm_nonneg (q h))
    rw [hrew, Real.sqrt_sq (norm_nonneg (q 0))] at hsqrt
    convert hsqrt using 1; field_simp
  have hpow := (hnorm.pow p).inv (pow_ne_zero p (norm_ne_zero_iff.mpr hq0))
  convert hpow using 1
  have hn0 : ‖q 0‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
  cases p with
  | zero => simp
  | succ k =>
    simp only [Nat.cast_succ, Nat.add_sub_cancel, Pi.pow_apply, pow_succ]
    field_simp

private lemma hasDerivAt_radialKernel_mulVec {q g : ℝ → Vec3} {q' g' : Vec3}
    (hq : HasDerivAt q q' 0) (hg : HasDerivAt g g' 0) (hq0 : q 0 ≠ 0) (p : ℕ) (c : ℝ) :
    let τ := q 0
    let v := ‖τ‖
    let u := unitDirOuter τ
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      c • (Matrix.vecMulVec τ.ofLp q'.ofLp + Matrix.vecMulVec q'.ofLp τ.ofLp) -
        ⟪τ, q'⟫_ℝ • ((p : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (c * (p + 2 : ℝ)) • u)
    HasDerivAt
      (fun h ↦ (‖q h‖ ^ p)⁻¹ • (g h).ofLp +
        c • (((‖q h‖ ^ (p + 2))⁻¹ * ⟪q h, g h⟫_ℝ) • (q h).ofLp))
      ((1 / v ^ (p + 2)) • (M *ᵥ (g 0).ofLp) +
        (1 / v ^ p) • (((1 : Matrix (Fin 3) (Fin 3) ℝ) + c • u) *ᵥ g'.ofLp)) 0 := by
  dsimp only
  let e : Vec3 →L[ℝ] (Fin 3 → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  have hqL : HasDerivAt (fun h ↦ (q h).ofLp) q'.ofLp 0 := e.hasFDerivAt.comp_hasDerivAt 0 hq
  have hgL : HasDerivAt (fun h ↦ (g h).ofLp) g'.ofLp 0 := e.hasFDerivAt.comp_hasDerivAt 0 hg
  have hsum := ((hasDerivAt_norm_pow_inv hq hq0 p).smul hgL).add
    (((hasDerivAt_norm_pow_inv hq hq0 (p + 2)).mul (hq.inner ℝ hg)).smul hqL |>.const_smul c)
  convert hsum using 1
  have hn0 : ‖q 0‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
  ext i
  have hdot : ∀ w z : Vec3, w.ofLp ⬝ᵥ z.ofLp = ⟪w, z⟫_ℝ := fun w z ↦ by
    rw [PiLp.inner_apply]; dsimp only [dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hvmv : ∀ w z v : Vec3, (Matrix.vecMulVec w.ofLp z.ofLp *ᵥ v.ofLp) i =
      ⟪z, v⟫_ℝ * w.ofLp i := fun w z v ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, add_mulVec,
    sub_mulVec, smul_mulVec, one_mulVec, unitDirOuter_mulVec, hn0, ↓reduceIte, hdot, hvmv,
    Nat.cast_add, Nat.cast_ofNat]
  have hp2_eq : ‖q 0‖ ^ (p + 2) = ‖q 0‖ ^ p * ‖q 0‖ ^ 2 := by rw [pow_add]
  have hp4_eq : ‖q 0‖ ^ (p + 2 + 2) = ‖q 0‖ ^ p * ‖q 0‖ ^ 4 := by
    rw [show p + 2 + 2 = p + 4 by omega, pow_add]
  rw [hp2_eq, hp4_eq]; field_simp [hn0]; ring

/-- Unified slope limit for subtracted radial-dyadic kernels `(‖q‖⁻ᵖ I + c ‖q‖⁻⁽ᵖ⁺²⁾ q qᵀ) f`
along the divided difference `q(h) = dividedDiff X s h` as `h → 0` (`h ≠ 0`). -/
theorem radialKernel_tendsto_of_contDiff {X f : ℝ → Vec3} {s : ℝ}
    (hX : ContDiffAt ℝ 2 X s) (hτ : deriv X s ≠ 0) (hf : DifferentiableAt ℝ f s)
    (p : ℕ) (c : ℝ) :
    let τ := deriv X s
    let κ := iteratedDeriv 2 X s
    let v := ‖τ‖
    let u := unitDirOuter τ
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      c • (Matrix.vecMulVec τ.ofLp κ.ofLp + Matrix.vecMulVec κ.ofLp τ.ofLp) -
        ⟪τ, κ⟫_ℝ • ((p : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (c * (p + 2 : ℝ)) • u)
    let F : ℝ → Fin 3 → ℝ := fun h ↦
      (‖dividedDiff X s h‖ ^ p)⁻¹ • (f (s + h)).ofLp +
        c • (((‖dividedDiff X s h‖ ^ (p + 2))⁻¹ * ⟪dividedDiff X s h, f (s + h)⟫_ℝ) •
          (dividedDiff X s h).ofLp)
    Tendsto (fun h : ℝ ↦ h⁻¹ • (F h - F 0)) (𝓝[≠] 0)
      (𝓝 ((1 / (2 * v ^ (p + 2))) • (M *ᵥ (f s).ofLp) +
        (1 / v ^ p) • (((1 : Matrix (Fin 3) (Fin 3) ℝ) + c • u) *ᵥ (deriv f s).ofLp))) := by
  dsimp only
  have hq : HasDerivAt (dividedDiff X s) ((1 / 2 : ℝ) • iteratedDeriv 2 X s) 0 :=
    hasDerivAt_dividedDiff hX
  have hq0 : dividedDiff X s 0 ≠ 0 := by simpa using hτ
  have hf0 : HasDerivAt f (deriv f s) (s + 0) := by simpa using hf.hasDerivAt
  have hg : HasDerivAt (fun h ↦ f (s + h)) (deriv f s) 0 := by
    have h1 := hf0.scomp 0 ((hasDerivAt_id' 0).const_add s)
    rwa [one_smul] at h1
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_radialKernel_mulVec hq hg hq0 p c)
  rw [dividedDiff_zero, add_zero] at hslope
  refine (hslope.congr fun t ↦ by rw [zero_add, dividedDiff_zero, add_zero]).trans_eq ?_
  congr 1; ext i
  simp only [Pi.smul_apply, smul_eq_mul, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
    Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    WithLp.ofLp_smul, inner_smul_right, Finset.mul_sum]
  have hs1 : (∑ j : Fin 3, (deriv X s).ofLp i * (1 / 2 * (iteratedDeriv 2 X s).ofLp j) *
      (f s).ofLp j) = (1 / 2) * ∑ j : Fin 3, (deriv X s).ofLp i * (iteratedDeriv 2 X s).ofLp j *
      (f s).ofLp j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hs2 : (∑ j : Fin 3, 1 / 2 * (iteratedDeriv 2 X s).ofLp i * (deriv X s).ofLp j *
      (f s).ofLp j) = (1 / 2) * ∑ j : Fin 3, (iteratedDeriv 2 X s).ofLp i * (deriv X s).ofLp j *
      (f s).ofLp j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hs1, hs2]; ring

end Papers.arxiv_2408_15913

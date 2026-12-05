module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supriyo Jana, "Characterization and
   dynamics of certain classes of polynomial vector fields on the torus", arXiv:2401.07843,
   https://arxiv.org/abs/2401.07843, DOI: https://doi.org/10.1016/j.jmaa.2024.128875. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.DarbouxIntegrability.Algebraic
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.CompactFlows
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.FirstIntegrals
public import Papers.arxiv_2401_07843.Defs
public import Papers.arxiv_2401_07843.InvariantCurves
public import Papers.arxiv_2401_07843.Meridians

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Papers.arxiv_2401_07843.PseudoType

/-!
# Periodic-Orbit Criteria, Limit-Cycle Isolation, and Polar-Sector Estimates

Necessary and sufficient periodic-orbit and limit-cycle criteria for cubic vector fields on the
torus $\mathbb{T}^2_a \subset \mathbb{R}^3$ ($a > 1$) admitting four invariant meridians, together
with local polar-sector distance and deviation-angle estimates used to establish orbital
asymptotic stability and instability for Supriyo Jana, *"Characterization and dynamics of certain
classes of polynomial vector fields on the torus"* (`arXiv:2401.07843`, `manuscript_rev2.tex`).

## Main declarations

* `Papers.arxiv_2401_07843.isPeriodicOrbitIn_cubicTorusField_invariantMeridian_iff`,
  `Papers.arxiv_2401_07843.four_invariantMeridians_isLimitCycleIn_iff`: periodic-orbit and
  limit-cycle criteria for four-meridian cubic torus vector fields.
* `Papers.arxiv_2401_07843.isOrbitallyAsymptoticallyStableIn_of_pos_kappa`,
  `Papers.arxiv_2401_07843.isOrbitallyUnstableIn_of_neg_kappa`,
  `Papers.arxiv_2401_07843.plane_kappa_ne_zero`,
  `Papers.arxiv_2401_07843.cos_sin_eq_of_unit_plane_same_arc`: signed polar-sector orbital
  stability and instability criteria and geometric helper lemmas.

## Source correspondence

Corresponds to `manuscript_rev2.tex` (`arXiv:2401.07843`,
Sections 2 and 5): Theorem 2.4 (`\label{mer-periodic}`, L193–195, L574–586), periodic-orbit,
limit-cycle, and cylindrical polar-sector stability analysis.

## Formalization Notes

None.

Developed under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_07843

open MvPolynomial Filter
open PaperLib
open PaperLib.MvPolynomial PaperLib.Dynamics
open scoped Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Poly3" => MvPolynomial (Fin 3) ℝ

/-! ### 1. Immersed Meridians, Periodic Orbits, and Limit Cycles -/

private lemma sq_add_sq_pos {u v : ℝ} (h : u ≠ 0 ∨ v ≠ 0) : 0 < u ^ 2 + v ^ 2 :=
  h.elim (fun hu ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v))
    (fun hv ↦ add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv))

private lemma meridianImmersion_props {a c₀ s₀ : ℝ} (ha : 1 < a) (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) :
    ContDiff ℝ 1 (meridianImmersion a c₀ s₀) ∧
      (∀ φ, deriv (meridianImmersion a c₀ s₀) φ =
        ((-Real.sin φ / (2 * Real.sqrt (a ^ 2 + Real.cos φ))) * c₀) •
          EuclideanSpace.single 0 1 +
        ((-Real.sin φ / (2 * Real.sqrt (a ^ 2 + Real.cos φ))) * s₀) •
          EuclideanSpace.single 1 1 +
        Real.cos φ • EuclideanSpace.single 2 1) ∧
      (∀ φ, deriv (meridianImmersion a c₀ s₀) φ ≠ 0) ∧
      Function.Periodic (meridianImmersion a c₀ s₀) (2 * Real.pi) := by
  have hpos (φ : ℝ) : 0 < a ^ 2 + Real.cos φ := by nlinarith [Real.neg_one_le_cos φ]
  have heq : meridianImmersion a c₀ s₀ = fun φ ↦
      (Real.sqrt (a ^ 2 + Real.cos φ) * c₀) • EuclideanSpace.single 0 1 +
      (Real.sqrt (a ^ 2 + Real.cos φ) * s₀) • EuclideanSpace.single 1 1 +
      Real.sin φ • EuclideanSpace.single 2 1 := by
    funext φ; ext i; fin_cases i <;>
      simp [meridianImmersion_zero, meridianImmersion_one, meridianImmersion_two]
  have hrad_cd : ContDiff ℝ 1 (fun φ ↦ Real.sqrt (a ^ 2 + Real.cos φ)) :=
    contDiff_iff_contDiffAt.mpr fun φ ↦
      (Real.contDiffAt_sqrt (hpos φ).ne').comp φ ((contDiff_const.add Real.contDiff_cos).contDiffAt)
  have hcd : ContDiff ℝ 1 (meridianImmersion a c₀ s₀) := by
    rw [heq]
    exact (((hrad_cd.mul contDiff_const).smul contDiff_const).add
      ((hrad_cd.mul contDiff_const).smul contDiff_const)).add
      (Real.contDiff_sin.smul contDiff_const)
  have hder : ∀ φ, deriv (meridianImmersion a c₀ s₀) φ =
      ((-Real.sin φ / (2 * Real.sqrt (a ^ 2 + Real.cos φ))) * c₀) • EuclideanSpace.single 0 1 +
      ((-Real.sin φ / (2 * Real.sqrt (a ^ 2 + Real.cos φ))) * s₀) • EuclideanSpace.single 1 1 +
      Real.cos φ • EuclideanSpace.single 2 1 := fun φ ↦ by
    have hd_r : HasDerivAt (fun s ↦ Real.sqrt (a ^ 2 + Real.cos s))
        (-Real.sin φ / (2 * Real.sqrt (a ^ 2 + Real.cos φ))) φ := by
      simpa using ((hasDerivAt_const φ (a ^ 2)).add (Real.hasDerivAt_cos φ)).sqrt (hpos φ).ne'
    rw [heq]
    exact ((((hd_r.mul_const c₀).smul_const _).add
      ((hd_r.mul_const s₀).smul_const _)).add ((Real.hasDerivAt_sin φ).smul_const _)).deriv
  refine ⟨hcd, hder, fun φ h0 ↦ ?_, fun φ ↦ ?_⟩
  · have hz : (deriv (meridianImmersion a c₀ s₀) φ).ofLp 2 = 0 := by rw [h0]; rfl
    have hx : (deriv (meridianImmersion a c₀ s₀) φ).ofLp 0 = 0 := by rw [h0]; rfl
    have hy : (deriv (meridianImmersion a c₀ s₀) φ).ofLp 1 = 0 := by rw [h0]; rfl
    rw [hder φ] at hz hx hy
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single] at hz hx hy
    have hz' : Real.cos φ = 0 := by simpa using hz
    have hx' : (-Real.sin φ / (2 * Real.sqrt (a ^ 2 + Real.cos φ))) * c₀ = 0 := by simpa using hx
    have hy' : (-Real.sin φ / (2 * Real.sqrt (a ^ 2 + Real.cos φ))) * s₀ = 0 := by simpa using hy
    have hr_ne : 2 * Real.sqrt (a ^ 2 + Real.cos φ) ≠ 0 :=
      mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hpos φ)).ne'
    have hsin2 : (-Real.sin φ / (2 * Real.sqrt (a ^ 2 + Real.cos φ))) ^ 2 = 0 := by
      calc _ = ((-Real.sin φ / (2 * Real.sqrt (a ^ 2 + Real.cos φ))) * c₀) ^ 2 +
          ((-Real.sin φ / (2 * Real.sqrt (a ^ 2 + Real.cos φ))) * s₀) ^ 2 := by
            linear_combination -(-Real.sin φ / (2 * Real.sqrt (a ^ 2 + Real.cos φ))) ^ 2 * hcs
        _ = 0 := by rw [hx', hy']; norm_num
    have hsin0 : Real.sin φ = 0 := by
      have hdiv0 := sq_eq_zero_iff.mp hsin2
      rw [div_eq_zero_iff] at hdiv0; linarith [hdiv0.resolve_right hr_ne]
    linarith [Real.cos_sq_add_sin_sq φ, show Real.cos φ ^ 2 + Real.sin φ ^ 2 = 0 by
      rw [hz', hsin0]; norm_num]
  · ext i; fin_cases i <;>
      simp [meridianImmersion_zero, meridianImmersion_one, meridianImmersion_two,
        Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma isPeriodicOrbitIn_cubicTorusField_zero_zero_iff {a : ℝ} (ha : 1 < a)
    {f K' : Poly3} {M : Set ℝ³} (hM : IsInvariantMeridian a (cubicTorusField a f K' 0 0) M) :
    IsPeriodicOrbitIn (realPolyVecField (cubicTorusField a f K' 0 0)) (torusSet a) M ↔
      ∀ p ∈ M, evalEuclidean K' p ≠ 0 := by
  set χ := cubicTorusField a f K' 0 0
  obtain ⟨c₀, s₀, hcs, rfl⟩ := unit_of_isInvariantMeridian hM
  have hsc_ne : -s₀ ≠ 0 ∨ c₀ ≠ 0 := by
    by_contra! h0; have : c₀ ^ 2 + s₀ ^ 2 = 0 := by rw [h0.2, show s₀ = 0 by linarith [h0.1]]; ring
    linarith
  obtain ⟨_, hf_eq⟩ := (isInvariantMeridianPlane_cubicTorusField_zero_zero_iff a f K' hsc_ne).mp
    ((isInvariantMeridian_rayMeridian_iff ha hcs).mp hM)
  obtain ⟨hcd, hder, himm, hper⟩ := meridianImmersion_props ha hcs
  set c := meridianImmersion a c₀ s₀
  have hrange : Set.range c = rayMeridian a c₀ s₀ := range_meridianImmersion_eq_rayMeridian ha hcs
  let ω : ℝ → ℝ := fun φ ↦ -(1 / 2 : ℝ) * (a ^ 2 + Real.cos φ) * evalEuclidean K' (c φ)
  have htan : ∀ φ, realPolyVecField χ (c φ) = ω φ • deriv c φ := fun φ ↦ by
    have hpos : 0 < a ^ 2 + Real.cos φ := by nlinarith [Real.neg_one_le_cos φ]
    set r := Real.sqrt (a ^ 2 + Real.cos φ)
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hr2 : r ^ 2 = a ^ 2 + Real.cos φ := Real.sq_sqrt hpos.le
    have hf_c : evalEuclidean f (c φ) = 0 := by
      rw [hf_eq, evalEuclidean_mul, evalEuclidean_meridianPlanePoly]
      simp only [c, meridianImmersion_zero, meridianImmersion_one]
      rw [show -s₀ * (r * c₀) + c₀ * (r * s₀) = 0 by ring, zero_mul]
    ext i; rw [hder φ]
    have hs (j k : Fin 3) : (EuclideanSpace.single j (1 : ℝ)).ofLp k = if k = j then 1 else 0 := by
      simp only [PiLp.single_apply, eq_comm]
    fin_cases i
    · have heq0 : 1 / 4 * (evalEuclidean K' (c φ) * Real.sin φ) * (r * c₀) =
          -(1 / 2) * (a ^ 2 + Real.cos φ) * evalEuclidean K' (c φ) *
            (-Real.sin φ / (2 * r) * c₀) := by
        rw [← hr2]; field_simp [hr]; ring
      simpa only [Fin.zero_eta, realPolyVecField_ofLp_apply, χ, cubicTorusField_zero,
        evalEuclidean_add, evalEuclidean_mul, evalEuclidean_C, evalEuclidean_X, hf_c, zero_mul,
        add_zero, c, meridianImmersion_zero, meridianImmersion_two, ω, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, hs, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero,
        add_zero] using heq0
    · have heq1 : 1 / 4 * (evalEuclidean K' (c φ) * Real.sin φ) * (r * s₀) =
          -(1 / 2) * (a ^ 2 + Real.cos φ) * evalEuclidean K' (c φ) *
            (-Real.sin φ / (2 * r) * s₀) := by
        rw [← hr2]; field_simp [hr]; ring
      simpa only [Fin.mk_one, realPolyVecField_ofLp_apply, χ, cubicTorusField_one,
        evalEuclidean_add, evalEuclidean_sub, evalEuclidean_mul, evalEuclidean_C, evalEuclidean_X,
        hf_c, zero_mul, sub_zero, add_zero, c, meridianImmersion_one, meridianImmersion_two, ω,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs, ↓reduceIte, Fin.reduceEq, mul_one,
        mul_zero, zero_add, add_zero] using heq1
    · have hrad : (r * c₀) ^ 2 + (r * s₀) ^ 2 = a ^ 2 + Real.cos φ := by
        calc (r * c₀) ^ 2 + (r * s₀) ^ 2 = r ^ 2 * (c₀ ^ 2 + s₀ ^ 2) := by ring
          _ = a ^ 2 + Real.cos φ := by rw [hr2, hcs, mul_one]
      have hsin : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.cos_sq_add_sin_sq φ]
      have heq2 : 1 / 2 * evalEuclidean K' (c φ) *
            (-(a ^ 2 * ((r * c₀) ^ 2 + (r * s₀) ^ 2)) + Real.sin φ ^ 2 + (a ^ 4 - 1)) =
          -(1 / 2) * (a ^ 2 + Real.cos φ) * evalEuclidean K' (c φ) * Real.cos φ := by
        rw [hrad, hsin]; ring
      simpa only [Fin.reduceFinMk, realPolyVecField_ofLp_apply, χ, cubicTorusField_two,
        evalEuclidean_sub, evalEuclidean_add, evalEuclidean_neg, evalEuclidean_mul,
        evalEuclidean_pow, evalEuclidean_C, evalEuclidean_X, evalEuclidean_ofNat, mul_zero,
        add_zero, zero_mul, sub_zero, c, meridianImmersion_zero, meridianImmersion_one,
        meridianImmersion_two, ω, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs, ↓reduceIte,
        Fin.reduceEq, mul_one, mul_zero, zero_add] using heq2
  have hiff := isPeriodicOrbitIn_range_iff_forall_ne_zero
    (contDiff_realPolyVecField χ) (contDiff_evalEuclidean (torusPoly a))
    (continuous_evalEuclidean (K' * X 2))
    (fderiv_torusPoly_realPolyVecField_of_hasCofactor (hasCofactor_cubicTorusField a f K' 0 0))
    (torusSet_def a ▸ isCompact_torusSet a) hcd himm Real.two_pi_pos hper
    (by rw [hrange, ← torusSet_def]; exact fun _ hp ↦ (mem_rayMeridian_iff.mp hp).1)
    ⟨ω, htan⟩
  rw [← torusSet_def, hrange] at hiff
  refine hiff.trans ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨φ, rfl⟩ := hrange.symm ▸ hp
    intro hK0; exact h (c φ) hp (by rw [htan φ]; simp [ω, hK0])
  · obtain ⟨φ, rfl⟩ := hrange.symm ▸ hp
    rw [htan φ]; refine smul_ne_zero ?_ (himm φ)
    have hpos : 0 < a ^ 2 + Real.cos φ := by nlinarith [Real.neg_one_le_cos φ]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpos.ne') (h (c φ) hp)

/-- For a cubic vector field `cubicTorusField a f K' β γ` (`1 < a`, `deg f ≤ 2`) with four
invariant meridians, each invariant meridian `M` is a periodic orbit on `torusSet a` if and only if
`K'` vanishes nowhere on `M`. -/
theorem isPeriodicOrbitIn_cubicTorusField_invariantMeridian_iff {a : ℝ} (ha : 1 < a)
    {f : MvPolynomial (Fin 3) ℝ} (hf : f.totalDegree ≤ 2) (K' : MvPolynomial (Fin 3) ℝ)
    (β γ : ℝ)
    (hfin : {M | IsInvariantMeridian a (cubicTorusField a f K' β γ) M}.Finite)
    (hcard : {M | IsInvariantMeridian a (cubicTorusField a f K' β γ) M}.ncard = 4)
    {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : IsInvariantMeridian a (cubicTorusField a f K' β γ) M) :
    Dynamics.IsPeriodicOrbitIn (MvPolynomial.realPolyVecField (cubicTorusField a f K' β γ))
        (torusSet a) M ↔
      ∀ p ∈ M, MvPolynomial.evalEuclidean K' p ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, _⟩ := extract_four_meridian_data ha hf hfin hcard
  exact isPeriodicOrbitIn_cubicTorusField_zero_zero_iff ha hM

private lemma hasDerivAt_radialProj {a : ℝ} (ha : 1 < a) (f K' : Poly3) (c₀ s₀ : ℝ)
    {γ : ℝ → ℝ³} (hγ_tor : ∀ t, γ t ∈ torusSet a)
    (hγ : ∀ t, HasDerivAt γ (realPolyVecField (cubicTorusField a f K' 0 0) (γ t)) t) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (c₀ * (γ s) 0 + s₀ * (γ s) 1) / Real.sqrt ((γ s) 0 ^ 2 + (γ s) 1 ^ 2))
      (evalEuclidean f (γ t) * (-s₀ * (γ t) 0 + c₀ * (γ t) 1) /
        Real.sqrt ((γ t) 0 ^ 2 + (γ t) 1 ^ 2)) t := by
  set χ := cubicTorusField a f K' 0 0
  have hx : HasDerivAt (fun s ↦ (γ s) 0) ((realPolyVecField χ (γ t)) 0) t :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hy : HasDerivAt (fun s ↦ (γ s) 1) ((realPolyVecField χ (γ t)) 1) t :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hnum := (hx.const_mul c₀).fun_add (hy.const_mul s₀)
  have hrad_pos := radSq_pos_of_mem_torusSet ha (hγ_tor t)
  have hradSq : HasDerivAt (fun s ↦ (γ s) 0 ^ 2 + (γ s) 1 ^ 2)
      (((realPolyVecField χ (γ t)) 0 * (γ t) 0 + (γ t) 0 * (realPolyVecField χ (γ t)) 0) +
        ((realPolyVecField χ (γ t)) 1 * (γ t) 1 + (γ t) 1 * (realPolyVecField χ (γ t)) 1)) t := by
    simpa only [pow_two] using (hx.fun_mul hx).fun_add (hy.fun_mul hy)
  have hr_pos : 0 < Real.sqrt ((γ t) 0 ^ 2 + (γ t) 1 ^ 2) := Real.sqrt_pos.mpr hrad_pos
  refine (hnum.fun_div (hradSq.sqrt hrad_pos.ne') hr_pos.ne').congr_deriv ?_
  simp only [realPolyVecField_ofLp_apply, χ, cubicTorusField_zero, cubicTorusField_one,
    evalEuclidean_add, evalEuclidean_sub, evalEuclidean_mul, evalEuclidean_C, evalEuclidean_X,
    zero_mul, add_zero]
  field_simp [hr_pos.ne']; rw [Real.sq_sqrt hrad_pos.le]; ring

private lemma subset_invariantMeridian_of_isPeriodicOrbitIn {a : ℝ} (ha : 1 < a)
    {f K' : Poly3} {u₁ v₁ u₂ v₂ c : ℝ} (h₁ : u₁ ≠ 0 ∨ v₁ ≠ 0) (h₂ : u₂ ≠ 0 ∨ v₂ ≠ 0)
    (hc : c ≠ 0) (hf_eq : f = C c * meridianPlanePoly u₁ v₁ * meridianPlanePoly u₂ v₂)
    {Γ : Set ℝ³}
    (hΓ : IsPeriodicOrbitIn (realPolyVecField (cubicTorusField a f K' 0 0)) (torusSet a) Γ) :
    ∃ M, IsInvariantMeridian a (cubicTorusField a f K' 0 0) M ∧ Γ ⊆ M := by
  set χ := cubicTorusField a f K' 0 0
  obtain ⟨_, x₀, _, T, hT, _, γ, hγ_c, hγT, rfl⟩ := isPeriodicOrbitIn_iff.mp hΓ
  obtain ⟨hγ0, hγ_tor, hγ⟩ := isGlobalIntegralCurveIn_iff.mp hγ_c
  set d₁ := Real.sqrt (u₁ ^ 2 + v₁ ^ 2)
  have hd₁_pos : 0 < d₁ := Real.sqrt_pos.mpr (sq_add_sq_pos h₁)
  let g : ℝ → ℝ := fun s ↦
    ((-v₁ / d₁) * (γ s) 0 + (u₁ / d₁) * (γ s) 1) / Real.sqrt ((γ s) 0 ^ 2 + (γ s) 1 ^ 2)
  have hg_d (s : ℝ) := hasDerivAt_radialProj ha f K' (-v₁ / d₁) (u₁ / d₁) hγ_tor hγ s
  have hg_cont : Continuous g := Differentiable.continuous fun s ↦ (hg_d s).differentiableAt
  obtain ⟨t₁, _, ht₁⟩ := exists_deriv_eq_zero hT hg_cont.continuousOn (by dsimp [g]; rw [hγ0, hγT])
  rw [(hg_d t₁).deriv, div_eq_zero_iff] at ht₁
  have hr₁_ne : Real.sqrt ((γ t₁) 0 ^ 2 + (γ t₁) 1 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (radSq_pos_of_mem_torusSet ha (hγ_tor t₁))).ne'
  have hprod0 := ht₁.resolve_right hr₁_ne
  have hplane_hit : ∃ u v : ℝ, IsInvariantMeridianPlane χ u v ∧
      evalEuclidean (meridianPlanePoly u v) (γ t₁) = 0 := by
    have hinv₁ : IsInvariantMeridianPlane χ u₁ v₁ :=
      (isInvariantMeridianPlane_cubicTorusField_zero_zero_iff a f K' h₁).mpr
        ⟨C c * meridianPlanePoly u₂ v₂, by rw [hf_eq]; ring⟩
    have hinv₂ : IsInvariantMeridianPlane χ u₂ v₂ :=
      (isInvariantMeridianPlane_cubicTorusField_zero_zero_iff a f K' h₂).mpr
        ⟨C c * meridianPlanePoly u₁ v₁, by rw [hf_eq]; ring⟩
    rcases mul_eq_zero.mp hprod0 with hf0 | hl0
    · rw [hf_eq, evalEuclidean_mul, evalEuclidean_mul, evalEuclidean_C] at hf0
      rcases mul_eq_zero.mp hf0 with hcL1 | hL2
      · exact ⟨u₁, v₁, hinv₁, (mul_eq_zero.mp hcL1).resolve_left hc⟩
      · exact ⟨u₂, v₂, hinv₂, hL2⟩
    · refine ⟨u₁, v₁, hinv₁, ?_⟩
      rw [evalEuclidean_meridianPlanePoly]
      have : -(u₁ * (γ t₁) 0 + v₁ * (γ t₁) 1) / d₁ = 0 := by
        convert hl0 using 1; field_simp [hd₁_pos.ne']; ring
      rw [div_eq_zero_iff] at this; linarith [this.resolve_right hd₁_pos.ne']
  obtain ⟨u, v, hinv, hhit⟩ := hplane_hit
  obtain ⟨huv, KP, hKP⟩ := isInvariantMeridianPlane_iff.mp hinv
  have hall_plane : ∀ t, γ t ∈ meridianPlaneSet u v := fun t ↦ by
    rw [mem_meridianPlaneSet_iff, ← evalEuclidean_meridianPlanePoly]
    exact apply_eq_zero_of_fderiv_eq_mul_global
      (contDiff_evalEuclidean (meridianPlanePoly u v)) (continuous_evalEuclidean KP)
      (fun p ↦ by rw [fderiv_evalEuclidean_apply_realPolyVecField, hasCofactor_iff.mp hKP,
        evalEuclidean_mul]) hγ hhit t
  have hunion := meridianPlaneSet_inter_torusSet_eq_union ha huv
  set d := Real.sqrt (u ^ 2 + v ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (sq_add_sq_pos huv)
  set M₁ := rayMeridian a (-v / d) (u / d)
  set M₂ := rayMeridian a (v / d) (-u / d)
  have hmem_union : ∀ t, γ t ∈ M₁ ∪ M₂ := fun t ↦ hunion ▸ ⟨hall_plane t, hγ_tor t⟩
  let w : ℝ → ℝ := fun t ↦ -v * (γ t) 0 + u * (γ t) 1
  have hw_cont : Continuous w :=
    ((continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp
      (Differentiable.continuous fun s ↦ (hγ s).differentiableAt))).add
     (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp
      (Differentiable.continuous fun s ↦ (hγ s).differentiableAt))))
  have hw_sign : ∀ t, (γ t ∈ M₁ → 0 < w t) ∧ (γ t ∈ M₂ → w t < 0) := fun t ↦ by
    have hd2 : d ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (sq_add_sq_pos huv).le
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨_, r, hr, h0, h1⟩ := mem_rayMeridian_iff.mp h
      have : w t = r * d := by
        dsimp [w]; rw [h0, h1]
        calc -v * (r * (-v / d)) + u * (r * (u / d))
            = r * ((u ^ 2 + v ^ 2) / d) := by ring
          _ = r * (d ^ 2 / d) := by rw [hd2]
          _ = r * d := by field_simp [hd_pos.ne']
      rw [this]; exact mul_pos hr hd_pos
    · obtain ⟨_, r, hr, h0, h1⟩ := mem_rayMeridian_iff.mp h
      have : w t = -(r * d) := by
        dsimp [w]; rw [h0, h1]
        calc -v * (r * (v / d)) + u * (r * (-u / d))
            = -(r * ((u ^ 2 + v ^ 2) / d)) := by ring
          _ = -(r * (d ^ 2 / d)) := by rw [hd2]
          _ = -(r * d) := by field_simp [hd_pos.ne']
      rw [this]; linarith [mul_pos hr hd_pos]
  have hw_ne : ∀ t, w t ≠ 0 := fun t ↦ (hmem_union t).elim
    (fun h ↦ ((hw_sign t).1 h).ne') (fun h ↦ ((hw_sign t).2 h).ne)
  rcases lt_or_gt_of_ne (hw_ne 0) with hw0_neg | hw0_pos
  · refine ⟨M₂, isInvariantMeridian_iff.mpr ⟨u, v, hinv, Or.inr rfl⟩, ?_⟩
    rintro _ ⟨t, rfl⟩; refine (hmem_union t).resolve_left fun h1 ↦ ?_
    obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ 0) (Set.mem_univ t)
      hw_cont.continuousOn ⟨hw0_neg.le, ((hw_sign t).1 h1).le⟩
    exact hw_ne s hs
  · refine ⟨M₁, isInvariantMeridian_iff.mpr ⟨u, v, hinv, Or.inl rfl⟩, ?_⟩
    rintro _ ⟨t, rfl⟩; refine (hmem_union t).resolve_right fun h2 ↦ ?_
    obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ t) (Set.mem_univ 0)
      hw_cont.continuousOn ⟨((hw_sign t).2 h2).le, hw0_pos.le⟩
    exact hw_ne s hs

private lemma eq_of_periodicOrbitIn_subset
    {v : ℝ³ → ℝ³} {F Kf : ℝ³ → ℝ} (hv : ContDiff ℝ 1 v) (hF : ContDiff ℝ 1 F)
    (hK : Continuous Kf) (hcof : ∀ x, fderiv ℝ F x (v x) = Kf x * F x)
    (hS : IsCompact {x : ℝ³ | F x = 0}) {Γ M : Set ℝ³}
    (hΓ : IsPeriodicOrbitIn v {x : ℝ³ | F x = 0} Γ)
    (hM : IsPeriodicOrbitIn v {x : ℝ³ | F x = 0} M) (hsub : Γ ⊆ M) : Γ = M := by
  let φ := compactZeroLocusFlow hv hF hK hcof hS
  obtain ⟨z₁, _, _, _, _, _, hΓ_orb⟩ :=
    (isPeriodicOrbitIn_zeroLocus_iff_compactZeroLocusFlow hv hF hK hcof hS).mp hΓ
  obtain ⟨z₂, _, _, _, _, _, hM_orb⟩ :=
    (isPeriodicOrbitIn_zeroLocus_iff_compactZeroLocusFlow hv hF hK hcof hS).mp hM
  obtain ⟨y, hyΓ⟩ := hΓ.nonempty
  have hy_eq : ∀ {z : {x : ℝ³ | F x = 0}}, y ∈ Subtype.val '' Flow.orbit φ z →
      Subtype.val '' Flow.orbit φ z = Set.range (fun t ↦ (φ t ⟨y, hΓ.subset hyΓ⟩ : ℝ³)) := by
    intro z ⟨w, hw, hwy⟩
    obtain ⟨s, rfl⟩ := Flow.orbit_eq_range φ z ▸ hw
    have hys : (⟨y, hΓ.subset hyΓ⟩ : {x : ℝ³ | F x = 0}) = φ s z := Subtype.ext hwy.symm
    rw [Flow.orbit_eq_range]; ext p; simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t - s, by rw [hys, ← Flow.map_add, sub_add_cancel]⟩
    · rintro ⟨t, rfl⟩; exact ⟨φ (t + s) z, ⟨t + s, rfl⟩, by rw [hys, ← Flow.map_add]⟩
  exact (hΓ_orb.trans (hy_eq (hΓ_orb ▸ hyΓ))).trans
    (hM_orb.trans (hy_eq (hM_orb ▸ hsub hyΓ))).symm

private lemma exists_pos_infDist_finset {M : Set ℝ³} (hM_cl : IsClosed M) (hM_ne : M.Nonempty)
    (S : Finset (Set ℝ³)) (hS : ∀ M' ∈ S, M'.Nonempty ∧ Disjoint M' M) :
    ∃ δ > 0, ∀ M' ∈ S, ∃ x ∈ M', δ ≤ Metric.infDist x M := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert M₁ s hMs ih =>
    obtain ⟨δ₁, hδ₁, h_s⟩ := ih fun M' hM' ↦ hS M' (Finset.mem_insert_of_mem hM')
    obtain ⟨⟨x₁, hx₁⟩, hdisj⟩ := hS M₁ (Finset.mem_insert_self M₁ s)
    have hx₁_not : x₁ ∉ M := Set.disjoint_left.mp hdisj hx₁
    have hd₁ : 0 < Metric.infDist x₁ M := (hM_cl.notMem_iff_infDist_pos hM_ne).mp hx₁_not
    refine ⟨min δ₁ (Metric.infDist x₁ M), lt_min hδ₁ hd₁, fun M' hM' ↦ ?_⟩
    rcases Finset.mem_insert.mp hM' with rfl | hmem
    · exact ⟨x₁, hx₁, min_le_right _ _⟩
    · obtain ⟨x, hx, hle⟩ := h_s M' hmem
      exact ⟨x, hx, (min_le_left _ _).trans hle⟩

/-- For a cubic vector field `cubicTorusField a f K' β γ` (`1 < a`, `deg f ≤ 2`) with four
invariant meridians, all four invariant meridians are limit cycles on `torusSet a` if and only if
`K'` vanishes nowhere on any of the four invariant meridians. -/
theorem four_invariantMeridians_isLimitCycleIn_iff {a : ℝ} (ha : 1 < a)
    {f : MvPolynomial (Fin 3) ℝ} (hf : f.totalDegree ≤ 2) (K' : MvPolynomial (Fin 3) ℝ)
    (β γ : ℝ)
    (hfin : {M | IsInvariantMeridian a (cubicTorusField a f K' β γ) M}.Finite)
    (hcard : {M | IsInvariantMeridian a (cubicTorusField a f K' β γ) M}.ncard = 4) :
    (∀ M, IsInvariantMeridian a (cubicTorusField a f K' β γ) M →
      Dynamics.IsLimitCycleIn (MvPolynomial.realPolyVecField (cubicTorusField a f K' β γ))
        (torusSet a) M) ↔
    (∀ M, IsInvariantMeridian a (cubicTorusField a f K' β γ) M →
      ∀ p ∈ M, MvPolynomial.evalEuclidean K' p ≠ 0) := by
  obtain ⟨u₁, v₁, u₂, v₂, c, h₁, h₂, _, hc, hf_eq, rfl, rfl, _⟩ :=
    extract_four_meridian_data ha hf hfin hcard
  set χ := cubicTorusField a f K' 0 0
  refine ⟨fun hlc M hM ↦ (isPeriodicOrbitIn_cubicTorusField_zero_zero_iff ha hM).mp
    (hlc M hM).isPeriodicOrbitIn, fun hK' M hM ↦ ?_⟩
  have hper_all : ∀ M', IsInvariantMeridian a χ M' →
      IsPeriodicOrbitIn (realPolyVecField χ) (torusSet a) M' :=
    fun M' hM' ↦ (isPeriodicOrbitIn_cubicTorusField_zero_zero_iff ha hM').mpr (hK' M' hM')
  obtain ⟨c₀, s₀, hcs, hM_ray⟩ := unit_of_isInvariantMeridian hM
  obtain ⟨hM_cl, hM_ne⟩ := hM_ray ▸ rayMeridian_closed_and_nonempty ha hcs
  classical
  obtain ⟨δ, hδ, hisol⟩ := exists_pos_infDist_finset hM_cl hM_ne (hfin.toFinset.erase M)
    fun M' hM' ↦ by
      have hne : M' ≠ M := (Finset.mem_erase.mp hM').1
      have hM'_inv : IsInvariantMeridian a χ M' := hfin.mem_toFinset.mp (Finset.mem_erase.mp hM').2
      obtain ⟨c', s', hcs', rfl⟩ := unit_of_isInvariantMeridian hM'_inv
      exact ⟨(rayMeridian_closed_and_nonempty ha hcs').2,
        hM_ray ▸ disjoint_rayMeridian_of_ne hcs' hcs (hM_ray ▸ hne)⟩
  refine isLimitCycleIn_iff.mpr ⟨hper_all M hM, δ, hδ, fun Γ' hΓ' hclose ↦ ?_⟩
  obtain ⟨Mstar, hMstar, hsub⟩ :=
    subset_invariantMeridian_of_isPeriodicOrbitIn ha h₁ h₂ hc hf_eq hΓ'
  have hΓ'_eq : Γ' = Mstar := eq_of_periodicOrbitIn_subset
    (contDiff_realPolyVecField χ) (contDiff_evalEuclidean (torusPoly a))
    (continuous_evalEuclidean (K' * X 2))
    (fderiv_torusPoly_realPolyVecField_of_hasCofactor (hasCofactor_cubicTorusField a f K' 0 0))
    (torusSet_def a ▸ isCompact_torusSet a) (torusSet_def a ▸ hΓ')
    (torusSet_def a ▸ hper_all Mstar hMstar) hsub
  by_contra hne
  obtain ⟨x, hx, hle⟩ :=
    hisol Γ' (Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr (hΓ'_eq ▸ hMstar)⟩)
  linarith [hclose x hx]

/-! ### 2. Polar-Sector Geometry, Trigonometric Bounds, and Angular-Deviation Flow -/

private lemma hasDerivAt_polarDeviation {a : ℝ} (ha : 1 < a) {f K' : Poly3} {c₀ s₀ : ℝ}
    (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) {γ : ℝ → ℝ³} (hγ_tor : ∀ t, γ t ∈ torusSet a)
    (hγ : ∀ t, HasDerivAt γ (realPolyVecField (cubicTorusField a f K' 0 0) (γ t)) t)
    {t : ℝ} (hpos : 0 < c₀ * (γ t) 0 + s₀ * (γ t) 1) :
    HasDerivAt
      (fun s ↦ Real.arctan ((-s₀ * (γ s) 0 + c₀ * (γ s) 1) / (c₀ * (γ s) 0 + s₀ * (γ s) 1)))
      (-evalEuclidean f (γ t)) t := by
  set χ := cubicTorusField a f K' 0 0
  have hx : HasDerivAt (fun s ↦ (γ s) 0) ((realPolyVecField χ (γ t)) 0) t :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hy : HasDerivAt (fun s ↦ (γ s) 1) ((realPolyVecField χ (γ t)) 1) t :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hnum := (hx.const_mul (-s₀)).fun_add (hy.const_mul c₀)
  have hden := (hx.const_mul c₀).fun_add (hy.const_mul s₀)
  have hquot := (hnum.fun_div hden hpos.ne').arctan
  refine hquot.congr_deriv ?_
  have hrot_sq : (-s₀ * (γ t) 0 + c₀ * (γ t) 1) ^ 2 + (c₀ * (γ t) 0 + s₀ * (γ t) 1) ^ 2 =
      (γ t) 0 ^ 2 + (γ t) 1 ^ 2 := by
    calc _ = (c₀ ^ 2 + s₀ ^ 2) * ((γ t) 0 ^ 2 + (γ t) 1 ^ 2) := by ring
      _ = (γ t) 0 ^ 2 + (γ t) 1 ^ 2 := by rw [hcs, one_mul]
  have hrad_pos : 0 < (γ t) 0 ^ 2 + (γ t) 1 ^ 2 := radSq_pos_of_mem_torusSet ha (hγ_tor t)
  simp only [realPolyVecField_ofLp_apply, χ, cubicTorusField_zero, cubicTorusField_one,
    evalEuclidean_add, evalEuclidean_sub, evalEuclidean_mul, evalEuclidean_C, evalEuclidean_X,
    zero_mul, add_zero]
  have hone : 1 + ((-s₀ * (γ t) 0 + c₀ * (γ t) 1) / (c₀ * (γ t) 0 + s₀ * (γ t) 1)) ^ 2 =
      ((γ t) 0 ^ 2 + (γ t) 1 ^ 2) / (c₀ * (γ t) 0 + s₀ * (γ t) 1) ^ 2 := by
    rw [div_pow, one_add_div (pow_ne_zero 2 hpos.ne'), add_comm, hrot_sq]
  have hnum_eq :
      (-s₀ * (1 / 4 * (evalEuclidean K' (γ t) * (γ t) 2) * (γ t) 0 +
          evalEuclidean f (γ t) * (γ t) 1) +
        c₀ * (1 / 4 * (evalEuclidean K' (γ t) * (γ t) 2) * (γ t) 1 -
          evalEuclidean f (γ t) * (γ t) 0)) * (c₀ * (γ t) 0 + s₀ * (γ t) 1) -
        (-s₀ * (γ t) 0 + c₀ * (γ t) 1) *
          (c₀ * (1 / 4 * (evalEuclidean K' (γ t) * (γ t) 2) * (γ t) 0 +
            evalEuclidean f (γ t) * (γ t) 1) +
          s₀ * (1 / 4 * (evalEuclidean K' (γ t) * (γ t) 2) * (γ t) 1 -
            evalEuclidean f (γ t) * (γ t) 0)) =
        -evalEuclidean f (γ t) * ((γ t) 0 ^ 2 + (γ t) 1 ^ 2) := by
    calc _ = -evalEuclidean f (γ t) * ((c₀ ^ 2 + s₀ ^ 2) * ((γ t) 0 ^ 2 + (γ t) 1 ^ 2)) := by ring
      _ = -evalEuclidean f (γ t) * ((γ t) 0 ^ 2 + (γ t) 1 ^ 2) := by rw [hcs, one_mul]
  rw [hone, one_div_div, hnum_eq]
  have hu2 : (c₀ * (γ t) 0 + s₀ * (γ t) 1) ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  calc (c₀ * (γ t) 0 + s₀ * (γ t) 1) ^ 2 / ((γ t) 0 ^ 2 + (γ t) 1 ^ 2) *
        ((-evalEuclidean f (γ t) * ((γ t) 0 ^ 2 + (γ t) 1 ^ 2)) /
          (c₀ * (γ t) 0 + s₀ * (γ t) 1) ^ 2)
      = -evalEuclidean f (γ t) *
          (((c₀ * (γ t) 0 + s₀ * (γ t) 1) ^ 2 / (c₀ * (γ t) 0 + s₀ * (γ t) 1) ^ 2) *
            (((γ t) 0 ^ 2 + (γ t) 1 ^ 2) / ((γ t) 0 ^ 2 + (γ t) 1 ^ 2))) := by ring
    _ = -evalEuclidean f (γ t) := by rw [div_self hu2, div_self hrad_pos.ne', mul_one, mul_one]

private lemma proj_mem_torusSet_of_mem_torusSet {a c₀ s₀ : ℝ} (ha : 1 < a)
    (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) {p : ℝ³} (hp : p ∈ torusSet a) :
    (!₂[Real.sqrt (p 0 ^ 2 + p 1 ^ 2) * c₀, Real.sqrt (p 0 ^ 2 + p 1 ^ 2) * s₀, p 2] : ℝ³) ∈
      rayMeridian a c₀ s₀ := by
  have hrad_pos := radSq_pos_of_mem_torusSet ha hp
  set r := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
  refine mem_rayMeridian_iff.mpr ⟨?_, r, Real.sqrt_pos.mpr hrad_pos, by simp, by simp⟩
  rw [mem_torusSet_iff]
  have hr2 : (r * c₀) ^ 2 + (r * s₀) ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    calc (r * c₀) ^ 2 + (r * s₀) ^ 2 = r ^ 2 * (c₀ ^ 2 + s₀ ^ 2) := by ring
      _ = p 0 ^ 2 + p 1 ^ 2 := by rw [Real.sq_sqrt hrad_pos.le, hcs, mul_one]
  change ((r * c₀) ^ 2 + (r * s₀) ^ 2 - a ^ 2) ^ 2 + p 2 ^ 2 - 1 = 0
  rw [hr2]; exact mem_torusSet_iff.mp hp

private lemma dist_to_rotProj_le {a c₀ s₀ : ℝ} (ha : 1 < a) (hcs : c₀ ^ 2 + s₀ ^ 2 = 1)
    {p : ℝ³} (hp : p ∈ torusSet a) (hu : 0 < c₀ * p 0 + s₀ * p 1) :
    Metric.infDist p (rayMeridian a c₀ s₀) ≤
      Real.sqrt (a ^ 2 + 1) *
        Real.sqrt (2 * (1 - Real.cos (Real.arctan ((-s₀ * p 0 + c₀ * p 1) /
          (c₀ * p 0 + s₀ * p 1))))) := by
  set u := c₀ * p 0 + s₀ * p 1; set w := -s₀ * p 0 + c₀ * p 1
  set r := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
  let q : ℝ³ := !₂[r * c₀, r * s₀, p 2]
  have hq : q ∈ rayMeridian a c₀ s₀ := proj_mem_torusSet_of_mem_torusSet ha hcs hp
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (radSq_pos_of_mem_torusSet ha hp)
  have hr_le : r ≤ Real.sqrt (a ^ 2 + 1) := Real.sqrt_le_sqrt (mem_torusSet_bounds hp).2.1
  have hr2 : r ^ 2 = u ^ 2 + w ^ 2 := by
    rw [Real.sq_sqrt (radSq_pos_of_mem_torusSet ha hp).le]
    dsimp [u, w]; linear_combination -((p 0 ^ 2 + p 1 ^ 2) * hcs)
  have hcos_at : Real.cos (Real.arctan (w / u)) = u / r := by
    rw [Real.cos_arctan, one_div]
    have hs : Real.sqrt (1 + (w / u) ^ 2) = r / u := by
      have h1 : 1 + (w / u) ^ 2 = (r / u) ^ 2 := by field_simp [hu.ne']; rw [hr2]
      rw [h1, Real.sqrt_sq (div_pos hr_pos hu).le]
    rw [hs, inv_div]
  have hnorm_sq : ‖p - q‖ ^ 2 = r ^ 2 * (2 * (1 - Real.cos (Real.arctan (w / u)))) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rw [hcos_at]
    have hp_sq : p 0 ^ 2 + p 1 ^ 2 = r ^ 2 :=
      (Real.sq_sqrt (radSq_pos_of_mem_torusSet ha hp).le).symm
    have hp_dot : p 0 * (r * c₀) + p 1 * (r * s₀) = r * u := by dsimp [u]; ring
    have hr_dot : (r * c₀) ^ 2 + (r * s₀) ^ 2 = r ^ 2 := by
      calc (r * c₀) ^ 2 + (r * s₀) ^ 2 = r ^ 2 * (c₀ ^ 2 + s₀ ^ 2) := by ring
        _ = r ^ 2 := by rw [hcs, mul_one]
    calc (p 0 - r * c₀) ^ 2 + (p 1 - r * s₀) ^ 2
        = (p 0 ^ 2 + p 1 ^ 2) - 2 * (p 0 * (r * c₀) + p 1 * (r * s₀)) +
          ((r * c₀) ^ 2 + (r * s₀) ^ 2) := by ring
      _ = r ^ 2 - 2 * (r * u) + r ^ 2 := by rw [hp_sq, hp_dot, hr_dot]
      _ = r ^ 2 * (2 * (1 - u / r)) := by field_simp [hr_pos.ne']; ring
  have h1c : 0 ≤ 2 * (1 - Real.cos (Real.arctan (w / u))) := by
    linarith [Real.cos_le_one (Real.arctan (w / u))]
  have hnorm : ‖p - q‖ = r * Real.sqrt (2 * (1 - Real.cos (Real.arctan (w / u)))) := by
    have hsq : ‖p - q‖ ^ 2 = (r * Real.sqrt (2 * (1 - Real.cos (Real.arctan (w / u))))) ^ 2 := by
      rw [hnorm_sq, mul_pow, Real.sq_sqrt h1c]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr_pos.le (Real.sqrt_nonneg _))).mp hsq
  calc Metric.infDist p (rayMeridian a c₀ s₀) ≤ dist p q := Metric.infDist_le_dist_of_mem hq
    _ = ‖p - q‖ := dist_eq_norm p q
    _ = r * Real.sqrt (2 * (1 - Real.cos (Real.arctan (w / u)))) := hnorm
    _ ≤ Real.sqrt (a ^ 2 + 1) * Real.sqrt (2 * (1 - Real.cos (Real.arctan (w / u)))) :=
      mul_le_mul_of_nonneg_right hr_le (Real.sqrt_nonneg _)

private lemma infDist_ge_abs_perp_of_rayMeridian {a c₀ s₀ : ℝ} (ha : 1 < a)
    (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) (p : ℝ³) :
    |-s₀ * p 0 + c₀ * p 1| ≤ Metric.infDist p (rayMeridian a c₀ s₀) := by
  have hne := (rayMeridian_closed_and_nonempty ha hcs).2
  refine (Metric.le_infDist hne).mpr fun q hq ↦ ?_
  obtain ⟨_, r, _, hq0, hq1⟩ := mem_rayMeridian_iff.mp hq
  have hlin : -s₀ * q 0 + c₀ * q 1 = 0 := by rw [hq0, hq1]; ring
  have hdiff : (-s₀ * p 0 + c₀ * p 1) ^ 2 = (-s₀ * (p 0 - q 0) + c₀ * (p 1 - q 1)) ^ 2 := by
    rw [show -s₀ * (p 0 - q 0) + c₀ * (p 1 - q 1) =
        -s₀ * p 0 + c₀ * p 1 - (-s₀ * q 0 + c₀ * q 1) by ring, hlin, sub_zero]
  have hcs_ineq : (-s₀ * (p 0 - q 0) + c₀ * (p 1 - q 1)) ^ 2 ≤
      (c₀ ^ 2 + s₀ ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
    nlinarith [sq_nonneg (c₀ * (p 0 - q 0) + s₀ * (p 1 - q 1))]
  have hnorm : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply]; linarith [sq_nonneg (p 2 - q 2)]
  have hsq : |-s₀ * p 0 + c₀ * p 1| ^ 2 ≤ dist p q ^ 2 := by
    rw [sq_abs, dist_eq_norm, hdiff]; calc
      (-s₀ * (p 0 - q 0) + c₀ * (p 1 - q 1)) ^ 2 ≤
          (c₀ ^ 2 + s₀ ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := hcs_ineq
      _ = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by rw [hcs, one_mul]
      _ ≤ ‖p - q‖ ^ 2 := hnorm
  exact (abs_le_of_sq_le_sq' hsq dist_nonneg).2

private lemma polar_halfplane_of_infDist_lt {a c₀ s₀ : ℝ} (ha : 1 < a)
    (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) {p : ℝ³} (hp : p ∈ torusSet a)
    (hdist : Metric.infDist p (rayMeridian a c₀ s₀) < Real.sqrt (a ^ 2 - 1)) :
    0 < c₀ * p 0 + s₀ * p 1 := by
  have ha1 : a ^ 2 - 1 ≤ p 0 ^ 2 + p 1 ^ 2 := (mem_torusSet_bounds hp).1
  by_contra! hle
  have hle_dist : Real.sqrt (a ^ 2 - 1) ≤ Metric.infDist p (rayMeridian a c₀ s₀) := by
    refine (Metric.le_infDist (rayMeridian_closed_and_nonempty ha hcs).2).mpr fun q hq ↦ ?_
    obtain ⟨_, rq, hrq, hq0', hq1'⟩ := mem_rayMeridian_iff.mp hq
    set u := c₀ * p 0 + s₀ * p 1; set w := -s₀ * p 0 + c₀ * p 1
    have hnorm2 : u ^ 2 + w ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      dsimp [u, w]; linear_combination (p 0 ^ 2 + p 1 ^ 2) * hcs
    have hdist2 : a ^ 2 - 1 ≤ dist p q ^ 2 := by
      calc a ^ 2 - 1 ≤ u ^ 2 + w ^ 2 := hnorm2 ▸ ha1
        _ ≤ (u - rq) ^ 2 + w ^ 2 := by
            nlinarith [mul_nonneg (neg_nonneg.mpr hle) hrq.le, sq_nonneg rq]
        _ = (c₀ * (p 0 - q 0) + s₀ * (p 1 - q 1)) ^ 2 +
            (-s₀ * (p 0 - q 0) + c₀ * (p 1 - q 1)) ^ 2 := by
          rw [hq0', hq1']
          have h1 : c₀ * (p 0 - rq * c₀) + s₀ * (p 1 - rq * s₀) = u - rq := by
            dsimp [u]; linear_combination -rq * hcs
          have h2 : -s₀ * (p 0 - rq * c₀) + c₀ * (p 1 - rq * s₀) = w := by dsimp [w]; ring
          rw [h1, h2]
        _ = (c₀ ^ 2 + s₀ ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by ring
        _ = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by rw [hcs, one_mul]
        _ ≤ ‖p - q‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          simp only [PiLp.sub_apply]; linarith [sq_nonneg (p 2 - q 2)]
        _ = dist p q ^ 2 := by rw [dist_eq_norm]
    exact Real.sqrt_le_iff.mpr ⟨dist_nonneg, hdist2⟩
  linarith

private lemma eval_meridianPlanePoly_rot {c₀ s₀ u v : ℝ} (p : ℝ³) (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) :
    evalEuclidean (meridianPlanePoly u v) p =
      (u * c₀ + v * s₀) * (c₀ * p 0 + s₀ * p 1) +
        (v * c₀ - u * s₀) * (-s₀ * p 0 + c₀ * p 1) := by
  rw [evalEuclidean_meridianPlanePoly]
  linear_combination -(u * p 0 + v * p 1) * hcs

private lemma abs_sin_ge_half_abs {x : ℝ} (hx : |x| ≤ 1) : |x| / 2 ≤ |Real.sin x| := by
  have hx_nonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t / 2 ≤ Real.sin t := fun t ht0 ht1 ↦ by
    let φ : ℝ → ℝ := fun s ↦ Real.sin s - s / 2
    have hφ : ∀ s, HasDerivAt φ (Real.cos s - 1 / 2) s := fun s ↦ by
      simpa [φ] using (Real.hasDerivAt_sin s).fun_sub ((hasDerivAt_id s).div_const 2)
    have hf : MonotoneOn φ (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (Real.continuous_sin.sub (continuous_id.div_const 2)).continuousOn
        (fun s _ ↦ (hφ s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      have hsIcc := interior_subset hs
      rw [(hφ s).deriv]
      have hcos := Real.one_sub_sq_div_two_le_cos (x := s)
      have hs2 : s ^ 2 ≤ 1 := by nlinarith [hsIcc.1, hsIcc.2]
      linarith
    have h0 := hf (Set.left_mem_Icc.mpr zero_le_one) ⟨ht0, ht1⟩ ht0
    dsimp [φ] at h0; simp only [Real.sin_zero, zero_div, sub_zero] at h0; linarith
  rcases le_total 0 x with hx0 | hx0
  · have hpos := hx_nonneg x hx0 (le_trans (le_abs_self x) hx)
    have hsin0 : 0 ≤ Real.sin x := by linarith
    rw [abs_of_nonneg hx0, abs_of_nonneg hsin0]; exact hpos
  · have hneg := hx_nonneg (-x) (neg_nonneg.mpr hx0) (le_trans (neg_le_abs x) hx)
    rw [Real.sin_neg] at hneg
    have hsin0 : Real.sin x ≤ 0 := by linarith [neg_nonneg.mpr hx0]
    rw [abs_of_nonpos hx0, abs_of_nonpos hsin0]; linarith

private lemma one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

private lemma cos_ge_half_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : (1 / 2 : ℝ) ≤ Real.cos x := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

private lemma polar_eval_meridian_factor {c₀ s₀ u₁ v₁ u₂ v₂ c : ℝ}
    (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) (hzero : u₁ * c₀ + v₁ * s₀ = 0) (p : ℝ³)
    (hpos : 0 < c₀ * p 0 + s₀ * p 1) :
    let u := c₀ * p 0 + s₀ * p 1
    let w := -s₀ * p 0 + c₀ * p 1
    let r := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
    let α := Real.arctan (w / u)
    let κ := c * (v₁ * c₀ - u₁ * s₀) * (u₂ * c₀ + v₂ * s₀)
    let μ := c * (v₁ * c₀ - u₁ * s₀) * (v₂ * c₀ - u₂ * s₀)
    evalEuclidean (C c * meridianPlanePoly u₁ v₁ * meridianPlanePoly u₂ v₂) p =
      r ^ 2 * Real.sin α * (κ * Real.cos α + μ * Real.sin α) := by
  intro u w r α κ μ
  have hsq : u ^ 2 + w ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    dsimp [u, w]; linear_combination (p 0 ^ 2 + p 1 ^ 2) * hcs
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by rw [← hsq]; positivity)
  have hden : Real.sqrt (1 + (w / u) ^ 2) = r / u := by
    have hr_sq : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hsq_eq : 1 + (w / u) ^ 2 = (r / u) ^ 2 := by
      rw [div_pow, one_add_div (pow_ne_zero 2 hpos.ne'), hsq, ← hr_sq, div_pow]
    rw [hsq_eq, Real.sqrt_sq (div_pos hr_pos hpos).le]
  have hcos : r * Real.cos α = u := by
    rw [Real.cos_arctan, hden, one_div_div, mul_div_cancel₀ _ hr_pos.ne']
  have hsin : r * Real.sin α = w := by
    rw [Real.sin_arctan, hden, div_div_div_cancel_right₀ hpos.ne', mul_div_cancel₀ _ hr_pos.ne']
  rw [evalEuclidean_mul, evalEuclidean_mul, evalEuclidean_C,
    eval_meridianPlanePoly_rot p hcs, eval_meridianPlanePoly_rot p hcs, hzero, zero_mul, zero_add]
  change c * ((v₁ * c₀ - u₁ * s₀) * w) * ((u₂ * c₀ + v₂ * s₀) * u + (v₂ * c₀ - u₂ * s₀) * w) = _
  rw [← hcos, ← hsin]; dsimp [κ, μ]; ring

/-- Given two distinct meridian planes `meridianPlaneSet u₁ v₁ ≠ meridianPlaneSet u₂ v₂`, a unit
vector `(c₀, s₀)` on the first plane (`u₁ c₀ + v₁ s₀ = 0`), and `c ≠ 0`, the transverse polar
coefficient `c * (v₁ c₀ - u₁ s₀) * (u₂ c₀ + v₂ s₀)` is nonzero. -/
lemma plane_kappa_ne_zero {u₁ v₁ u₂ v₂ c c₀ s₀ : ℝ}
    (h₁ : u₁ ≠ 0 ∨ v₁ ≠ 0) (h₂ : u₂ ≠ 0 ∨ v₂ ≠ 0)
    (hne : meridianPlaneSet u₁ v₁ ≠ meridianPlaneSet u₂ v₂) (hc : c ≠ 0)
    (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) (hzero : u₁ * c₀ + v₁ * s₀ = 0) :
    c * (v₁ * c₀ - u₁ * s₀) * (u₂ * c₀ + v₂ * s₀) ≠ 0 := by
  have hsq1 : (u₁ * c₀ + v₁ * s₀) ^ 2 + (v₁ * c₀ - u₁ * s₀) ^ 2 = u₁ ^ 2 + v₁ ^ 2 := by
    linear_combination (u₁ ^ 2 + v₁ ^ 2) * hcs
  have hrot1 : v₁ * c₀ - u₁ * s₀ ≠ 0 := fun h0 ↦ by
    rw [hzero, h0] at hsq1; linarith [sq_add_sq_pos h₁]
  have hdot2 : u₂ * c₀ + v₂ * s₀ ≠ 0 := fun h20 ↦ hne ((meridianPlaneSet_eq_iff h₁ h₂).mpr (by
    have hlam1 : u₁ * c₀ + v₁ * s₀ = 0 := hzero
    set det1 : ℝ := v₁ * c₀ - u₁ * s₀
    have hu₁ : u₁ = det1 * (-s₀) := by
      dsimp [det1]
      calc u₁ = u₁ * (c₀ ^ 2 + s₀ ^ 2) - c₀ * (u₁ * c₀ + v₁ * s₀) := by
            rw [hcs, hlam1]; ring
        _ = (v₁ * c₀ - u₁ * s₀) * (-s₀) := by ring
    have hv₁ : v₁ = det1 * c₀ := by
      dsimp [det1]
      calc v₁ = v₁ * (c₀ ^ 2 + s₀ ^ 2) - s₀ * (u₁ * c₀ + v₁ * s₀) := by
            rw [hcs, hlam1]; ring
        _ = (v₁ * c₀ - u₁ * s₀) * c₀ := by ring
    set det2 : ℝ := v₂ * c₀ - u₂ * s₀
    have hu₂ : u₂ = det2 * (-s₀) := by
      dsimp [det2]
      calc u₂ = u₂ * (c₀ ^ 2 + s₀ ^ 2) - c₀ * (u₂ * c₀ + v₂ * s₀) := by
            rw [hcs, h20]; ring
        _ = (v₂ * c₀ - u₂ * s₀) * (-s₀) := by ring
    have hv₂ : v₂ = det2 * c₀ := by
      dsimp [det2]
      calc v₂ = v₂ * (c₀ ^ 2 + s₀ ^ 2) - s₀ * (u₂ * c₀ + v₂ * s₀) := by
            rw [hcs, h20]; ring
        _ = (v₂ * c₀ - u₂ * s₀) * c₀ := by ring
    have hdet2 : det2 ≠ 0 := fun h0 ↦ by
      have hsq2 : (u₂ * c₀ + v₂ * s₀) ^ 2 + det2 ^ 2 = u₂ ^ 2 + v₂ ^ 2 := by
        dsimp [det2]; linear_combination (u₂ ^ 2 + v₂ ^ 2) * hcs
      rw [h20, h0] at hsq2; linarith [sq_add_sq_pos h₂]
    refine ⟨det2 / det1, div_ne_zero hdet2 hrot1, ?_, ?_⟩
    · rw [hu₁, hu₂]; field_simp [hrot1]
    · rw [hv₁, hv₂]; field_simp [hrot1]))
  exact mul_ne_zero (mul_ne_zero hc hrot1) hdot2

private lemma polar_angle_bound_of_infDist_lt {a c₀ s₀ α₀ : ℝ} (ha : 1 < a)
    (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) {p : ℝ³} (hp : p ∈ torusSet a)
    (hdist : Metric.infDist p (rayMeridian a c₀ s₀) <
      min (Real.sqrt (a ^ 2 - 1) / 2) (α₀ / (2 / Real.sqrt (a ^ 2 - 1)))) :
    0 < c₀ * p 0 + s₀ * p 1 ∧
      |Real.arctan ((-s₀ * p 0 + c₀ * p 1) / (c₀ * p 0 + s₀ * p 1))| ≤
        (2 / Real.sqrt (a ^ 2 - 1)) * Metric.infDist p (rayMeridian a c₀ s₀) ∧
      |Real.arctan ((-s₀ * p 0 + c₀ * p 1) / (c₀ * p 0 + s₀ * p 1))| < α₀ := by
  have ha1_pos : 0 < Real.sqrt (a ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  set C_ang : ℝ := 2 / Real.sqrt (a ^ 2 - 1)
  have hC_ang_pos : 0 < C_ang := div_pos two_pos ha1_pos
  have hd1 : Metric.infDist p (rayMeridian a c₀ s₀) < Real.sqrt (a ^ 2 - 1) / 2 :=
    lt_of_lt_of_le hdist (min_le_left _ _)
  have hd2 : Metric.infDist p (rayMeridian a c₀ s₀) < α₀ / C_ang :=
    lt_of_lt_of_le hdist (min_le_right _ _)
  have hlt_sq : Metric.infDist p (rayMeridian a c₀ s₀) < Real.sqrt (a ^ 2 - 1) := by linarith
  have hD_pos : 0 < c₀ * p 0 + s₀ * p 1 := polar_halfplane_of_infDist_lt ha hcs hp hlt_sq
  set D := c₀ * p 0 + s₀ * p 1
  set W := -s₀ * p 0 + c₀ * p 1
  have hW_le : |W| ≤ Metric.infDist p (rayMeridian a c₀ s₀) :=
    infDist_ge_abs_perp_of_rayMeridian ha hcs p
  have hW_sq : W ^ 2 ≤ (a ^ 2 - 1) / 4 := by
    have hlt_half : |W| < Real.sqrt (a ^ 2 - 1) / 2 := lt_of_le_of_lt hW_le hd1
    calc W ^ 2 = |W| ^ 2 := (sq_abs W).symm
      _ ≤ (Real.sqrt (a ^ 2 - 1) / 2) ^ 2 := sq_le_sq' (by linarith [abs_nonneg W]) hlt_half.le
      _ = (a ^ 2 - 1) / 4 := by rw [div_pow, Real.sq_sqrt (by nlinarith)]; norm_num
  have hDW : D ^ 2 + W ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    dsimp [D, W]; linear_combination (p 0 ^ 2 + p 1 ^ 2) * hcs
  have hD_sq : (Real.sqrt (a ^ 2 - 1) / 2) ^ 2 ≤ D ^ 2 := by
    have hr1 : a ^ 2 - 1 ≤ p 0 ^ 2 + p 1 ^ 2 := (mem_torusSet_bounds hp).1
    rw [div_pow, Real.sq_sqrt (by nlinarith)]
    have h34 : (a ^ 2 - 1) / 4 ≤ (a ^ 2 - 1) - (a ^ 2 - 1) / 4 := by nlinarith
    have hsum : (a ^ 2 - 1) - W ^ 2 ≤ D ^ 2 := by linarith
    calc (a ^ 2 - 1) / 2 ^ 2 = (a ^ 2 - 1) / 4 := by norm_num
      _ ≤ (a ^ 2 - 1) - (a ^ 2 - 1) / 4 := h34
      _ ≤ (a ^ 2 - 1) - W ^ 2 := by linarith
      _ ≤ D ^ 2 := hsum
  have hD_ge : Real.sqrt (a ^ 2 - 1) / 2 ≤ D :=
    (sq_le_sq₀ (by positivity) hD_pos.le).mp hD_sq
  have hat_le : |Real.arctan (W / D)| ≤ C_ang * Metric.infDist p (rayMeridian a c₀ s₀) := by
    calc |Real.arctan (W / D)| ≤ |W / D| := Real.abs_arctan_le_abs
      _ = |W| / D := by rw [abs_div, abs_of_pos hD_pos]
      _ ≤ Metric.infDist p (rayMeridian a c₀ s₀) / (Real.sqrt (a ^ 2 - 1) / 2) :=
          div_le_div₀ (Metric.infDist_nonneg) hW_le (half_pos ha1_pos) hD_ge
      _ = C_ang * Metric.infDist p (rayMeridian a c₀ s₀) := by dsimp [C_ang]; ring
  have hlt_α : |Real.arctan (W / D)| < α₀ :=
    lt_of_le_of_lt hat_le ((lt_div_iff₀' hC_ang_pos).mp hd2)
  exact ⟨hD_pos, hat_le, hlt_α⟩

private lemma infDist_le_dist_angle {a c₀ s₀ : ℝ} (ha : 1 < a) (hcs : c₀ ^ 2 + s₀ ^ 2 = 1)
    {p : ℝ³} (hp : p ∈ torusSet a) (hpos : 0 < c₀ * p 0 + s₀ * p 1) :
    Metric.infDist p (rayMeridian a c₀ s₀) ≤
      Real.sqrt (a ^ 2 + 1) * |Real.arctan ((-s₀ * p 0 + c₀ * p 1) / (c₀ * p 0 + s₀ * p 1))| := by
  set α := Real.arctan ((-s₀ * p 0 + c₀ * p 1) / (c₀ * p 0 + s₀ * p 1))
  have hsq : 2 * (1 - Real.cos α) ≤ |α| ^ 2 := by
    rw [sq_abs]; linarith [one_sub_cos_le_sq_div_two α]
  have hrt : Real.sqrt (2 * (1 - Real.cos α)) ≤ |α| :=
    Real.sqrt_le_iff.mpr ⟨abs_nonneg α, hsq⟩
  exact (dist_to_rotProj_le ha hcs hp hpos).trans
    (mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _))

private lemma abs_tan_lt_of_abs_arctan_lt {w u α₀ : ℝ} (hu : 0 < u) (hα₀ : α₀ < Real.pi / 2)
    (hlt : |Real.arctan (w / u)| < α₀) : |w| < Real.tan α₀ * u := by
  have h1 : -(Real.pi / 2) < Real.arctan (w / u) := Real.neg_pi_div_two_lt_arctan _
  have h2 : Real.arctan (w / u) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hbd := abs_lt.mp hlt
  have hneg_lt : -(Real.pi / 2) < -α₀ := by linarith
  have htan_hi : w / u < Real.tan α₀ := by
    rw [← Real.tan_arctan (w / u)]
    exact Real.strictMonoOn_tan ⟨h1, h2⟩
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan (w / u), hbd.1], hα₀⟩ hbd.2
  have htan_lo : -Real.tan α₀ < w / u := by
    rw [← Real.tan_neg α₀, ← Real.tan_arctan (w / u)]
    exact Real.strictMonoOn_tan ⟨hneg_lt, by linarith [Real.arctan_lt_pi_div_two (w / u), hbd.2]⟩
      ⟨h1, h2⟩ hbd.1
  exact abs_lt.mpr ⟨by linarith [(lt_div_iff₀ hu).mp htan_lo], (div_lt_iff₀ hu).mp htan_hi⟩

private lemma abs_arctan_le_of_abs_le_tan {w u α₀ : ℝ} (hu : 0 < u) (hα₀ : 0 ≤ α₀)
    (hα₀_pi : α₀ < Real.pi / 2) (hle : |w| ≤ Real.tan α₀ * u) :
    |Real.arctan (w / u)| ≤ α₀ := by
  have hbd := abs_le.mp hle
  have hdiv : -Real.tan α₀ ≤ w / u ∧ w / u ≤ Real.tan α₀ :=
    ⟨by rw [le_div_iff₀ hu]; linarith, (div_le_iff₀ hu).mpr hbd.2⟩
  rw [← Real.tan_neg α₀] at hdiv
  have hmono : ∀ x y : ℝ, x ≤ y → Real.arctan x ≤ Real.arctan y := fun _ _ h ↦ Real.arctan_mono h
  have hhi : Real.arctan (w / u) ≤ α₀ := by
    calc Real.arctan (w / u) ≤ Real.arctan (Real.tan α₀) := hmono _ _ hdiv.2
      _ = α₀ := Real.arctan_tan (by linarith) hα₀_pi
  have hlo : -α₀ ≤ Real.arctan (w / u) := by
    calc -α₀ = Real.arctan (Real.tan (-α₀)) := (Real.arctan_tan (by linarith) (by linarith)).symm
      _ ≤ Real.arctan (w / u) := hmono _ _ hdiv.1
  exact abs_le.mpr ⟨hlo, hhi⟩

/-! ### 3. Orbital Asymptotic Stability and Instability from Signed Polar Drift -/

/-- When the transverse polar coefficient `κ = c (v₁ c₀ - u₁ s₀) (u₂ c₀ + v₂ s₀)` is positive,
the invariant meridian `rayMeridian a c₀ s₀` is orbitally asymptotically stable on `torusSet a`.
-/
lemma isOrbitallyAsymptoticallyStableIn_of_pos_kappa {a : ℝ} (ha : 1 < a)
    {f K' : Poly3} {c₀ s₀ u₁ v₁ u₂ v₂ c : ℝ}
    (hcs : c₀ ^ 2 + s₀ ^ 2 = 1)
    (hper : IsPeriodicOrbitIn (realPolyVecField (cubicTorusField a f K' 0 0)) (torusSet a)
      (rayMeridian a c₀ s₀))
    (hf_eq : f = C c * meridianPlanePoly u₁ v₁ * meridianPlanePoly u₂ v₂)
    (hzero : u₁ * c₀ + v₁ * s₀ = 0)
    (hκ_pos : 0 < c * (v₁ * c₀ - u₁ * s₀) * (u₂ * c₀ + v₂ * s₀)) :
    IsOrbitallyAsymptoticallyStableIn (realPolyVecField (cubicTorusField a f K' 0 0))
      (torusSet a) (rayMeridian a c₀ s₀) := by
  set χ := cubicTorusField a f K' 0 0
  set M := rayMeridian a c₀ s₀
  set κ := c * (v₁ * c₀ - u₁ * s₀) * (u₂ * c₀ + v₂ * s₀)
  set μ := c * (v₁ * c₀ - u₁ * s₀) * (v₂ * c₀ - u₂ * s₀)
  set α₀ : ℝ := min 1 (κ / (4 * (|μ| + 1)))
  have hα₀_pos : 0 < α₀ := lt_min zero_lt_one (div_pos hκ_pos (by positivity))
  have hα₀_le1 : α₀ ≤ 1 := min_le_left _ _
  have hpi2 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hα₀_lt_pi2 : α₀ < Real.pi / 2 := hα₀_le1.trans_lt hpi2
  have hμ_bd : ∀ α : ℝ, |α| ≤ α₀ → κ / 4 ≤ κ * Real.cos α + μ * Real.sin α := fun α hα ↦ by
    have hcos := cos_ge_half_of_abs_le_one (hα.trans hα₀_le1)
    have hsin : |Real.sin α| ≤ κ / (4 * (|μ| + 1)) :=
      Real.abs_sin_le_abs.trans (hα.trans (min_le_right _ _))
    have hμsin : |μ * Real.sin α| ≤ κ / 4 := by
      rw [abs_mul]
      calc |μ| * |Real.sin α| ≤ |μ| * (κ / (4 * (|μ| + 1))) :=
            mul_le_mul_of_nonneg_left hsin (abs_nonneg μ)
        _ = (κ / 4) * (|μ| / (|μ| + 1)) := by field_simp
        _ ≤ (κ / 4) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
        _ = κ / 4 := mul_one _
    linarith [neg_abs_le (μ * Real.sin α), mul_le_mul_of_nonneg_left hcos hκ_pos.le]
  set lam : ℝ := (a ^ 2 - 1) * κ / 8
  have hlam_pos : 0 < lam := div_pos (mul_pos (by nlinarith) hκ_pos) (by norm_num)
  have ha1_pos : 0 < Real.sqrt (a ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  set C_ang : ℝ := 2 / Real.sqrt (a ^ 2 - 1)
  set C_dist : ℝ := Real.sqrt (a ^ 2 + 1)
  have hC_ang_pos : 0 < C_ang := div_pos two_pos ha1_pos
  have hC_dist_pos : 0 < C_dist := Real.sqrt_pos.mpr (by positivity)
  set δ₀ : ℝ := min (Real.sqrt (a ^ 2 - 1) / 2) (α₀ / C_ang)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos ha1_pos) (div_pos hα₀_pos hC_ang_pos)
  have hpolar_ev : ∀ p : ℝ³, 0 < c₀ * p 0 + s₀ * p 1 →
      let u := c₀ * p 0 + s₀ * p 1
      let w := -s₀ * p 0 + c₀ * p 1
      let α := Real.arctan (w / u)
      evalEuclidean f p = (p 0 ^ 2 + p 1 ^ 2) * Real.sin α *
        (κ * Real.cos α + μ * Real.sin α) := fun p hp ↦ by
    have hev := polar_eval_meridian_factor (u₂ := u₂) (v₂ := v₂) (c := c) hcs hzero p hp
    dsimp only at hev ⊢
    rw [hf_eq, hev, Real.sq_sqrt (by positivity)]
  have htrap : ∀ (γ : ℝ → ℝ³), (∀ t, γ t ∈ torusSet a) →
      (∀ t, HasDerivAt γ (realPolyVecField χ (γ t)) t) →
      0 < c₀ * (γ 0) 0 + s₀ * (γ 0) 1 →
      |Real.arctan ((-s₀ * (γ 0) 0 + c₀ * (γ 0) 1) / (c₀ * (γ 0) 0 + s₀ * (γ 0) 1))| < α₀ →
      ∀ t ≥ 0, 0 < c₀ * (γ t) 0 + s₀ * (γ t) 1 ∧
        |Real.arctan ((-s₀ * (γ t) 0 + c₀ * (γ t) 1) / (c₀ * (γ t) 0 + s₀ * (γ t) 1))| ≤
          Real.exp (-lam * t) *
            |Real.arctan ((-s₀ * (γ 0) 0 + c₀ * (γ 0) 1) / (c₀ * (γ 0) 0 + s₀ * (γ 0) 1))| := by
    intro γ hγ_tor hγ hD0 hα_init
    let D : ℝ → ℝ := fun s ↦ c₀ * (γ s) 0 + s₀ * (γ s) 1
    let W : ℝ → ℝ := fun s ↦ -s₀ * (γ s) 0 + c₀ * (γ s) 1
    let α : ℝ → ℝ := fun s ↦ Real.arctan (W s / D s)
    let g : ℝ → ℝ := fun s ↦ Real.exp (2 * lam * s) * α s ^ 2
    have hγ_cont : Continuous γ := Differentiable.continuous fun s ↦ (hγ s).differentiableAt
    have hD_cont : Continuous D :=
      (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp hγ_cont)).add
      (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp hγ_cont))
    have hW_cont : Continuous W :=
      (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp hγ_cont)).add
      (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp hγ_cont))
    have hg_deriv : ∀ s, 0 < D s → |α s| ≤ α₀ →
        HasDerivAt g (Real.exp (2 * lam * s) *
          (2 * lam * α s ^ 2 - 2 * α s * evalEuclidean f (γ s))) s ∧
        deriv g s ≤ 0 := fun s hsD hsα ↦ by
      have hα_d : HasDerivAt α (-evalEuclidean f (γ s)) s :=
        hasDerivAt_polarDeviation ha hcs hγ_tor hγ hsD
      have hα2_d : HasDerivAt (fun t ↦ α t ^ 2) (2 * α s * (-evalEuclidean f (γ s))) s :=
        (hα_d.pow 2).congr_deriv (by ring)
      have hexp_d : HasDerivAt (fun t ↦ Real.exp (2 * lam * t))
          (Real.exp (2 * lam * s) * (2 * lam)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (2 * lam)).exp
      have hg_d : HasDerivAt g (Real.exp (2 * lam * s) *
          (2 * lam * α s ^ 2 - 2 * α s * evalEuclidean f (γ s))) s := by
        refine (hexp_d.fun_mul hα2_d).congr_deriv ?_; ring
      refine ⟨hg_d, ?_⟩
      rw [hg_d.deriv]
      have hf_s := hpolar_ev (γ s) hsD
      dsimp only at hf_s
      have hfac_sin : (α s) ^ 2 / 2 ≤ α s * Real.sin (α s) := by
        have h1 : |α s| ≤ 1 := hsα.trans hα₀_le1
        have hsin := abs_sin_ge_half_abs h1
        have hsgn : 0 ≤ α s * Real.sin (α s) := by
          rcases le_total 0 (α s) with ha0 | ha0
          · have htan : 0 ≤ W s / D s := Real.arctan_nonneg.mp ha0
            have hsin0 : 0 ≤ Real.sin (α s) := Real.sin_arctan_nonneg.mpr htan
            exact mul_nonneg ha0 hsin0
          · have htan : W s / D s ≤ 0 := Real.arctan_le_zero.mp ha0
            have hsin0 : Real.sin (α s) ≤ 0 := Real.sin_arctan_le_zero.mpr htan
            exact mul_nonneg_of_nonpos_of_nonpos ha0 hsin0
        calc (α s) ^ 2 / 2 = |α s| * (|α s| / 2) := by rw [← sq_abs (α s)]; ring
          _ ≤ |α s| * |Real.sin (α s)| := mul_le_mul_of_nonneg_left hsin (abs_nonneg _)
          _ = |α s * Real.sin (α s)| := (abs_mul _ _).symm
          _ = α s * Real.sin (α s) := abs_of_nonneg hsgn
      have hrad : a ^ 2 - 1 ≤ (γ s) 0 ^ 2 + (γ s) 1 ^ 2 := (mem_torusSet_bounds (hγ_tor s)).1
      have hκμ : κ / 4 ≤ κ * Real.cos (α s) + μ * Real.sin (α s) := hμ_bd (α s) hsα
      have hprod : 2 * lam * α s ^ 2 ≤ 2 * α s * evalEuclidean f (γ s) := by
        rw [hf_s]
        have hpos_r2 : 0 ≤ (γ s) 0 ^ 2 + (γ s) 1 ^ 2 := by positivity
        have hpos_κμ : 0 ≤ κ * Real.cos (α s) + μ * Real.sin (α s) := by linarith
        calc 2 * lam * α s ^ 2
            = 2 * ((a ^ 2 - 1) * (κ / 4)) * (α s ^ 2 / 2) := by dsimp [lam]; ring
          _ ≤ 2 * (((γ s) 0 ^ 2 + (γ s) 1 ^ 2) * (κ * Real.cos (α s) + μ * Real.sin (α s))) *
              (α s * Real.sin (α s)) := by
            refine mul_le_mul ?_ hfac_sin (by positivity) (by positivity)
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul hrad hκμ (by positivity) hpos_r2) (by norm_num)
          _ = 2 * α s * (((γ s) 0 ^ 2 + (γ s) 1 ^ 2) * Real.sin (α s) *
              (κ * Real.cos (α s) + μ * Real.sin (α s))) := by ring
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    let S_bad : Set ℝ := {s : ℝ | 0 ≤ s ∧ (D s ≤ 0 ∨ Real.tan α₀ * D s ≤ |W s|)}
    have hS_closed : IsClosed S_bad :=
      isClosed_Ici.inter ((isClosed_le hD_cont continuous_const).union
        (isClosed_le (continuous_const.mul hD_cont) hW_cont.abs))
    have hS_empty : S_bad = ∅ := by
      by_contra hne_S
      have hS_bdd : BddBelow S_bad := ⟨0, fun s hs ↦ (hs : 0 ≤ s ∧ _).1⟩
      set T := sInf S_bad
      have hT_mem : T ∈ S_bad :=
        hS_closed.csInf_mem (Set.nonempty_iff_ne_empty.mpr hne_S) hS_bdd
      have hT_pos : 0 < T := by
        refine lt_of_le_of_ne hT_mem.1 fun hT0 ↦ ?_
        rw [← hT0] at hT_mem
        rcases hT_mem.2 with hD_le | hW_ge
        · exact hD0.not_ge hD_le
        · exact (abs_tan_lt_of_abs_arctan_lt hD0 hα₀_lt_pi2 hα_init).not_ge hW_ge
      have h_good_lt : ∀ t ∈ Set.Ico 0 T, 0 < D t ∧ |W t| < Real.tan α₀ * D t := fun t ht ↦ by
        have hnot : t ∉ S_bad := fun hm ↦ (csInf_le hS_bdd hm).not_gt ht.2
        have h0t : 0 ≤ t := ht.1
        simp only [S_bad, Set.mem_ofPred_eq, h0t, true_and, not_or, not_le] at hnot
        exact hnot
      have hseq_lim : Filter.Tendsto (fun n : ℕ ↦ T - T / (n + 2 : ℝ)) Filter.atTop (𝓝 T) := by
        have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right Filter.atTop 2
            tendsto_natCast_atTop_atTop)
        have hsub : Filter.Tendsto (fun n : ℕ ↦ T - T * ((n : ℝ) + 2)⁻¹) Filter.atTop
            (𝓝 (T - T * 0)) := tendsto_const_nhds.sub (hinv.const_mul T)
        simpa [div_eq_mul_inv, mul_zero, sub_zero] using hsub
      have hseq_mem : ∀ n : ℕ, T - T / (n + 2 : ℝ) ∈ Set.Ico 0 T := fun n ↦ by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hpos_div : 0 < T / ((n : ℝ) + 2) := div_pos hT_pos (by linarith)
        have hle_div : T / ((n : ℝ) + 2) ≤ T / 2 :=
          div_le_div_of_nonneg_left hT_pos.le zero_lt_two hn2
        exact ⟨by linarith, by linarith⟩
      have hD_nonneg_T : 0 ≤ D T := ge_of_tendsto (hD_cont.continuousAt.tendsto.comp hseq_lim)
        (Filter.Eventually.of_forall fun n ↦ (h_good_lt _ (hseq_mem n)).1.le)
      have hW_le_T : |W T| ≤ Real.tan α₀ * D T := by
        have h0le : 0 ≤ Real.tan α₀ * D T - |W T| :=
          ge_of_tendsto (((continuous_const.mul hD_cont).sub hW_cont.abs).continuousAt.tendsto.comp
            hseq_lim) (Filter.Eventually.of_forall fun n ↦ by
              dsimp; linarith [(h_good_lt _ (hseq_mem n)).2])
        linarith
      have hDT_pos : 0 < D T := by
        refine lt_of_le_of_ne hD_nonneg_T fun hD0_T ↦ ?_
        rw [← hD0_T, mul_zero] at hW_le_T
        have hW0_T : W T = 0 := abs_nonpos_iff.mp hW_le_T
        have hsq : D T ^ 2 + W T ^ 2 = (γ T) 0 ^ 2 + (γ T) 1 ^ 2 := by
          dsimp [D, W]; linear_combination ((γ T) 0 ^ 2 + (γ T) 1 ^ 2) * hcs
        have hrad := radSq_pos_of_mem_torusSet ha (hγ_tor T)
        rw [← hD0_T, hW0_T] at hsq; norm_num at hsq; linarith
      have hIcc_good : ∀ t ∈ Set.Icc 0 T, 0 < D t ∧ |α t| ≤ α₀ := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact ⟨hDT_pos, abs_arctan_le_of_abs_le_tan hDT_pos hα₀_pos.le hα₀_lt_pi2 hW_le_T⟩
        · have hg := h_good_lt t ⟨ht.1, hlt⟩
          exact ⟨hg.1, abs_arctan_le_of_abs_le_tan hg.1 hα₀_pos.le hα₀_lt_pi2 hg.2.le⟩
      have hg_cont : ContinuousOn g (Set.Icc 0 T) := fun t ht ↦
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
          ((Real.continuous_arctan.continuousAt.comp
            (ContinuousAt.div hW_cont.continuousAt hD_cont.continuousAt (hIcc_good t ht).1.ne')).pow
            2)).continuousWithinAt
      have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 T)) := fun t ht ↦
        (hg_deriv t (hIcc_good t (interior_subset ht)).1
          (hIcc_good t (interior_subset ht)).2).1.differentiableAt.differentiableWithinAt
      have hg_nonpos : ∀ t ∈ interior (Set.Icc 0 T), deriv g t ≤ 0 := fun t ht ↦
        (hg_deriv t (hIcc_good t (interior_subset ht)).1
          (hIcc_good t (interior_subset ht)).2).2
      have hg_anti : g T ≤ g 0 :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hg_cont hg_diff hg_nonpos
          (Set.left_mem_Icc.mpr hT_pos.le) (Set.right_mem_Icc.mpr hT_pos.le) hT_pos.le
      have hexp1 : (1 : ℝ) ≤ Real.exp (2 * lam * T) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg two_pos.le hlam_pos.le) hT_pos.le)
      have hαT_sq : α T ^ 2 < α₀ ^ 2 := by
        calc α T ^ 2 ≤ Real.exp (2 * lam * T) * α T ^ 2 :=
              le_mul_of_one_le_left (sq_nonneg _) hexp1
          _ = g T := rfl
          _ ≤ g 0 := hg_anti
          _ = α 0 ^ 2 := by simp [g]
          _ < α₀ ^ 2 :=
              sq_lt_sq' (by linarith [(abs_lt.mp hα_init).1]) (abs_lt.mp hα_init).2
      have hαT_lt : |α T| < α₀ := by
        rw [← sq_abs (α T), ← sq_abs α₀] at hαT_sq
        have hlt := lt_of_pow_lt_pow_left₀ 2 (abs_nonneg α₀) hαT_sq
        rwa [abs_of_pos hα₀_pos] at hlt
      have hWT_lt := abs_tan_lt_of_abs_arctan_lt hDT_pos hα₀_lt_pi2 hαT_lt
      rcases hT_mem.2 with hD_le | hW_ge
      · exact hDT_pos.not_ge hD_le
      · exact hWT_lt.not_ge hW_ge
    intro t ht
    have hgood_all : ∀ s ∈ Set.Icc 0 t, 0 < D s ∧ |α s| ≤ α₀ := fun s hs ↦ by
      have hnot : s ∉ S_bad := hS_empty ▸ Set.notMem_empty s
      simp only [S_bad, Set.mem_ofPred_eq, hs.1, true_and, not_or, not_le] at hnot
      exact ⟨hnot.1, (abs_arctan_le_of_abs_le_tan hnot.1 hα₀_pos.le hα₀_lt_pi2 hnot.2.le)⟩
    have hg_cont : ContinuousOn g (Set.Icc 0 t) := fun s hs ↦
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
        ((Real.continuous_arctan.continuousAt.comp
          (ContinuousAt.div hW_cont.continuousAt hD_cont.continuousAt (hgood_all s hs).1.ne')).pow
          2)).continuousWithinAt
    have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 t)) := fun s hs ↦
      (hg_deriv s (hgood_all s (interior_subset hs)).1
        (hgood_all s (interior_subset hs)).2).1.differentiableAt.differentiableWithinAt
    have hg_nonpos : ∀ s ∈ interior (Set.Icc 0 t), deriv g s ≤ 0 := fun s hs ↦
      (hg_deriv s (hgood_all s (interior_subset hs)).1
        (hgood_all s (interior_subset hs)).2).2
    have hg_anti : g t ≤ g 0 :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont hg_diff hg_nonpos
        (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    have hsq_exp : α t ^ 2 ≤ (Real.exp (-lam * t) * |α 0|) ^ 2 := by
      have hexp_pos : 0 < Real.exp (2 * lam * t) := Real.exp_pos _
      have hmul : α t ^ 2 ≤ Real.exp (-(2 * lam * t)) * α 0 ^ 2 := by
        rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ hexp_pos]
        calc α t ^ 2 * Real.exp (2 * lam * t) = g t := by dsimp [g]; ring
          _ ≤ g 0 := hg_anti
          _ = α 0 ^ 2 := by simp [g]
      calc α t ^ 2 ≤ Real.exp (-(2 * lam * t)) * α 0 ^ 2 := hmul
        _ = (Real.exp (-lam * t) * |α 0|) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul, sq_abs]; congr 2; ring
    have h_abs : |α t| ≤ Real.exp (-lam * t) * |α 0| := by
      rw [← sq_abs (α t)] at hsq_exp
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq_exp
    exact ⟨(hgood_all t ⟨ht, le_rfl⟩).1, h_abs⟩
  have hstab : IsOrbitallyStableIn (realPolyVecField χ) (torusSet a) M := by
    refine isOrbitallyStableIn_iff.mpr ⟨hper, fun ε hε ↦ ?_⟩
    set δ := min δ₀ (ε / (C_dist * C_ang + 1))
    refine ⟨δ, lt_min hδ₀_pos (div_pos hε (by positivity)), fun x hx hdist γ hγ t ht ↦ ?_⟩
    obtain ⟨_, hγ_tor, hγ_d⟩ := isGlobalIntegralCurveIn_iff.mp hγ
    have hx_eq : γ 0 = x := (isGlobalIntegralCurveIn_iff.mp hγ).1
    obtain ⟨hD0, hα0_le, hα0_lt⟩ := polar_angle_bound_of_infDist_lt ha hcs hx
      (lt_of_lt_of_le hdist (min_le_left _ _))
    have hD0' : 0 < c₀ * (γ 0) 0 + s₀ * (γ 0) 1 := by rw [hx_eq]; exact hD0
    have hα0_lt' : |Real.arctan ((-s₀ * (γ 0) 0 + c₀ * (γ 0) 1) /
        (c₀ * (γ 0) 0 + s₀ * (γ 0) 1))| < α₀ := by rw [hx_eq]; exact hα0_lt
    obtain ⟨hDt, hαt⟩ := htrap γ hγ_tor hγ_d hD0' hα0_lt' t ht
    have hexp_le1 : Real.exp (-lam * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam_pos.le) ht)
    have hα0_le' : |Real.arctan ((-s₀ * (γ 0) 0 + c₀ * (γ 0) 1) /
        (c₀ * (γ 0) 0 + s₀ * (γ 0) 1))| ≤ C_ang * Metric.infDist x M := by
      rw [hx_eq]; exact hα0_le
    calc Metric.infDist (γ t) M
        ≤ C_dist * |Real.arctan ((-s₀ * (γ t) 0 + c₀ * (γ t) 1) /
            (c₀ * (γ t) 0 + s₀ * (γ t) 1))| := infDist_le_dist_angle ha hcs (hγ_tor t) hDt
      _ ≤ C_dist * (Real.exp (-lam * t) * |Real.arctan ((-s₀ * (γ 0) 0 + c₀ * (γ 0) 1) /
            (c₀ * (γ 0) 0 + s₀ * (γ 0) 1))|) := mul_le_mul_of_nonneg_left hαt hC_dist_pos.le
      _ ≤ C_dist * (1 * (C_ang * Metric.infDist x M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hexp_le1 hα0_le' (abs_nonneg _) zero_le_one)
            hC_dist_pos.le
      _ = (C_dist * C_ang) * Metric.infDist x M := by ring
      _ ≤ (C_dist * C_ang + 1) * Metric.infDist x M :=
          mul_le_mul_of_nonneg_right (by linarith) Metric.infDist_nonneg
      _ < (C_dist * C_ang + 1) * (ε / (C_dist * C_ang + 1)) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hdist (min_le_right _ _)) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  refine isOrbitallyAsymptoticallyStableIn_iff.mpr ⟨hstab, δ₀, hδ₀_pos, fun x hx hdist γ hγ ↦ ?_⟩
  obtain ⟨hx0, hγ_tor, hγ_d⟩ := isGlobalIntegralCurveIn_iff.mp hγ
  obtain ⟨hD0, _, hα0_lt⟩ := polar_angle_bound_of_infDist_lt ha hcs hx hdist
  have hD0' : 0 < c₀ * (γ 0) 0 + s₀ * (γ 0) 1 := by rw [hx0]; exact hD0
  have hα0_lt' : |Real.arctan ((-s₀ * (γ 0) 0 + c₀ * (γ 0) 1) /
      (c₀ * (γ 0) 0 + s₀ * (γ 0) 1))| < α₀ := by rw [hx0]; exact hα0_lt
  set A₀ := |Real.arctan ((-s₀ * (γ 0) 0 + c₀ * (γ 0) 1) / (c₀ * (γ 0) 0 + s₀ * (γ 0) 1))|
  have hupper : ∀ᶠ t : ℝ in Filter.atTop,
      Metric.infDist (γ t) M ≤ (C_dist * A₀) * Real.exp (-lam * t) := by
    refine Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    obtain ⟨hDt, hαt⟩ := htrap γ hγ_tor hγ_d hD0' hα0_lt' t ht
    calc Metric.infDist (γ t) M
        ≤ C_dist * |Real.arctan ((-s₀ * (γ t) 0 + c₀ * (γ t) 1) /
            (c₀ * (γ t) 0 + s₀ * (γ t) 1))| := infDist_le_dist_angle ha hcs (hγ_tor t) hDt
      _ ≤ C_dist * (Real.exp (-lam * t) * A₀) := mul_le_mul_of_nonneg_left hαt hC_dist_pos.le
      _ = (C_dist * A₀) * Real.exp (-lam * t) := by ring
  have hlim_exp : Filter.Tendsto (fun t : ℝ ↦ (C_dist * A₀) * Real.exp (-lam * t))
      Filter.atTop (𝓝 0) := by
    have hbot : Filter.Tendsto (fun t : ℝ ↦ -lam * t) Filter.atTop Filter.atBot := by
      have hid : Filter.Tendsto (fun t : ℝ ↦ t) Filter.atTop Filter.atTop := Filter.tendsto_id
      have hmul := (Filter.tendsto_const_mul_atTop_of_pos hlam_pos
        (f := fun t : ℝ ↦ t) (l := Filter.atTop)).mpr hid
      simpa only [Function.comp_def, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp hmul
    have hexp0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hbot
    simpa only [mul_zero] using (Filter.Tendsto.const_mul (C_dist * A₀) hexp0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
    (Filter.Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) hupper

/-- When the transverse polar coefficient `κ = c (v₁ c₀ - u₁ s₀) (u₂ c₀ + v₂ s₀)` is negative,
the invariant meridian `rayMeridian a c₀ s₀` is orbitally unstable on `torusSet a`. -/
lemma isOrbitallyUnstableIn_of_neg_kappa {a : ℝ} (ha : 1 < a)
    {f K' : Poly3} {c₀ s₀ u₁ v₁ u₂ v₂ c : ℝ}
    (hcs : c₀ ^ 2 + s₀ ^ 2 = 1)
    (hper : IsPeriodicOrbitIn (realPolyVecField (cubicTorusField a f K' 0 0)) (torusSet a)
      (rayMeridian a c₀ s₀))
    (hf_eq : f = C c * meridianPlanePoly u₁ v₁ * meridianPlanePoly u₂ v₂)
    (hzero : u₁ * c₀ + v₁ * s₀ = 0)
    (hκ_neg : c * (v₁ * c₀ - u₁ * s₀) * (u₂ * c₀ + v₂ * s₀) < 0) :
    IsOrbitallyUnstableIn (realPolyVecField (cubicTorusField a f K' 0 0))
      (torusSet a) (rayMeridian a c₀ s₀) := by
  refine isOrbitallyUnstableIn_iff.mpr ⟨hper, fun hstab ↦ ?_⟩
  set χ := cubicTorusField a f K' 0 0
  set M := rayMeridian a c₀ s₀
  set κ := c * (v₁ * c₀ - u₁ * s₀) * (u₂ * c₀ + v₂ * s₀)
  set μ := c * (v₁ * c₀ - u₁ * s₀) * (v₂ * c₀ - u₂ * s₀)
  set α₀ : ℝ := min 1 ((-κ) / (4 * (|μ| + 1)))
  have hα₀_pos : 0 < α₀ := lt_min zero_lt_one (div_pos (neg_pos.mpr hκ_neg) (by positivity))
  have hα₀_le1 : α₀ ≤ 1 := min_le_left _ _
  have hpi2 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hμ_bd : ∀ α : ℝ, |α| ≤ α₀ → κ * Real.cos α + μ * Real.sin α ≤ κ / 4 := fun α hα ↦ by
    have hcos := cos_ge_half_of_abs_le_one (hα.trans hα₀_le1)
    have hsin : |Real.sin α| ≤ (-κ) / (4 * (|μ| + 1)) :=
      Real.abs_sin_le_abs.trans (hα.trans (min_le_right _ _))
    have hμsin : |μ * Real.sin α| ≤ (-κ) / 4 := by
      rw [abs_mul]
      calc |μ| * |Real.sin α| ≤ |μ| * ((-κ) / (4 * (|μ| + 1))) :=
            mul_le_mul_of_nonneg_left hsin (abs_nonneg μ)
        _ = ((-κ) / 4) * (|μ| / (|μ| + 1)) := by field_simp
        _ ≤ ((-κ) / 4) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith)) (div_nonneg (neg_nonneg.mpr hκ_neg.le)
              (by norm_num))
        _ = (-κ) / 4 := mul_one _
    have hκcos : κ * Real.cos α ≤ κ / 2 := by nlinarith [hcos, hκ_neg]
    linarith [(abs_le.mp hμsin).2]
  have ha1_pos : 0 < Real.sqrt (a ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  set C_ang : ℝ := 2 / Real.sqrt (a ^ 2 - 1)
  have hC_ang_pos : 0 < C_ang := div_pos two_pos ha1_pos
  set ε₀ : ℝ := min (Real.sqrt (a ^ 2 - 1) / 2) ((α₀ / 2) / C_ang)
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos ha1_pos) (div_pos (half_pos hα₀_pos) hC_ang_pos)
  obtain ⟨δ, hδ_pos, hstab_δ⟩ := (isOrbitallyStableIn_iff.mp hstab).2 ε₀ hε₀_pos
  set η : ℝ := min (min (α₀ / 2) 1) (δ / (2 * a + 1))
  have hη_pos : 0 < η := lt_min (lt_min (half_pos hα₀_pos) zero_lt_one)
    (div_pos hδ_pos (by linarith))
  have hη_le1 : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  let x₀ : ℝ³ := !₂[a * (c₀ * Real.cos η - s₀ * Real.sin η),
    a * (s₀ * Real.cos η + c₀ * Real.sin η), 1]
  have hx₀_tor : x₀ ∈ torusSet a := by
    rw [mem_torusSet_iff]
    have hrad : x₀ 0 ^ 2 + x₀ 1 ^ 2 = a ^ 2 := by
      dsimp [x₀]
      calc (a * (c₀ * Real.cos η - s₀ * Real.sin η)) ^ 2 +
            (a * (s₀ * Real.cos η + c₀ * Real.sin η)) ^ 2
          = a ^ 2 * ((c₀ ^ 2 + s₀ ^ 2) * (Real.cos η ^ 2 + Real.sin η ^ 2)) := by ring
        _ = a ^ 2 := by rw [hcs, Real.cos_sq_add_sin_sq, mul_one, mul_one]
    rw [hrad]; dsimp [x₀]; norm_num
  let q₀ : ℝ³ := !₂[a * c₀, a * s₀, 1]
  have hq₀_M : q₀ ∈ M := by
    refine mem_rayMeridian_iff.mpr ⟨?_, a, by linarith, rfl, rfl⟩
    rw [mem_torusSet_iff]
    change ((a * c₀) ^ 2 + (a * s₀) ^ 2 - a ^ 2) ^ 2 + (1 : ℝ) ^ 2 - 1 = 0
    rw [show (a * c₀) ^ 2 + (a * s₀) ^ 2 = a ^ 2 by linear_combination a ^ 2 * hcs]; norm_num
  have hdist_x₀ : Metric.infDist x₀ M < δ := by
    have hnorm2 : ‖x₀ - q₀‖ ^ 2 ≤ (a * η) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, x₀, q₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hid : (a * (c₀ * Real.cos η - s₀ * Real.sin η) - a * c₀) ^ 2 +
          (a * (s₀ * Real.cos η + c₀ * Real.sin η) - a * s₀) ^ 2 =
          a ^ 2 * (2 * (1 - Real.cos η)) := by
        calc _ = a ^ 2 * ((c₀ ^ 2 + s₀ ^ 2) * (2 - 2 * Real.cos η +
              (Real.cos η ^ 2 + Real.sin η ^ 2 - 1))) := by ring
          _ = a ^ 2 * (2 * (1 - Real.cos η)) := by rw [hcs, Real.cos_sq_add_sin_sq]; ring
      rw [hid]
      have h1c := one_sub_cos_le_sq_div_two η
      nlinarith [sq_nonneg a]
    have hle_aη : dist x₀ q₀ ≤ a * η := by
      rw [dist_eq_norm]
      exact (sq_le_sq₀ (norm_nonneg _) (by nlinarith [hη_pos])).mp hnorm2
    have hlt_δ : a * η < δ := by
      calc a * η < (2 * a + 1) * η := mul_lt_mul_of_pos_right (by linarith) hη_pos
        _ ≤ (2 * a + 1) * (δ / (2 * a + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
        _ = δ := mul_div_cancel₀ _ (by linarith)
    exact (Metric.infDist_le_dist_of_mem hq₀_M).trans_lt (hle_aη.trans_lt hlt_δ)
  obtain ⟨γ, hγ, _⟩ := existsUnique_isGlobalIntegralCurveIn_zeroLocus
    (contDiff_realPolyVecField χ) (contDiff_evalEuclidean (torusPoly a))
    (continuous_evalEuclidean (K' * X 2))
    (fderiv_torusPoly_realPolyVecField_of_hasCofactor (hasCofactor_cubicTorusField a f K' 0 0))
    (torusSet_def a ▸ isCompact_torusSet a) (torusSet_def a ▸ hx₀_tor)
  rw [← torusSet_def] at hγ
  obtain ⟨hγ0, hγ_tor, hγ_d⟩ := isGlobalIntegralCurveIn_iff.mp hγ
  have hstay : ∀ t ≥ 0, Metric.infDist (γ t) M < ε₀ := hstab_δ x₀ hx₀_tor hdist_x₀ γ hγ
  have hgood : ∀ t ≥ 0, 0 < c₀ * (γ t) 0 + s₀ * (γ t) 1 ∧
      |Real.arctan ((-s₀ * (γ t) 0 + c₀ * (γ t) 1) / (c₀ * (γ t) 0 + s₀ * (γ t) 1))| <
        α₀ / 2 := fun t ht ↦ by
    obtain ⟨hD, _, hα⟩ := polar_angle_bound_of_infDist_lt ha hcs (hγ_tor t) (hstay t ht)
    exact ⟨hD, hα⟩
  let D : ℝ → ℝ := fun s ↦ c₀ * (γ s) 0 + s₀ * (γ s) 1
  let W : ℝ → ℝ := fun s ↦ -s₀ * (γ s) 0 + c₀ * (γ s) 1
  let α : ℝ → ℝ := fun s ↦ Real.arctan (W s / D s)
  have hα0_eq : α 0 = η := by
    dsimp [α, W, D]; rw [hγ0]
    have hD_x0 : c₀ * x₀ 0 + s₀ * x₀ 1 = a * Real.cos η := by
      change c₀ * (a * (c₀ * Real.cos η - s₀ * Real.sin η)) +
        s₀ * (a * (s₀ * Real.cos η + c₀ * Real.sin η)) = a * Real.cos η
      calc _ = a * ((c₀ ^ 2 + s₀ ^ 2) * Real.cos η) := by ring
        _ = a * Real.cos η := by rw [hcs, one_mul]
    have hW_x0 : -s₀ * x₀ 0 + c₀ * x₀ 1 = a * Real.sin η := by
      change -s₀ * (a * (c₀ * Real.cos η - s₀ * Real.sin η)) +
        c₀ * (a * (s₀ * Real.cos η + c₀ * Real.sin η)) = a * Real.sin η
      calc _ = a * ((c₀ ^ 2 + s₀ ^ 2) * Real.sin η) := by ring
        _ = a * Real.sin η := by rw [hcs, one_mul]
    rw [hD_x0, hW_x0]
    have hcos_pos : 0 < Real.cos η := by
      linarith [cos_ge_half_of_abs_le_one (by rwa [abs_of_pos hη_pos])]
    have hquot : (a * Real.sin η) / (a * Real.cos η) = Real.tan η := by
      rw [Real.tan_eq_sin_div_cos]; field_simp [(by linarith : a ≠ 0), hcos_pos.ne']
    rw [hquot, Real.arctan_tan (by linarith [hη_pos, hpi2]) (hη_le1.trans_lt hpi2)]
  set lam : ℝ := (a ^ 2 - 1) * (-κ) / 8
  have hlam_pos : 0 < lam := div_pos (mul_pos (by nlinarith) (neg_pos.mpr hκ_neg)) (by norm_num)
  have hpolar_ev : ∀ p : ℝ³, 0 < c₀ * p 0 + s₀ * p 1 →
      let u := c₀ * p 0 + s₀ * p 1
      let w := -s₀ * p 0 + c₀ * p 1
      let α := Real.arctan (w / u)
      evalEuclidean f p = (p 0 ^ 2 + p 1 ^ 2) * Real.sin α *
        (κ * Real.cos α + μ * Real.sin α) := fun p hp ↦ by
    have hev := polar_eval_meridian_factor (u₂ := u₂) (v₂ := v₂) (c := c) hcs hzero p hp
    dsimp only at hev ⊢
    rw [hf_eq, hev, Real.sq_sqrt (by positivity)]
  have hα_deriv_ge : ∀ t ≥ 0, 0 ≤ α t → lam * α t ≤ deriv α t := fun t ht hαnn ↦ by
    obtain ⟨hDt, hαt_lt⟩ := hgood t ht
    have hα_d := hasDerivAt_polarDeviation ha hcs hγ_tor hγ_d hDt
    rw [hα_d.deriv, hpolar_ev (γ t) hDt]
    have hαt_le1 : |α t| ≤ 1 := (hαt_lt.trans (half_lt_self hα₀_pos)).le.trans hα₀_le1
    have hsin_ge : α t / 2 ≤ Real.sin (α t) := by
      have h1 := abs_sin_ge_half_abs hαt_le1
      have htan : 0 ≤ W t / D t := Real.arctan_nonneg.mp hαnn
      have hsin0 : 0 ≤ Real.sin (α t) := Real.sin_arctan_nonneg.mpr htan
      rwa [abs_of_nonneg hαnn, abs_of_nonneg hsin0] at h1
    have hrad : a ^ 2 - 1 ≤ (γ t) 0 ^ 2 + (γ t) 1 ^ 2 := (mem_torusSet_bounds (hγ_tor t)).1
    have hκμ : (-κ) / 4 ≤ -(κ * Real.cos (α t) + μ * Real.sin (α t)) := by
      linarith [hμ_bd (α t) (hαt_lt.le.trans (by linarith))]
    have hr2_nn : 0 ≤ (γ t) 0 ^ 2 + (γ t) 1 ^ 2 := by positivity
    have hκμ_nn : 0 ≤ -(κ * Real.cos (α t) + μ * Real.sin (α t)) := by
      have hnk : 0 ≤ (-κ) / 4 := div_nonneg (neg_nonneg.mpr hκ_neg.le) (by norm_num)
      linarith
    have hκ4_nn : 0 ≤ (-κ) / 4 := div_nonneg (neg_nonneg.mpr hκ_neg.le) (by norm_num)
    have hrκ_nn : 0 ≤ ((γ t) 0 ^ 2 + (γ t) 1 ^ 2) * (-(κ * Real.cos (α t) + μ * Real.sin (α t))) :=
      mul_nonneg hr2_nn hκμ_nn
    calc lam * α t = ((a ^ 2 - 1) * ((-κ) / 4)) * (α t / 2) := by dsimp [lam]; ring
      _ ≤ (((γ t) 0 ^ 2 + (γ t) 1 ^ 2) * (-(κ * Real.cos (α t) + μ * Real.sin (α t)))) *
          Real.sin (α t) := by
        refine mul_le_mul (mul_le_mul hrad hκμ hκ4_nn hr2_nn) hsin_ge
          (div_nonneg hαnn zero_le_two) hrκ_nn
      _ = -(((γ t) 0 ^ 2 + (γ t) 1 ^ 2) * Real.sin (α t) *
          (κ * Real.cos (α t) + μ * Real.sin (α t))) := by ring
  have hγ_cont : Continuous γ := Differentiable.continuous fun s ↦ (hγ_d s).differentiableAt
  have hD_cont : Continuous D :=
    (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp hγ_cont)).add
    (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp hγ_cont))
  have hW_cont : Continuous W :=
    (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp hγ_cont)).add
    (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp hγ_cont))
  have hα_pos : ∀ t ≥ 0, 0 < α t := by
    let S_zero : Set ℝ := {s : ℝ | 0 ≤ s ∧ α s ≤ 0}
    have hS_empty : S_zero = ∅ := by
      by_contra hne_S
      have hS_cl : IsClosed S_zero := by
        have hcomp : S_zero = {s : ℝ | 0 ≤ s ∧ W s ≤ 0} := by
          ext s; simp only [S_zero, Set.mem_ofPred_eq, and_congr_right_iff]
          intro hs
          have hDs := (hgood s hs).1
          rw [show α s ≤ 0 ↔ W s / D s ≤ 0 from Real.arctan_le_zero, div_nonpos_iff]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd hDs h1.2.not_gt) (fun h2 ↦ h2.1),
            fun hW ↦ Or.inr ⟨hW, hDs.le⟩⟩
        rw [hcomp]
        exact isClosed_Ici.inter (isClosed_le hW_cont continuous_const)
      have hS_bdd : BddBelow S_zero := ⟨0, fun s hs ↦ (hs : 0 ≤ s ∧ _).1⟩
      set T := sInf S_zero
      have hT_mem : T ∈ S_zero :=
        hS_cl.csInf_mem (Set.nonempty_iff_ne_empty.mpr hne_S) hS_bdd
      have hT_pos : 0 < T := by
        refine lt_of_le_of_ne hT_mem.1 fun hT0 ↦ ?_
        have hmem0 : (0 : ℝ) ∈ S_zero := hT0 ▸ hT_mem
        have hle0 : α 0 ≤ 0 := hmem0.2
        rw [hα0_eq] at hle0; linarith
      have h_pos_Ico : ∀ s ∈ Set.Icc 0 T, 0 ≤ α s := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · have hseq_lim : Filter.Tendsto (fun n : ℕ ↦ T - T / (n + 2 : ℝ)) Filter.atTop (𝓝 T) := by
            have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right Filter.atTop 2
                tendsto_natCast_atTop_atTop)
            have hsub : Filter.Tendsto (fun n : ℕ ↦ T - T * ((n : ℝ) + 2)⁻¹) Filter.atTop
                (𝓝 (T - T * 0)) := tendsto_const_nhds.sub (hinv.const_mul T)
            simpa [div_eq_mul_inv, mul_zero, sub_zero] using hsub
          have hseq_mem : ∀ n : ℕ, T - T / (n + 2 : ℝ) ∈ Set.Ico 0 T := fun n ↦ by
            have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hpos_div : 0 < T / ((n : ℝ) + 2) := div_pos hT_pos (by linarith)
            have hle_div : T / ((n : ℝ) + 2) ≤ T / 2 :=
              div_le_div_of_nonneg_left hT_pos.le zero_lt_two hn2
            exact ⟨by linarith, by linarith⟩
          have hW_ge : 0 ≤ W T := ge_of_tendsto (hW_cont.continuousAt.tendsto.comp hseq_lim)
            (Filter.Eventually.of_forall fun n ↦ by
              have hu := hseq_mem n
              have hnot : T - T / (n + 2 : ℝ) ∉ S_zero :=
                fun hm ↦ (csInf_le hS_bdd hm).not_gt hu.2
              have h0u : 0 ≤ T - T / (n + 2 : ℝ) := hu.1
              simp only [S_zero, Set.mem_ofPred_eq, h0u, true_and, not_le] at hnot
              have hDu := (hgood _ hu.1).1
              have hdiv : 0 < W (T - T / (n + 2 : ℝ)) / D (T - T / (n + 2 : ℝ)) :=
                Real.arctan_pos.mp hnot
              exact ((div_pos_iff.mp hdiv).elim (fun h1 ↦ h1.1.le)
                (fun h2 ↦ absurd hDu h2.2.not_gt)))
          exact Real.arctan_nonneg.mpr (div_nonneg hW_ge (hgood T hs.1).1.le)
        · have hnot : s ∉ S_zero := fun hm ↦ (csInf_le hS_bdd hm).not_gt hlt
          have h0s : 0 ≤ s := hs.1
          simp only [S_zero, Set.mem_ofPred_eq, h0s, true_and, not_le] at hnot; exact hnot.le
      have hα_cont : ContinuousOn α (Set.Icc 0 T) := fun s hs ↦
        (Real.continuous_arctan.continuousAt.comp
          (ContinuousAt.div hW_cont.continuousAt hD_cont.continuousAt
            (hgood s hs.1).1.ne')).continuousWithinAt
      have hα_diff : DifferentiableOn ℝ α (interior (Set.Icc 0 T)) := fun s hs ↦
        (hasDerivAt_polarDeviation ha hcs hγ_tor hγ_d
          (hgood s (interior_subset hs).1).1).differentiableAt.differentiableWithinAt
      have hα_nonneg_d : ∀ s ∈ interior (Set.Icc 0 T), 0 ≤ deriv α s := fun s hs ↦ by
        have hsI := interior_subset hs
        exact le_trans (mul_nonneg hlam_pos.le (h_pos_Ico s hsI))
          (hα_deriv_ge s hsI.1 (h_pos_Ico s hsI))
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hα_cont hα_diff hα_nonneg_d
        (Set.left_mem_Icc.mpr hT_pos.le) (Set.right_mem_Icc.mpr hT_pos.le) hT_pos.le
      rw [hα0_eq] at hmono; linarith [hT_mem.2]
    intro t ht
    by_contra! hle
    have hmem : t ∈ S_zero := ⟨ht, hle⟩
    rw [hS_empty] at hmem; exact hmem
  let h : ℝ → ℝ := fun s ↦ Real.exp (-lam * s) * α s
  have hT_big : 0 < (Real.log (α₀ / η) + 1) / lam := by
    have hratio : 1 < α₀ / η := by
      have : η ≤ α₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      rw [one_lt_div hη_pos]; linarith
    have hlog : 0 < Real.log (α₀ / η) := Real.log_pos hratio
    exact div_pos (by linarith) hlam_pos
  have hh_cont : ContinuousOn h (Set.Icc 0 ((Real.log (α₀ / η) + 1) / lam)) := fun s hs ↦
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
      (Real.continuous_arctan.continuousAt.comp
        (ContinuousAt.div hW_cont.continuousAt hD_cont.continuousAt
          (hgood s hs.1).1.ne'))).continuousWithinAt
  have hh_diff :
      DifferentiableOn ℝ h (interior (Set.Icc 0 ((Real.log (α₀ / η) + 1) / lam))) :=
    fun s hs ↦ by
      have hs1 := (interior_subset hs).1
      have hexp := ((hasDerivAt_id s).const_mul (-lam)).exp
      have hα_d := hasDerivAt_polarDeviation ha hcs hγ_tor hγ_d (hgood s hs1).1
      exact (hexp.fun_mul hα_d).differentiableAt.differentiableWithinAt
  have hh_nonneg :
      ∀ s ∈ interior (Set.Icc 0 ((Real.log (α₀ / η) + 1) / lam)), 0 ≤ deriv h s :=
    fun s hs ↦ by
      have hs1 := (interior_subset hs).1
      have hexp : HasDerivAt (fun u ↦ Real.exp (-lam * u)) (Real.exp (-lam * s) * (-lam)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-lam)).exp
      have hα_d := hasDerivAt_polarDeviation ha hcs hγ_tor hγ_d (hgood s hs1).1
      have hd : HasDerivAt h (Real.exp (-lam * s) * (-lam) * α s +
          Real.exp (-lam * s) * (-evalEuclidean f (γ s))) s := hexp.fun_mul hα_d
      rw [hd.deriv, ← hα_d.deriv]
      have hge := hα_deriv_ge s hs1 (hα_pos s hs1).le
      have hfac : Real.exp (-lam * s) * (-lam) * α s +
          Real.exp (-lam * s) * deriv α s =
          Real.exp (-lam * s) * (deriv α s - lam * α s) := by ring
      rw [hfac]
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
  set T_big := (Real.log (α₀ / η) + 1) / lam
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 T_big) hh_cont hh_diff hh_nonneg
    (Set.left_mem_Icc.mpr hT_big.le) (Set.right_mem_Icc.mpr hT_big.le) hT_big.le
  have hα_T_ge : α₀ < α T_big := by
    have h0 : h 0 = η := by simp [h, hα0_eq]
    have hT : h T_big = Real.exp (-lam * T_big) * α T_big := rfl
    have hexp_eq : Real.exp (lam * T_big) = (α₀ / η) * Real.exp 1 := by
      have hl : lam * T_big = Real.log (α₀ / η) + 1 := mul_div_cancel₀ _ hlam_pos.ne'
      rw [hl, Real.exp_add, Real.exp_log (div_pos hα₀_pos hη_pos)]
    have h1lt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hα_lb : (α₀ / η) * Real.exp 1 * η ≤ α T_big := by
      have hh_le : η ≤ Real.exp (-lam * T_big) * α T_big := by linarith [hmono, h0, hT]
      have hneg : Real.exp (-lam * T_big) = (Real.exp (lam * T_big))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hneg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm η] at hh_le
      rw [← hexp_eq]; exact hh_le
    have hratio_eq : (α₀ / η) * Real.exp 1 * η = α₀ * Real.exp 1 := by
      field_simp [hη_pos.ne']
    rw [hratio_eq] at hα_lb
    nlinarith [hα₀_pos, h1lt]
  have hα_T_lt := (hgood T_big hT_big.le).2
  linarith [(abs_lt.mp hα_T_lt).2, hα₀_pos]

/-- Angular separation lemma along a single meridian plane `{u x + v y = 0}`: two unit-circle angles
`α < β < α + 2π` satisfying `u cos θ + v sin θ = 0` must differ by `π`. -/
lemma cos_sin_eq_of_unit_plane_same_arc {α β : ℝ} (hlt : α < β) (h2pi : β < α + 2 * Real.pi)
    {u v : ℝ} (hα : u * Real.cos α + v * Real.sin α = 0)
    (hβ : u * Real.cos β + v * Real.sin β = 0) (huv : u ≠ 0 ∨ v ≠ 0) :
    β = α + Real.pi := by
  have hsin_sub : Real.sin (β - α) = 0 := by
    have hc := Real.sin_sub β α
    have hsq : u ^ 2 + v ^ 2 ≠ 0 := (sq_add_sq_pos huv).ne'
    have hmul : (u ^ 2 + v ^ 2) * Real.sin (β - α) = 0 := by
      rw [hc]
      calc (u ^ 2 + v ^ 2) * (Real.sin β * Real.cos α - Real.cos β * Real.sin α)
          = (u * Real.cos β + v * Real.sin β) * (v * Real.cos α - u * Real.sin α) -
            (u * Real.cos α + v * Real.sin α) * (v * Real.cos β - u * Real.sin β) := by ring
        _ = 0 := by rw [hα, hβ]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hsq
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_sub
  have hk_gt : (0 : ℝ) < k := by
    have : 0 < (k : ℝ) * Real.pi := by linarith
    exact (mul_pos_iff.mp this).elim (fun h ↦ h.1) (fun h ↦ absurd Real.pi_pos h.2.not_gt)
  have hk_lt : (k : ℝ) < 2 := by
    have : (k : ℝ) * Real.pi < 2 * Real.pi := by linarith
    exact (mul_lt_mul_iff_left₀ Real.pi_pos).mp this
  have hk1 : k = 1 := by
    have hkZ : (0 : ℤ) < k ∧ k < 2 := ⟨Int.cast_pos.mp hk_gt, by exact_mod_cast hk_lt⟩
    omega
  rw [hk1, Int.cast_one, one_mul] at hk; linarith

end Papers.arxiv_2401_07843

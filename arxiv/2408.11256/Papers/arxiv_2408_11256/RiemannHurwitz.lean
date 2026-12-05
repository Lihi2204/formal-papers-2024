module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal
public import PaperLib.Topology.JordanCurve.JordanDomainCover
public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_2408_11256.Prelims
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Topology.Covering.LocalPower

import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersBeurling
import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersStoilow
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm

/-!
# Riemann–Hurwitz Formula for Proper Quasiregular Maps on Jordan Domains

Formalization of Theorem 2.6 (`\label{thm:rh}`, `BF_greens.tex`
lines 318–325) of Broderius and Fletcher, *An analogue of Green's functions for quasiregular maps*
(`arXiv:2408.11256`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsQuasiregularOnSphere`: $K$-quasiregularity of a continuous map $f : D_1 \to D_2$ between
  subsets of the Riemann sphere $\mathbb{C}_\infty = \mathrm{OnePoint}\ \mathbb{C}$ in local
  affine/inverted charts.
- `isLocalPowerAt_of_isKQuasiregularOn_nonconst`: any locally nonconstant planar $K$-quasiregular
  map is locally a power map $w \mapsto w^e$ ($e \ge 1$) via local Stoïlow factorization.
- `isLocalPowerAt_of_isQuasiregularOnSphere`: every surjective spherical quasiregular map
  between finite-Jordan-boundary domains is nonconstant near every point and locally a power map.
- `finite_preimage_and_const_degree_of_isQuasiregularOnSphere`: properness yields finite fibres
  and constant total preimage multiplicity $d \ge 1$.
- `riemannHurwitz_quasiregular` & `riemannHurwitz_quasiregular_of_degree`: the spherical
  Riemann–Hurwitz formula $2 - d_1 = d(2 - d_2) - L$.
- `riemannHurwitz_quasiregular_nonvacuity`: non-holomorphic ($K = 2$) witness on $\mathbb{C}_\infty$
  verifying $d = 2$, $L = 2$, and $2 - 0 = 2(2 - 0) - 2$.

## Source correspondence

- `BF_greens.tex` (`\label{thm:rh}`, lines 318–325):
  `riemannHurwitz_quasiregular`, `riemannHurwitz_quasiregular_of_degree`,
  `finite_preimage_and_const_degree_of_isQuasiregularOnSphere`,
  `isLocalPowerAt_of_isQuasiregularOnSphere`.
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology Metric MeasureTheory OnePoint TauCeti
open scoped BigOperators ENNReal Manifold

/-! ### 1. Quasiregular Maps on Domains in the Riemann Sphere -/

/-- A map $f : D_1 \to D_2$ between subsets of the Riemann sphere $\mathbb{C}_\infty =
\mathrm{OnePoint}\ \mathbb{C}$ is **$K$-quasiregular** (`IsQuasiregularOnSphere K D₁ D₂ f`) if
$K \ge 1$, $f$ is continuous, and around every $z_0 \in D_1$ there exist charts $\chi_1, \chi_2$
from the atlas of $\mathbb{C}_\infty$ at $z_0$ and $f(z_0)$ and an open neighborhood $U$ of
$\chi_1(z_0)$ mapping via $\chi_1^{-1}$ into $\chi_1.\mathrm{source} \cap D_1$ on which the
chart representative $f_{\mathrm{loc}} = \chi_2 \circ f \circ \chi_1^{-1}$ is $K$-quasiregular. -/
def IsQuasiregularOnSphere (K : ℝ) (D₁ D₂ : Set (OnePoint ℂ)) (f : ↥D₁ → ↥D₂) : Prop :=
  1 ≤ K ∧ Continuous f ∧ ∀ z₀ : ↥D₁,
    ∃ (χ₁ χ₂ : OpenPartialHomeomorph (OnePoint ℂ) ℂ) (U : Set ℂ) (f_loc : ℂ → ℂ),
      χ₁ ∈ atlas ℂ (OnePoint ℂ) ∧ χ₂ ∈ atlas ℂ (OnePoint ℂ) ∧
      z₀.1 ∈ χ₁.source ∧ (f z₀).1 ∈ χ₂.source ∧
      IsOpen U ∧ χ₁ z₀.1 ∈ U ∧ Set.MapsTo χ₁.symm U (χ₁.source ∩ D₁) ∧
      (∀ u ∈ U, ∃ h : χ₁.symm u ∈ D₁, (f ⟨χ₁.symm u, h⟩).1 ∈ χ₂.source ∧
        f_loc u = χ₂ (f ⟨χ₁.symm u, h⟩).1) ∧
      Complex.IsKQuasiregularOn K f_loc U

/-- Definitional unfolding of `IsQuasiregularOnSphere`. -/
lemma isQuasiregularOnSphere_def (K : ℝ) (D₁ D₂ : Set (OnePoint ℂ)) (f : ↥D₁ → ↥D₂) :
    IsQuasiregularOnSphere K D₁ D₂ f =
      (1 ≤ K ∧ Continuous f ∧ ∀ z₀ : ↥D₁,
        ∃ (χ₁ χ₂ : OpenPartialHomeomorph (OnePoint ℂ) ℂ) (U : Set ℂ) (f_loc : ℂ → ℂ),
          χ₁ ∈ atlas ℂ (OnePoint ℂ) ∧ χ₂ ∈ atlas ℂ (OnePoint ℂ) ∧
          z₀.1 ∈ χ₁.source ∧ (f z₀).1 ∈ χ₂.source ∧
          IsOpen U ∧ χ₁ z₀.1 ∈ U ∧ Set.MapsTo χ₁.symm U (χ₁.source ∩ D₁) ∧
          (∀ u ∈ U, ∃ h : χ₁.symm u ∈ D₁, (f ⟨χ₁.symm u, h⟩).1 ∈ χ₂.source ∧
            f_loc u = χ₂ (f ⟨χ₁.symm u, h⟩).1) ∧
          Complex.IsKQuasiregularOn K f_loc U) := by rfl

/-- Characterization of `IsQuasiregularOnSphere`. -/
lemma isQuasiregularOnSphere_iff {K : ℝ} {D₁ D₂ : Set (OnePoint ℂ)} {f : ↥D₁ → ↥D₂} :
    IsQuasiregularOnSphere K D₁ D₂ f ↔
      1 ≤ K ∧ Continuous f ∧ ∀ z₀ : ↥D₁,
        ∃ (χ₁ χ₂ : OpenPartialHomeomorph (OnePoint ℂ) ℂ) (U : Set ℂ) (f_loc : ℂ → ℂ),
          χ₁ ∈ atlas ℂ (OnePoint ℂ) ∧ χ₂ ∈ atlas ℂ (OnePoint ℂ) ∧
          z₀.1 ∈ χ₁.source ∧ (f z₀).1 ∈ χ₂.source ∧
          IsOpen U ∧ χ₁ z₀.1 ∈ U ∧ Set.MapsTo χ₁.symm U (χ₁.source ∩ D₁) ∧
          (∀ u ∈ U, ∃ h : χ₁.symm u ∈ D₁, (f ⟨χ₁.symm u, h⟩).1 ∈ χ₂.source ∧
            f_loc u = χ₂ (f ⟨χ₁.symm u, h⟩).1) ∧
          Complex.IsKQuasiregularOn K f_loc U := by rfl

/-! ### 2. Local Stoïlow Factorization and Local Power Normal Form -/

private lemma exists_homeomorph_differentiableOn_ball_of_isKQuasiregularOn
    {K : ℝ} {U : Set ℂ} {f_loc : ℂ → ℂ} {u₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hB : Metric.ball u₀ r ⊆ U) (hqr : Complex.IsKQuasiregularOn K f_loc U) :
    ∃ F : ℂ ≃ₜ ℂ, DifferentiableOn ℂ (f_loc ∘ F.symm) (F '' Metric.ball u₀ r) := by
  have hk : Complex.IsBeltramiCoeff (Complex.beltramiEccentricity K) :=
    Complex.isBeltramiCoeff_beltramiEccentricity hqr.1
  obtain ⟨p, hp2, -, hcontr_all⟩ :=
    Complex.AhlforsBers.exists_beurlingLp_exponent_mul_norm_lt_one hk
  have hp_fact : Fact (1 ≤ (p : ℝ≥0∞)) := Complex.AhlforsBers.fact_one_le_of_two_lt hp2
  have hcontr := hcontr_all
  let B : Set ℂ := Metric.ball u₀ r
  let Ω : TopologicalSpace.Opens ℂ := ⟨B, Metric.isOpen_ball⟩
  let R : ℝ := ‖u₀‖ + r
  have hR : 0 ≤ R := by positivity
  let ν : ℂ → ℂ := B.indicator (Complex.beltramiCoeff f_loc)
  have hsupp : Function.support ν ⊆ Metric.closedBall 0 R := by
    intro z hz
    have hzB : z ∈ B := by
      by_contra hnot
      exact hz (Set.indicator_of_notMem hnot _)
    rw [Metric.mem_ball, dist_eq_norm] at hzB
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖z‖ = ‖(z - u₀) + u₀‖ := by ring_nf
      _ ≤ ‖z - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ ≤ r + ‖u₀‖ := by linarith
      _ = R := by ring
  have hmeas_bel : Measurable (Complex.beltramiCoeff f_loc) := by
    rw [Complex.beltramiCoeff_def]
    exact (Complex.measurable_planarWirtingerDerivBar f_loc).div
      (Complex.measurable_planarWirtingerDeriv f_loc)
  have hν_ae_le : ∀ᵐ z : ℂ ∂volume, ‖ν z‖ ≤ Complex.beltramiEccentricity K := by
    have hecc : ∀ᵐ z : ℂ ∂volume.restrict B,
        ‖Complex.planarWirtingerDerivBar f_loc z‖ ≤
          Complex.beltramiEccentricity K * ‖Complex.planarWirtingerDeriv f_loc z‖ :=
      ae_restrict_of_ae_restrict_of_subset hB hqr.2.2.2.2.2.2
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet] at hecc
    filter_upwards [hecc] with z hz
    by_cases hzB : z ∈ B
    · simp only [ν, Set.indicator_of_mem hzB, Complex.beltramiCoeff_apply]
      by_cases hp : Complex.planarWirtingerDeriv f_loc z = 0
      · simpa [hp] using hk.nonneg
      · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hp)]
        exact hz hzB
    · simp [ν, Set.indicator_of_notMem hzB, hk.nonneg]
  have hν : Complex.IsGlobalBeltramiCoeff (Complex.beltramiEccentricity K) ν :=
    ⟨hk, (hmeas_bel.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable, hν_ae_le⟩
  have hbel : ∀ᵐ z : ℂ ∂volume.restrict (Ω : Set ℂ),
      Complex.planarWirtingerDerivBar f_loc z = ν z * Complex.planarWirtingerDeriv f_loc z := by
    have hecc : ∀ᵐ z : ℂ ∂volume.restrict B,
        ‖Complex.planarWirtingerDerivBar f_loc z‖ ≤
          Complex.beltramiEccentricity K * ‖Complex.planarWirtingerDeriv f_loc z‖ :=
      ae_restrict_of_ae_restrict_of_subset hB hqr.2.2.2.2.2.2
    filter_upwards [hecc, ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hzB
    have hzB' : z ∈ B := hzB
    dsimp [ν]
    rw [Set.indicator_of_mem hzB', Complex.beltramiCoeff_apply]
    by_cases hp : Complex.planarWirtingerDeriv f_loc z = 0
    · rw [hp, norm_zero, mul_zero] at hz
      simp [norm_le_zero_iff.mp hz, hp]
    · exact (div_mul_cancel₀ _ hp).symm
  let F := Complex.AhlforsBers.principalBeltramiHomeomorph hp2 hR hν hsupp hcontr
  refine ⟨F, Complex.AhlforsBers.stoilow_local_differentiableOn_comp_symm hp2 hR hν hsupp hcontr
    (hqr.2.1.mono hB) (hqr.2.2.1.mono hB) (hqr.2.2.2.1.mono_set hB)
    (ae_restrict_of_ae_restrict_of_subset hB hqr.2.2.2.2.1) hbel⟩

private lemma eventuallyConst_ball_of_isKQuasiregularOn {K : ℝ} {U : Set ℂ} {f_loc : ℂ → ℂ}
    {u₀ u : ℂ} {r : ℝ} (hB : Metric.ball u₀ r ⊆ U) (hqr : Complex.IsKQuasiregularOn K f_loc U)
    (hu : u ∈ Metric.ball u₀ r) (hconst : EventuallyConst f_loc (𝓝 u)) :
    ∀ v ∈ Metric.ball u₀ r, f_loc v = f_loc u := by
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.mp hu)
  obtain ⟨F, hdiff⟩ := exists_homeomorph_differentiableOn_ball_of_isKQuasiregularOn hr hB hqr
  have hFB_open : IsOpen (F '' Metric.ball u₀ r) := F.isOpenMap _ Metric.isOpen_ball
  have hFB_pre : IsPreconnected (F '' Metric.ball u₀ r) :=
    (Metric.isPreconnected_ball).image F F.continuous.continuousOn
  have hana : AnalyticOnNhd ℂ (f_loc ∘ F.symm) (F '' Metric.ball u₀ r) :=
    hdiff.analyticOnNhd hFB_open
  obtain ⟨c, hc⟩ := hconst.eventuallyEq_const
  have hc_eq : c = f_loc u := hc.eq_of_nhds.symm
  have hcomp_ev : (f_loc ∘ F.symm) =ᶠ[𝓝 (F u)] fun _ ↦ c := by
    have ht : Tendsto F.symm (𝓝 (F u)) (𝓝 u) := by
      simpa only [F.symm_apply_apply] using F.symm.continuous.tendsto (F u)
    exact ht.eventually hc
  have heqOn := hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hFB_pre
    ⟨u, hu, rfl⟩ hcomp_ev
  intro v hv
  have hfv := heqOn ⟨v, hv, rfl⟩
  simpa [Function.comp_apply, F.symm_apply_apply, hc_eq] using hfv

/-- Any locally nonconstant planar $K$-quasiregular map on an open set $U \subseteq \mathbb{C}$
is locally a complex power map $w \mapsto w^e$ ($e \ge 1$) around each non-locally-constant
point $u \in U$. -/
theorem isLocalPowerAt_of_isKQuasiregularOn_nonconst {K : ℝ} {U : Set ℂ} {f_loc : ℂ → ℂ} {u : ℂ}
    (hU : IsOpen U) (hqr : Complex.IsKQuasiregularOn K f_loc U) (hu : u ∈ U)
    (hne : ¬ EventuallyConst f_loc (𝓝 u)) :
    ∃ e : ℕ, 1 ≤ e ∧ IsLocalPowerAt f_loc u e := by
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp hU u hu
  obtain ⟨F, hdiff⟩ := exists_homeomorph_differentiableOn_ball_of_isKQuasiregularOn hr hB hqr
  have hFB_open : IsOpen (F '' Metric.ball u r) := F.isOpenMap _ Metric.isOpen_ball
  have hFu_mem : F u ∈ F '' Metric.ball u r := ⟨u, Metric.mem_ball_self hr, rfl⟩
  have hmdiff : ∀ᶠ w in 𝓝 (F u), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f_loc ∘ F.symm) w := by
    filter_upwards [hFB_open.mem_nhds hFu_mem] with w hw
    exact (hdiff.differentiableAt (hFB_open.mem_nhds hw)).mdifferentiableAt
  have hne_g : ¬ EventuallyConst (f_loc ∘ F.symm) (𝓝 (F u)) := by
    intro hcon
    have hcomp : EventuallyConst ((f_loc ∘ F.symm) ∘ F) (𝓝 u) :=
      hcon.comp_tendsto (F.continuous.tendsto u)
    exact hne (by simpa only [Function.comp_def, F.symm_apply_apply] using hcomp)
  have hpow_g := TauCeti.RiemannSurface.isLocalPowerAt_localMultiplicity hmdiff hne_g
  have hpow_f : IsLocalPowerAt f_loc u
      (TauCeti.RiemannSurface.localMultiplicity (f_loc ∘ F.symm) (F u)) := by
    have hcomp := hpow_g.comp_homeomorph F
    simpa only [Function.comp_def, F.symm_apply_apply] using hcomp
  exact ⟨_, Nat.pos_of_ne_zero hpow_f.ne_zero, hpow_f⟩

/-- Ball-nonconstancy variant of `isLocalPowerAt_of_isKQuasiregularOn_nonconst`: if a
$K$-quasiregular map on an open set $U \subseteq \mathbb{C}$ is not constant on an open ball
$B(u_0, r) \subseteq U$, then it is locally a power map at every point of $B(u_0, r)$. -/
theorem isLocalPowerAt_ball_of_isKQuasiregularOn_nonconst {K : ℝ} {U : Set ℂ} {f_loc : ℂ → ℂ}
    {u₀ : ℂ} {r : ℝ} (hB : Metric.ball u₀ r ⊆ U) (hqr : Complex.IsKQuasiregularOn K f_loc U)
    (hne : ∃ u₁ ∈ Metric.ball u₀ r, f_loc u₁ ≠ f_loc u₀) :
    ∀ u ∈ Metric.ball u₀ r, ∃ e : ℕ, 1 ≤ e ∧ IsLocalPowerAt f_loc u e := by
  intro u hu
  have hne_u : ¬ EventuallyConst f_loc (𝓝 u) := by
    intro hcon
    obtain ⟨u₁, hu₁, hne₁⟩ := hne
    have h1 := eventuallyConst_ball_of_isKQuasiregularOn hB hqr hu hcon u₁ hu₁
    have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.mp hu)
    have h0 := eventuallyConst_ball_of_isKQuasiregularOn hB hqr hu hcon u₀
      (Metric.mem_ball_self hr)
    exact hne₁ (h1.trans h0.symm)
  exact isLocalPowerAt_of_isKQuasiregularOn_nonconst Metric.isOpen_ball
    ⟨hqr.1, hqr.2.1.mono hB, hqr.2.2.1.mono hB, hqr.2.2.2.1.mono_set hB,
      ae_restrict_of_ae_restrict_of_subset hB hqr.2.2.2.2.1,
      ae_restrict_of_ae_restrict_of_subset hB hqr.2.2.2.2.2.1,
      ae_restrict_of_ae_restrict_of_subset hB hqr.2.2.2.2.2.2⟩ hu hne_u

private lemma exists_sphere_chart_model {K : ℝ} {D₁ D₂ : Set (OnePoint ℂ)}
    (hD₂ : IsOpen D₂) {f : ↥D₁ → ↥D₂} (hf_qr : IsQuasiregularOnSphere K D₁ D₂ f) (z : ↥D₁) :
    ∃ (φ₀ : OpenPartialHomeomorph ↥D₁ ℂ) (ψ₀ : OpenPartialHomeomorph ↥D₂ ℂ)
      (U' : Set ℂ) (f_loc : ℂ → ℂ),
      z ∈ φ₀.source ∧ φ₀.target = U' ∧ IsOpen U' ∧ Complex.IsKQuasiregularOn K f_loc U' ∧
      (∀ x ∈ φ₀.source, f x ∈ ψ₀.source ∧ ψ₀ (f x) = f_loc (φ₀ x)) ∧
      ∀ x ∈ φ₀.source, EventuallyConst f (𝓝 x) ↔ EventuallyConst f_loc (𝓝 (φ₀ x)) := by
  classical
  have : Nonempty ↥D₂ := ⟨f z⟩
  let iD₂ := hD₂.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  obtain ⟨χ₁, χ₂, U, f_loc, _, _, hz₁, _, hUo, hu₀, hmaps, heq_loc, hqr⟩ := hf_qr.2.2 z
  let U' : Set ℂ := U ∩ χ₁.target
  have hU'o : IsOpen U' := hUo.inter χ₁.open_target
  have hU'_sub : U' ⊆ U := inter_subset_left
  let φ₀ : OpenPartialHomeomorph ↥D₁ ℂ :=
    { toFun := fun x ↦ χ₁ x.1
      invFun := fun u ↦ if hu : u ∈ U' then ⟨χ₁.symm u, (hmaps hu.1).2⟩ else z
      source := {x : ↥D₁ | x.1 ∈ χ₁.source ∧ χ₁ x.1 ∈ U'}
      target := U'
      map_source' := fun _ hx ↦ hx.2
      map_target' := fun u hu ↦ by
        simp only [hu, ↓reduceDIte]
        exact ⟨(hmaps hu.1).1, by rwa [χ₁.right_inv hu.2]⟩
      left_inv' := fun x hx ↦ by
        simp only [hx.2, ↓reduceDIte]
        exact Subtype.ext (χ₁.left_inv hx.1)
      right_inv' := fun u hu ↦ by
        simp only [hu, ↓reduceDIte]
        exact χ₁.right_inv hu.2
      open_source := (χ₁.isOpen_inter_preimage hU'o).preimage continuous_subtype_val
      open_target := hU'o
      continuousOn_toFun :=
        χ₁.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx ↦ hx.1
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_induced_rng.mpr ?_
        have hfun : Subtype.val ∘ U'.domRestrict (fun v ↦
            if hv : v ∈ U' then (⟨χ₁.symm v, (hmaps hv.1).2⟩ : ↥D₁) else z) =
            fun u : ↥U' ↦ χ₁.symm u.1 := funext fun u ↦ by
          change (if hv : u.1 ∈ U' then (⟨χ₁.symm u.1, (hmaps hv.1).2⟩ : ↥D₁) else z).1 = _
          simp only [u.2, ↓reduceDIte]
        rw [hfun]
        exact continuousOn_iff_continuous_domRestrict.mp
          (χ₁.symm.continuousOn.mono inter_subset_right) }
  let ψ₀ : OpenPartialHomeomorph ↥D₂ ℂ := iD₂.trans χ₂
  have hmodel : ∀ x ∈ φ₀.source, f x ∈ ψ₀.source ∧ ψ₀ (f x) = f_loc (φ₀ x) := by
    intro x hx
    have huU : χ₁ x.1 ∈ U := hx.2.1
    obtain ⟨hD, hfx₂, hfeq⟩ := heq_loc (χ₁ x.1) huU
    have hx_eq : (⟨χ₁.symm (χ₁ x.1), hD⟩ : ↥D₁) = x := Subtype.ext (χ₁.left_inv hx.1)
    rw [hx_eq] at hfx₂ hfeq
    refine ⟨⟨trivial, hfx₂⟩, ?_⟩
    change χ₂ (f x).1 = f_loc (χ₁ x.1)
    exact hfeq.symm
  have hqr' : Complex.IsKQuasiregularOn K f_loc U' :=
    ⟨hqr.1, hqr.2.1.mono hU'_sub, hqr.2.2.1.mono hU'_sub, hqr.2.2.2.1.mono_set hU'_sub,
      ae_restrict_of_ae_restrict_of_subset hU'_sub hqr.2.2.2.2.1,
      ae_restrict_of_ae_restrict_of_subset hU'_sub hqr.2.2.2.2.2.1,
      ae_restrict_of_ae_restrict_of_subset hU'_sub hqr.2.2.2.2.2.2⟩
  refine ⟨φ₀, ψ₀, U', f_loc, ⟨hz₁, hu₀, χ₁.map_source hz₁⟩, rfl, hU'o, hqr', hmodel,
    fun x hx ↦ ⟨fun hcon ↦ ?_, fun hcon ↦ ?_⟩⟩
  · obtain ⟨y₀, hy₀⟩ := hcon.eventuallyEq_const
    have hcont : ContinuousAt φ₀.symm (φ₀ x) := φ₀.continuousAt_symm (φ₀.map_source hx)
    have htend : Tendsto φ₀.symm (𝓝 (φ₀ x)) (𝓝 x) := by
      simpa only [φ₀.left_inv hx] using hcont.tendsto
    have hmem : ∀ᶠ u in 𝓝 (φ₀ x), u ∈ U' ∧ f (φ₀.symm u) = y₀ :=
      Filter.Eventually.and (hU'o.mem_nhds (φ₀.map_source hx)) (htend.eventually hy₀)
    refine eventuallyConst_iff_exists_eventuallyEq.mpr ⟨ψ₀ y₀, ?_⟩
    filter_upwards [hmem] with u ⟨huU', hfu⟩
    have hsrc : φ₀.symm u ∈ φ₀.source := φ₀.map_target huU'
    have h1 := (hmodel _ hsrc).2
    rw [φ₀.right_inv huU', hfu] at h1
    exact h1.symm
  · obtain ⟨w₀, hw₀⟩ := hcon.eventuallyEq_const
    have htend : Tendsto φ₀ (𝓝 x) (𝓝 (φ₀ x)) := (φ₀.continuousAt hx).tendsto
    have hmem : ∀ᶠ x' in 𝓝 x, x' ∈ φ₀.source ∧ f_loc (φ₀ x') = w₀ :=
      Filter.Eventually.and (φ₀.open_source.mem_nhds hx) (htend.eventually hw₀)
    refine eventuallyConst_iff_exists_eventuallyEq.mpr ⟨ψ₀.symm w₀, ?_⟩
    filter_upwards [hmem] with x' ⟨hx', hfw⟩
    obtain ⟨hfx'ψ, hfeq⟩ := hmodel x' hx'
    rw [← hfw, ← hfeq, ψ₀.left_inv hfx'ψ]

/-- Every surjective $K$-quasiregular map between finite-Jordan-boundary domains on
$\mathbb{C}_\infty$ is nowhere locally constant and is locally a complex power map $w \mapsto w^e$
($e \ge 1$) at every point of its domain. -/
theorem isLocalPowerAt_of_isQuasiregularOnSphere {K : ℝ} {D₁ D₂ : Set (OnePoint ℂ)}
    {d₁ d₂ : ℕ} (hD₁ : IsFiniteJordanDomain D₁ d₁) (hD₂ : IsFiniteJordanDomain D₂ d₂)
    {f : ↥D₁ → ↥D₂} (hf_qr : IsQuasiregularOnSphere K D₁ D₂ f)
    (hf_surj : Function.Surjective f) (z₀ : ↥D₁) :
    ∃ e : ℕ, 1 ≤ e ∧ IsLocalPowerAt f z₀ e := by
  have _ : Nonempty ↥D₂ := hD₂.nonempty.to_subtype
  let S : Set ↥D₁ := {z : ↥D₁ | EventuallyConst f (𝓝 z)}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨y, hy⟩ := (hz : EventuallyConst f (𝓝 z)).eventuallyEq_const
    obtain ⟨V, hVy, hVo, hVz⟩ := eventually_nhds_iff.mp hy
    refine mem_nhds_iff.mpr ⟨V, fun w hwV ↦ ?_, hVo, hVz⟩
    exact eventuallyConst_iff_exists_eventuallyEq.mpr
      ⟨y, Filter.eventually_of_mem (hVo.mem_nhds hwV) hVy⟩
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨φ₀, ψ₀, U', f_loc, hz_φ₀, hφ₀_tgt, hU'o, hqr', _, h_equiv⟩ :=
      exists_sphere_chart_model hD₂.isOpen hf_qr z
    obtain ⟨r, hr_pos, hBr⟩ := Metric.isOpen_iff.mp hU'o (φ₀ z) (hφ₀_tgt ▸ φ₀.map_source hz_φ₀)
    let V : Set ↥D₁ := φ₀.source ∩ φ₀ ⁻¹' Metric.ball (φ₀ z) r
    have hVo : IsOpen V := φ₀.isOpen_inter_preimage Metric.isOpen_ball
    have hzV : z ∈ V := ⟨hz_φ₀, Metric.mem_ball_self hr_pos⟩
    refine mem_nhds_iff.mpr ⟨V, fun w hwV hwS ↦ hz ?_, hVo, hzV⟩
    have hw_floc : EventuallyConst f_loc (𝓝 (φ₀ w)) := (h_equiv w hwV.1).mp hwS
    have hconst_ball :=
      eventuallyConst_ball_of_isKQuasiregularOn hBr hqr' hwV.2 hw_floc
    have hball_nhd : ∀ᶠ u in 𝓝 (φ₀ z), f_loc u = f_loc (φ₀ w) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds (φ₀ z) hr_pos) hconst_ball
    exact (h_equiv z hz_φ₀).mpr (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨_, hball_nhd⟩)
  have _ : PreconnectedSpace ↥D₁ :=
    isPreconnected_iff_preconnectedSpace.mp hD₁.isConnected.isPreconnected
  have hS_eq : S = ∅ := by
    rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with h | h_univ
    · exact h
    · exfalso
      let y₀ : ↥D₂ := f z₀
      let C : Set ↥D₁ := {z : ↥D₁ | f z = y₀}
      have hC_closed : IsClosed C := isClosed_singleton.preimage hf_qr.2.1
      have hC_open : IsOpen C := by
        rw [isOpen_iff_mem_nhds]
        intro z hz
        have hcon : EventuallyConst f (𝓝 z) := by
          change z ∈ S; rw [h_univ]; trivial
        obtain ⟨y, hy⟩ := hcon.eventuallyEq_const
        have hy_eq : y = y₀ := (hy.eq_of_nhds).symm.trans hz
        filter_upwards [hy] with w hw
        exact hw.trans hy_eq
      have hC_univ : C = Set.univ :=
        IsClopen.eq_univ ⟨hC_closed, hC_open⟩ ⟨z₀, rfl⟩
      have hsub : Subsingleton ↥D₂ := ⟨fun y₁ y₂ ↦ by
        obtain ⟨x₁, rfl⟩ := hf_surj y₁
        obtain ⟨x₂, rfl⟩ := hf_surj y₂
        have hx₁ : x₁ ∈ C := hC_univ ▸ trivial
        have hx₂ : x₂ ∈ C := hC_univ ▸ trivial
        exact hx₁.trans hx₂.symm⟩
      obtain ⟨S_fin, hS_fin, _, ⟨e⟩⟩ := hD₂.exists_homeomorph_compl_finite
      have huniv_inf : (Set.univ : Set (OnePoint ℂ)).Infinite :=
        Set.infinite_univ_iff.mpr (Infinite.of_injective OnePoint.some OnePoint.coe_injective)
      have hcompl_inf : (S_finᶜ : Set (OnePoint ℂ)).Infinite := by
        rw [Set.compl_eq_univ_sdiff]
        exact huniv_inf.sdiff hS_fin
      have _ : Infinite ↥S_finᶜ := hcompl_inf.to_subtype
      have _ : Infinite ↥D₂ := Infinite.of_injective e.symm e.symm.injective
      exact false_of_nontrivial_of_subsingleton ↥D₂
  obtain ⟨φ₀, ψ₀, U', f_loc, hz₀_φ₀, hφ₀_tgt, hU'o, hqr', hmodel, h_equiv⟩ :=
    exists_sphere_chart_model hD₂.isOpen hf_qr z₀
  have hne_f : ¬ EventuallyConst f (𝓝 z₀) := by
    intro hcon; have hzS : z₀ ∈ S := hcon; rw [hS_eq] at hzS; exact hzS
  have hne_loc : ¬ EventuallyConst f_loc (𝓝 (φ₀ z₀)) := by
    intro hcon; exact hne_f ((h_equiv z₀ hz₀_φ₀).mpr hcon)
  obtain ⟨e, he_pos, hpow_loc⟩ := isLocalPowerAt_of_isKQuasiregularOn_nonconst
    hU'o hqr' (hφ₀_tgt ▸ φ₀.map_source hz₀_φ₀) hne_loc
  rw [isLocalPowerAt_iff] at hpow_loc
  obtain ⟨φ₁, ψ₁, hz₁_φ₁, hmaps₁, hφ₁0, hψ₁0, hpow₁⟩ := hpow_loc
  refine ⟨e, he_pos, ?_⟩
  rw [isLocalPowerAt_iff]
  refine ⟨φ₀.trans φ₁, ψ₀.trans ψ₁, ⟨hz₀_φ₀, hz₁_φ₁⟩, fun x hx ↦ ?_, ?_, ?_, fun v hv ↦ ?_⟩
  · refine ⟨(hmodel x hx.1).1, ?_⟩
    change ψ₀ (f x) ∈ ψ₁.source
    rw [(hmodel x hx.1).2]
    exact hmaps₁ hx.2
  · simp [OpenPartialHomeomorph.trans_apply, hφ₁0]
  · simp [OpenPartialHomeomorph.trans_apply, (hmodel z₀ hz₀_φ₀).2, hψ₁0]
  · have hv_tgt : v ∈ φ₁.target ∩ φ₁.symm ⁻¹' φ₀.target := hv
    have hφu_src : φ₀.symm (φ₁.symm v) ∈ φ₀.source := φ₀.map_target hv_tgt.2
    change ψ₁ (ψ₀ (f (φ₀.symm (φ₁.symm v)))) = v ^ e
    rw [(hmodel _ hφu_src).2, φ₀.right_inv hv_tgt.2]
    exact hpow₁ v hv_tgt.1

private lemma localDegreeAt_eq_one_of_isLocalPowerAt_ne {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {e : ℕ} {z : X}
    (he : 1 ≤ e) (φ : OpenPartialHomeomorph X ℂ) (ψ : OpenPartialHomeomorph Y ℂ)
    (hzφ : z ∈ φ.source) (hmaps : MapsTo f φ.source ψ.source) (hφz : φ z = 0)
    (hpow : ∀ u ∈ φ.target, ψ (f (φ.symm u)) = u ^ e) :
    ∀ x ∈ φ.source, x ≠ z → Topology.localDegreeAt f x = 1 := by
  intro x hx hxz
  let u₀ : ℂ := φ x
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hxz (φ.injOn hx hzφ (h0.trans hφz.symm))
  have hderiv : HasStrictDerivAt (fun u : ℂ ↦ u ^ e) ((e : ℂ) * u₀ ^ (e - 1)) u₀ :=
    hasStrictDerivAt_pow e u₀
  have hderiv_ne : (e : ℂ) * u₀ ^ (e - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt he)) (pow_ne_zero _ hu₀_ne)
  let hloc := (hderiv.hasStrictFDerivAt_equiv hderiv_ne).toOpenPartialHomeomorph (fun u ↦ u ^ e)
  have hu₀_src : u₀ ∈ hloc.source :=
    (hderiv.hasStrictFDerivAt_equiv hderiv_ne).mem_toOpenPartialHomeomorph_source
  let sh := (Homeomorph.subRight (u₀ ^ e)).toOpenPartialHomeomorph
  have hpow1 : IsLocalPowerAt f x 1 := by
    rw [isLocalPowerAt_iff]
    refine ⟨(φ.trans hloc).trans sh, ψ.trans sh, ⟨⟨hx, hu₀_src⟩, trivial⟩,
      fun y hy ↦ ⟨hmaps hy.1.1, trivial⟩, ?_, ?_, fun v hv ↦ ?_⟩
    · change hloc (φ x) - u₀ ^ e = 0
      change hloc u₀ - u₀ ^ e = 0
      rw [(hderiv.hasStrictFDerivAt_equiv hderiv_ne).toOpenPartialHomeomorph_coe]
      simp
    · change ψ (f x) - u₀ ^ e = 0
      have h1 := hpow u₀ (φ.map_source hx)
      rw [φ.left_inv hx] at h1
      rw [h1, sub_self]
    · have hv1 : v + u₀ ^ e ∈ hloc.target ∩ hloc.symm ⁻¹' φ.target := hv.2
      have h_symm_mem : hloc.symm (v + u₀ ^ e) ∈ φ.target := hv1.2
      have h_coe : hloc (hloc.symm (v + u₀ ^ e)) = (hloc.symm (v + u₀ ^ e)) ^ e :=
        congrFun (hderiv.hasStrictFDerivAt_equiv hderiv_ne).toOpenPartialHomeomorph_coe _
      have h_r : hloc (hloc.symm (v + u₀ ^ e)) = v + u₀ ^ e := hloc.right_inv hv1.1
      change ψ (f (φ.symm (hloc.symm (v + u₀ ^ e)))) - u₀ ^ e = v ^ 1
      rw [hpow _ h_symm_mem, ← h_coe, h_r, add_sub_cancel_right, pow_one]
  exact Topology.localDegreeAt_eq_of_isLocalPowerAt hpow1

/-- Properness of a surjective spherical $K$-quasiregular map between finite-Jordan-boundary
domains yields finite preimage fibers and a constant total preimage degree $d \ge 1$. -/
theorem finite_preimage_and_const_degree_of_isQuasiregularOnSphere
    {K : ℝ} {D₁ D₂ : Set (OnePoint ℂ)} {d₁ d₂ : ℕ}
    (hD₁ : IsFiniteJordanDomain D₁ d₁) (hD₂ : IsFiniteJordanDomain D₂ d₂)
    {f : ↥D₁ → ↥D₂} (hf_qr : IsQuasiregularOnSphere K D₁ D₂ f)
    (hf_prop : IsProperMap f) (hf_surj : Function.Surjective f) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ hfin : ∀ w : ↥D₂, (f ⁻¹' {w}).Finite,
      ∀ w : ↥D₂, ∑ z ∈ (hfin w).toFinset, Topology.localDegreeAt f z = d := by
  classical
  have hpow : ∀ z : ↥D₁, ∃ e : ℕ, 1 ≤ e ∧ IsLocalPowerAt f z e :=
    isLocalPowerAt_of_isQuasiregularOnSphere hD₁ hD₂ hf_qr hf_surj
  have hfin : ∀ w : ↥D₂, (f ⁻¹' {w}).Finite := by
    intro w
    refine (hf_prop.isCompact_preimage isCompact_singleton).finite (isDiscrete_iff_nhdsNE.mpr ?_)
    intro z hz
    rw [Filter.inf_principal_eq_bot]
    obtain ⟨e, _, he⟩ := hpow z
    filter_upwards [he.eventually_ne] with z' hz' hmem
    exact hz' (hmem.trans hz.symm)
  let degFun (w : ↥D₂) : ℕ := ∑ z ∈ (hfin w).toFinset, Topology.localDegreeAt f z
  have hdeg_open : ∀ d : ℕ, IsOpen {w : ↥D₂ | degFun w = d} := by
    intro d
    rw [isOpen_iff_mem_nhds]
    rintro w₀ (rfl : degFun w₀ = d)
    let S₀ : Finset ↥D₁ := (hfin w₀).toFinset
    have hdisj_sep : ∃ W : ↥D₁ → Set ↥D₁,
        (∀ z ∈ S₀, IsOpen (W z) ∧ z ∈ W z) ∧
        ∀ z₁ ∈ S₀, ∀ z₂ ∈ S₀, z₁ ≠ z₂ → Disjoint (W z₁) (W z₂) := by
      have hpair : ∀ a b : ↥D₁, a ≠ b →
          ∃ U V : Set ↥D₁, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ Disjoint U V :=
        fun a b hab ↦ t2_separation hab
      let P : ↥D₁ → ↥D₁ → Set ↥D₁ := fun a b ↦
        if h : a ≠ b then (hpair a b h).choose else Set.univ
      let Q : ↥D₁ → ↥D₁ → Set ↥D₁ := fun a b ↦
        if h : a ≠ b then (hpair a b h).choose_spec.choose else Set.univ
      have hPQ : ∀ a b (h : a ≠ b),
          IsOpen (P a b) ∧ IsOpen (Q a b) ∧ a ∈ P a b ∧ b ∈ Q a b ∧ Disjoint (P a b) (Q a b) := by
        intro a b h
        dsimp [P, Q]
        simp only [h]
        exact (hpair a b h).choose_spec.choose_spec
      let W : ↥D₁ → Set ↥D₁ := fun z ↦
        ⋂ z' ∈ S₀.erase z, P z z' ∩ Q z' z
      refine ⟨W, fun z _ ↦ ⟨isOpen_biInter_finset fun z' hz' ↦
          (hPQ z z' (Finset.ne_of_mem_erase hz').symm).1.inter
            (hPQ z' z (Finset.ne_of_mem_erase hz')).2.1,
        mem_iInter₂.mpr fun z' hz' ↦
          ⟨(hPQ z z' (Finset.ne_of_mem_erase hz').symm).2.2.1,
           (hPQ z' z (Finset.ne_of_mem_erase hz')).2.2.2.1⟩⟩,
        fun z₁ hz₁ z₂ hz₂ hne ↦ ?_⟩
      refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      have hxP : x ∈ P z₁ z₂ := (mem_iInter₂.mp hx₁ z₂ (Finset.mem_erase.mpr ⟨hne.symm, hz₂⟩)).1
      have hxQ : x ∈ Q z₁ z₂ := (mem_iInter₂.mp hx₂ z₁ (Finset.mem_erase.mpr ⟨hne, hz₁⟩)).2
      exact disjoint_left.mp (hPQ z₁ z₂ hne).2.2.2.2 hxP hxQ
    obtain ⟨W, hW_spec, hW_disj⟩ := hdisj_sep
    have hV_ex : ∀ z : ↥D₁, ∃ V : Set ↥D₁, z ∈ S₀ →
        IsOpen V ∧ z ∈ V ∧ V ⊆ W z ∧
        (∀ᶠ y in 𝓝[≠] w₀, (V ∩ f ⁻¹' {y}).ncard = Topology.localDegreeAt f z) ∧
        (∀ x ∈ V, x ≠ z → Topology.localDegreeAt f x = 1) := by
      intro z
      by_cases hz : z ∈ S₀
      · obtain ⟨e, _, he⟩ := hpow z
        have hloc_z : IsLocalPowerAt f z (Topology.localDegreeAt f z) :=
          Topology.isLocalPowerAt_localDegreeAt ⟨e, he⟩
        obtain ⟨φ, ψ, hzφ, hmaps, hφz, _, hpow_eq⟩ := isLocalPowerAt_iff.mp hloc_z
        let V' : Set ↥D₁ := φ.source ∩ W z
        have hV'o : IsOpen V' := φ.open_source.inter (hW_spec z hz).1
        obtain ⟨V, hVV', hVo, hzV, hnc⟩ :=
          hloc_z.exists_ncard_inter_preimage_eq (hV'o.mem_nhds ⟨hzφ, (hW_spec z hz).2⟩)
        have hfz : f z = w₀ := (hfin w₀).mem_toFinset.mp hz
        rw [hfz] at hnc
        refine ⟨V, fun _ ↦ ⟨hVo, hzV, hVV'.trans inter_subset_right, hnc, fun x hx hxz ↦ ?_⟩⟩
        exact localDegreeAt_eq_one_of_isLocalPowerAt_ne
          (Topology.localDegreeAt_pos ⟨e, he⟩) φ ψ hzφ hmaps hφz hpow_eq x
          (hVV' hx).1 hxz
      · exact ⟨∅, fun h ↦ absurd h hz⟩
    choose V hV_spec using hV_ex
    let U_rest : Set ↥D₁ := (⋃ z ∈ S₀, V z)ᶜ
    have hU_closed : IsClosed U_rest :=
      (isOpen_biUnion fun z hz ↦ (hV_spec z hz).1).isClosed_compl
    have hf_rest_closed : IsClosed (f '' U_rest) :=
      hf_prop.isClosedMap U_rest hU_closed
    have hw₀_not : w₀ ∉ f '' U_rest := by
      rintro ⟨x, hxU, hfx⟩
      have hxS : x ∈ S₀ := (hfin w₀).mem_toFinset.mpr hfx
      exact hxU (mem_biUnion hxS (hV_spec x hxS).2.1)
    let N₀ : Set ↥D₂ := (f '' U_rest)ᶜ
    have hN₀_open : IsOpen N₀ := hf_rest_closed.isOpen_compl
    have hw₀_N₀ : w₀ ∈ N₀ := hw₀_not
    have hN_z : ∀ z ∈ S₀, ∀ᶠ y in 𝓝 w₀,
        y ≠ w₀ → (V z ∩ f ⁻¹' {y}).ncard = Topology.localDegreeAt f z := fun z hz ↦
      eventually_nhdsWithin_iff.mp (hV_spec z hz).2.2.2.1
    have hN_all : ∀ᶠ y in 𝓝 w₀,
        y ∈ N₀ ∧ ∀ z ∈ S₀, y ≠ w₀ → (V z ∩ f ⁻¹' {y}).ncard = Topology.localDegreeAt f z :=
      Filter.Eventually.and (hN₀_open.mem_nhds hw₀_N₀) ((Filter.eventually_all_finset S₀).mpr hN_z)
    filter_upwards [hN_all] with y ⟨hyN₀, hy_nc⟩
    rcases eq_or_ne y w₀ with rfl | hy_ne
    · rfl
    · have hpre_sub : f ⁻¹' {y} ⊆ ⋃ z ∈ S₀, V z := by
        intro x hfx
        by_contra hnot
        exact hyN₀ ⟨x, hnot, hfx⟩
      have hpre_eq : f ⁻¹' {y} = ⋃ z ∈ S₀, (V z ∩ f ⁻¹' {y}) := by
        ext x; constructor
        · intro hx
          obtain ⟨z, hzS, hzV_x⟩ := mem_iUnion₂.mp (hpre_sub hx)
          exact mem_iUnion₂.mpr ⟨z, hzS, hzV_x, hx⟩
        · intro hx
          obtain ⟨_, _, _, hfx⟩ := mem_iUnion₂.mp hx
          exact hfx
      have hdeg_eq_one : ∀ x ∈ f ⁻¹' {y}, Topology.localDegreeAt f x = 1 := by
        intro x hx
        obtain ⟨z, hzS, hxV⟩ := mem_iUnion₂.mp (hpre_sub hx)
        have hxz : x ≠ z := by
          rintro rfl
          have hfxw : f x = w₀ := (hfin w₀).mem_toFinset.mp hzS
          exact hy_ne ((hx : f x = y).symm.trans hfxw)
        exact (hV_spec z hzS).2.2.2.2 x hxV hxz
      have hpart_disj : (S₀ : Set ↥D₁).PairwiseDisjoint (fun z ↦ V z ∩ f ⁻¹' {y}) := by
        intro z₁ hz₁ z₂ hz₂ hne
        exact (hW_disj z₁ hz₁ z₂ hz₂ hne).mono
          (inter_subset_left.trans (hV_spec z₁ hz₁).2.2.1)
          (inter_subset_left.trans (hV_spec z₂ hz₂).2.2.1)
      have hdeg_sum : degFun y = (hfin y).toFinset.card := by
        dsimp [degFun]
        have h1 : ∑ x ∈ (hfin y).toFinset, Topology.localDegreeAt f x =
            ∑ _x ∈ (hfin y).toFinset, 1 := Finset.sum_congr rfl fun x hx ↦
          hdeg_eq_one x ((hfin y).mem_toFinset.mp hx)
        rw [h1, Finset.sum_const, smul_eq_mul, mul_one]
      have hfin_int : ∀ z ∈ S₀, (V z ∩ f ⁻¹' {y}).Finite :=
        fun z _ ↦ (hfin y).subset inter_subset_right
      let F_z : {z : ↥D₁ // z ∈ S₀} → Finset ↥D₁ := fun z ↦ (hfin_int z.1 z.2).toFinset
      have hbi : (hfin y).toFinset = S₀.attach.biUnion F_z := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, (hfin y).mem_toFinset]
        constructor
        · intro hx
          obtain ⟨z, hzS, hxV⟩ := mem_iUnion₂.mp (hpre_sub hx)
          exact ⟨⟨z, hzS⟩, (hfin_int z hzS).mem_toFinset.mpr ⟨hxV, hx⟩⟩
        · rintro ⟨⟨z, hzS⟩, hmem⟩
          exact ((hfin_int z hzS).mem_toFinset.mp hmem).2
      have hdisj_fin : (S₀.attach : Set {z : ↥D₁ // z ∈ S₀}).PairwiseDisjoint F_z := by
        intro z₁ _ z₂ _ hne
        change Disjoint (F_z z₁) (F_z z₂)
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        dsimp only [F_z] at hx₁ hx₂
        rw [(hfin_int z₁.1 z₁.2).mem_toFinset] at hx₁
        rw [(hfin_int z₂.1 z₂.2).mem_toFinset] at hx₂
        exact disjoint_left.mp (hW_disj z₁.1 z₁.2 z₂.1 z₂.2 (mt Subtype.ext hne))
          ((hV_spec z₁.1 z₁.2).2.2.1 hx₁.1) ((hV_spec z₂.1 z₂.2).2.2.1 hx₂.1)
      rw [hdeg_sum, hbi, Finset.card_biUnion hdisj_fin]
      trans ∑ z ∈ S₀.attach, Topology.localDegreeAt f z.1
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [← hy_nc z.1 z.2 hy_ne]
        exact (Set.ncard_eq_toFinset_card _ (hfin_int z.1 z.2)).symm
      · exact Finset.sum_attach S₀ (fun z ↦ Topology.localDegreeAt f z)
  obtain ⟨w₀⟩ := hD₂.nonempty.to_subtype
  have hclopen_w₀ : IsClopen {w : ↥D₂ | degFun w = degFun w₀} := by
    refine ⟨?_, hdeg_open (degFun w₀)⟩
    rw [← isOpen_compl_iff]
    have hcomp_eq : {w : ↥D₂ | degFun w = degFun w₀}ᶜ =
        ⋃ d ∈ ({degFun w₀}ᶜ : Set ℕ), {w : ↥D₂ | degFun w = d} := by
      ext w
      simp [eq_comm]
    rw [hcomp_eq]
    exact isOpen_biUnion fun d _ ↦ hdeg_open d
  have _ : PreconnectedSpace ↥D₂ :=
    isPreconnected_iff_preconnectedSpace.mp hD₂.isConnected.isPreconnected
  have heq_univ : {w : ↥D₂ | degFun w = degFun w₀} = Set.univ :=
    IsClopen.eq_univ hclopen_w₀ ⟨w₀, rfl⟩
  have hconst : ∀ w : ↥D₂, degFun w = degFun w₀ := fun w ↦ by
    change w ∈ {w : ↥D₂ | degFun w = degFun w₀}
    rw [heq_univ]; trivial
  have h1_le : 1 ≤ degFun w₀ := by
    obtain ⟨z₀, hz₀⟩ := hf_surj w₀
    have hz₀_S : z₀ ∈ (hfin w₀).toFinset := (hfin w₀).mem_toFinset.mpr hz₀
    obtain ⟨e₀, _, he₀⟩ := hpow z₀
    have hpos : 1 ≤ Topology.localDegreeAt f z₀ := Topology.localDegreeAt_pos ⟨e₀, he₀⟩
    have hle : Topology.localDegreeAt f z₀ ≤ degFun w₀ :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hz₀_S
    exact hpos.trans hle
  exact ⟨degFun w₀, h1_le, hfin, hconst⟩

/-- **Theorem 2.6** (`\label{thm:rh}`, `BF_greens.tex` lines 318–325):
Let $D_1, D_2 \subseteq \mathbb{C}_\infty$ be finite-Jordan-boundary domains with $d_1, d_2$
boundary components respectively, and let $f : D_1 \to D_2$ be a proper surjective spherical
$K$-quasiregular map with finitely many branch points. Then there exists $d \ge 1$ such that every
$w \in D_2$ has $d$ preimages counting multiplicity, and
$2 - d_1 = d(2 - d_2) - L$, where $L = \sum_{z} (\mathrm{deg}_f(z) - 1)$. -/
theorem riemannHurwitz_quasiregular
    {K : ℝ} {D₁ D₂ : Set (OnePoint ℂ)} {d₁ d₂ : ℕ}
    (hD₁ : IsFiniteJordanDomain D₁ d₁) (hD₂ : IsFiniteJordanDomain D₂ d₂)
    {f : ↥D₁ → ↥D₂} (hf_qr : IsQuasiregularOnSphere K D₁ D₂ f)
    (hf_prop : IsProperMap f) (hf_surj : Function.Surjective f)
    (hbranch : {z : ↥D₁ | 1 < Topology.localDegreeAt f z}.Finite) :
    ∃ (d : ℕ) (hfin : ∀ w : ↥D₂, (f ⁻¹' {w}).Finite),
      1 ≤ d ∧
      (∀ w : ↥D₂, ∑ z ∈ (hfin w).toFinset, Topology.localDegreeAt f z = d) ∧
      (2 : ℤ) - (d₁ : ℤ) =
        (d : ℤ) * (2 - (d₂ : ℤ)) -
          ((∑ z ∈ hbranch.toFinset, (Topology.localDegreeAt f z - 1) : ℕ) : ℤ) := by
  have hpow : ∀ z : ↥D₁, ∃ e : ℕ, IsLocalPowerAt f z e := fun z ↦
    let ⟨e, _, he⟩ := isLocalPowerAt_of_isQuasiregularOnSphere hD₁ hD₂ hf_qr hf_surj z
    ⟨e, he⟩
  obtain ⟨d, hd, hfin, hdeg⟩ :=
    finite_preimage_and_const_degree_of_isQuasiregularOnSphere hD₁ hD₂ hf_qr hf_prop hf_surj
  refine ⟨d, hfin, hd, hdeg, ?_⟩
  exact Topology.riemannHurwitz_jordanDomain hD₁ hD₂ hd hf_qr.2.1 hf_prop hf_surj
    hpow hfin hdeg hbranch

/-- Fixed-degree formulation of Theorem 2.6 (`\label{thm:rh}`). -/
theorem riemannHurwitz_quasiregular_of_degree
    {K : ℝ} {D₁ D₂ : Set (OnePoint ℂ)} {d₁ d₂ d : ℕ}
    (hD₁ : IsFiniteJordanDomain D₁ d₁) (hD₂ : IsFiniteJordanDomain D₂ d₂)
    {f : ↥D₁ → ↥D₂} (hf_qr : IsQuasiregularOnSphere K D₁ D₂ f)
    (hf_prop : IsProperMap f) (hf_surj : Function.Surjective f)
    (hfin : ∀ w : ↥D₂, (f ⁻¹' {w}).Finite)
    (hdeg : ∀ w : ↥D₂, ∑ z ∈ (hfin w).toFinset, Topology.localDegreeAt f z = d)
    (hbranch : {z : ↥D₁ | 1 < Topology.localDegreeAt f z}.Finite) :
    1 ≤ d ∧
    (2 : ℤ) - (d₁ : ℤ) =
      (d : ℤ) * (2 - (d₂ : ℤ)) -
        ((∑ z ∈ hbranch.toFinset, (Topology.localDegreeAt f z - 1) : ℕ) : ℤ) := by
  have hpow : ∀ z : ↥D₁, ∃ e : ℕ, IsLocalPowerAt f z e := fun z ↦
    let ⟨e, _, he⟩ := isLocalPowerAt_of_isQuasiregularOnSphere hD₁ hD₂ hf_qr hf_surj z
    ⟨e, he⟩
  have hd_pos : 1 ≤ d := by
    obtain ⟨w₀⟩ := hD₂.nonempty.to_subtype
    obtain ⟨z₀, hz₀⟩ := hf_surj w₀
    have hz₀_S : z₀ ∈ (hfin w₀).toFinset := (hfin w₀).mem_toFinset.mpr hz₀
    have h1 := Topology.localDegreeAt_pos (hpow z₀)
    have h2 : Topology.localDegreeAt f z₀ ≤ d :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hz₀_S).trans (hdeg w₀).le
    exact h1.trans h2
  exact ⟨hd_pos, Topology.riemannHurwitz_jordanDomain hD₁ hD₂ hd_pos hf_qr.2.1 hf_prop hf_surj
    hpow hfin hdeg hbranch⟩

private noncomputable def nonvacStretchCLM : ℂ →L[ℝ] ℂ :=
  (3 / 2 : ℂ) • ContinuousLinearMap.id ℝ ℂ +
    (1 / 2 : ℂ) • Complex.conjCLE.toContinuousLinearMap

private lemma nonvacStretchCLM_eq (z : ℂ) :
    nonvacStretchCLM z = (2 : ℝ) * z.re + Complex.I * z.im := by
  apply Complex.ext <;> simp [nonvacStretchCLM] <;> ring

private lemma nonvac_stretch_eq (z : ℂ) : stretchMap 2 0 z = nonvacStretchCLM z := by
  rw [stretchMap_apply, nonvacStretchCLM_eq]
  apply Complex.ext <;> simp <;> ring

private lemma nonvac_qrQuad_eq (z : ℂ) : qrQuad 2 0 0 z = (nonvacStretchCLM z) ^ 2 := by
  rw [qrQuad_apply, quadPoly_apply, add_zero, nonvac_stretch_eq]

private lemma nonvacStretchCLM_norm_ge (z : ℂ) : ‖z‖ ≤ ‖nonvacStretchCLM z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg z) (norm_nonneg (nonvacStretchCLM z)),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, nonvacStretchCLM_eq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.I_re, Complex.I_im, zero_mul, add_zero,
    Complex.add_im, Complex.mul_im, one_mul, zero_add]
  nlinarith [sq_nonneg z.re]

private lemma nonvacStretchCLM_norm_le (z : ℂ) : ‖nonvacStretchCLM z‖ ≤ 2 * ‖z‖ := by
  calc ‖nonvacStretchCLM z‖ = ‖(3 / 2 : ℂ) * z + (1 / 2 : ℂ) * starRingEnd ℂ z‖ := by
        simp [nonvacStretchCLM]
    _ ≤ ‖(3 / 2 : ℂ) * z‖ + ‖(1 / 2 : ℂ) * starRingEnd ℂ z‖ := norm_add_le _ _
    _ = (3 / 2) * ‖z‖ + (1 / 2) * ‖z‖ := by
        rw [norm_mul, norm_mul, Complex.norm_conj]; norm_num
    _ = 2 * ‖z‖ := by ring

private lemma nonvac_qrQuad_norm_ge (z : ℂ) : ‖z‖ ^ 2 ≤ ‖qrQuad 2 0 0 z‖ := by
  rw [nonvac_qrQuad_eq, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg z) (nonvacStretchCLM_norm_ge z) 2

private lemma nonvac_qrQuad_zero_iff (z : ℂ) : qrQuad 2 0 0 z = 0 ↔ z = 0 := by
  constructor
  · intro h0
    have hle := nonvac_qrQuad_norm_ge z
    rw [h0, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg z]) (norm_nonneg z))
  · rintro rfl; simp [qrQuad_apply, quadPoly_apply, stretchMap_apply]

private lemma nonvacStretchCLM_wirt (z : ℂ) :
    Complex.planarWirtingerDeriv nonvacStretchCLM z = 3 / 2 ∧
    Complex.planarWirtingerDerivBar nonvacStretchCLM z = 1 / 2 := by
  rw [Complex.planarWirtingerDeriv_eq_fderiv, Complex.planarWirtingerDerivBar_eq_fderiv,
    nonvacStretchCLM.fderiv]
  constructor <;> (apply Complex.ext <;> simp [nonvacStretchCLM]; norm_num)

private lemma nonvac_qrQuad_wirt (z : ℂ) :
    Complex.planarWirtingerDeriv (qrQuad 2 0 0) z = 3 * nonvacStretchCLM z ∧
    Complex.planarWirtingerDerivBar (qrQuad 2 0 0) z = nonvacStretchCLM z := by
  have hfun : qrQuad 2 0 0 = (fun y : ℂ ↦ y ^ 2) ∘ nonvacStretchCLM := funext nonvac_qrQuad_eq
  have hd : deriv (fun y : ℂ ↦ y ^ 2) (nonvacStretchCLM z) = 2 * nonvacStretchCLM z := by simp
  rw [hfun,
    Complex.planarWirtingerDeriv_comp_of_differentiableAt_left
      (differentiableAt_pow 2) nonvacStretchCLM.differentiableAt,
    Complex.planarWirtingerDerivBar_comp_of_differentiableAt_left
      (differentiableAt_pow 2) nonvacStretchCLM.differentiableAt,
    hd, (nonvacStretchCLM_wirt z).1, (nonvacStretchCLM_wirt z).2]
  constructor <;> ring

private lemma nonvac_qrQuad_kqr :
    Complex.IsKQuasiregularOn 2 (qrQuad 2 0 0) Set.univ := by
  have hL_diff : ContDiff ℝ 1 nonvacStretchCLM := nonvacStretchCLM.contDiff.of_le le_top
  have hqr_diff : ContDiff ℝ 1 (qrQuad 2 0 0) := by
    have hfun : qrQuad 2 0 0 = fun z ↦ nonvacStretchCLM z ^ 2 := funext nonvac_qrQuad_eq
    rw [hfun]; exact hL_diff.pow 2
  refine ⟨by norm_num, hqr_diff.continuous.continuousOn,
    Complex.isACLOn_of_contDiffOn hqr_diff.contDiffOn,
    ((continuous_norm.comp (hqr_diff.continuous_fderiv one_ne_zero)).pow 2
      ).locallyIntegrable.locallyIntegrableOn _,
    Eventually.of_forall fun _ ↦ hqr_diff.differentiable one_ne_zero _,
    Eventually.of_forall fun z ↦ ?_, Eventually.of_forall fun z ↦ ?_⟩
  · rw [Complex.complexJacobian_apply, (nonvac_qrQuad_wirt z).1, (nonvac_qrQuad_wirt z).2,
      norm_mul, Complex.norm_ofNat]
    nlinarith [sq_nonneg ‖nonvacStretchCLM z‖]
  · rw [(nonvac_qrQuad_wirt z).1, (nonvac_qrQuad_wirt z).2, Complex.beltramiEccentricity_def,
      norm_mul, Complex.norm_ofNat]
    norm_num; ring_nf; rfl

private lemma nonvac_inv_qrQuad_kqr :
    Complex.IsKQuasiregularOn 2 (fun w : ℂ ↦ (qrQuad 2 0 0 (w⁻¹))⁻¹) Set.univ := by
  let g : ℂ → ℂ := fun w ↦ (qrQuad 2 0 0 (w⁻¹))⁻¹
  have hL_diff : ContDiff ℝ 1 nonvacStretchCLM := nonvacStretchCLM.contDiff.of_le le_top
  have hqr_diff : ContDiff ℝ 1 (qrQuad 2 0 0) := by
    have hfun : qrQuad 2 0 0 = fun z ↦ nonvacStretchCLM z ^ 2 := funext nonvac_qrQuad_eq
    rw [hfun]; exact hL_diff.pow 2
  have hL_opNorm : ‖nonvacStretchCLM‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound nonvacStretchCLM zero_le_two nonvacStretchCLM_norm_le
  have h0_fderiv : HasFDerivAt g (0 : ℂ →L[ℝ] ℂ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hc] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [zero_add, show g 0 = 0 by simp [g], sub_zero, zero_apply, sub_zero]
    have hgb : ‖g w‖ ≤ ‖w‖ ^ 2 := by
      by_cases hw0 : w = 0
      · simp [hw0, g]
      · dsimp [g]; rw [norm_inv]
        have h1 : ‖w⁻¹‖ ^ 2 ≤ ‖qrQuad 2 0 0 (w⁻¹)‖ := nonvac_qrQuad_norm_ge (w⁻¹)
        have hpos : 0 < ‖w⁻¹‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (inv_ne_zero hw0))
        calc ‖qrQuad 2 0 0 (w⁻¹)‖⁻¹ ≤ (‖w⁻¹‖ ^ 2)⁻¹ := inv_anti₀ hpos h1
          _ = ‖w‖ ^ 2 := by rw [norm_inv, inv_pow, inv_inv]
    calc ‖g w‖ ≤ ‖w‖ * ‖w‖ := by simpa [sq] using hgb
      _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right hw.le (norm_nonneg w)
  have hne_contDiffAt : ∀ w : ℂ, w ≠ 0 → ContDiffAt ℝ 1 g w := fun w hw ↦ by
    have hinv1 : ContDiffAt ℝ 1 (fun u : ℂ ↦ u⁻¹) w :=
      (contDiffAt_inv ℂ hw).restrict_scalars ℝ
    have hq_ne : qrQuad 2 0 0 (w⁻¹) ≠ 0 := by
      rw [ne_eq, nonvac_qrQuad_zero_iff]; exact inv_ne_zero hw
    have hinv2 : ContDiffAt ℝ 1 (fun u : ℂ ↦ u⁻¹) (qrQuad 2 0 0 (w⁻¹)) :=
      (contDiffAt_inv ℂ hq_ne).restrict_scalars ℝ
    exact hinv2.comp w (hqr_diff.contDiffAt.comp w hinv1)
  have hg_contDiff : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun w ↦ ?_, continuous_iff_continuousAt.mpr fun w ↦ ?_⟩
    · by_cases hw : w = 0
      · exact hw ▸ h0_fderiv.differentiableAt
      · exact (hne_contDiffAt w hw).differentiableAt one_ne_zero
    · by_cases hw : w = 0
      · subst hw
        rw [ContinuousAt, h0_fderiv.fderiv, Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < ε / 8)] with u hu
        rw [Metric.mem_ball, dist_zero_right] at hu
        rw [dist_zero_right]
        by_cases hu0 : u = 0
        · simpa [hu0, h0_fderiv.fderiv] using hε
        · have hq_ne : qrQuad 2 0 0 (u⁻¹) ≠ 0 := by
            rw [ne_eq, nonvac_qrQuad_zero_iff]; exact inv_ne_zero hu0
          have h_op : ∀ {h : ℂ → ℂ} {c₀ x : ℂ}, HasDerivAt h c₀ x →
              ‖fderiv ℝ h x‖ ≤ ‖c₀‖ := fun hd ↦ by
            rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
            refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
            simp [smul_eq_mul, mul_comm]
          have hinv1_d : DifferentiableAt ℝ (fun y : ℂ ↦ y⁻¹) u :=
            (hasDerivAt_inv hu0).differentiableAt.restrictScalars ℝ
          have hsq_d : DifferentiableAt ℝ (fun y : ℂ ↦ y ^ 2) (nonvacStretchCLM (u⁻¹)) :=
            (hasDerivAt_pow 2 (nonvacStretchCLM (u⁻¹))).differentiableAt.restrictScalars ℝ
          have hqr_d : DifferentiableAt ℝ (qrQuad 2 0 0) (u⁻¹) := by
            have hfun : qrQuad 2 0 0 = (fun y : ℂ ↦ y ^ 2) ∘ nonvacStretchCLM :=
              funext nonvac_qrQuad_eq
            rw [hfun]; exact hsq_d.comp (u⁻¹) nonvacStretchCLM.differentiableAt
          have hinv2_d : DifferentiableAt ℝ (fun y : ℂ ↦ y⁻¹) (qrQuad 2 0 0 (u⁻¹)) :=
            (hasDerivAt_inv hq_ne).differentiableAt.restrictScalars ℝ
          let F : ℂ → ℂ := fun y ↦ qrQuad 2 0 0 (y⁻¹)
          have hF_d : DifferentiableAt ℝ F u := hqr_d.comp u hinv1_d
          have hg_eq : g = (fun y : ℂ ↦ y⁻¹) ∘ F := rfl
          have hfderiv_g : ‖fderiv ℝ g u‖ ≤
              ‖fderiv ℝ (fun y : ℂ ↦ y⁻¹) (qrQuad 2 0 0 (u⁻¹))‖ *
                (‖fderiv ℝ (qrQuad 2 0 0) (u⁻¹)‖ * ‖fderiv ℝ (fun y : ℂ ↦ y⁻¹) u‖) := by
            rw [hg_eq, fderiv_comp u hinv2_d hF_d]
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            change ‖fderiv ℝ (qrQuad 2 0 0 ∘ fun y : ℂ ↦ y⁻¹) u‖ ≤ _
            rw [fderiv_comp u hqr_d hinv1_d]
            exact ContinuousLinearMap.opNorm_comp_le _ _
          have hop_inv1 : ‖fderiv ℝ (fun y : ℂ ↦ y⁻¹) u‖ ≤ ‖u‖⁻¹ ^ 2 := by
            refine (h_op (hasDerivAt_inv hu0)).trans_eq ?_
            rw [norm_neg, norm_inv, norm_pow, inv_pow]
          have hop_inv2 :
              ‖fderiv ℝ (fun y : ℂ ↦ y⁻¹) (qrQuad 2 0 0 (u⁻¹))‖ ≤
                ‖qrQuad 2 0 0 (u⁻¹)‖⁻¹ ^ 2 := by
            refine (h_op (hasDerivAt_inv hq_ne)).trans_eq ?_
            rw [norm_neg, norm_inv, norm_pow, inv_pow]
          have hop_qr : ‖fderiv ℝ (qrQuad 2 0 0) (u⁻¹)‖ ≤ 4 * ‖u⁻¹‖ * 2 := by
            have hfun : qrQuad 2 0 0 = (fun y : ℂ ↦ y ^ 2) ∘ nonvacStretchCLM :=
              funext nonvac_qrQuad_eq
            rw [hfun, fderiv_comp (u⁻¹) hsq_d nonvacStretchCLM.differentiableAt,
              nonvacStretchCLM.fderiv]
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
            have hop_sq :
                ‖fderiv ℝ (fun y : ℂ ↦ y ^ 2) (nonvacStretchCLM (u⁻¹))‖ ≤ 4 * ‖u⁻¹‖ := by
              refine (h_op (hasDerivAt_pow 2 (nonvacStretchCLM (u⁻¹)))).trans ?_
              simp only [Nat.cast_ofNat, norm_mul, Complex.norm_ofNat, Nat.add_one_sub_one,
                pow_one]
              have h4 := nonvacStretchCLM_norm_le (u⁻¹)
              linarith
            exact mul_le_mul hop_sq hL_opNorm (norm_nonneg _) (by positivity)
          have hinv2_le : ‖qrQuad 2 0 0 (u⁻¹)‖⁻¹ ^ 2 ≤ ‖u‖ ^ 4 := by
            have h1 : ‖u⁻¹‖ ^ 2 ≤ ‖qrQuad 2 0 0 (u⁻¹)‖ := nonvac_qrQuad_norm_ge (u⁻¹)
            have hpos : 0 < ‖u⁻¹‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (inv_ne_zero hu0))
            have hinv_le : ‖qrQuad 2 0 0 (u⁻¹)‖⁻¹ ≤ ‖u‖ ^ 2 := by
              calc ‖qrQuad 2 0 0 (u⁻¹)‖⁻¹ ≤ (‖u⁻¹‖ ^ 2)⁻¹ := inv_anti₀ hpos h1
                _ = ‖u‖ ^ 2 := by rw [norm_inv, inv_pow, inv_inv]
            calc ‖qrQuad 2 0 0 (u⁻¹)‖⁻¹ ^ 2 ≤ (‖u‖ ^ 2) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hinv_le 2
              _ = ‖u‖ ^ 4 := by ring
          have hcomp_le : ‖fderiv ℝ g u‖ ≤ ‖u‖ ^ 4 * ((4 * ‖u⁻¹‖ * 2) * ‖u‖⁻¹ ^ 2) :=
            hfderiv_g.trans (mul_le_mul (hop_inv2.trans hinv2_le)
              (mul_le_mul hop_qr hop_inv1 (norm_nonneg _) (by positivity))
              (by positivity) (by positivity))
          have hnorm_u : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
          have hrhs_eq : ‖u‖ ^ 4 * ((4 * ‖u⁻¹‖ * 2) * ‖u‖⁻¹ ^ 2) = 8 * ‖u‖ := by
            rw [norm_inv]; field_simp [hnorm_u]; ring
          linarith
      · exact (hne_contDiffAt w hw).continuousAt_fderiv one_ne_zero
  have hae0 : ∀ᵐ w : ℂ ∂volume.restrict Set.univ, w ≠ 0 := by
    rw [Measure.restrict_univ, ae_iff]; simp
  have hwirt_ae : ∀ᵐ w : ℂ ∂volume.restrict Set.univ,
      Complex.planarWirtingerDeriv g w =
        deriv (fun u : ℂ ↦ u⁻¹) (qrQuad 2 0 0 (w⁻¹)) *
          ((3 * nonvacStretchCLM (w⁻¹)) * deriv (fun u : ℂ ↦ u⁻¹) w) ∧
      Complex.planarWirtingerDerivBar g w =
        deriv (fun u : ℂ ↦ u⁻¹) (qrQuad 2 0 0 (w⁻¹)) *
          (nonvacStretchCLM (w⁻¹) * starRingEnd ℂ (deriv (fun u : ℂ ↦ u⁻¹) w)) := by
    filter_upwards [hae0] with w hw
    have hq_ne : qrQuad 2 0 0 (w⁻¹) ≠ 0 := by
      rw [ne_eq, nonvac_qrQuad_zero_iff]; exact inv_ne_zero hw
    have hinv1_d : DifferentiableAt ℂ (fun u : ℂ ↦ u⁻¹) w := differentiableAt_inv hw
    have hinv2_d : DifferentiableAt ℂ (fun u : ℂ ↦ u⁻¹) (qrQuad 2 0 0 (w⁻¹)) :=
      differentiableAt_inv hq_ne
    let F : ℂ → ℂ := fun u ↦ qrQuad 2 0 0 (u⁻¹)
    have hF_d : DifferentiableAt ℝ F w :=
      (hqr_diff.differentiable one_ne_zero _).comp w (hinv1_d.restrictScalars ℝ)
    have hF_w : Complex.planarWirtingerDeriv F w =
        (3 * nonvacStretchCLM (w⁻¹)) * deriv (fun u : ℂ ↦ u⁻¹) w := by
      change Complex.planarWirtingerDeriv (qrQuad 2 0 0 ∘ fun u : ℂ ↦ u⁻¹) w = _
      rw [Complex.planarWirtingerDeriv_comp (hqr_diff.differentiable one_ne_zero _)
          (hinv1_d.restrictScalars ℝ),
        (nonvac_qrQuad_wirt _).1, Complex.planarWirtingerDeriv_of_differentiableAt hinv1_d,
        Complex.planarWirtingerDerivBar_of_differentiableAt hinv1_d, map_zero, mul_zero,
        add_zero]
    have hF_wb : Complex.planarWirtingerDerivBar F w =
        nonvacStretchCLM (w⁻¹) * starRingEnd ℂ (deriv (fun u : ℂ ↦ u⁻¹) w) := by
      change Complex.planarWirtingerDerivBar (qrQuad 2 0 0 ∘ fun u : ℂ ↦ u⁻¹) w = _
      rw [Complex.planarWirtingerDerivBar_comp (hqr_diff.differentiable one_ne_zero _)
          (hinv1_d.restrictScalars ℝ),
        (nonvac_qrQuad_wirt _).1, (nonvac_qrQuad_wirt _).2,
        Complex.planarWirtingerDerivBar_of_differentiableAt hinv1_d,
        Complex.planarWirtingerDeriv_of_differentiableAt hinv1_d, mul_zero, zero_add]
    have hw_chain := Complex.planarWirtingerDeriv_comp_of_differentiableAt_left
      (g := fun u : ℂ ↦ u⁻¹) (F := F) hinv2_d hF_d
    have hwb_chain := Complex.planarWirtingerDerivBar_comp_of_differentiableAt_left
      (g := fun u : ℂ ↦ u⁻¹) (F := F) hinv2_d hF_d
    change Complex.planarWirtingerDeriv ((fun u : ℂ ↦ u⁻¹) ∘ F) w = _ ∧
      Complex.planarWirtingerDerivBar ((fun u : ℂ ↦ u⁻¹) ∘ F) w = _
    rw [hw_chain, hwb_chain, hF_w, hF_wb]
    exact ⟨rfl, rfl⟩
  refine ⟨by norm_num, hg_contDiff.continuous.continuousOn,
    Complex.isACLOn_of_contDiffOn hg_contDiff.contDiffOn,
    ((continuous_norm.comp (hg_contDiff.continuous_fderiv one_ne_zero)).pow 2
      ).locallyIntegrable.locallyIntegrableOn _,
    Eventually.of_forall fun _ ↦ hg_contDiff.differentiable one_ne_zero _, ?_, ?_⟩
  · filter_upwards [hwirt_ae] with w ⟨hw_w, hw_wb⟩
    rw [Complex.complexJacobian_apply, hw_w, hw_wb]
    simp only [norm_mul, Complex.norm_conj, Complex.norm_ofNat]
    nlinarith [sq_nonneg (‖deriv (fun u : ℂ ↦ u⁻¹) (qrQuad 2 0 0 (w⁻¹))‖ *
      ‖nonvacStretchCLM (w⁻¹)‖ * ‖deriv (fun u : ℂ ↦ u⁻¹) w‖)]
  · filter_upwards [hwirt_ae] with w ⟨hw_w, hw_wb⟩
    rw [hw_w, hw_wb, Complex.beltramiEccentricity_def]
    simp only [norm_mul, Complex.norm_conj, Complex.norm_ofNat]
    norm_num; ring_nf; rfl

/-- Non-vacuity witness for `riemannHurwitz_quasiregular`: the genuinely non-holomorphic
$2$-quasiregular spherical quadratic map $H_{2,0,0} : \mathbb{C}_\infty \to \mathbb{C}_\infty$
($D_1 = D_2 = \mathbb{C}_\infty$, $d_1 = d_2 = 0$) satisfies all hypotheses of Theorem 2.6 with
degree $d = 2$ and branch locus $\{0, \infty\}$ ($L = 2$), verifying $2 - 0 = 2(2 - 0) - 2$. -/
theorem riemannHurwitz_quasiregular_nonvacuity :
    ∃ (f : ↥(Set.univ : Set (OnePoint ℂ)) → ↥(Set.univ : Set (OnePoint ℂ)))
      (hbranch : {z | 1 < Topology.localDegreeAt f z}.Finite),
      IsQuasiregularOnSphere 2 Set.univ Set.univ f ∧
      IsProperMap f ∧ Function.Surjective f ∧
      (∃ (hfin : ∀ w, (f ⁻¹' {w}).Finite),
        (∀ w, ∑ z ∈ (hfin w).toFinset, Topology.localDegreeAt f z = 2)) ∧
      (∑ z ∈ hbranch.toFinset, (Topology.localDegreeAt f z - 1) = 2) ∧
      ((2 : ℤ) - 0 = 2 * (2 - 0) - 2) := by
  classical
  let L_clm := nonvacStretchCLM
  have hL_eq := nonvacStretchCLM_eq
  have hstretch_eq := nonvac_stretch_eq
  have hqr_eq := nonvac_qrQuad_eq
  have hL_norm_ge := nonvacStretchCLM_norm_ge
  have hqr_norm_ge := nonvac_qrQuad_norm_ge
  have hqr_zero_iff := nonvac_qrQuad_zero_iff
  let g : ℂ → ℂ := fun w ↦ (qrQuad 2 0 0 (w⁻¹))⁻¹
  have hqr_kqr : Complex.IsKQuasiregularOn 2 (qrQuad 2 0 0) Set.univ := nonvac_qrQuad_kqr
  have hg_kqr : Complex.IsKQuasiregularOn 2 g Set.univ := nonvac_inv_qrQuad_kqr
  let f_raw : OnePoint ℂ → OnePoint ℂ :=
    OnePoint.rec ∞ (fun z ↦ (qrQuad 2 0 0 z : OnePoint ℂ))
  let f : ↥(Set.univ : Set (OnePoint ℂ)) → ↥(Set.univ : Set (OnePoint ℂ)) :=
    fun x ↦ ⟨f_raw x.1, trivial⟩
  have hf_raw_cont : Continuous f_raw := by
    rw [continuous_iff_continuousAt]
    intro x
    induction x using OnePoint.rec with
    | infty =>
      rw [continuousAt_infty']
      have hten : Tendsto (qrQuad 2 0 0) (Filter.coclosedCompact ℂ) (Filter.coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
          ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono hqr_norm_ge ?_
        exact (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop
      exact OnePoint.tendsto_coe_infty.comp hten
    | coe z =>
      have hcont : ContinuousAt (fun w : ℂ ↦ OnePoint.some (qrQuad 2 0 0 w)) z :=
        OnePoint.continuous_coe.continuousAt.comp (continuous_qrQuad 2 0 0).continuousAt
      exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff).mp hcont
  have hf_cont : Continuous f :=
    (hf_raw_cont.comp continuous_subtype_val).subtype_mk _
  have _ : CompactSpace ↥(Set.univ : Set (OnePoint ℂ)) :=
    isCompact_iff_compactSpace.mp isCompact_univ
  have hf_prop : IsProperMap f := hf_cont.isProperMap
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, _⟩
    induction y using OnePoint.rec with
    | infty => exact ⟨⟨∞, trivial⟩, rfl⟩
    | coe w =>
      obtain ⟨u, hu⟩ := IsAlgClosed.isSquare w
      refine ⟨⟨((stretchHomeomorph two_pos 0).symm u : OnePoint ℂ), trivial⟩, ?_⟩
      apply Subtype.ext
      change (qrQuad 2 0 0 ((stretchHomeomorph two_pos 0).symm u) : OnePoint ℂ) = (w : OnePoint ℂ)
      rw [qrQuad_apply, quadPoly_apply, stretchHomeomorph_symm_apply,
        stretchMap_stretchMap_inv two_pos.ne', sq, ← hu, add_zero]
  have hf_qr : IsQuasiregularOnSphere 2 Set.univ Set.univ f := by
    refine ⟨by norm_num, hf_cont, fun z₀ ↦ ?_⟩
    rcases z₀ with ⟨x₀, _⟩
    induction x₀ using OnePoint.rec with
    | infty =>
      refine ⟨OnePoint.invChart, OnePoint.invChart, Set.univ, g,
        OnePoint.mem_atlas_iff.mpr (Or.inr rfl), OnePoint.mem_atlas_iff.mpr (Or.inr rfl),
        ?_, ?_, isOpen_univ, trivial,
        fun u _ ↦ ⟨OnePoint.invChart.map_target (by simp), trivial⟩, fun u _ ↦ ?_, hg_kqr⟩
      · simp [OnePoint.invChart_source]
      · dsimp [f, f_raw]; rw [OnePoint.invChart_source]; exact OnePoint.infty_ne_coe 0
      · refine ⟨trivial, ?_, ?_⟩
        · by_cases hu : u = 0
          · subst hu
            rw [OnePoint.invChart_symm_zero]
            dsimp [f, f_raw]
            rw [OnePoint.invChart_source]
            exact OnePoint.infty_ne_coe 0
          · have hq_ne : qrQuad 2 0 0 (u⁻¹) ≠ 0 := by
              rw [ne_eq, hqr_zero_iff]; exact inv_ne_zero hu
            rw [OnePoint.invChart_symm_of_ne_zero hu]
            dsimp [f, f_raw]
            rw [OnePoint.invChart_source, mem_compl_iff, mem_singleton_iff]
            exact fun h ↦ hq_ne (OnePoint.coe_injective h)
        · by_cases hu : u = 0
          · subst hu
            rw [OnePoint.invChart_symm_zero]
            change ((qrQuad 2 0 0 (0 : ℂ)⁻¹)⁻¹ : ℂ) = OnePoint.invChart (∞ : OnePoint ℂ)
            rw [inv_zero, (hqr_zero_iff 0).mpr rfl, inv_zero, OnePoint.invChart_infty]
          · rw [OnePoint.invChart_symm_of_ne_zero hu]
            change ((qrQuad 2 0 0 (u⁻¹))⁻¹ : ℂ) =
              OnePoint.invChart ((qrQuad 2 0 0 (u⁻¹) : ℂ) : OnePoint ℂ)
            rw [OnePoint.invChart_coe]
    | coe z =>
      refine ⟨OnePoint.affineChart, OnePoint.affineChart, Set.univ, qrQuad 2 0 0,
        OnePoint.mem_atlas_iff.mpr (Or.inl rfl), OnePoint.mem_atlas_iff.mpr (Or.inl rfl),
        ?_, ?_, isOpen_univ, trivial,
        fun u _ ↦ ⟨OnePoint.affineChart.map_target (by simp), trivial⟩, fun u _ ↦ ?_, hqr_kqr⟩
      · simp [OnePoint.affineChart_source]
      · dsimp [f, f_raw]; rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty _
      · refine ⟨trivial, ?_, ?_⟩
        · rw [OnePoint.affineChart_symm_apply]
          dsimp [f, f_raw]
          rw [OnePoint.affineChart_source]
          exact OnePoint.coe_ne_infty _
        · rw [OnePoint.affineChart_symm_apply]
          change qrQuad 2 0 0 u = OnePoint.affineChart ((qrQuad 2 0 0 u : ℂ) : OnePoint ℂ)
          rw [OnePoint.affineChart_coe]
  have hpow_f := isLocalPowerAt_of_isQuasiregularOnSphere Topology.isFiniteJordanDomain_univ
    Topology.isFiniteJordanDomain_univ hf_qr hf_surj
  obtain ⟨d, _, hfin, hdeg⟩ := finite_preimage_and_const_degree_of_isQuasiregularOnSphere
    Topology.isFiniteJordanDomain_univ Topology.isFiniteJordanDomain_univ hf_qr hf_prop hf_surj
  have hf_neg : ∀ z : ℂ,
      f ⟨((-z : ℂ) : OnePoint ℂ), trivial⟩ = f ⟨(z : OnePoint ℂ), trivial⟩ := fun z ↦ by
    apply Subtype.ext
    change (qrQuad 2 0 0 (-z) : OnePoint ℂ) = (qrQuad 2 0 0 z : OnePoint ℂ)
    rw [hqr_eq, hqr_eq, map_neg, neg_sq]
  have hd_eq2 : d = 2 := by
    let p₁ : ↥(Set.univ : Set (OnePoint ℂ)) := ⟨((1 / 2 : ℂ) : OnePoint ℂ), trivial⟩
    let p₂ : ↥(Set.univ : Set (OnePoint ℂ)) := ⟨((-1 / 2 : ℂ) : OnePoint ℂ), trivial⟩
    let w₁ : ↥(Set.univ : Set (OnePoint ℂ)) := ⟨((1 : ℂ) : OnePoint ℂ), trivial⟩
    have hp₁_ne : p₁ ≠ p₂ := by
      intro heq
      have h1 := OnePoint.coe_injective (congrArg Subtype.val heq)
      norm_num at h1
    have hfib_w₁ : (hfin w₁).toFinset = {p₁, p₂} := by
      ext z; simp only [(hfin w₁).mem_toFinset, mem_preimage, mem_singleton_iff,
        Finset.mem_insert, Finset.mem_singleton]
      rcases z with ⟨x, _⟩
      induction x using OnePoint.rec with
      | infty =>
        constructor
        · intro h; exfalso; have h1 := congrArg Subtype.val h; exact OnePoint.infty_ne_coe 1 h1
        · rintro (h | h) <;> exact absurd (congrArg Subtype.val h) (OnePoint.infty_ne_coe _)
      | coe u =>
        constructor
        · intro h
          have h1 : qrQuad 2 0 0 u = 1 := OnePoint.coe_injective (congrArg Subtype.val h)
          rw [hqr_eq] at h1
          have hsq : L_clm u = 1 ∨ L_clm u = -1 := sq_eq_one_iff.mp h1
          rcases hsq with hpos | hneg
          · left; dsimp [p₁]; apply Subtype.ext; apply congrArg OnePoint.some
            apply Complex.ext
            · have hre : 2 * u.re = 1 := by
                have := congrArg Complex.re hpos; dsimp [L_clm] at this; rw [hL_eq] at this
                simpa using this
              norm_num; linarith
            · have him : u.im = 0 := by
                have := congrArg Complex.im hpos; dsimp [L_clm] at this; rw [hL_eq] at this
                simpa using this
              norm_num; exact him
          · right; dsimp [p₂]; apply Subtype.ext; apply congrArg OnePoint.some
            apply Complex.ext
            · have hre : 2 * u.re = -1 := by
                have := congrArg Complex.re hneg; dsimp [L_clm] at this; rw [hL_eq] at this
                simpa using this
              norm_num; linarith
            · have him : u.im = 0 := by
                have := congrArg Complex.im hneg; dsimp [L_clm] at this; rw [hL_eq] at this
                simpa using this
              norm_num; exact him
        · rintro (h | h)
          · rw [h]; apply Subtype.ext
            change (qrQuad 2 0 0 (1 / 2 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ)
            rw [hqr_eq, hL_eq]; norm_num
          · rw [h]; apply Subtype.ext
            change (qrQuad 2 0 0 (-1 / 2 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ)
            rw [hqr_eq, hL_eq]; norm_num
    have hpow1_p : ∀ p : ↥(Set.univ : Set (OnePoint ℂ)),
        ∀ u : ℂ, u ≠ 0 → p.1 = (u : OnePoint ℂ) → IsLocalPowerAt f p 1 := by
      intro p u hu hp_eq
      let e_s := stretchHomeomorph two_pos 0
      have he_s : ∀ z : ℂ, e_s z = L_clm z := hstretch_eq
      have hLu : L_clm u ≠ 0 := by
        intro h0
        have hle := hL_norm_ge u
        rw [h0, norm_zero] at hle
        exact hu (norm_eq_zero.mp (le_antisymm hle (norm_nonneg u)))
      have hderiv_sq : HasStrictDerivAt (fun y : ℂ ↦ y ^ 2) (2 * L_clm u) (L_clm u) := by
        simpa using hasStrictDerivAt_pow 2 (L_clm u)
      have hderiv_ne : (2 : ℂ) * L_clm u ≠ 0 := mul_ne_zero two_ne_zero hLu
      let hs_loc := (hderiv_sq.hasStrictFDerivAt_equiv hderiv_ne).toOpenPartialHomeomorph
        (fun y : ℂ ↦ y ^ 2)
      have hLu_src : L_clm u ∈ hs_loc.source :=
        (hderiv_sq.hasStrictFDerivAt_equiv hderiv_ne).mem_toOpenPartialHomeomorph_source
      let i_univ : ↥(Set.univ : Set (OnePoint ℂ)) ≃ₜ OnePoint ℂ := Homeomorph.Set.univ _
      let φ_u : OpenPartialHomeomorph ↥(Set.univ : Set (OnePoint ℂ)) ℂ :=
        ((i_univ.toOpenPartialHomeomorph.trans OnePoint.affineChart).trans
          (e_s.toOpenPartialHomeomorph.trans hs_loc)).trans
          (Homeomorph.subRight ((L_clm u) ^ 2)).toOpenPartialHomeomorph
      let ψ_u : OpenPartialHomeomorph ↥(Set.univ : Set (OnePoint ℂ)) ℂ :=
        (i_univ.toOpenPartialHomeomorph.trans OnePoint.affineChart).trans
          (Homeomorph.subRight ((L_clm u) ^ 2)).toOpenPartialHomeomorph
      rw [isLocalPowerAt_iff]
      refine ⟨φ_u, ψ_u, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [φ_u, OpenPartialHomeomorph.trans_source,
          Homeomorph.toOpenPartialHomeomorph_source, mem_inter_iff, mem_preimage, mem_univ,
          true_and, Homeomorph.toOpenPartialHomeomorph_apply, OpenPartialHomeomorph.trans_apply]
        have hp_src : i_univ p ∈ OnePoint.affineChart.source := by
          rw [OnePoint.affineChart_source, mem_compl_iff, mem_singleton_iff]
          change p.1 ≠ (∞ : OnePoint ℂ)
          rw [hp_eq]
          exact OnePoint.coe_ne_infty u
        have hp_aff : OnePoint.affineChart (i_univ p) = u := by
          change OnePoint.affineChart p.1 = u
          rw [hp_eq, OnePoint.affineChart_coe]
        refine ⟨⟨hp_src, ?_⟩, trivial⟩
        rw [hp_aff, he_s]
        exact hLu_src
      · intro x hx
        simp only [ψ_u, OpenPartialHomeomorph.trans_source,
          Homeomorph.toOpenPartialHomeomorph_source, mem_inter_iff, mem_preimage, mem_univ,
          true_and]
        have hx_src : x.1 ∈ OnePoint.affineChart.source := hx.1.1.2
        have h : (f x).1 ≠ (∞ : OnePoint ℂ) := by
          have hne_inf : x.1 ≠ (∞ : OnePoint ℂ) := by
            intro h0; rw [h0, OnePoint.affineChart_source] at hx_src; exact hx_src rfl
          obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hne_inf
          change f_raw x.1 ≠ (∞ : OnePoint ℂ)
          rw [← hz]
          exact OnePoint.coe_ne_infty _
        refine ⟨?_, trivial⟩
        change (f x).1 ∈ OnePoint.affineChart.source
        rw [OnePoint.affineChart_source]
        exact h
      · change hs_loc (e_s (OnePoint.affineChart p.1)) - L_clm u ^ 2 = 0
        rw [hp_eq, OnePoint.affineChart_coe, he_s,
          (hderiv_sq.hasStrictFDerivAt_equiv hderiv_ne).toOpenPartialHomeomorph_coe, sub_self]
      · have hp_val : p = ⟨(u : OnePoint ℂ), trivial⟩ := Subtype.ext hp_eq
        change OnePoint.affineChart (f p).1 - L_clm u ^ 2 = 0
        rw [hp_val]
        change OnePoint.affineChart (qrQuad 2 0 0 u : OnePoint ℂ) - L_clm u ^ 2 = 0
        rw [OnePoint.affineChart_coe, hqr_eq, sub_self]
      · intro v hv
        have hv1 : v + L_clm u ^ 2 ∈
            hs_loc.target ∩ hs_loc.symm ⁻¹' e_s.toOpenPartialHomeomorph.target := hv.2.1
        have h_coe : hs_loc (hs_loc.symm (v + L_clm u ^ 2)) =
            (hs_loc.symm (v + L_clm u ^ 2)) ^ 2 :=
          congrFun (hderiv_sq.hasStrictFDerivAt_equiv hderiv_ne).toOpenPartialHomeomorph_coe _
        have h_r : hs_loc (hs_loc.symm (v + L_clm u ^ 2)) = v + L_clm u ^ 2 :=
          hs_loc.right_inv hv1.1
        have hφ_val : (φ_u.symm v).1 =
            ((e_s.symm (hs_loc.symm (v + L_clm u ^ 2)) : ℂ) : OnePoint ℂ) := by
          simp only [φ_u, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
            OpenPartialHomeomorph.trans_apply]
          change OnePoint.affineChart.symm
            (e_s.symm (hs_loc.symm ((Homeomorph.subRight (L_clm u ^ 2)).symm v))) =
            ((e_s.symm (hs_loc.symm (v + L_clm u ^ 2)) : ℂ) : OnePoint ℂ)
          rw [OnePoint.affineChart_symm_apply]
          congr 3
        have hf_val : (f (φ_u.symm v)).1 =
            (qrQuad 2 0 0 (e_s.symm (hs_loc.symm (v + L_clm u ^ 2))) : OnePoint ℂ) := by
          change f_raw (φ_u.symm v).1 = _; rw [hφ_val]; rfl
        change OnePoint.affineChart (f (φ_u.symm v)).1 - L_clm u ^ 2 = v ^ 1
        rw [hf_val, OnePoint.affineChart_coe, hqr_eq, ← he_s, e_s.apply_symm_apply, ← h_coe,
          h_r, add_sub_cancel_right, pow_one]
    have hdeg_p1 : Topology.localDegreeAt f p₁ = 1 :=
      Topology.localDegreeAt_eq_of_isLocalPowerAt (hpow1_p p₁ (1 / 2) (by norm_num) rfl)
    have hdeg_p2 : Topology.localDegreeAt f p₂ = 1 :=
      Topology.localDegreeAt_eq_of_isLocalPowerAt (hpow1_p p₂ (-1 / 2) (by norm_num) rfl)
    have hd_sum := hdeg w₁
    rw [hfib_w₁, Finset.sum_pair hp₁_ne, hdeg_p1, hdeg_p2] at hd_sum
    exact hd_sum.symm
  have hdeg_ge2 : ∀ z : ↥(Set.univ : Set (OnePoint ℂ)),
      z = ⟨((0 : ℂ) : OnePoint ℂ), trivial⟩ ∨ z = ⟨∞, trivial⟩ ↔
        1 < Topology.localDegreeAt f z := by
    intro z
    constructor
    · rintro (rfl | rfl)
      · have hfib0 : (hfin ⟨((0 : ℂ) : OnePoint ℂ), trivial⟩).toFinset =
            {⟨((0 : ℂ) : OnePoint ℂ), trivial⟩} := by
          ext x; simp only [(hfin _).mem_toFinset, mem_preimage, mem_singleton_iff,
            Finset.mem_singleton]
          rcases x with ⟨y, _⟩
          induction y using OnePoint.rec with
          | infty =>
            constructor
            · intro h; exact absurd (congrArg Subtype.val h) (OnePoint.infty_ne_coe 0)
            · intro h; exact absurd (congrArg Subtype.val h) (OnePoint.infty_ne_coe 0)
          | coe u =>
            constructor
            · intro h
              have hu := (hqr_zero_iff u).mp (OnePoint.coe_injective (congrArg Subtype.val h))
              exact Subtype.ext (congrArg OnePoint.some hu)
            · intro h
              rw [h]
              apply Subtype.ext
              change (qrQuad 2 0 0 0 : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)
              rw [(hqr_zero_iff 0).mpr rfl]
        have hs0 := hdeg ⟨((0 : ℂ) : OnePoint ℂ), trivial⟩
        rw [hfib0, Finset.sum_singleton, hd_eq2] at hs0
        omega
      · have hfib_inf : (hfin ⟨∞, trivial⟩).toFinset = {⟨∞, trivial⟩} := by
          ext x; simp only [(hfin _).mem_toFinset, mem_preimage, mem_singleton_iff,
            Finset.mem_singleton]
          rcases x with ⟨y, _⟩
          induction y using OnePoint.rec with
          | infty => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
          | coe u =>
            constructor
            · intro h; exact absurd (congrArg Subtype.val h) (OnePoint.coe_ne_infty _)
            · intro h; exact absurd (congrArg Subtype.val h) (OnePoint.coe_ne_infty _)
        have hs_inf := hdeg ⟨∞, trivial⟩
        rw [hfib_inf, Finset.sum_singleton, hd_eq2] at hs_inf
        omega
    · intro hlt
      by_contra hneither; push Not at hneither
      rcases z with ⟨x, _⟩
      induction x using OnePoint.rec with
      | infty => exact hneither.2 rfl
      | coe u =>
        have hu0 : u ≠ 0 := fun h0 ↦ hneither.1 (Subtype.ext (congrArg OnePoint.some h0))
        let z₁ : ↥(Set.univ : Set (OnePoint ℂ)) := ⟨(u : OnePoint ℂ), trivial⟩
        let z₂ : ↥(Set.univ : Set (OnePoint ℂ)) := ⟨((-u : ℂ) : OnePoint ℂ), trivial⟩
        have hz_ne : z₁ ≠ z₂ := fun heq ↦ by
          have h1 := OnePoint.coe_injective (congrArg Subtype.val heq)
          exact hu0 (by linear_combination (1 / 2 : ℂ) * h1)
        have hz₁_mem : z₁ ∈ (hfin (f z₁)).toFinset := (hfin (f z₁)).mem_toFinset.mpr rfl
        have hz₂_mem : z₂ ∈ (hfin (f z₁)).toFinset :=
          (hfin (f z₁)).mem_toFinset.mpr (hf_neg u)
        have hsum_ge : Topology.localDegreeAt f z₁ + Topology.localDegreeAt f z₂ ≤
            ∑ w ∈ (hfin (f z₁)).toFinset, Topology.localDegreeAt f w := by
          rw [← Finset.sum_pair hz_ne]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
          rcases Finset.mem_insert.mp hw with rfl | hw2
          · exact hz₁_mem
          · rw [Finset.mem_singleton.mp hw2]; exact hz₂_mem
        have h1pos : 1 < Topology.localDegreeAt f z₁ := hlt
        obtain ⟨e₂, _, he₂⟩ := hpow_f z₂
        have h2pos := Topology.localDegreeAt_pos ⟨e₂, he₂⟩
        have hsum_eq := hdeg (f z₁)
        rw [hd_eq2] at hsum_eq
        omega
  have hbranch_set : {z : ↥(Set.univ : Set (OnePoint ℂ)) | 1 < Topology.localDegreeAt f z} =
      {⟨((0 : ℂ) : OnePoint ℂ), trivial⟩, ⟨∞, trivial⟩} := by
    ext z; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, ← hdeg_ge2 z]
  have hbranch : {z : ↥(Set.univ : Set (OnePoint ℂ)) | 1 < Topology.localDegreeAt f z}.Finite := by
    rw [hbranch_set]; exact (finite_singleton _).insert _
  have hne0inf : (⟨((0 : ℂ) : OnePoint ℂ), trivial⟩ : ↥(Set.univ : Set (OnePoint ℂ))) ≠
      ⟨∞, trivial⟩ := fun h ↦ OnePoint.coe_ne_infty 0 (congrArg Subtype.val h)
  have htoFinset : hbranch.toFinset = {⟨((0 : ℂ) : OnePoint ℂ), trivial⟩, ⟨∞, trivial⟩} := by
    ext z; simp only [hbranch.mem_toFinset, mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton, ← hdeg_ge2 z]
  have hdeg0 : Topology.localDegreeAt f ⟨((0 : ℂ) : OnePoint ℂ), trivial⟩ = 2 := by
    have hfib0 : (hfin ⟨((0 : ℂ) : OnePoint ℂ), trivial⟩).toFinset =
        {⟨((0 : ℂ) : OnePoint ℂ), trivial⟩} := by
      ext x
      simp only [(hfin _).mem_toFinset, mem_preimage, mem_singleton_iff, Finset.mem_singleton]
      rcases x with ⟨y, _⟩
      induction y using OnePoint.rec with
      | infty => exact ⟨fun h ↦ absurd (congrArg Subtype.val h) (OnePoint.infty_ne_coe 0),
          fun h ↦ absurd (congrArg Subtype.val h) (OnePoint.infty_ne_coe 0)⟩
      | coe u =>
        constructor
        · intro h
          exact Subtype.ext (congrArg OnePoint.some
            ((hqr_zero_iff u).mp (OnePoint.coe_injective (congrArg Subtype.val h))))
        · intro h
          rw [h]
          apply Subtype.ext
          change (qrQuad 2 0 0 0 : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)
          rw [(hqr_zero_iff 0).mpr rfl]
    have := hdeg ⟨((0 : ℂ) : OnePoint ℂ), trivial⟩
    rwa [hfib0, Finset.sum_singleton, hd_eq2] at this
  have hdeginf : Topology.localDegreeAt f ⟨∞, trivial⟩ = 2 := by
    have hfib_inf : (hfin ⟨∞, trivial⟩).toFinset = {⟨∞, trivial⟩} := by
      ext x
      simp only [(hfin _).mem_toFinset, mem_preimage, mem_singleton_iff, Finset.mem_singleton]
      rcases x with ⟨y, _⟩
      induction y using OnePoint.rec with
      | infty => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      | coe u => exact ⟨fun h ↦ absurd (congrArg Subtype.val h) (OnePoint.coe_ne_infty _),
          fun h ↦ absurd (congrArg Subtype.val h) (OnePoint.coe_ne_infty _)⟩
    have := hdeg ⟨∞, trivial⟩
    rwa [hfib_inf, Finset.sum_singleton, hd_eq2] at this
  refine ⟨f, hbranch, hf_qr, hf_prop, hf_surj,
    ⟨hfin, fun w ↦ (hdeg w).trans hd_eq2⟩, ?_, by norm_num⟩
  rw [htoFinset, Finset.sum_pair hne0inf, hdeg0, hdeginf]

end Papers.arxiv_2408_11256

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "On the continuum limit of the Follow-the-Leader model and its stability",
   arXiv:2403.11526, https://arxiv.org/abs/2403.11526, DOI:
   https://doi.org/10.3934/dcds.2024132. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Core Definitions for the Follow-the-Leader Continuum Limit and Stability

This module develops the foundational carriers, velocity hypotheses, Follow-the-Leader (FtL)
microscopic dynamics, Eulerian and Lagrangian discrete density reconstructions, empirical and
Eulerian probability measures, cumulative distribution and pseudo-inverse functions, the
one-dimensional 1-Wasserstein distance, weak-star and local $L^1$ convergence predicates, and
initial atomization schemes (Di Francesco--Rosini, modified oscillating atomization, and the
Bonzani--Mussone velocity law).

## Main declarations

* `Papers.arxiv_2403_11526.IsVelocityV1`, `Papers.arxiv_2403_11526.IsVelocityV2`,
  `Papers.arxiv_2403_11526.IsLiteralVelocityV2`: standing velocity hypotheses and the literal
  un-repaired codomain variant.
* `Papers.arxiv_2403_11526.vmax`, `Papers.arxiv_2403_11526.lwrFlux`,
  `Papers.arxiv_2403_11526.invDensityVel`: maximum speed $v(0)$, LWR flux $\rho v(\rho)$, and
  inverse-density speed $V(y) = v(1/y)$, together with strict monotonicity, bounds, and strict
  concavity of the flux under `(V1)` and `(V2)`.
* `Papers.arxiv_2403_11526.IsInitialVehicleConfig`,
  `Papers.arxiv_2403_11526.HasUniformBoundedInitialSupport`,
  `Papers.arxiv_2403_11526.IsFtLSolution`,
  `Papers.arxiv_2403_11526.discreteDensity`,
  `Papers.arxiv_2403_11526.invDiscreteDensity`: microscopic vehicle configurations, FtL
  trajectories on $[0, +\infty)$, and discrete/inverse-discrete densities.
* `Papers.arxiv_2403_11526.eulerianDensity`,
  `Papers.arxiv_2403_11526.invEulerianDensity`,
  `Papers.arxiv_2403_11526.empiricalMeasure`,
  `Papers.arxiv_2403_11526.eulerianMeasure`,
  `Papers.arxiv_2403_11526.lagrangianDensity`,
  `Papers.arxiv_2403_11526.invLagrangianDensity`: piecewise-constant reconstructions and
  associated probability measures on $\mathbb{R}$.
* `Papers.arxiv_2403_11526.IsCompactProbMeasure`,
  `Papers.arxiv_2403_11526.cumulDist`,
  `Papers.arxiv_2403_11526.pseudoInverse`,
  `Papers.arxiv_2403_11526.wasserstein1`: compactly supported probability measures on
  $\mathbb{R}$, cumulative distribution, quantile pseudo-inverse, and 1-Wasserstein distance with
  both $L^1(\mathbb{R})$ CDF and $L^1([0, 1])$ pseudo-inverse integral representations.
* `Papers.arxiv_2403_11526.TendstoWeakStarLInf`,
  `Papers.arxiv_2403_11526.TendstoL1LocSpaceTime`,
  `Papers.arxiv_2403_11526.densityMeasure`,
  `Papers.arxiv_2403_11526.dfrInitialPos`,
  `Papers.arxiv_2403_11526.modifiedDfrInitialPos`,
  `Papers.arxiv_2403_11526.bonzaniMussoneVel`: convergence modes, atomization schemes, and
  benchmark non-concave velocity profile.

## Source correspondence (`arXiv:2403.11526v1`)

* Standing hypotheses `(V1)`, `(V2)`, LWR flux, leader velocity, and uniformly bounded initial
  support.
* Initial vehicle ordering,
  FtL system, discrete density, and
  inverse discrete density.
* Eulerian, inverse Eulerian, empirical, Lagrangian, and inverse Lagrangian densities.
* Compactly supported probability measures, cumulative distribution, pseudo-inverse, and
  1-Wasserstein distance.
* Di Francesco--Rosini atomization, modified
  scheme, and Bonzani--Mussone velocity.

## Formalization Notes

* In Assumption `(V2)` (`main.tex:275-277`), the map $\rho \mapsto \rho v'(\rho)$ is written
  with domain and codomain $[0, +\infty)$, whereas `(V1)` (`main.tex:268-271`) only constrains $v$
  on $[0, 1]$ and requires $v'(\rho) \le c < 0$ almost everywhere on $[0, 1]$, making
  $\rho v'(\rho) < 0$ for a.e. $\rho \in (0, 1]$. Both the repaired condition on $[0, 1]$ with real
  codomain (`IsVelocityV2`) and the literal condition (`IsLiteralVelocityV2`) are formalized;
  their incompatibility with `(V1)` is proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11526

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-! ### Standing velocity and flux definitions -/

/-- Standing hypothesis `(V1)` on the traffic velocity profile $v : \mathbb{R} \to \mathbb{R}$
with Lipschitz constant $L$ on $[0, 1]$: $v$ is $L$-Lipschitz on $[0, 1]$, vanishes at maximal
density $v(1) = 0$, and satisfies $v'(\rho) \le c < 0$ almost everywhere on $[0, 1]$. -/
def IsVelocityV1 (v : ℝ → ℝ) (L : ℝ≥0) : Prop :=
  LipschitzOnWith L v (Icc 0 1) ∧
    v 1 = 0 ∧
    ∃ c < 0, ∀ᵐ ρ ∂volume.restrict (Icc 0 1), deriv v ρ ≤ c

lemma isVelocityV1_def (v : ℝ → ℝ) (L : ℝ≥0) :
    IsVelocityV1 v L =
      (LipschitzOnWith L v (Icc 0 1) ∧
        v 1 = 0 ∧
        ∃ c < 0, ∀ᵐ ρ ∂volume.restrict (Icc 0 1), deriv v ρ ≤ c) := by rfl

@[simp, grind =]
lemma isVelocityV1_iff (v : ℝ → ℝ) (L : ℝ≥0) :
    IsVelocityV1 v L ↔
      LipschitzOnWith L v (Icc 0 1) ∧
        v 1 = 0 ∧
        ∃ c < 0, ∀ᵐ ρ ∂volume.restrict (Icc 0 1), deriv v ρ ≤ c := by rfl

/-- Repaired hypothesis `(V2)` on $v : \mathbb{R} \to \mathbb{R}$: there exists a non-increasing
representative $g : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ agreeing almost everywhere on $[0, 1]$
with $\rho \mapsto \rho v'(\rho)$. -/
def IsVelocityV2 (v : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, AntitoneOn g (Icc 0 1) ∧
    ∀ᵐ ρ ∂volume.restrict (Icc 0 1), ρ * deriv v ρ = g ρ

lemma isVelocityV2_def (v : ℝ → ℝ) :
    IsVelocityV2 v =
      (∃ g : ℝ → ℝ, AntitoneOn g (Icc 0 1) ∧
        ∀ᵐ ρ ∂volume.restrict (Icc 0 1), ρ * deriv v ρ = g ρ) := by rfl

@[simp, grind =]
lemma isVelocityV2_iff (v : ℝ → ℝ) :
    IsVelocityV2 v ↔
      ∃ g : ℝ → ℝ, AntitoneOn g (Icc 0 1) ∧
        ∀ᵐ ρ ∂volume.restrict (Icc 0 1), ρ * deriv v ρ = g ρ := by rfl

/-- Literal un-repaired hypothesis `(V2)` with non-negative codomain $[0, +\infty)$, retained for
formalizing the statement discrepancy with `IsVelocityV1`. -/
def IsLiteralVelocityV2 (v : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ ρ ≥ 0, 0 ≤ g ρ) ∧ AntitoneOn g (Ici 0) ∧
    ∀ᵐ ρ ∂volume.restrict (Icc 0 1), ρ * deriv v ρ = g ρ

lemma isLiteralVelocityV2_def (v : ℝ → ℝ) :
    IsLiteralVelocityV2 v =
      (∃ g : ℝ → ℝ, (∀ ρ ≥ 0, 0 ≤ g ρ) ∧ AntitoneOn g (Ici 0) ∧
        ∀ᵐ ρ ∂volume.restrict (Icc 0 1), ρ * deriv v ρ = g ρ) := by rfl

@[simp, grind =]
lemma isLiteralVelocityV2_iff (v : ℝ → ℝ) :
    IsLiteralVelocityV2 v ↔
      ∃ g : ℝ → ℝ, (∀ ρ ≥ 0, 0 ≤ g ρ) ∧ AntitoneOn g (Ici 0) ∧
        ∀ᵐ ρ ∂volume.restrict (Icc 0 1), ρ * deriv v ρ = g ρ := by rfl

/-- Maximum traffic velocity $v_{\max} := v(0)$ attained at zero density. -/
def vmax (v : ℝ → ℝ) : ℝ := v 0

lemma vmax_def (v : ℝ → ℝ) : vmax v = v 0 := by rfl

@[simp, grind =]
lemma vmax_apply (v : ℝ → ℝ) : vmax v = v 0 := by rfl

/-- Macroscopic Lighthill--Whitham--Richards flux $f(\rho) := \rho v(\rho)$. -/
def lwrFlux (v : ℝ → ℝ) (ρ : ℝ) : ℝ := ρ * v ρ

lemma lwrFlux_def (v : ℝ → ℝ) (ρ : ℝ) : lwrFlux v ρ = ρ * v ρ := by rfl

@[simp, grind =]
lemma lwrFlux_apply (v : ℝ → ℝ) (ρ : ℝ) : lwrFlux v ρ = ρ * v ρ := by rfl

/-- Velocity $V(y) := v(1 / y)$ expressed as a function of the inverse density $y \in [1, +\infty)$.
-/
def invDensityVel (v : ℝ → ℝ) (y : ℝ) : ℝ := v (1 / y)

lemma invDensityVel_def (v : ℝ → ℝ) (y : ℝ) : invDensityVel v y = v (1 / y) := by rfl

@[simp, grind =]
lemma invDensityVel_apply (v : ℝ → ℝ) (y : ℝ) : invDensityVel v y = v (1 / y) := by rfl

/-! ### Basic properties of `IsVelocityV1`, `IsVelocityV2`, `lwrFlux`, and `invDensityVel` -/

/-- Projection of the Lipschitz condition on $[0, 1]$ from `IsVelocityV1`. -/
theorem IsVelocityV1.lipschitzOnWith {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L) :
    LipschitzOnWith L v (Icc 0 1) :=
  hv.1

/-- Projection of $v(1) = 0$ from `IsVelocityV1`. -/
theorem IsVelocityV1.apply_one {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L) : v 1 = 0 :=
  hv.2.1

/-- Continuity of $v$ on $[0, 1]$ under `IsVelocityV1`. -/
theorem IsVelocityV1.continuousOn {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L) :
    ContinuousOn v (Icc 0 1) :=
  hv.lipschitzOnWith.continuousOn

/-- Under `IsVelocityV1`, any witness $c < 0$ bounding $v' \le c$ a.e. on $[0, 1]$ yields the
quantitative negative slope bound $v(\rho_2) - v(\rho_1) \le c (\rho_2 - \rho_1)$ for all
$0 \le \rho_1 \le \rho_2 \le 1$. -/
theorem IsVelocityV1.sub_le_mul_sub_of_ae_deriv_le {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : LipschitzOnWith L v (Icc 0 1)) {c : ℝ}
    (hc : ∀ᵐ ρ ∂volume.restrict (Icc 0 1), deriv v ρ ≤ c)
    ⦃ρ₁ ρ₂ : ℝ⦄ (hρ₁ : ρ₁ ∈ Icc 0 1) (hρ₂ : ρ₂ ∈ Icc 0 1) (hle : ρ₁ ≤ ρ₂) :
    v ρ₂ - v ρ₁ ≤ c * (ρ₂ - ρ₁) := by
  have hsub : uIcc ρ₁ ρ₂ ⊆ Icc 0 1 := by
    rw [uIcc_of_le hle]
    exact Icc_subset_Icc hρ₁.1 hρ₂.2
  have hac : AbsolutelyContinuousOnInterval v ρ₁ ρ₂ :=
    (hv.mono hsub).absolutelyContinuousOnInterval
  rw [← hac.integral_deriv_eq_sub]
  have hae : deriv v ≤ᵐ[volume.restrict (Icc ρ₁ ρ₂)] fun _ ↦ c :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hρ₁.1 hρ₂.2) hc
  calc
    ∫ ρ in ρ₁..ρ₂, deriv v ρ ≤ ∫ _ in ρ₁..ρ₂, c :=
      intervalIntegral.integral_mono_ae_restrict hle hac.intervalIntegrable_deriv
        intervalIntegrable_const hae
    _ = c * (ρ₂ - ρ₁) := by
      simp [mul_comm]

/-- Under `IsVelocityV1`, there exists $c < 0$ such that
$v(\rho_2) - v(\rho_1) \le c (\rho_2 - \rho_1)$ for all $0 \le \rho_1 \le \rho_2 \le 1$. -/
theorem IsVelocityV1.exists_sub_le_mul_sub {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L) :
    ∃ c < 0, ∀ ⦃ρ₁ ρ₂ : ℝ⦄, ρ₁ ∈ Icc 0 1 → ρ₂ ∈ Icc 0 1 → ρ₁ ≤ ρ₂ →
      v ρ₂ - v ρ₁ ≤ c * (ρ₂ - ρ₁) := by
  obtain ⟨hLip, _, c, hc_neg, hc⟩ := hv
  exact ⟨c, hc_neg, IsVelocityV1.sub_le_mul_sub_of_ae_deriv_le hLip hc⟩

/-- Under `IsVelocityV1`, $v$ is strictly decreasing on $[0, 1]$. -/
theorem IsVelocityV1.strictAntiOn {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L) :
    StrictAntiOn v (Icc 0 1) := by
  obtain ⟨c, hc_neg, hslope⟩ := hv.exists_sub_le_mul_sub
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have hbound := hslope hρ₁ hρ₂ hlt.le
  have hneg : c * (ρ₂ - ρ₁) < 0 := mul_neg_of_neg_of_pos hc_neg (sub_pos.mpr hlt)
  linarith

/-- Under `IsVelocityV1`, $v$ is non-increasing on $[0, 1]$. -/
theorem IsVelocityV1.antitoneOn {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L) :
    AntitoneOn v (Icc 0 1) :=
  hv.strictAntiOn.antitoneOn

/-- Under `IsVelocityV1`, the maximum velocity $v_{\max} = v(0)$ is strictly positive. -/
theorem IsVelocityV1.vmax_pos {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L) :
    0 < vmax v := by
  rw [vmax_apply]
  have hlt : v 1 < v 0 := hv.strictAntiOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  linarith [hv.apply_one]

/-- Under `IsVelocityV1`, $0 \le v(\rho) \le v_{\max}$ for every $\rho \in [0, 1]$. -/
theorem IsVelocityV1.bounds {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {ρ : ℝ} (hρ : ρ ∈ Icc 0 1) : 0 ≤ v ρ ∧ v ρ ≤ vmax v := by
  refine ⟨?_, ?_⟩
  · have hle := hv.antitoneOn hρ ⟨zero_le_one, le_rfl⟩ hρ.2
    linarith [hv.apply_one]
  · rw [vmax_apply]
    exact hv.antitoneOn ⟨le_rfl, zero_le_one⟩ hρ hρ.1

/-- Inverse Lipschitz stability of $v$ on $[0, 1]$ under `IsVelocityV1`: there exists $C > 0$
such that $|\rho_1 - \rho_2| \le C |v(\rho_1) - v(\rho_2)|$ for all $\rho_1, \rho_2 \in [0, 1]$. -/
theorem IsVelocityV1.exists_abs_sub_le_mul_abs_sub {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) :
    ∃ C > 0, ∀ ⦃ρ₁ ρ₂ : ℝ⦄, ρ₁ ∈ Icc 0 1 → ρ₂ ∈ Icc 0 1 →
      |ρ₁ - ρ₂| ≤ C * |v ρ₁ - v ρ₂| := by
  obtain ⟨c, hc_neg, hslope⟩ := hv.exists_sub_le_mul_sub
  have haux : ∀ ⦃a b : ℝ⦄, a ∈ Icc 0 1 → b ∈ Icc 0 1 → a ≤ b →
      |a - b| ≤ (-c)⁻¹ * |v a - v b| := by
    intro a b ha hb hle
    have h1 : (-c) * (b - a) ≤ v a - v b := by linarith [hslope ha hb hle]
    have h2 : 0 ≤ b - a := sub_nonneg.mpr hle
    have h3 : 0 ≤ v a - v b := le_trans (mul_nonneg (neg_nonneg.mpr hc_neg.le) h2) h1
    rw [abs_sub_comm, abs_of_nonneg h2, abs_of_nonneg h3]
    exact (le_inv_mul_iff₀ (neg_pos.mpr hc_neg)).mpr h1
  refine ⟨(-c)⁻¹, inv_pos.mpr (neg_pos.mpr hc_neg), fun ρ₁ ρ₂ hρ₁ hρ₂ ↦ ?_⟩
  rcases le_total ρ₁ ρ₂ with hle | hle
  · exact haux hρ₁ hρ₂ hle
  · rw [abs_sub_comm, abs_sub_comm (v ρ₁)]
    exact haux hρ₂ hρ₁ hle

/-- No velocity function can simultaneously satisfy `IsVelocityV1` and the literal non-negative
codomain hypothesis `IsLiteralVelocityV2`. -/
theorem not_isLiteralVelocityV2_of_isVelocityV1 {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) : ¬ IsLiteralVelocityV2 v := by
  rintro ⟨g, hg_nonneg, _, hg_ae⟩
  obtain ⟨_, _, c, hc_neg, hc_ae⟩ := hv
  have hpos : 0 < volume.restrict (Icc (0 : ℝ) 1) (Ioo 0 1) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Icc_self,
      Real.volume_Ioo]
    simp
  have hae : ∀ᵐ ρ ∂volume.restrict (Icc (0 : ℝ) 1), ρ ∉ Ioo (0 : ℝ) 1 := by
    filter_upwards [hc_ae, hg_ae] with ρ hderiv hmul hmem
    have h1 : ρ * deriv v ρ < 0 := mul_neg_of_pos_of_neg hmem.1 (hderiv.trans_lt hc_neg)
    have h2 : 0 ≤ g ρ := hg_nonneg ρ hmem.1.le
    linarith
  have hzero : volume.restrict (Icc (0 : ℝ) 1) (Ioo 0 1) = 0 := by
    rw [← compl_compl (Ioo 0 1), ← mem_ae_iff]
    exact hae
  exact hpos.ne' hzero

/-- Sufficient criterion for `IsVelocityV2`: if $v$ is $C^1$ on $[0, 1]$ and
$\rho \mapsto \rho v'(\rho)$ is non-increasing on $(0, 1)$, then `IsVelocityV2 v` holds. -/
theorem isVelocityV2_of_contDiffOn {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Icc 0 1))
    (hanti : AntitoneOn (fun ρ ↦ ρ * deriv v ρ) (Ioo 0 1)) : IsVelocityV2 v := by
  let g : ℝ → ℝ := fun ρ ↦ ρ * derivWithin v (Icc 0 1) ρ
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    continuousOn_id.mul (hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  have hg_eq_Ioo : ∀ ρ ∈ Ioo (0 : ℝ) 1, g ρ = ρ * deriv v ρ := by
    intro ρ hρ
    simp only [g, derivWithin_of_mem_nhds (Icc_mem_nhds hρ.1 hρ.2)]
  have hg_anti_Ioo : AntitoneOn g (Ioo 0 1) := by
    intro a ha b hb hab
    rw [hg_eq_Ioo a ha, hg_eq_Ioo b hb]
    exact hanti ha hb hab
  have hg_anti : AntitoneOn g (Icc 0 1) := by
    intro a ha b hb hab
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · let aSeq : ℕ → ℝ := fun n ↦ a + (b - a) / (n + 3 : ℝ)
      let bSeq : ℕ → ℝ := fun n ↦ b - (b - a) / (n + 3 : ℝ)
      have hpos : ∀ n : ℕ, 0 < (b - a) / (n + 3 : ℝ) := fun n ↦
        div_pos (sub_pos.mpr hlt) (by positivity)
      have hthird : ∀ n : ℕ, (b - a) / (n + 3 : ℝ) ≤ (b - a) / 3 := fun n ↦ by
        gcongr
        linarith
      have ha_mem : ∀ n : ℕ, aSeq n ∈ Ioo (0 : ℝ) 1 := fun n ↦
        ⟨by linarith [ha.1, hpos n], by linarith [hb.2, hthird n, sub_pos.mpr hlt]⟩
      have hb_mem : ∀ n : ℕ, bSeq n ∈ Ioo (0 : ℝ) 1 := fun n ↦
        ⟨by linarith [ha.1, hthird n, sub_pos.mpr hlt], by linarith [hb.2, hpos n]⟩
      have hab_seq : ∀ n : ℕ, aSeq n ≤ bSeq n := fun n ↦ by
        dsimp [aSeq, bSeq]
        linarith [hthird n]
      have hdiv0 : Tendsto (fun n : ℕ ↦ (b - a) / (n + 3 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hta : Tendsto aSeq atTop (𝓝 a) := by
        simpa [aSeq, add_zero] using tendsto_const_nhds.add hdiv0
      have htb : Tendsto bSeq atTop (𝓝 b) := by
        simpa [bSeq, sub_zero] using tendsto_const_nhds.sub hdiv0
      have hga : Tendsto (g ∘ aSeq) atTop (𝓝 (g a)) :=
        (hg_cont a ha).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within aSeq hta
            (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (ha_mem n)))
      have hgb : Tendsto (g ∘ bSeq) atTop (𝓝 (g b)) :=
        (hg_cont b hb).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within bSeq htb
            (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hb_mem n)))
      exact le_of_tendsto_of_tendsto hgb hga
        (Eventually.of_forall fun n ↦ hg_anti_Ioo (ha_mem n) (hb_mem n) (hab_seq n))
  refine ⟨g, hg_anti, ?_⟩
  have hnull : volume (Icc (0 : ℝ) 1 \ Ioo 0 1) = 0 := by
    have hsub : Icc (0 : ℝ) 1 \ Ioo 0 1 ⊆ ({0, 1} : Set ℝ) := by
      intro x hx
      rcases hx with ⟨⟨hx0, hx1⟩, hnot⟩
      simp only [mem_Ioo, not_and_or, not_lt] at hnot
      rcases hnot with h | h
      · exact Or.inl (le_antisymm h hx0)
      · exact Or.inr (le_antisymm hx1 h)
    have hpair : volume ({0, 1} : Set ℝ) = 0 :=
      measure_union_null (measure_singleton 0) (measure_singleton 1)
    exact measure_mono_null hsub hpair
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ρ hρ hmem
  have hρ_oo : ρ ∈ Ioo (0 : ℝ) 1 := by
    by_contra hnot
    exact hρ ⟨hmem, hnot⟩
  exact (hg_eq_Ioo ρ hρ_oo).symm

/-- Together, `IsVelocityV1` and `IsVelocityV2` imply that the macroscopic LWR flux
$\rho \mapsto \rho v(\rho)$ is strictly concave on $[0, 1]$. -/
theorem strictConcaveOn_lwrFlux {v : ℝ → ℝ} {L : ℝ≥0}
    (hv1 : IsVelocityV1 v L) (hv2 : IsVelocityV2 v) :
    StrictConcaveOn ℝ (Icc 0 1) (lwrFlux v) := by
  obtain ⟨g, hg_anti, hg_ae⟩ := hv2
  let h : ℝ → ℝ := fun ρ ↦ v ρ + g ρ
  have hh_strict : StrictAntiOn h (Icc 0 1) := fun a ha b hb hab ↦
    add_lt_add_of_lt_of_le (hv1.strictAntiOn ha hb hab) (hg_anti ha hb hab.le)
  have hh_anti : AntitoneOn h (Icc 0 1) := hh_strict.antitoneOn
  have hflux_sub : ∀ ⦃a b : ℝ⦄, a ∈ Icc 0 1 → b ∈ Icc 0 1 → a ≤ b →
      lwrFlux v b - lwrFlux v a = ∫ ρ in a..b, h ρ := by
    intro a b ha hb hab
    have hsub : uIcc a b ⊆ Icc 0 1 := by
      rw [uIcc_of_le hab]
      exact Icc_subset_Icc ha.1 hb.2
    have hac_v : AbsolutelyContinuousOnInterval v a b :=
      (hv1.lipschitzOnWith.mono hsub).absolutelyContinuousOnInterval
    have hac_id : AbsolutelyContinuousOnInterval id a b :=
      (LipschitzWith.id.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
    have hac_f : AbsolutelyContinuousOnInterval (lwrFlux v) a b := hac_id.fun_mul hac_v
    rw [← hac_f.integral_deriv_eq_sub]
    have hg_vol : ∀ᵐ ρ ∂volume, ρ ∈ Icc 0 1 → ρ * deriv v ρ = g ρ :=
      (ae_restrict_iff' measurableSet_Icc).mp hg_ae
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hac_v.ae_differentiableAt, hg_vol] with ρ hdiff hmul hρ
    have hρ_u : ρ ∈ uIcc a b := by
      rw [uIcc_of_le hab]
      exact Ioc_subset_Icc_self hρ
    have hρ_icc : ρ ∈ Icc 0 1 :=
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha.1 hb.2)) hρ
    have hd : HasDerivAt (lwrFlux v) (1 * v ρ + ρ * deriv v ρ) ρ :=
      (hasDerivAt_id ρ).mul (hdiff hρ_u).hasDerivAt
    simp [h, hd.deriv, ← hmul hρ_icc]
  have hord : ∀ ⦃x y : ℝ⦄, x ∈ Icc 0 1 → y ∈ Icc 0 1 → x < y →
      ∀ ⦃α β : ℝ⦄, 0 < α → 0 < β → α + β = 1 →
        α * lwrFlux v x + β * lwrFlux v y < lwrFlux v (α * x + β * y) := by
    intro x y hx hy hlt α β hα hβ hαβ
    let z : ℝ := α * x + β * y
    have hz_gt : x < z := by
      have : x = (α + β) * x := by rw [hαβ, one_mul]
      dsimp [z]
      nlinarith
    have hz_lt : z < y := by
      have : y = (α + β) * y := by rw [hαβ, one_mul]
      dsimp [z]
      nlinarith
    have hz_mem : z ∈ Icc 0 1 := ⟨by linarith [hx.1], by linarith [hy.2]⟩
    let m : ℝ := (x + z) / 2
    have hxm : x < m := by dsimp [m]; linarith
    have hmz : m < z := by dsimp [m]; linarith
    have hm_mem : m ∈ Icc 0 1 := ⟨by linarith [hx.1], by linarith [hz_mem.2]⟩
    have hint_xm : IntervalIntegrable h volume x m :=
      (hh_anti.mono
        (by rw [uIcc_of_le hxm.le]; exact Icc_subset_Icc hx.1 hm_mem.2)).intervalIntegrable
    have hint_mz : IntervalIntegrable h volume m z :=
      (hh_anti.mono
        (by rw [uIcc_of_le hmz.le]; exact Icc_subset_Icc hm_mem.1 hz_mem.2)).intervalIntegrable
    have hint_zy : IntervalIntegrable h volume z y :=
      (hh_anti.mono
        (by rw [uIcc_of_le hz_lt.le]; exact Icc_subset_Icc hz_mem.1 hy.2)).intervalIntegrable
    have h1 : (m - x) * h m ≤ ∫ ρ in x..m, h ρ := by
      calc
        (m - x) * h m = ∫ _ in x..m, h m := by simp
        _ ≤ ∫ ρ in x..m, h ρ :=
          intervalIntegral.integral_mono_on hxm.le intervalIntegrable_const hint_xm fun ρ hρ ↦
            hh_anti ⟨hx.1.trans hρ.1, hρ.2.trans hm_mem.2⟩ hm_mem hρ.2
    have h2 : (z - m) * h z ≤ ∫ ρ in m..z, h ρ := by
      calc
        (z - m) * h z = ∫ _ in m..z, h z := by simp
        _ ≤ ∫ ρ in m..z, h ρ :=
          intervalIntegral.integral_mono_on hmz.le intervalIntegrable_const hint_mz fun ρ hρ ↦
            hh_anti ⟨hm_mem.1.trans hρ.1, hρ.2.trans hz_mem.2⟩ hz_mem hρ.2
    have hleft : (z - x) * h z < lwrFlux v z - lwrFlux v x := by
      rw [hflux_sub hx hz_mem hz_gt.le,
        ← intervalIntegral.integral_add_adjacent_intervals hint_xm hint_mz]
      have hm_gt : h z < h m := hh_strict hm_mem hz_mem hmz
      have hlen : (m - x) + (z - m) = z - x := by ring
      have hpos_mx : 0 < m - x := sub_pos.mpr hxm
      nlinarith
    have hright : lwrFlux v y - lwrFlux v z ≤ (y - z) * h z := by
      rw [hflux_sub hz_mem hy hz_lt.le]
      calc
        ∫ ρ in z..y, h ρ ≤ ∫ _ in z..y, h z :=
          intervalIntegral.integral_mono_on hz_lt.le hint_zy intervalIntegrable_const fun ρ hρ ↦
            hh_anti hz_mem ⟨hz_mem.1.trans hρ.1, hρ.2.trans hy.2⟩ hρ.1
        _ = (y - z) * h z := by simp
    have hrel : α * (z - x) = β * (y - z) := by
      have hx1 : x = (α + β) * x := by rw [hαβ, one_mul]
      have hy1 : y = (α + β) * y := by rw [hαβ, one_mul]
      dsimp [z]
      calc
        α * (α * x + β * y - x) = α * (α * x + β * y - (α + β) * x) := by rw [← hx1]
        _ = α * β * (y - x) := by ring
        _ = β * ((α + β) * y - (α * x + β * y)) := by ring
        _ = β * (y - (α * x + β * y)) := by rw [← hy1]
    have hmul1 : α * ((z - x) * h z) < α * (lwrFlux v z - lwrFlux v x) :=
      mul_lt_mul_of_pos_left hleft hα
    have hmul2 : β * (lwrFlux v y - lwrFlux v z) ≤ β * ((y - z) * h z) :=
      mul_le_mul_of_nonneg_left hright hβ.le
    have heq : α * ((z - x) * h z) = β * ((y - z) * h z) := by
      rw [← mul_assoc, hrel, mul_assoc]
    have hcomb : β * (lwrFlux v y - lwrFlux v z) < α * (lwrFlux v z - lwrFlux v x) :=
      hmul2.trans_lt (heq ▸ hmul1)
    have hsumz : (α + β) * lwrFlux v z = lwrFlux v z := by rw [hαβ, one_mul]
    change α * lwrFlux v x + β * lwrFlux v y < lwrFlux v z
    linarith
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact hord hx hy hlt hα hβ hαβ
  · simpa [add_comm] using hord hy hx hgt hβ hα (by linarith)

/-- Under `IsVelocityV1`, $V(1) = v(1) = 0$. -/
theorem IsVelocityV1.invDensityVel_one {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L) :
    invDensityVel v 1 = 0 := by
  simp [hv.apply_one]

/-- Under `IsVelocityV1`, the inverse-density velocity $V(y) = v(1/y)$ is strictly increasing on
$[1, +\infty)$. -/
theorem IsVelocityV1.strictMonoOn_invDensityVel {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L) :
    StrictMonoOn (invDensityVel v) (Ici 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hy₁_pos : (0 : ℝ) < y₁ := zero_lt_one.trans_le hy₁
  have hy₂_pos : (0 : ℝ) < y₂ := hy₁_pos.trans hlt
  have hmem₁ : 1 / y₁ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ hy₁ hy₁_pos.le⟩
  have hmem₂ : 1 / y₂ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ hy₂ hy₂_pos.le⟩
  exact hv.strictAntiOn hmem₂ hmem₁ (one_div_lt_one_div_of_lt hy₁_pos hlt)

/-- Under `IsVelocityV1`, the inverse-density velocity $V(y) = v(1/y)$ is non-decreasing on
$[1, +\infty)$. -/
theorem IsVelocityV1.monotoneOn_invDensityVel {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L) :
    MonotoneOn (invDensityVel v) (Ici 1) :=
  hv.strictMonoOn_invDensityVel.monotoneOn

/-- Under `IsVelocityV1 v L`, the inverse-density velocity $V(y) = v(1/y)$ is $L$-Lipschitz on
$[1, +\infty)$. -/
theorem IsVelocityV1.lipschitzOnWith_invDensityVel {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) :
    LipschitzOnWith L (invDensityVel v) (Ici 1) := by
  have hinv : LipschitzOnWith 1 (fun y : ℝ ↦ 1 / y) (Ici 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    have hy₁_pos : (0 : ℝ) < y₁ := zero_lt_one.trans_le hy₁
    have hy₂_pos : (0 : ℝ) < y₂ := zero_lt_one.trans_le hy₂
    have hprod : (1 : ℝ) ≤ y₁ * y₂ := one_le_mul_of_one_le_of_one_le hy₁ hy₂
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have hident : 1 / y₁ - 1 / y₂ = (y₂ - y₁) / (y₁ * y₂) := by
      field_simp
    rw [hident, abs_div, abs_of_pos (mul_pos hy₁_pos hy₂_pos), abs_sub_comm]
    exact div_le_self (abs_nonneg _) hprod
  have hmaps : MapsTo (fun y : ℝ ↦ 1 / y) (Ici 1) (Icc 0 1) := fun y hy ↦
    ⟨div_nonneg zero_le_one (zero_le_one.trans hy),
     div_le_one_of_le₀ hy (zero_le_one.trans hy)⟩
  change LipschitzOnWith L (v ∘ fun y : ℝ ↦ 1 / y) (Ici 1)
  rw [← mul_one L]
  exact hv.lipschitzOnWith.comp hinv hmaps

/-- Under `IsVelocityV1`, $0 \le V(y) \le v_{\max}$ for every $y \ge 1$. -/
theorem IsVelocityV1.invDensityVel_bounds {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {y : ℝ} (hy : y ∈ Ici (1 : ℝ)) : 0 ≤ invDensityVel v y ∧ invDensityVel v y ≤ vmax v :=
  hv.bounds ⟨div_nonneg zero_le_one (zero_le_one.trans hy),
    div_le_one_of_le₀ hy (zero_le_one.trans hy)⟩

/-! ### Follow-the-Leader configurations, trajectories, and discrete densities -/

/-- Admissible initial $(N + 1)$-vehicle configuration with minimum inter-vehicle spacing
$\bar{x}_{j+1} - \bar{x}_j \ge 1 / N$. -/
def IsInitialVehicleConfig (N : ℕ) (xBar : Fin (N + 1) → ℝ) : Prop :=
  ∀ j : Fin N, (1 : ℝ) / N ≤ xBar j.succ - xBar j.castSucc

lemma isInitialVehicleConfig_def (N : ℕ) (xBar : Fin (N + 1) → ℝ) :
    IsInitialVehicleConfig N xBar =
      (∀ j : Fin N, (1 : ℝ) / N ≤ xBar j.succ - xBar j.castSucc) := by rfl

@[simp, grind =]
lemma isInitialVehicleConfig_iff (N : ℕ) (xBar : Fin (N + 1) → ℝ) :
    IsInitialVehicleConfig N xBar ↔
      ∀ j : Fin N, (1 : ℝ) / N ≤ xBar j.succ - xBar j.castSucc := by rfl

/-- For $N > 0$, any configuration satisfying `IsInitialVehicleConfig N xBar` has strictly ordered
vehicle positions $\bar{x}_0 < \bar{x}_1 < \dots < \bar{x}_N$. -/
theorem IsInitialVehicleConfig.strictMono {N : ℕ} (hN : 0 < N) {xBar : Fin (N + 1) → ℝ}
    (hx : IsInitialVehicleConfig N xBar) : StrictMono xBar := by
  refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
  have hgap := hx j
  have hpos : (0 : ℝ) < (1 : ℝ) / N := by positivity
  linarith

/-- Uniformly bounded initial support condition for a family of $(N + 1)$-vehicle trajectories
indexed by $N \in \mathbb{N}$: all initial vehicle positions for $N > 0$ lie in a fixed bounded set
$K \subseteq \mathbb{R}$. -/
def HasUniformBoundedInitialSupport (x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ) (K : Set ℝ) : Prop :=
  Bornology.IsBounded K ∧ ∀ N : ℕ, 0 < N → ∀ i : Fin (N + 1), x N 0 i ∈ K

lemma hasUniformBoundedInitialSupport_def (x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ) (K : Set ℝ) :
    HasUniformBoundedInitialSupport x K =
      (Bornology.IsBounded K ∧ ∀ N : ℕ, 0 < N → ∀ i : Fin (N + 1), x N 0 i ∈ K) := by rfl

@[simp, grind =]
lemma hasUniformBoundedInitialSupport_iff (x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ) (K : Set ℝ) :
    HasUniformBoundedInitialSupport x K ↔
      Bornology.IsBounded K ∧ ∀ N : ℕ, 0 < N → ∀ i : Fin (N + 1), x N 0 i ∈ K := by rfl

/-- Solution predicate for the $(N + 1)$-vehicle Follow-the-Leader ODE system on $[0, +\infty)$
with velocity map $v$ and initial configuration `xBar`. -/
def IsFtLSolution (v : ℝ → ℝ) (N : ℕ) (xBar : Fin (N + 1) → ℝ)
    (x : ℝ → Fin (N + 1) → ℝ) : Prop :=
  0 < N ∧
    IsInitialVehicleConfig N xBar ∧
    (∀ i : Fin (N + 1), x 0 i = xBar i) ∧
    (∀ t ≥ 0, ∀ j : Fin N, (1 : ℝ) / N ≤ x t j.succ - x t j.castSucc) ∧
    (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ x s (Fin.last N)) (v 0) (Ici 0) t) ∧
    (∀ t ≥ 0, ∀ j : Fin N,
      HasDerivWithinAt (fun s ↦ x s j.castSucc)
        (v (((1 : ℝ) / N) / (x t j.succ - x t j.castSucc))) (Ici 0) t)

lemma isFtLSolution_def (v : ℝ → ℝ) (N : ℕ) (xBar : Fin (N + 1) → ℝ)
    (x : ℝ → Fin (N + 1) → ℝ) :
    IsFtLSolution v N xBar x =
      (0 < N ∧
        IsInitialVehicleConfig N xBar ∧
        (∀ i : Fin (N + 1), x 0 i = xBar i) ∧
        (∀ t ≥ 0, ∀ j : Fin N, (1 : ℝ) / N ≤ x t j.succ - x t j.castSucc) ∧
        (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ x s (Fin.last N)) (v 0) (Ici 0) t) ∧
        (∀ t ≥ 0, ∀ j : Fin N,
          HasDerivWithinAt (fun s ↦ x s j.castSucc)
            (v (((1 : ℝ) / N) / (x t j.succ - x t j.castSucc))) (Ici 0) t)) := by rfl

@[simp, grind =]
lemma isFtLSolution_iff (v : ℝ → ℝ) (N : ℕ) (xBar : Fin (N + 1) → ℝ)
    (x : ℝ → Fin (N + 1) → ℝ) :
    IsFtLSolution v N xBar x ↔
      0 < N ∧
        IsInitialVehicleConfig N xBar ∧
        (∀ i : Fin (N + 1), x 0 i = xBar i) ∧
        (∀ t ≥ 0, ∀ j : Fin N, (1 : ℝ) / N ≤ x t j.succ - x t j.castSucc) ∧
        (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ x s (Fin.last N)) (v 0) (Ici 0) t) ∧
        (∀ t ≥ 0, ∀ j : Fin N,
          HasDerivWithinAt (fun s ↦ x s j.castSucc)
            (v (((1 : ℝ) / N) / (x t j.succ - x t j.castSucc))) (Ici 0) t) := by rfl

/-- Positivity of $N$ for an FtL solution. -/
theorem IsFtLSolution.pos {v : ℝ → ℝ} {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) : 0 < N :=
  hx.1

/-- Admissibility of the initial configuration of an FtL solution. -/
theorem IsFtLSolution.initialConfig {v : ℝ → ℝ} {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) :
    IsInitialVehicleConfig N xBar :=
  hx.2.1

/-- Initial value condition $x_i(0) = \bar{x}_i$ of an FtL solution. -/
theorem IsFtLSolution.init {v : ℝ → ℝ} {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) (i : Fin (N + 1)) :
    x 0 i = xBar i :=
  hx.2.2.1 i

/-- Minimum spacing $x_{j+1}(t) - x_j(t) \ge 1 / N$ for $t \ge 0$ along an FtL solution. -/
theorem IsFtLSolution.gap_ge {v : ℝ → ℝ} {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t)
    (j : Fin N) : (1 : ℝ) / N ≤ x t j.succ - x t j.castSucc :=
  hx.2.2.2.1 t ht j

/-- Leader derivative law $\dot{x}_N(t) = v(0)$ on $[0, +\infty)$ for an FtL solution. -/
theorem IsFtLSolution.hasDerivWithinAt_last {v : ℝ → ℝ} {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ x s (Fin.last N)) (v 0) (Ici 0) t :=
  hx.2.2.2.2.1 t ht

/-- Follower derivative law $\dot{x}_j(t) = v((1/N)/(x_{j+1}(t) - x_j(t)))$ on $[0, +\infty)$ for
an FtL solution. -/
theorem IsFtLSolution.hasDerivWithinAt_castSucc {v : ℝ → ℝ} {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t)
    (j : Fin N) :
    HasDerivWithinAt (fun s ↦ x s j.castSucc)
      (v (((1 : ℝ) / N) / (x t j.succ - x t j.castSucc))) (Ici 0) t :=
  hx.2.2.2.2.2 t ht j

/-- Strict spatial ordering $x_0(t) < x_1(t) < \dots < x_N(t)$ at every $t \ge 0$ along an FtL
solution. -/
theorem IsFtLSolution.strictMono {v : ℝ → ℝ} {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) :
    StrictMono (x t) :=
  IsInitialVehicleConfig.strictMono hx.pos (hx.gap_ge ht)

/-- Continuity on $[0, +\infty)$ of each vehicle trajectory $s \mapsto x_i(s)$ along an FtL
solution. -/
theorem IsFtLSolution.continuousOn_coord {v : ℝ → ℝ} {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) (i : Fin (N + 1)) :
    ContinuousOn (fun s ↦ x s i) (Ici 0) := by
  refine Fin.lastCases ?_ ?_ i
  · intro t ht
    exact (hx.hasDerivWithinAt_last ht).continuousWithinAt
  · intro j t ht
    exact (hx.hasDerivWithinAt_castSucc ht j).continuousWithinAt

/-- Continuity on $[0, +\infty)$ of the full configuration trajectory $s \mapsto x(s)$ along an
FtL solution. -/
theorem IsFtLSolution.continuousOn {v : ℝ → ℝ} {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) :
    ContinuousOn x (Ici 0) :=
  continuousOn_pi.mpr hx.continuousOn_coord

/-- Discrete local vehicle density $\rho_j^N(t) := \frac{1/N}{x_{j+1}(t) - x_j(t)}$ between
vehicles $j$ and $j + 1$. -/
def discreteDensity (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) (j : Fin N) : ℝ :=
  ((1 : ℝ) / N) / (x t j.succ - x t j.castSucc)

lemma discreteDensity_def (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) (j : Fin N) :
    discreteDensity N x t j = ((1 : ℝ) / N) / (x t j.succ - x t j.castSucc) := by rfl

@[simp, grind =]
lemma discreteDensity_apply (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) (j : Fin N) :
    discreteDensity N x t j = ((1 : ℝ) / N) / (x t j.succ - x t j.castSucc) := by rfl

/-- Inverse discrete local density $y_j^N(t) := \frac{x_{j+1}(t) - x_j(t)}{1/N}$ between vehicles
$j$ and $j + 1$. -/
def invDiscreteDensity (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) (j : Fin N) : ℝ :=
  (x t j.succ - x t j.castSucc) / ((1 : ℝ) / N)

lemma invDiscreteDensity_def (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) (j : Fin N) :
    invDiscreteDensity N x t j = (x t j.succ - x t j.castSucc) / ((1 : ℝ) / N) := by rfl

@[simp, grind =]
lemma invDiscreteDensity_apply (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) (j : Fin N) :
    invDiscreteDensity N x t j = (x t j.succ - x t j.castSucc) / ((1 : ℝ) / N) := by rfl

/-- Reciprocal relation $y_j^N(t) = 1 / \rho_j^N(t)$ between the inverse discrete density and the
discrete density. -/
theorem invDiscreteDensity_eq_one_div_discreteDensity (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ)
    (t : ℝ) (j : Fin N) :
    invDiscreteDensity N x t j = 1 / discreteDensity N x t j := by
  rw [invDiscreteDensity_apply, discreteDensity_apply, one_div_div]

/-- Reciprocal relation $\rho_j^N(t) = 1 / y_j^N(t)$ between the discrete density and the inverse
discrete density. -/
theorem discreteDensity_eq_one_div_invDiscreteDensity (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ)
    (t : ℝ) (j : Fin N) :
    discreteDensity N x t j = 1 / invDiscreteDensity N x t j := by
  rw [invDiscreteDensity_apply, discreteDensity_apply, one_div_div]

/-! ### Eulerian, Lagrangian, and empirical reconstructions -/

/-- Piecewise-constant Eulerian discrete density
$\rho^{E,N}(t, \xi) := \sum_{j=0}^{N-1} \rho_j^N(t) \mathbf{1}_{[x_j(t), x_{j+1}(t))}(\xi)$. -/
def eulerianDensity (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t ξ : ℝ) : ℝ :=
  ∑ j : Fin N, indicator (Ico (x t j.castSucc) (x t j.succ)) (fun _ ↦ discreteDensity N x t j) ξ

lemma eulerianDensity_def (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t ξ : ℝ) :
    eulerianDensity N x t ξ =
      ∑ j : Fin N,
        indicator (Ico (x t j.castSucc) (x t j.succ))
          (fun _ ↦ discreteDensity N x t j) ξ := by rfl

@[simp, grind =]
lemma eulerianDensity_apply (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t ξ : ℝ) :
    eulerianDensity N x t ξ =
      ∑ j : Fin N,
        indicator (Ico (x t j.castSucc) (x t j.succ))
          (fun _ ↦ discreteDensity N x t j) ξ := by rfl

/-- Piecewise-constant inverse Eulerian discrete density
$y^{E,N}(t, \xi) := \sum_{j=0}^{N-1} y_j^N(t) \mathbf{1}_{[x_j(t), x_{j+1}(t))}(\xi)$. -/
def invEulerianDensity (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t ξ : ℝ) : ℝ :=
  ∑ j : Fin N,
    indicator (Ico (x t j.castSucc) (x t j.succ)) (fun _ ↦ invDiscreteDensity N x t j) ξ

lemma invEulerianDensity_def (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t ξ : ℝ) :
    invEulerianDensity N x t ξ =
      ∑ j : Fin N,
        indicator (Ico (x t j.castSucc) (x t j.succ))
          (fun _ ↦ invDiscreteDensity N x t j) ξ := by rfl

@[simp, grind =]
lemma invEulerianDensity_apply (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t ξ : ℝ) :
    invEulerianDensity N x t ξ =
      ∑ j : Fin N,
        indicator (Ico (x t j.castSucc) (x t j.succ))
          (fun _ ↦ invDiscreteDensity N x t j) ξ := by rfl

/-- Empirical Dirac probability measure
$\rho^{D,N}(t) := \frac{1}{N} \sum_{j=0}^{N-1} \delta_{x_j(t)}$ on $\mathbb{R}$. -/
def empiricalMeasure (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) : Measure ℝ :=
  ∑ j : Fin N, ((1 : ℝ≥0∞) / N) • Measure.dirac (x t j.castSucc)

lemma empiricalMeasure_def (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) :
    empiricalMeasure N x t =
      ∑ j : Fin N, ((1 : ℝ≥0∞) / N) • Measure.dirac (x t j.castSucc) := by rfl

@[simp, grind =]
lemma empiricalMeasure_apply_set (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) (s : Set ℝ) :
    empiricalMeasure N x t s =
      ∑ j : Fin N, ((1 : ℝ≥0∞) / N) * (Measure.dirac (x t j.castSucc) s) := by
  simp [empiricalMeasure_def, sum_apply, smul_apply]

/-- Measure on $\mathbb{R}$ with Lebesgue density given by the Eulerian discrete density
$\rho^{E,N}(t, \cdot)$. -/
def eulerianMeasure (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) : Measure ℝ :=
  volume.withDensity (fun ξ ↦ ENNReal.ofReal (eulerianDensity N x t ξ))

lemma eulerianMeasure_def (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) :
    eulerianMeasure N x t =
      volume.withDensity (fun ξ ↦ ENNReal.ofReal (eulerianDensity N x t ξ)) := by rfl

@[simp, grind =]
lemma eulerianMeasure_apply_set (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    eulerianMeasure N x t s =
      ∫⁻ ξ in s, ENNReal.ofReal (eulerianDensity N x t ξ) :=
  withDensity_apply _ hs

/-- Piecewise-constant Lagrangian discrete density
$\rho^{L,N}(t, z) := \sum_{j=0}^{N-1} \rho_j^N(t) \mathbf{1}_{[j/N, (j+1)/N)}(z)$. -/
def lagrangianDensity (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t z : ℝ) : ℝ :=
  ∑ j : Fin N,
    indicator (Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)) (fun _ ↦ discreteDensity N x t j) z

lemma lagrangianDensity_def (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t z : ℝ) :
    lagrangianDensity N x t z =
      ∑ j : Fin N,
        indicator (Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N))
          (fun _ ↦ discreteDensity N x t j) z := by rfl

@[simp, grind =]
lemma lagrangianDensity_apply (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t z : ℝ) :
    lagrangianDensity N x t z =
      ∑ j : Fin N,
        indicator (Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N))
          (fun _ ↦ discreteDensity N x t j) z := by rfl

/-- Piecewise-constant inverse Lagrangian discrete density
$y^{L,N}(t, z) := \sum_{j=0}^{N-1} y_j^N(t) \mathbf{1}_{[j/N, (j+1)/N)}(z)$. -/
def invLagrangianDensity (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t z : ℝ) : ℝ :=
  ∑ j : Fin N,
    indicator (Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)) (fun _ ↦ invDiscreteDensity N x t j) z

lemma invLagrangianDensity_def (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t z : ℝ) :
    invLagrangianDensity N x t z =
      ∑ j : Fin N,
        indicator (Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N))
          (fun _ ↦ invDiscreteDensity N x t j) z := by rfl

@[simp, grind =]
lemma invLagrangianDensity_apply (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t z : ℝ) :
    invLagrangianDensity N x t z =
      ∑ j : Fin N,
        indicator (Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N))
          (fun _ ↦ invDiscreteDensity N x t j) z := by rfl

/-- For $N > 0$, the empirical measure $\rho^{D,N}(t)$ is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_empiricalMeasure {N : ℕ} (hN : 0 < N)
    (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) :
    IsProbabilityMeasure (empiricalMeasure N x t) := by
  refine ⟨?_⟩
  rw [empiricalMeasure_apply_set]
  have hterm : ∀ j : Fin N,
      ((1 : ℝ≥0∞) / N) * Measure.dirac (x t j.castSucc) univ = (1 : ℝ≥0∞) / N := by
    intro j
    simp [Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)

private lemma lintegral_finset_sum_univ {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ ξ, ∑ i : ι, f i ξ) = ∑ i : ι, ∫⁻ ξ, f i ξ := by
  classical
  have hgen : ∀ s : Finset ι, (∫⁻ ξ, ∑ i ∈ s, f i ξ) = ∑ i ∈ s, ∫⁻ ξ, f i ξ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hfn : (fun ξ ↦ ∑ i ∈ insert a s, f i ξ) =
          fun ξ ↦ f a ξ + ∑ i ∈ s, f i ξ := by
        ext ξ
        exact Finset.sum_insert ha
      rw [hfn, lintegral_add_left (hf a), ih, Finset.sum_insert ha]
  exact hgen Finset.univ

/-- When $N > 0$ and the vehicle positions at time $t$ are strictly increasing, the Eulerian
measure $\rho^{E,N}(t)\,d\xi$ is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_eulerianMeasure {N : ℕ} (hN : 0 < N)
    (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) (hmono : StrictMono (x t)) :
    IsProbabilityMeasure (eulerianMeasure N x t) := by
  refine ⟨?_⟩
  rw [eulerianMeasure_apply_set N x t MeasurableSet.univ, Measure.restrict_univ]
  have hnonneg : ∀ j : Fin N, ∀ ξ : ℝ,
      0 ≤ indicator (Ico (x t j.castSucc) (x t j.succ))
        (fun _ ↦ discreteDensity N x t j) ξ := by
    intro j ξ
    refine indicator_nonneg (fun _ _ ↦ ?_) ξ
    have hlt : x t j.castSucc < x t j.succ := hmono Fin.castSucc_lt_succ
    exact div_nonneg (by positivity) (sub_pos.mpr hlt).le
  have hfn : (fun ξ ↦ ENNReal.ofReal (eulerianDensity N x t ξ)) =
      fun ξ ↦ ∑ j : Fin N,
        indicator (Ico (x t j.castSucc) (x t j.succ))
          (fun _ ↦ ENNReal.ofReal (discreteDensity N x t j)) ξ := by
    ext ξ
    rw [eulerianDensity_apply, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnonneg j ξ)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hξ : ξ ∈ Ico (x t j.castSucc) (x t j.succ) <;> simp [hξ]
  rw [hfn, lintegral_finset_sum_univ _ (fun _ ↦ measurable_const.indicator measurableSet_Ico)]
  have hterm : ∀ j : Fin N,
      (∫⁻ ξ, indicator (Ico (x t j.castSucc) (x t j.succ))
        (fun _ ↦ ENNReal.ofReal (discreteDensity N x t j)) ξ) = (1 : ℝ≥0∞) / N := by
    intro j
    have hlt : x t j.castSucc < x t j.succ := hmono Fin.castSucc_lt_succ
    have hgap : 0 < x t j.succ - x t j.castSucc := sub_pos.mpr hlt
    rw [lintegral_indicator measurableSet_Ico, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Ico, discreteDensity_apply, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ hgap.ne', ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hN),
      ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)

/-! ### Compactly supported probability measures, CDF, pseudo-inverse, and 1-Wasserstein -/

/-- Space $\mathcal{P}_c(\mathbb{R})$ of probability measures on $\mathbb{R}$ with bounded
(equivalently, compact) topological support. -/
def IsCompactProbMeasure (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ Bornology.IsBounded (Measure.support μ)

lemma isCompactProbMeasure_def (μ : Measure ℝ) :
    IsCompactProbMeasure μ =
      (IsProbabilityMeasure μ ∧ Bornology.IsBounded (Measure.support μ)) := by rfl

@[simp, grind =]
lemma isCompactProbMeasure_iff (μ : Measure ℝ) :
    IsCompactProbMeasure μ ↔
      IsProbabilityMeasure μ ∧ Bornology.IsBounded (Measure.support μ) := by rfl

/-- Cumulative distribution function $F_\mu(\xi) := \mu((-\infty, \xi])$ of a measure on
$\mathbb{R}$, defined via `ProbabilityTheory.cdf`. -/
def cumulDist (μ : Measure ℝ) (ξ : ℝ) : ℝ :=
  ProbabilityTheory.cdf μ ξ

lemma cumulDist_def (μ : Measure ℝ) (ξ : ℝ) :
    cumulDist μ ξ = ProbabilityTheory.cdf μ ξ := by rfl

@[simp, grind =]
lemma cumulDist_apply (μ : Measure ℝ) (ξ : ℝ) :
    cumulDist μ ξ = ProbabilityTheory.cdf μ ξ := by rfl

/-- For a probability measure $\mu$ on $\mathbb{R}$, $F_\mu(\xi) = \mu((-\infty, \xi])$. -/
theorem cumulDist_eq_measureReal_Iic (μ : Measure ℝ) [IsProbabilityMeasure μ] (ξ : ℝ) :
    cumulDist μ ξ = μ.real (Iic ξ) := by
  rw [cumulDist_apply, cdf_eq_real]

/-- Left-continuous quantile pseudo-inverse
$X_\mu(z) := \inf\{\xi \in \mathbb{R} : z \le F_\mu(\xi)\}$ of `cumulDist μ`. -/
def pseudoInverse (μ : Measure ℝ) (z : ℝ) : ℝ :=
  sInf {ξ : ℝ | z ≤ cumulDist μ ξ}

lemma pseudoInverse_def (μ : Measure ℝ) (z : ℝ) :
    pseudoInverse μ z = sInf {ξ : ℝ | z ≤ cumulDist μ ξ} := by rfl

@[simp, grind =]
lemma pseudoInverse_apply (μ : Measure ℝ) (z : ℝ) :
    pseudoInverse μ z = sInf {ξ : ℝ | z ≤ cumulDist μ ξ} := by rfl

/-- Exact agreement between `pseudoInverse` and `MeasureTheory.Measure.quantile` for all levels
$z \in \mathbb{R}$. -/
theorem pseudoInverse_eq_quantile (μ : Measure ℝ) (z : ℝ) :
    pseudoInverse μ z = μ.quantile z := by
  rw [pseudoInverse_def, Measure.quantile_def]
  rfl

/-- Agreement between `pseudoInverse` and `MeasureTheory.Measure.quantile` on $(0, 1)$. -/
theorem pseudoInverse_eq_quantile_of_mem_Ioo (μ : Measure ℝ) {z : ℝ} (_hz : z ∈ Ioo (0 : ℝ) 1) :
    pseudoInverse μ z = μ.quantile z :=
  pseudoInverse_eq_quantile μ z

/-- Real-valued 1-Wasserstein distance $W_1(\mu, \nu)$ on $\mathbb{R}$, defined as the real part of
`TauCeti.wassersteinEDist 1 μ ν`. -/
def wasserstein1 (μ ν : Measure ℝ) : ℝ :=
  (TauCeti.wassersteinEDist 1 μ ν).toReal

lemma wasserstein1_def (μ ν : Measure ℝ) :
    wasserstein1 μ ν = (TauCeti.wassersteinEDist 1 μ ν).toReal := by rfl

@[simp, grind =]
lemma wasserstein1_apply (μ ν : Measure ℝ) :
    wasserstein1 μ ν = (TauCeti.wassersteinEDist 1 μ ν).toReal := by rfl

/-- Non-negativity of `wasserstein1`. -/
theorem wasserstein1_nonneg (μ ν : Measure ℝ) : 0 ≤ wasserstein1 μ ν :=
  ENNReal.toReal_nonneg

/-- Self-distance $W_1(\mu, \mu) = 0$ for any measure $\mu$ on $\mathbb{R}$. -/
theorem wasserstein1_self (μ : Measure ℝ) : wasserstein1 μ μ = 0 := by
  simp

/-- Symmetry $W_1(\mu, \nu) = W_1(\nu, \mu)$ of `wasserstein1`. -/
theorem wasserstein1_comm (μ ν : Measure ℝ) : wasserstein1 μ ν = wasserstein1 ν μ := by
  rw [wasserstein1_def, wasserstein1_def, TauCeti.wassersteinEDist_comm measurable_edist]

/-- For any compactly supported probability measure $\mu$ on $\mathbb{R}$, there exist bounds
$a \le b$ such that $F_\mu(\xi) = 0$ for $\xi < a$ and $F_\mu(\xi) = 1$ for $\xi \ge b$. -/
theorem IsCompactProbMeasure.exists_cumulDist_eq_zero_and_one {μ : Measure ℝ}
    (hμ : IsCompactProbMeasure μ) :
    ∃ a b : ℝ, a ≤ b ∧ (∀ ξ < a, cumulDist μ ξ = 0) ∧ (∀ ξ ≥ b, cumulDist μ ξ = 1) := by
  have : IsProbabilityMeasure μ := hμ.1
  obtain ⟨R, hR⟩ := hμ.2.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 0 + 1
  have hsupp : Measure.support μ ⊆ Icc (-M) M := by
    intro x hx
    have hxR := hR hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hxR
    exact ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
  refine ⟨-M, M, by linarith [le_max_right R 0], ?_, ?_⟩
  · intro ξ hξ
    rw [cumulDist_eq_measureReal_Iic, measureReal_def]
    have hsub : Iic ξ ⊆ (Measure.support μ)ᶜ := fun y hy hys ↦
      not_le.mpr hξ ((hsupp hys).1.trans hy)
    simp [measure_mono_null hsub μ.measure_compl_support]
  · intro ξ hξ
    rw [cumulDist_eq_measureReal_Iic, measureReal_def]
    have hsub : Ioi ξ ⊆ (Measure.support μ)ᶜ := fun y hy hys ↦
      not_lt.mpr ((hsupp hys).2.trans hξ) hy
    have hcompl : μ (Ioi ξ) = 0 := measure_mono_null hsub μ.measure_compl_support
    have huniv : μ (Iic ξ) + μ (Ioi ξ) = 1 := by
      rw [← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
        Iic_union_Ioi, measure_univ]
    rw [hcompl, add_zero] at huniv
    simp [huniv]

private lemma integrable_cumulDist_sub_of_isCompactProbMeasure {μ ν : Measure ℝ}
    (hμ : IsCompactProbMeasure μ) (hν : IsCompactProbMeasure ν) :
    Integrable (fun ξ ↦ cumulDist μ ξ - cumulDist ν ξ) volume := by
  have : IsProbabilityMeasure μ := hμ.1
  have : IsProbabilityMeasure ν := hν.1
  obtain ⟨a₁, b₁, _, hμ0, hμ1⟩ := hμ.exists_cumulDist_eq_zero_and_one
  obtain ⟨a₂, b₂, _, hν0, hν1⟩ := hν.exists_cumulDist_eq_zero_and_one
  let a : ℝ := min a₁ a₂
  let b : ℝ := max b₁ b₂
  have hmeas : Measurable (fun ξ ↦ cumulDist μ ξ - cumulDist ν ξ) :=
    (cdf μ).mono.measurable.sub (cdf ν).mono.measurable
  have hdom : Integrable (indicator (Icc a b) (fun _ : ℝ ↦ (1 : ℝ))) volume :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ Icc a b
  · rw [indicator_of_mem hξ, Real.norm_eq_abs, cumulDist_apply, cumulDist_apply]
    exact abs_sub_le_iff.mpr
      ⟨by linarith [cdf_nonneg ν ξ, cdf_le_one μ ξ],
       by linarith [cdf_nonneg μ ξ, cdf_le_one ν ξ]⟩
  · rw [indicator_of_notMem hξ, Real.norm_eq_abs]
    rw [mem_Icc, not_and_or, not_le, not_le] at hξ
    rcases hξ with hlt | hgt
    · rw [hμ0 ξ (hlt.trans_le (min_le_left _ _)), hν0 ξ (hlt.trans_le (min_le_right _ _))]
      simp
    · rw [hμ1 ξ ((le_max_left _ _).trans hgt.le), hν1 ξ ((le_max_right _ _).trans hgt.le)]
      simp

/-- Finiteness of `TauCeti.wassersteinEDist 1 μ ν` for compactly supported probability measures on
$\mathbb{R}$. -/
theorem wassersteinEDist_one_ne_top_of_isCompactProbMeasure {μ ν : Measure ℝ}
    (hμ : IsCompactProbMeasure μ) (hν : IsCompactProbMeasure ν) :
    TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ := by
  have : IsProbabilityMeasure μ := hμ.1
  have : IsProbabilityMeasure ν := hν.1
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ ν]
  exact (integrable_cumulDist_sub_of_isCompactProbMeasure hμ hν).2.ne

/-- Triangle inequality for `wasserstein1` on compactly supported probability measures. -/
theorem wasserstein1_triangle {μ ν ρ : Measure ℝ}
    (hμ : IsCompactProbMeasure μ) (hν : IsCompactProbMeasure ν) (hρ : IsCompactProbMeasure ρ) :
    wasserstein1 μ ρ ≤ wasserstein1 μ ν + wasserstein1 ν ρ := by
  have : IsProbabilityMeasure ν := hν.1
  rw [wasserstein1_def, wasserstein1_def, wasserstein1_def,
    ← ENNReal.toReal_add (wassersteinEDist_one_ne_top_of_isCompactProbMeasure hμ hν)
      (wassersteinEDist_one_ne_top_of_isCompactProbMeasure hν hρ)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr
      ⟨wassersteinEDist_one_ne_top_of_isCompactProbMeasure hμ hν,
       wassersteinEDist_one_ne_top_of_isCompactProbMeasure hν hρ⟩)
    (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl μ ν ρ)

/-- One-dimensional CDF representation of the 1-Wasserstein distance for compactly supported
probability measures: $W_1(\mu, \nu) = \int_{\mathbb{R}} |F_\mu(\xi) - F_\nu(\xi)|\,d\xi$. -/
theorem wasserstein1_eq_integral_abs_cumulDist_sub {μ ν : Measure ℝ}
    (hμ : IsCompactProbMeasure μ) (hν : IsCompactProbMeasure ν) :
    wasserstein1 μ ν = ∫ ξ : ℝ, |cumulDist μ ξ - cumulDist ν ξ| := by
  have : IsProbabilityMeasure μ := hμ.1
  have : IsProbabilityMeasure ν := hν.1
  have hint := integrable_cumulDist_sub_of_isCompactProbMeasure hμ hν
  rw [wasserstein1_apply, TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ ν]
  simpa [Real.norm_eq_abs, cumulDist_apply] using
    (integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable).symm

/-- One-dimensional pseudo-inverse representation of the 1-Wasserstein distance for compactly
supported probability measures:
$W_1(\mu, \nu) = \int_{[0, 1]} |X_\mu(z) - X_\nu(z)|\,dz$. -/
theorem wasserstein1_eq_setIntegral_abs_pseudoInverse_sub {μ ν : Measure ℝ}
    (hμ : IsCompactProbMeasure μ) (hν : IsCompactProbMeasure ν) :
    wasserstein1 μ ν = ∫ z in Icc (0 : ℝ) 1, |pseudoInverse μ z - pseudoInverse ν z| := by
  have : IsProbabilityMeasure μ := hμ.1
  have : IsProbabilityMeasure ν := hν.1
  have hmeas : AEStronglyMeasurable (fun z ↦ μ.quantile z - ν.quantile z)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((Measure.measurable_quantile μ).sub (Measure.measurable_quantile ν)).aestronglyMeasurable
  rw [wasserstein1_apply, TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ ν,
    ← TauCeti.lintegral_enorm_quantile_sub_eq_lintegral_enorm_cdf_sub μ ν,
    ← integral_norm_eq_lintegral_eNorm hmeas, ← setIntegral_congr_set Ioo_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
  rw [Real.norm_eq_abs, ← pseudoInverse_eq_quantile, ← pseudoInverse_eq_quantile]

/-- For $N > 0$, the empirical measure $\rho^{D,N}(t)$ belongs to $\mathcal{P}_c(\mathbb{R})$. -/
theorem isCompactProbMeasure_empiricalMeasure {N : ℕ} (hN : 0 < N)
    (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) :
    IsCompactProbMeasure (empiricalMeasure N x t) := by
  refine ⟨isProbabilityMeasure_empiricalMeasure hN x t, ?_⟩
  let s : Finset ℝ := Finset.univ.image (fun j : Fin N ↦ x t j.castSucc)
  have hsupp : Measure.support (empiricalMeasure N x t) ⊆ (s : Set ℝ) := by
    refine Measure.support_subset_of_isClosed s.finite_toSet.isClosed ?_
    rw [mem_ae_iff, empiricalMeasure_apply_set]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmeas : MeasurableSet (s : Set ℝ)ᶜ := s.finite_toSet.isClosed.measurableSet.compl
    have hmem : x t j.castSucc ∈ (s : Set ℝ) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    simp [Measure.dirac_apply' _ hmeas, hmem]
  exact s.finite_toSet.isBounded.subset hsupp

/-- When $N > 0$ and $x(t)$ is strictly increasing, the Eulerian measure $\rho^{E,N}(t)\,d\xi$
belongs to $\mathcal{P}_c(\mathbb{R})$ with support contained in $[x_0(t), x_N(t)]$. -/
theorem isCompactProbMeasure_eulerianMeasure {N : ℕ} (hN : 0 < N)
    (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) (hmono : StrictMono (x t)) :
    IsCompactProbMeasure (eulerianMeasure N x t) := by
  refine ⟨isProbabilityMeasure_eulerianMeasure hN x t hmono, ?_⟩
  have hsupp : Measure.support (eulerianMeasure N x t) ⊆ Icc (x t 0) (x t (Fin.last N)) := by
    refine Measure.support_subset_of_isClosed isClosed_Icc ?_
    rw [mem_ae_iff, eulerianMeasure_apply_set N x t isClosed_Icc.measurableSet.compl]
    have hcongr : ∫⁻ ξ in (Icc (x t 0) (x t (Fin.last N)))ᶜ,
        ENNReal.ofReal (eulerianDensity N x t ξ) =
        ∫⁻ _ in (Icc (x t 0) (x t (Fin.last N)))ᶜ, 0 := by
      refine setLIntegral_congr_fun isClosed_Icc.measurableSet.compl fun ξ hξ ↦ ?_
      have hzero : eulerianDensity N x t ξ = 0 := by
        rw [eulerianDensity_apply]
        refine Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (fun hmem ↦ hξ ?_) _
        exact ⟨(hmono.monotone (Fin.zero_le j.castSucc)).trans hmem.1,
          hmem.2.le.trans (hmono.monotone (Fin.le_last j.succ))⟩
      rw [hzero]
      simp
    rw [hcongr]
    simp
  exact (Metric.isBounded_Icc _ _).subset hsupp

/-! ### Convergence predicates, atomization schemes, and benchmark velocity -/

/-- Weak-star convergence in $L^\infty(\mathbb{R})$ of a sequence $(u_N)$ to $u_{\mathrm{lim}}$. -/
def TendstoWeakStarLInf (u : ℕ → ℝ → ℝ) (uLim : ℝ → ℝ) : Prop :=
  (∀ᶠ N in atTop, MemLp (u N) ∞ volume) ∧
    MemLp uLim ∞ volume ∧
    ∀ φ : ℝ → ℝ, Integrable φ volume →
      Tendsto (fun N ↦ ∫ ξ, φ ξ * u N ξ) atTop (𝓝 (∫ ξ, φ ξ * uLim ξ))

lemma tendstoWeakStarLInf_def (u : ℕ → ℝ → ℝ) (uLim : ℝ → ℝ) :
    TendstoWeakStarLInf u uLim =
      ((∀ᶠ N in atTop, MemLp (u N) ∞ volume) ∧
        MemLp uLim ∞ volume ∧
        ∀ φ : ℝ → ℝ, Integrable φ volume →
          Tendsto (fun N ↦ ∫ ξ, φ ξ * u N ξ) atTop (𝓝 (∫ ξ, φ ξ * uLim ξ))) := by rfl

@[simp, grind =]
lemma tendstoWeakStarLInf_iff (u : ℕ → ℝ → ℝ) (uLim : ℝ → ℝ) :
    TendstoWeakStarLInf u uLim ↔
      (∀ᶠ N in atTop, MemLp (u N) ∞ volume) ∧
        MemLp uLim ∞ volume ∧
        ∀ φ : ℝ → ℝ, Integrable φ volume →
          Tendsto (fun N ↦ ∫ ξ, φ ξ * u N ξ) atTop (𝓝 (∫ ξ, φ ξ * uLim ξ)) := by rfl

/-- Strong convergence in $L^1_{\mathrm{loc}}([0, +\infty) \times \mathbb{R})$ of a sequence of
space-time functions $(u_N)$ to $u_{\mathrm{lim}}$. -/
def TendstoL1LocSpaceTime (u : ℕ → ℝ → ℝ → ℝ) (uLim : ℝ → ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ K : Set ℝ, IsCompact K →
    Tendsto
      (fun N ↦ eLpNorm (fun p : ℝ × ℝ ↦ u N p.1 p.2 - uLim p.1 p.2) 1
        (volume.restrict (Icc 0 T ×ˢ K)))
      atTop (𝓝 0)

lemma tendstoL1LocSpaceTime_def (u : ℕ → ℝ → ℝ → ℝ) (uLim : ℝ → ℝ → ℝ) :
    TendstoL1LocSpaceTime u uLim =
      (∀ T : ℝ, 0 ≤ T → ∀ K : Set ℝ, IsCompact K →
        Tendsto
          (fun N ↦ eLpNorm (fun p : ℝ × ℝ ↦ u N p.1 p.2 - uLim p.1 p.2) 1
            (volume.restrict (Icc 0 T ×ˢ K)))
          atTop (𝓝 0)) := by rfl

@[simp, grind =]
lemma tendstoL1LocSpaceTime_iff (u : ℕ → ℝ → ℝ → ℝ) (uLim : ℝ → ℝ → ℝ) :
    TendstoL1LocSpaceTime u uLim ↔
      ∀ T : ℝ, 0 ≤ T → ∀ K : Set ℝ, IsCompact K →
        Tendsto
          (fun N ↦ eLpNorm (fun p : ℝ × ℝ ↦ u N p.1 p.2 - uLim p.1 p.2) 1
            (volume.restrict (Icc 0 T ×ˢ K)))
          atTop (𝓝 0) := by rfl

/-- Measure on $\mathbb{R}$ with Lebesgue density $\bar{\rho}$. -/
def densityMeasure (barRho : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun ξ ↦ ENNReal.ofReal (barRho ξ))

lemma densityMeasure_def (barRho : ℝ → ℝ) :
    densityMeasure barRho = volume.withDensity (fun ξ ↦ ENNReal.ofReal (barRho ξ)) := by rfl

@[simp, grind =]
lemma densityMeasure_apply_set (barRho : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    densityMeasure barRho s = ∫⁻ ξ in s, ENNReal.ofReal (barRho ξ) :=
  withDensity_apply _ hs

private def dfrAux (barRho : ℝ → ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => sInf (Measure.support (densityMeasure barRho))
  | k + 1 => sSup {ξ : ℝ | ∫ y in Icc (dfrAux barRho N k) ξ, barRho y < (1 : ℝ) / N}

/-- Di Francesco--Rosini equal-mass initial vehicle positions associated with an initial density
$\bar{\rho}$ and discretization parameter $N$. -/
def dfrInitialPos (barRho : ℝ → ℝ) (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  dfrAux barRho N j.val

lemma dfrInitialPos_def (barRho : ℝ → ℝ) (N : ℕ) :
    dfrInitialPos barRho N 0 = sInf (Measure.support (densityMeasure barRho)) ∧
      ∀ j : Fin N, dfrInitialPos barRho N j.succ =
        sSup {ξ : ℝ |
          ∫ y in Icc (dfrInitialPos barRho N j.castSucc) ξ, barRho y < (1 : ℝ) / N} := by
  exact ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
lemma dfrInitialPos_zero (barRho : ℝ → ℝ) (N : ℕ) :
    dfrInitialPos barRho N 0 = sInf (Measure.support (densityMeasure barRho)) := by rfl

@[simp, grind =]
lemma dfrInitialPos_succ (barRho : ℝ → ℝ) (N : ℕ) (j : Fin N) :
    dfrInitialPos barRho N j.succ =
      sSup {ξ : ℝ |
        ∫ y in Icc (dfrInitialPos barRho N j.castSucc) ξ, barRho y < (1 : ℝ) / N} := by
  rfl

/-- Modified oscillating atomization scheme shifting odd interior nodes of `dfrInitialPos` to the
midpoint with their predecessor while keeping even nodes and the leading node $j = N$ fixed. -/
def modifiedDfrInitialPos (barRho : ℝ → ℝ) (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  if Even j.val ∨ j.val = N then
    dfrInitialPos barRho N j
  else
    (dfrInitialPos barRho N ⟨j.val - 1, by omega⟩ + dfrInitialPos barRho N j) / 2

lemma modifiedDfrInitialPos_def (barRho : ℝ → ℝ) (N : ℕ) (j : Fin (N + 1)) :
    modifiedDfrInitialPos barRho N j =
      if Even j.val ∨ j.val = N then
        dfrInitialPos barRho N j
      else
        (dfrInitialPos barRho N ⟨j.val - 1, by omega⟩ + dfrInitialPos barRho N j) / 2 := by rfl

@[simp, grind =]
lemma modifiedDfrInitialPos_apply (barRho : ℝ → ℝ) (N : ℕ) (j : Fin (N + 1)) :
    modifiedDfrInitialPos barRho N j =
      if Even j.val ∨ j.val = N then
        dfrInitialPos barRho N j
      else
        (dfrInitialPos barRho N ⟨j.val - 1, by omega⟩ + dfrInitialPos barRho N j) / 2 := by rfl

/-- Bonzani--Mussone exponential traffic velocity profile
$v(\rho) := \exp(\rho / (\rho - 1))$ for $\rho < 1$ and $0$ for $\rho \ge 1$. -/
def bonzaniMussoneVel (ρ : ℝ) : ℝ :=
  if ρ < 1 then Real.exp (ρ / (ρ - 1)) else 0

lemma bonzaniMussoneVel_def (ρ : ℝ) :
    bonzaniMussoneVel ρ = if ρ < 1 then Real.exp (ρ / (ρ - 1)) else 0 := by rfl

@[simp, grind =]
lemma bonzaniMussoneVel_apply (ρ : ℝ) :
    bonzaniMussoneVel ρ = if ρ < 1 then Real.exp (ρ / (ρ - 1)) else 0 := by rfl

end Papers.arxiv_2403_11526

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Aigner, Marcus Waurick, "A simple
   way to well-posedness in H1 of a delay differential equation from cell biology",
   arXiv:2406.06630, https://arxiv.org/abs/2406.06630, DOI:
   https://doi.org/10.1016/j.jde.2025.113241. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Basic and Further Model Assumptions for Stem-Cell Maturation DDEs

This module formalizes the regularity, positivity, horizon, and growth hypotheses for the
two-compartment state-dependent delay differential equation modeling stem-cell maturation:
$$
  w'(t) = q(v(t))\, w(t), \qquad
  v'(t) = \beta(v(t - \tau(v_t)))\, w(t - \tau(v_t))\, \mathcal{G}(v_t) - \mu\, v(t),
$$
where the maturation characteristic $y_\varphi'(s) = -g(y_\varphi(s), \varphi(-s))$ with
$y_\varphi(0) = x_2$ determines the state-dependent maturation delay $\tau(\varphi) \in [0, h]$ via
$y_\varphi(\tau(\varphi)) = x_1$ over the backward time horizon $h = b / K$, and
$$
  \mathcal{G}(\psi) = g(x_2, \psi(0))
    \exp\!\left(\int_0^{\tau(\psi)} (d - D_1 g)(y_\psi(s), \psi(-s))\, \mathrm{d}s\right).
$$

All model hypotheses are formulated directly as pure `Prop` predicates on canonical functions
`q β : ℝ → ℝ` and `d g : ℝ × ℝ → ℝ` together with interval domains `I J : Set ℝ` and real
parameters `x₁ x₂ b ε K : ℝ`.

## Main declarations

* `Papers.arxiv_2406_06630.maturationHorizon`: the backward time horizon $h = b / K$, with
  `maturationHorizon_pos` and `mul_maturationHorizon`.
* `Papers.arxiv_2406_06630.partialDerivFst`: partial derivative $D_1 g(x, z)$ with respect to the
  first (maturity) variable, together with `abs_partialDerivFst_le_of_lipschitzOnWith` and
  `measurable_partialDerivFst_fst`.
* `Papers.arxiv_2406_06630.aestronglyMeasurable_comp_of_lipschitz_snd`,
  `Papers.arxiv_2406_06630.integrableOn_comp_of_lipschitz_snd`,
  `Papers.arxiv_2406_06630.intervalIntegrable_comp_of_lipschitz_snd`: Carathéodory superposition
  measurability and integrability for `u ↦ f (u, γ u)`.
* `Papers.arxiv_2406_06630.IsLocallySecondLipschitzOn`: local Lipschitz continuity of
  `f : ℝ × ℝ → ℝ` in its second component on `J ×ˢ I`, its algebraic closure rules,
  `isLocallySecondLipschitzOn_of_locallyLipschitzOn`, the compact-slice uniform Lipschitz lemma
  `IsLocallySecondLipschitzOn.exists_lipschitz_in_snd_on_Icc`, and
  `exists_nonneg_abs_sub_partialDerivFst_le_of_isCompact`.
* `Papers.arxiv_2406_06630.IsBasicAssumptions`,
  `Papers.arxiv_2406_06630.IsGlobalBasicAssumptions`,
  `Papers.arxiv_2406_06630.IsFurtherAssumptions`,
  `Papers.arxiv_2406_06630.IsGlobalFurtherAssumptions`: local and global well-posedness and
  global-existence hypotheses with full projection and boundedness APIs.
* `Papers.arxiv_2406_06630.bioGrowthRate`,
  `Papers.arxiv_2406_06630.bioMaturationInflow`,
  `Papers.arxiv_2406_06630.bioProgenitorNetRate`,
  `Papers.arxiv_2406_06630.bioMaturationSpeed`,
  `Papers.arxiv_2406_06630.isGlobalBasicAssumptions_bio`,
  `Papers.arxiv_2406_06630.isGlobalFurtherAssumptions_bio`: explicit smooth Hill-type cell-biology
  regulation rates satisfying both the basic and further global assumptions, paired with sharpness
  and separation witnesses (`isLocallySecondLipschitzOn_abs_fst_rpow_half`,
  `not_locallyLipschitz_abs_fst_rpow_half`).

## Source correspondence

* Source: Bernhard Aigner and Marcus Waurick, *A simple way to well-posedness in $H^1$ of a delay
  differential equation from cell biology*, `arXiv:2406.06630`.
* `\label{Assumptions}` (Assumptions 2.2, lines 233–247): `maturationHorizon`, `partialDerivFst`,
  `IsLocallySecondLipschitzOn`, `IsBasicAssumptions`, `IsGlobalBasicAssumptions`. On totalized
  ambient functions `ℝ → ℝ` and `ℝ × ℝ → ℝ`, `IsBasicAssumptions` makes explicit the domain
  conditions implicit in `\label{Assumptions}` (`I.Nonempty`, `0 < b`, and
  `Metric.closedBall x₂ b ⊆ J`, from which `[x₁, x₂] ⊆ J` follows via
  `IsBasicAssumptions.Icc_subset_J`).
* `\label{Furhter assumptions}` (Assumptions 2.3, lines 250–258): `IsFurtherAssumptions`,
  `IsGlobalFurtherAssumptions`, `isFurtherAssumptions_of_bounded`,
  `isGlobalFurtherAssumptions_of_bounded`.
* Subsection 2.1 biological setting (lines 165–183, Hill-type bounded smooth regulation rates after
  Doumic et al. 2011 and Alarcón et al. 2011): `bioGrowthRate`, `bioMaturationInflow`,
  `bioProgenitorNetRate`, `bioMaturationSpeed`, `isGlobalBasicAssumptions_bio`,
  `isGlobalFurtherAssumptions_bio`, `abs_bioMaturationInflow_le_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2406_06630

/-! ### Backward time horizon and partial derivative in the first component -/

/-- The backward time horizon $h = b / K$ associated with closed-ball radius $b$ and upper
maturation speed bound $K$. -/
def maturationHorizon (b K : ℝ) : ℝ := b / K

theorem maturationHorizon_def (b K : ℝ) : maturationHorizon b K = b / K := by rfl

/-- When both radius `b` and upper maturation speed `K` are strictly positive, the backward time
horizon `maturationHorizon b K` is strictly positive. -/
theorem maturationHorizon_pos {b K : ℝ} (hb : 0 < b) (hK : 0 < K) : 0 < maturationHorizon b K :=
  div_pos hb hK

/-- When `0 ≤ b` and `0 ≤ K`, the backward time horizon `maturationHorizon b K` is nonnegative. -/
theorem maturationHorizon_nonneg {b K : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K) : 0 ≤ maturationHorizon b K :=
  div_nonneg hb hK

/-- Multiplying `maturationHorizon b K` on the left by a nonzero `K` recovers `b`. -/
theorem mul_maturationHorizon {b K : ℝ} (hK : K ≠ 0) : K * maturationHorizon b K = b :=
  mul_div_cancel₀ b hK

/-- Multiplying `maturationHorizon b K` on the right by a nonzero `K` recovers `b`. -/
theorem maturationHorizon_mul {b K : ℝ} (hK : K ≠ 0) : maturationHorizon b K * K = b :=
  div_mul_cancel₀ b hK

/-- Partial derivative $D_1 g(p_1, p_2)$ of `g : ℝ × ℝ → ℝ` with respect to its first coordinate. -/
def partialDerivFst (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun u ↦ g (u, p.2)) p.1

theorem partialDerivFst_def (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDerivFst g p = deriv (fun u ↦ g (u, p.2)) p.1 := by rfl

@[simp, grind =]
theorem partialDerivFst_apply (g : ℝ × ℝ → ℝ) (x z : ℝ) :
    partialDerivFst g (x, z) = deriv (fun u ↦ g (u, z)) x := by rfl

/-- If `g : ℝ × ℝ → ℝ` is `L`-Lipschitz on `J ×ˢ I` with `J` open, then for every `x ∈ J` and
`z ∈ I` the first-coordinate partial derivative satisfies `|partialDerivFst g (x, z)| ≤ L`. -/
theorem abs_partialDerivFst_le_of_lipschitzOnWith {J I : Set ℝ} {g : ℝ × ℝ → ℝ} {L : ℝ≥0}
    {x z : ℝ} (hJ : IsOpen J) (hx : x ∈ J) (hz : z ∈ I) (hg : LipschitzOnWith L g (J ×ˢ I)) :
    |partialDerivFst g (x, z)| ≤ L := by
  have hlip : LipschitzOnWith L (fun u ↦ g (u, z)) J :=
    LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ by
      simpa only [dist_prod_same_right] using hg.dist_le_mul (u₁, z) ⟨hu₁, hz⟩ (u₂, z) ⟨hu₂, hz⟩
  simpa only [partialDerivFst_apply, Real.norm_eq_abs] using
    norm_deriv_le_of_lipschitzOn (hJ.mem_nhds hx) hlip

/-- For every fixed second coordinate `z : ℝ`, `x ↦ partialDerivFst g (x, z)` is Borel
measurable. -/
theorem measurable_partialDerivFst_fst (g : ℝ × ℝ → ℝ) (z : ℝ) :
    Measurable fun x ↦ partialDerivFst g (x, z) :=
  measurable_deriv fun u ↦ g (u, z)

/-! ### Carathéodory superposition measurability and integrability -/

/-- If `f : ℝ × ℝ → ℝ` is Borel measurable in its first coordinate for each `z ∈ Icc c₁ c₂` and
uniformly Lipschitz in its second coordinate across `Icc x₁ x₂ ×ˢ Icc c₁ c₂`, then for every
curve `γ : ℝ → ℝ` continuous on `Icc x₁ x₂` with `MapsTo γ (Icc x₁ x₂) (Icc c₁ c₂)`, the composite
`u ↦ f (u, γ u)` is almost everywhere strongly measurable on `volume.restrict (Icc x₁ x₂)`. -/
theorem aestronglyMeasurable_comp_of_lipschitz_snd {x₁ x₂ c₁ c₂ : ℝ} {f : ℝ × ℝ → ℝ}
    {γ : ℝ → ℝ} (hc : c₁ ≤ c₂) (hf_meas : ∀ z ∈ Icc c₁ c₂, Measurable fun x ↦ f (x, z))
    (hf_lip : ∃ L : ℝ≥0, ∀ x ∈ Icc x₁ x₂, ∀ z₁ ∈ Icc c₁ c₂, ∀ z₂ ∈ Icc c₁ c₂,
      |f (x, z₁) - f (x, z₂)| ≤ L * |z₁ - z₂|)
    (hγ_cont : ContinuousOn γ (Icc x₁ x₂)) (hγ_maps : MapsTo γ (Icc x₁ x₂) (Icc c₁ c₂)) :
    AEStronglyMeasurable (fun u ↦ f (u, γ u)) (volume.restrict (Icc x₁ x₂)) := by
  obtain ⟨L, hL⟩ := hf_lip
  let F : ℝ → ℝ → ℝ := fun z x ↦
    (Icc x₁ x₂).indicator (fun x' ↦ f (x', (projIcc c₁ c₂ hc z : ℝ))) x
  have hF_cont : ∀ x : ℝ, Continuous fun z ↦ F z x := fun x ↦ by
    by_cases hx : x ∈ Icc x₁ x₂
    · refine (LipschitzWith.of_dist_le_mul (K := L) fun z₁ z₂ ↦ ?_).continuous
      simp only [F, indicator_of_mem hx, Real.dist_eq]
      have hproj : |(projIcc c₁ c₂ hc z₁ : ℝ) - (projIcc c₁ c₂ hc z₂ : ℝ)| ≤ |z₁ - z₂| := by
        simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] using
          (LipschitzWith.projIcc hc).dist_le_mul z₁ z₂
      exact (hL x hx _ (projIcc c₁ c₂ hc z₁).2 _ (projIcc c₁ c₂ hc z₂).2).trans
        (mul_le_mul_of_nonneg_left hproj L.coe_nonneg)
    · have hzero : (fun z ↦ F z x) = fun _ ↦ 0 := funext fun _ ↦ indicator_of_notMem hx _
      exact hzero ▸ continuous_const
  have hF_meas : ∀ z : ℝ, Measurable (F z) := fun z ↦
    (hf_meas _ (projIcc c₁ c₂ hc z).2).indicator measurableSet_Icc
  have hF_joint : Measurable (Function.uncurry F) :=
    measurable_uncurry_of_continuous_of_measurable hF_cont hF_meas
  have hγ_ae : AEMeasurable γ (volume.restrict (Icc x₁ x₂)) :=
    (hγ_cont.aestronglyMeasurable measurableSet_Icc).aemeasurable
  refine (hF_joint.comp_aemeasurable (hγ_ae.prodMk measurable_id.aemeasurable))
    |>.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hproj_eq : (projIcc c₁ c₂ hc (γ u) : ℝ) = γ u :=
    congrArg Subtype.val (projIcc_of_mem hc (hγ_maps hu))
  simp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq, F, indicator_of_mem hu,
    hproj_eq]

/-- Under the hypotheses of `aestronglyMeasurable_comp_of_lipschitz_snd`, the composite
`u ↦ f (u, γ u)` is almost everywhere strongly measurable on `volume.restrict (Ioc x₁ x₂)`. -/
theorem aestronglyMeasurable_comp_of_lipschitz_snd_Ioc {x₁ x₂ c₁ c₂ : ℝ} {f : ℝ × ℝ → ℝ}
    {γ : ℝ → ℝ} (hc : c₁ ≤ c₂) (hf_meas : ∀ z ∈ Icc c₁ c₂, Measurable fun x ↦ f (x, z))
    (hf_lip : ∃ L : ℝ≥0, ∀ x ∈ Icc x₁ x₂, ∀ z₁ ∈ Icc c₁ c₂, ∀ z₂ ∈ Icc c₁ c₂,
      |f (x, z₁) - f (x, z₂)| ≤ L * |z₁ - z₂|)
    (hγ_cont : ContinuousOn γ (Icc x₁ x₂)) (hγ_maps : MapsTo γ (Icc x₁ x₂) (Icc c₁ c₂)) :
    AEStronglyMeasurable (fun u ↦ f (u, γ u)) (volume.restrict (Ioc x₁ x₂)) :=
  (aestronglyMeasurable_comp_of_lipschitz_snd hc hf_meas hf_lip hγ_cont hγ_maps).mono_set
    Ioc_subset_Icc_self

/-- If `f : ℝ × ℝ → ℝ` is measurable in its first variable, uniformly Lipschitz in its second
variable, and uniformly bounded on `Icc x₁ x₂ ×ˢ Icc c₁ c₂`, then for every continuous curve
`γ : ℝ → ℝ` on `Icc x₁ x₂` mapping into `Icc c₁ c₂`, `u ↦ f (u, γ u)` is integrable on
`Icc x₁ x₂` with respect to Lebesgue measure. -/
theorem integrableOn_comp_of_lipschitz_snd {x₁ x₂ c₁ c₂ : ℝ} {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ}
    (hc : c₁ ≤ c₂) (hf_meas : ∀ z ∈ Icc c₁ c₂, Measurable fun x ↦ f (x, z))
    (hf_lip : ∃ L : ℝ≥0, ∀ x ∈ Icc x₁ x₂, ∀ z₁ ∈ Icc c₁ c₂, ∀ z₂ ∈ Icc c₁ c₂,
      |f (x, z₁) - f (x, z₂)| ≤ L * |z₁ - z₂|)
    (hγ_cont : ContinuousOn γ (Icc x₁ x₂)) (hγ_maps : MapsTo γ (Icc x₁ x₂) (Icc c₁ c₂))
    (hf_bdd : ∃ M : ℝ, ∀ x ∈ Icc x₁ x₂, ∀ z ∈ Icc c₁ c₂, |f (x, z)| ≤ M) :
    IntegrableOn (fun u ↦ f (u, γ u)) (Icc x₁ x₂) volume := by
  obtain ⟨M, hM⟩ := hf_bdd
  refine ⟨aestronglyMeasurable_comp_of_lipschitz_snd hc hf_meas hf_lip hγ_cont hγ_maps,
    HasFiniteIntegral.restrict_of_bounded (C := M) measure_Icc_lt_top ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  simpa only [Real.norm_eq_abs] using hM u hu (γ u) (hγ_maps hu)

/-- When `x₁ ≤ x₂` and `c₁ ≤ c₂`, a Carathéodory integrand `f : ℝ × ℝ → ℝ` that is uniformly
Lipschitz in its second coordinate and uniformly bounded on `Icc x₁ x₂ ×ˢ Icc c₁ c₂` composes
with any continuous curve `γ : ℝ → ℝ` mapping `Icc x₁ x₂` into `Icc c₁ c₂` to yield an
interval-integrable function on `[x₁, x₂]`. -/
theorem intervalIntegrable_comp_of_lipschitz_snd {x₁ x₂ c₁ c₂ : ℝ} {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ}
    (hx : x₁ ≤ x₂) (hc : c₁ ≤ c₂) (hf_meas : ∀ z ∈ Icc c₁ c₂, Measurable fun x ↦ f (x, z))
    (hf_lip : ∃ L : ℝ≥0, ∀ x ∈ Icc x₁ x₂, ∀ z₁ ∈ Icc c₁ c₂, ∀ z₂ ∈ Icc c₁ c₂,
      |f (x, z₁) - f (x, z₂)| ≤ L * |z₁ - z₂|)
    (hγ_cont : ContinuousOn γ (Icc x₁ x₂)) (hγ_maps : MapsTo γ (Icc x₁ x₂) (Icc c₁ c₂))
    (hf_bdd : ∃ M : ℝ, ∀ x ∈ Icc x₁ x₂, ∀ z ∈ Icc c₁ c₂, |f (x, z)| ≤ M) :
    IntervalIntegrable (fun u ↦ f (u, γ u)) volume x₁ x₂ :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
    ((integrableOn_comp_of_lipschitz_snd hc hf_meas hf_lip hγ_cont hγ_maps hf_bdd).mono_set
      Ioc_subset_Icc_self)

/-! ### Local Lipschitz continuity in the second component -/

/-- A function `f : ℝ × ℝ → ℝ` is locally Lipschitz continuous in its second component on
`J ×ˢ I` if every point `(x₀, z₀) ∈ J ×ˢ I` admits a neighborhood `U ∈ 𝓝 (x₀, z₀)` and `L : ℝ≥0`
such that `|f (x, z₁) - f (x, z₂)| ≤ L * |z₁ - z₂|` on `U ∩ (J ×ˢ I)`. -/
def IsLocallySecondLipschitzOn (J I : Set ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ x₀ ∈ J, ∀ z₀ ∈ I, ∃ U ∈ 𝓝 (x₀, z₀), ∃ L : ℝ≥0,
    ∀ ⦃x z₁ z₂ : ℝ⦄, (x, z₁) ∈ U ∩ (J ×ˢ I) → (x, z₂) ∈ U ∩ (J ×ˢ I) →
      |f (x, z₁) - f (x, z₂)| ≤ L * |z₁ - z₂|

theorem isLocallySecondLipschitzOn_def (J I : Set ℝ) (f : ℝ × ℝ → ℝ) :
    IsLocallySecondLipschitzOn J I f =
      (∀ x₀ ∈ J, ∀ z₀ ∈ I, ∃ U ∈ 𝓝 (x₀, z₀), ∃ L : ℝ≥0,
        ∀ ⦃x z₁ z₂ : ℝ⦄, (x, z₁) ∈ U ∩ (J ×ˢ I) → (x, z₂) ∈ U ∩ (J ×ˢ I) →
          |f (x, z₁) - f (x, z₂)| ≤ L * |z₁ - z₂|) := by rfl

theorem isLocallySecondLipschitzOn_iff {J I : Set ℝ} {f : ℝ × ℝ → ℝ} :
    IsLocallySecondLipschitzOn J I f ↔
      ∀ x₀ ∈ J, ∀ z₀ ∈ I, ∃ U ∈ 𝓝 (x₀, z₀), ∃ L : ℝ≥0,
        ∀ ⦃x z₁ z₂ : ℝ⦄, (x, z₁) ∈ U ∩ (J ×ˢ I) → (x, z₂) ∈ U ∩ (J ×ˢ I) →
          |f (x, z₁) - f (x, z₂)| ≤ L * |z₁ - z₂| := Iff.rfl

/-- Any function depending only on the first coordinate is locally `0`-Lipschitz in its second
component on `J ×ˢ I`. -/
theorem isLocallySecondLipschitzOn_fst (J I : Set ℝ) (φ : ℝ → ℝ) :
    IsLocallySecondLipschitzOn J I (fun p ↦ φ p.1) :=
  fun _ _ _ _ ↦ ⟨univ, univ_mem, 0, fun _ _ _ _ _ ↦ by simp⟩

/-- Constant functions are locally Lipschitz in the second component on any `J ×ˢ I`. -/
@[simp]
theorem isLocallySecondLipschitzOn_const (J I : Set ℝ) (c : ℝ) :
    IsLocallySecondLipschitzOn J I (fun _ ↦ c) :=
  isLocallySecondLipschitzOn_fst J I (fun _ ↦ c)

/-- Monotonicity of `IsLocallySecondLipschitzOn` under shrinking both factor domains. -/
theorem IsLocallySecondLipschitzOn.mono {J J' I I' : Set ℝ} {f : ℝ × ℝ → ℝ}
    (hf : IsLocallySecondLipschitzOn J I f) (hJ : J' ⊆ J) (hI : I' ⊆ I) :
    IsLocallySecondLipschitzOn J' I' f := fun x₀ hx₀ z₀ hz₀ ↦ by
  obtain ⟨U, hU, L, hL⟩ := hf x₀ (hJ hx₀) z₀ (hI hz₀)
  exact ⟨U, hU, L, fun x z₁ z₂ h₁ h₂ ↦ hL ⟨h₁.1, hJ h₁.2.1, hI h₁.2.2⟩
    ⟨h₂.1, hJ h₂.2.1, hI h₂.2.2⟩⟩

/-- Negation preserves `IsLocallySecondLipschitzOn`. -/
theorem IsLocallySecondLipschitzOn.neg {J I : Set ℝ} {f : ℝ × ℝ → ℝ}
    (hf : IsLocallySecondLipschitzOn J I f) :
    IsLocallySecondLipschitzOn J I (fun p ↦ -f p) := fun x₀ hx₀ z₀ hz₀ ↦ by
  obtain ⟨U, hU, L, hL⟩ := hf x₀ hx₀ z₀ hz₀
  refine ⟨U, hU, L, fun x z₁ z₂ h₁ h₂ ↦ ?_⟩
  simpa only [neg_sub_neg, abs_sub_comm] using hL h₁ h₂

/-- Pointwise addition preserves `IsLocallySecondLipschitzOn`. -/
theorem IsLocallySecondLipschitzOn.add {J I : Set ℝ} {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsLocallySecondLipschitzOn J I f₁) (hf₂ : IsLocallySecondLipschitzOn J I f₂) :
    IsLocallySecondLipschitzOn J I (fun p ↦ f₁ p + f₂ p) := fun x₀ hx₀ z₀ hz₀ ↦ by
  obtain ⟨U₁, hU₁, L₁, hL₁⟩ := hf₁ x₀ hx₀ z₀ hz₀
  obtain ⟨U₂, hU₂, L₂, hL₂⟩ := hf₂ x₀ hx₀ z₀ hz₀
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, L₁ + L₂, fun x z₁ z₂ h₁ h₂ ↦ ?_⟩
  have heq : f₁ (x, z₁) + f₂ (x, z₁) - (f₁ (x, z₂) + f₂ (x, z₂)) =
      (f₁ (x, z₁) - f₁ (x, z₂)) + (f₂ (x, z₁) - f₂ (x, z₂)) := by ring
  rw [heq]
  calc
    |(f₁ (x, z₁) - f₁ (x, z₂)) + (f₂ (x, z₁) - f₂ (x, z₂))|
        ≤ |f₁ (x, z₁) - f₁ (x, z₂)| + |f₂ (x, z₁) - f₂ (x, z₂)| := abs_add_le _ _
    _ ≤ L₁ * |z₁ - z₂| + L₂ * |z₁ - z₂| :=
        add_le_add (hL₁ ⟨h₁.1.1, h₁.2⟩ ⟨h₂.1.1, h₂.2⟩) (hL₂ ⟨h₁.1.2, h₁.2⟩ ⟨h₂.1.2, h₂.2⟩)
    _ = ↑(L₁ + L₂) * |z₁ - z₂| := by push_cast; ring

/-- Pointwise subtraction preserves `IsLocallySecondLipschitzOn`. -/
theorem IsLocallySecondLipschitzOn.sub {J I : Set ℝ} {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsLocallySecondLipschitzOn J I f₁) (hf₂ : IsLocallySecondLipschitzOn J I f₂) :
    IsLocallySecondLipschitzOn J I (fun p ↦ f₁ p - f₂ p) := by
  simpa only [sub_eq_add_neg] using hf₁.add hf₂.neg

/-- Scalar multiplication by a real constant preserves `IsLocallySecondLipschitzOn`. -/
theorem IsLocallySecondLipschitzOn.const_mul {J I : Set ℝ} {f : ℝ × ℝ → ℝ}
    (c : ℝ) (hf : IsLocallySecondLipschitzOn J I f) :
    IsLocallySecondLipschitzOn J I (fun p ↦ c * f p) := fun x₀ hx₀ z₀ hz₀ ↦ by
  obtain ⟨U, hU, L, hL⟩ := hf x₀ hx₀ z₀ hz₀
  refine ⟨U, hU, ‖c‖₊ * L, fun x z₁ z₂ h₁ h₂ ↦ ?_⟩
  calc
    |c * f (x, z₁) - c * f (x, z₂)| = |c| * |f (x, z₁) - f (x, z₂)| := by rw [← mul_sub, abs_mul]
    _ ≤ |c| * (L * |z₁ - z₂|) := mul_le_mul_of_nonneg_left (hL h₁ h₂) (abs_nonneg c)
    _ = ↑(‖c‖₊ * L) * |z₁ - z₂| := by
      simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, mul_assoc]

/-- Left scalar action `c • f` preserves `IsLocallySecondLipschitzOn`. -/
theorem IsLocallySecondLipschitzOn.const_smul {J I : Set ℝ} {f : ℝ × ℝ → ℝ}
    (c : ℝ) (hf : IsLocallySecondLipschitzOn J I f) :
    IsLocallySecondLipschitzOn J I (c • f) :=
  hf.const_mul c

/-- Every jointly locally Lipschitz function on `J ×ˢ I` is locally Lipschitz in its second
component on `J ×ˢ I`. -/
theorem isLocallySecondLipschitzOn_of_locallyLipschitzOn {J I : Set ℝ} {f : ℝ × ℝ → ℝ}
    (hf : LocallyLipschitzOn (J ×ˢ I) f) : IsLocallySecondLipschitzOn J I f := by
  intro x₀ hx₀ z₀ hz₀
  obtain ⟨L, t, ht, hLt⟩ := hf (x := (x₀, z₀)) ⟨hx₀, hz₀⟩
  obtain ⟨U, hU, hUt⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht
  refine ⟨U, hU, L, fun x z₁ z₂ h₁ h₂ ↦ ?_⟩
  simpa only [Real.dist_eq, dist_prod_same_left] using hLt.dist_le_mul _ (hUt h₁) _ (hUt h₂)

/-- Midpoint-chaining helper: a uniform small-step Lipschitz bound on `Icc c₁ c₂` propagates with
the same constant `L` to arbitrary pairs in `Icc c₁ c₂`. -/
private lemma abs_sub_le_of_small_step_on_Icc {c₁ c₂ δ : ℝ} {L : ℝ≥0} {φ : ℝ → ℝ} (hδ : 0 < δ)
    (hstep : ∀ w₁ ∈ Icc c₁ c₂, ∀ w₂ ∈ Icc c₁ c₂, |w₁ - w₂| < δ → |φ w₁ - φ w₂| ≤ L * |w₁ - w₂|) :
    ∀ z₁ ∈ Icc c₁ c₂, ∀ z₂ ∈ Icc c₁ c₂, |φ z₁ - φ z₂| ≤ L * |z₁ - z₂| := by
  have hpow : ∀ n : ℕ, ∀ z₁ ∈ Icc c₁ c₂, ∀ z₂ ∈ Icc c₁ c₂,
      |z₁ - z₂| < (2 : ℝ) ^ n * δ → |φ z₁ - φ z₂| ≤ L * |z₁ - z₂| := by
    intro n
    induction n with
    | zero => exact fun z₁ hz₁ z₂ hz₂ hlt ↦ hstep z₁ hz₁ z₂ hz₂ (by simpa using hlt)
    | succ n ih =>
      intro z₁ hz₁ z₂ hz₂ hlt
      have hm : (z₁ + z₂) / 2 ∈ Icc c₁ c₂ :=
        ⟨by linarith [hz₁.1, hz₂.1], by linarith [hz₁.2, hz₂.2]⟩
      have hsub₁ : z₁ - (z₁ + z₂) / 2 = (z₁ - z₂) / 2 := by ring
      have hsub₂ : (z₁ + z₂) / 2 - z₂ = (z₁ - z₂) / 2 := by ring
      have habs_half : |(z₁ - z₂) / 2| = |z₁ - z₂| / 2 := by rw [abs_div, abs_two]
      have hhalf_lt : |z₁ - z₂| / 2 < (2 : ℝ) ^ n * δ := by
        have hlt' : |z₁ - z₂| < 2 * ((2 : ℝ) ^ n * δ) := by
          simpa only [pow_succ', mul_assoc] using hlt
        linarith
      have h₁ := ih z₁ hz₁ ((z₁ + z₂) / 2) hm (by rwa [hsub₁, habs_half])
      have h₂ := ih ((z₁ + z₂) / 2) hm z₂ hz₂ (by rwa [hsub₂, habs_half])
      calc
        |φ z₁ - φ z₂| ≤ |φ z₁ - φ ((z₁ + z₂) / 2)| + |φ ((z₁ + z₂) / 2) - φ z₂| :=
          abs_sub_le _ _ _
        _ ≤ L * |z₁ - (z₁ + z₂) / 2| + L * |(z₁ + z₂) / 2 - z₂| := add_le_add h₁ h₂
        _ = L * |z₁ - z₂| := by rw [hsub₁, hsub₂, habs_half]; ring
  have hnat_lt_pow : ∀ n : ℕ, (n : ℝ) < (2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      push_cast [pow_succ]
      linarith
  intro z₁ hz₁ z₂ hz₂
  obtain ⟨n, hn⟩ := exists_nat_gt (|z₁ - z₂| / δ)
  exact hpow n z₁ hz₁ z₂ hz₂ ((div_lt_iff₀ hδ).mp (hn.trans (hnat_lt_pow n)))

/-- If `f : ℝ × ℝ → ℝ` is locally Lipschitz in its second component on `J ×ˢ I`, then on every
product `K₁ ×ˢ Icc c₁ c₂` of a compact set `K₁ ⊆ J` with a closed interval `Icc c₁ c₂ ⊆ I`
(`c₁ ≤ c₂`), `f` satisfies a uniform global Lipschitz bound in its second coordinate. -/
theorem IsLocallySecondLipschitzOn.exists_lipschitz_in_snd_on_Icc
    {J I K₁ : Set ℝ} {c₁ c₂ : ℝ} {f : ℝ × ℝ → ℝ} (hf : IsLocallySecondLipschitzOn J I f)
    (hK₁ : IsCompact K₁) (hK₁J : K₁ ⊆ J) (hc : c₁ ≤ c₂) (hIcc : Icc c₁ c₂ ⊆ I) :
    ∃ L : ℝ≥0, ∀ x ∈ K₁, ∀ z₁ ∈ Icc c₁ c₂, ∀ z₂ ∈ Icc c₁ c₂,
      |f (x, z₁) - f (x, z₂)| ≤ L * |z₁ - z₂| := by
  rcases K₁.eq_empty_or_nonempty with rfl | ⟨x_wit, hx_wit⟩
  · exact ⟨0, fun _ hx ↦ False.elim hx⟩
  have hloc : ∀ p : ↥(K₁ ×ˢ Icc c₁ c₂), ∃ r > 0, ∃ L : ℝ≥0,
      ∀ ⦃x z₁ z₂ : ℝ⦄, (x, z₁) ∈ ball p.1 (2 * r) ∩ (J ×ˢ I) →
        (x, z₂) ∈ ball p.1 (2 * r) ∩ (J ×ˢ I) → |f (x, z₁) - f (x, z₂)| ≤ L * |z₁ - z₂| := by
    rintro ⟨⟨x₀, z₀⟩, hx₀, hz₀⟩
    obtain ⟨U, hU, L, hL⟩ := hf x₀ (hK₁J hx₀) z₀ (hIcc hz₀)
    obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨R / 2, half_pos hR, L, fun x z₁ z₂ h₁ h₂ ↦ ?_⟩
    have h2 : 2 * (R / 2) = R := by ring
    rw [h2] at h₁ h₂
    exact hL ⟨hRU h₁.1, h₁.2⟩ ⟨hRU h₂.1, h₂.2⟩
  choose r hr L hL using hloc
  obtain ⟨F, hcov⟩ := (hK₁.prod isCompact_Icc).elim_finite_subcover
    (fun p : ↥(K₁ ×ˢ Icc c₁ c₂) ↦ ball p.1 (r p)) (fun _ ↦ isOpen_ball)
    (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hr ⟨p, hp⟩)⟩)
  have hF_ne : F.Nonempty := by
    have hp₀ : (x_wit, c₁) ∈ K₁ ×ˢ Icc c₁ c₂ := ⟨hx_wit, left_mem_Icc.mpr hc⟩
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.mp (hcov hp₀)
    exact ⟨i, hi⟩
  let δ : ℝ := F.inf' hF_ne r
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun i _ ↦ hr i
  refine ⟨F.sup L, fun x hx ↦ abs_sub_le_of_small_step_on_Icc hδ_pos fun w₁ hw₁ w₂ hw₂ hw ↦ ?_⟩
  have hxw₁ : (x, w₁) ∈ K₁ ×ˢ Icc c₁ c₂ := ⟨hx, hw₁⟩
  obtain ⟨i, hiF, hxi⟩ := mem_iUnion₂.mp (hcov hxw₁)
  have hδ_le : δ ≤ r i := Finset.inf'_le r hiF
  have hr_pos : 0 < r i := hr i
  have h_in₁ : (x, w₁) ∈ ball i.1 (2 * r i) ∩ (J ×ˢ I) :=
    ⟨Metric.mem_ball.mpr ((Metric.mem_ball.mp hxi).trans (by linarith)), hK₁J hx, hIcc hw₁⟩
  have h_in₂ : (x, w₂) ∈ ball i.1 (2 * r i) ∩ (J ×ˢ I) := by
    refine ⟨?_, hK₁J hx, hIcc hw₂⟩
    have hd_w : dist (x, w₂) (x, w₁) < r i := by
      rw [dist_prod_same_left, Real.dist_eq, abs_sub_comm]
      exact hw.trans_le hδ_le
    exact Metric.mem_ball.mpr
      ((dist_triangle (x, w₂) (x, w₁) i.1).trans_lt (by linarith [Metric.mem_ball.mp hxi]))
  exact (hL i h_in₁ h_in₂).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (Finset.le_sup hiF)) (abs_nonneg _))

/-- If `d` is continuous on `J ×ˢ I`, `J` is open, and `g` is `L_g`-Lipschitz on `J ×ˢ I`, then on
every product `K₁ ×ˢ K₂` of compact subsets `K₁ ⊆ J` and `K₂ ⊆ I` the difference
`d (x, z) - partialDerivFst g (x, z)` admits a nonnegative uniform bound. -/
theorem exists_nonneg_abs_sub_partialDerivFst_le_of_isCompact
    {J I K₁ K₂ : Set ℝ} {d g : ℝ × ℝ → ℝ} {L_g : ℝ≥0}
    (hd : ContinuousOn d (J ×ˢ I)) (hJ : IsOpen J) (hg : LipschitzOnWith L_g g (J ×ˢ I))
    (hK₁ : IsCompact K₁) (hK₁J : K₁ ⊆ J) (hK₂ : IsCompact K₂) (hK₂I : K₂ ⊆ I) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K₁, ∀ z ∈ K₂, |d (x, z) - partialDerivFst g (x, z)| ≤ M := by
  have hd_cont : ContinuousOn (fun p ↦ |d p|) (K₁ ×ˢ K₂) :=
    continuous_abs.comp_continuousOn (hd.mono (prod_mono hK₁J hK₂I))
  obtain ⟨M_d, hM_d⟩ := (hK₁.prod hK₂).bddAbove_image hd_cont
  refine ⟨max M_d 0 + L_g, by positivity, fun x hx z hz ↦ ?_⟩
  have hd_le : |d (x, z)| ≤ max M_d 0 :=
    (hM_d (mem_image_of_mem (fun p ↦ |d p|) ⟨hx, hz⟩)).trans (le_max_left M_d 0)
  have hg_le := abs_partialDerivFst_le_of_lipschitzOnWith hJ (hK₁J hx) (hK₂I hz) hg
  exact (abs_sub _ _).trans (add_le_add hd_le hg_le)

/-! ### Basic model assumptions (local and global) -/

/-- Basic regularity, domain-geometry, and strict maturation-speed hypotheses on open intervals
`I` (concentration range) and `J` (maturity range), maturity endpoints `x₁` and `x₂`, closed-ball
radius `b`, maturation speed bounds `ε` and `K`, single-variable rates `q β : ℝ → ℝ`, and
two-variable rates `d g : ℝ × ℝ → ℝ`. -/
def IsBasicAssumptions (I J : Set ℝ) (x₁ x₂ b ε K : ℝ)
    (q β : ℝ → ℝ) (d g : ℝ × ℝ → ℝ) : Prop :=
  (IsOpen I ∧ I.OrdConnected ∧ I.Nonempty) ∧
  (IsOpen J ∧ J.OrdConnected) ∧
  (0 < b ∧ Metric.closedBall x₂ b ⊆ J) ∧
  (LocallyLipschitzOn I q ∧ LocallyLipschitzOn I β) ∧
  (ContinuousOn d (J ×ˢ I) ∧ IsLocallySecondLipschitzOn J I d) ∧
  (∃ L : ℝ≥0, LipschitzOnWith L g (J ×ˢ I)) ∧
  (∀ x ∈ J, ∀ z ∈ I, DifferentiableAt ℝ (fun u ↦ g (u, z)) x) ∧
  IsLocallySecondLipschitzOn J I (partialDerivFst g) ∧
  (0 < ε ∧ ∀ x ∈ Metric.closedBall x₂ b, ∀ y ∈ I, ε ≤ g (x, y) ∧ g (x, y) ≤ K) ∧
  x₂ - x₁ ∈ Ioo 0 (maturationHorizon b K * ε)

theorem isBasicAssumptions_def (I J : Set ℝ) (x₁ x₂ b ε K : ℝ) (q β : ℝ → ℝ) (d g : ℝ × ℝ → ℝ) :
    IsBasicAssumptions I J x₁ x₂ b ε K q β d g =
      ((IsOpen I ∧ I.OrdConnected ∧ I.Nonempty) ∧ (IsOpen J ∧ J.OrdConnected) ∧
        (0 < b ∧ Metric.closedBall x₂ b ⊆ J) ∧ (LocallyLipschitzOn I q ∧ LocallyLipschitzOn I β) ∧
        (ContinuousOn d (J ×ˢ I) ∧ IsLocallySecondLipschitzOn J I d) ∧
        (∃ L : ℝ≥0, LipschitzOnWith L g (J ×ˢ I)) ∧
        (∀ x ∈ J, ∀ z ∈ I, DifferentiableAt ℝ (fun u ↦ g (u, z)) x) ∧
        IsLocallySecondLipschitzOn J I (partialDerivFst g) ∧
        (0 < ε ∧ ∀ x ∈ Metric.closedBall x₂ b, ∀ y ∈ I, ε ≤ g (x, y) ∧ g (x, y) ≤ K) ∧
        x₂ - x₁ ∈ Ioo 0 (maturationHorizon b K * ε)) := by rfl

theorem isBasicAssumptions_iff {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ} :
    IsBasicAssumptions I J x₁ x₂ b ε K q β d g ↔
      (IsOpen I ∧ I.OrdConnected ∧ I.Nonempty) ∧ (IsOpen J ∧ J.OrdConnected) ∧
      (0 < b ∧ Metric.closedBall x₂ b ⊆ J) ∧ (LocallyLipschitzOn I q ∧ LocallyLipschitzOn I β) ∧
      (ContinuousOn d (J ×ˢ I) ∧ IsLocallySecondLipschitzOn J I d) ∧
      (∃ L : ℝ≥0, LipschitzOnWith L g (J ×ˢ I)) ∧
      (∀ x ∈ J, ∀ z ∈ I, DifferentiableAt ℝ (fun u ↦ g (u, z)) x) ∧
      IsLocallySecondLipschitzOn J I (partialDerivFst g) ∧
      (0 < ε ∧ ∀ x ∈ Metric.closedBall x₂ b, ∀ y ∈ I, ε ≤ g (x, y) ∧ g (x, y) ≤ K) ∧
      x₂ - x₁ ∈ Ioo 0 (maturationHorizon b K * ε) := Iff.rfl

section BasicProjections

variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}

theorem IsBasicAssumptions.isOpen_I (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) : IsOpen I :=
  h.1.1

theorem IsBasicAssumptions.ordConnected_I (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    I.OrdConnected := h.1.2.1

theorem IsBasicAssumptions.nonempty_I (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    I.Nonempty := h.1.2.2

theorem IsBasicAssumptions.isOpen_J (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) : IsOpen J :=
  h.2.1.1

theorem IsBasicAssumptions.ordConnected_J (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    J.OrdConnected := h.2.1.2

theorem IsBasicAssumptions.pos_b (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) : 0 < b :=
  h.2.2.1.1

theorem IsBasicAssumptions.closedBall_subset_J (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    Metric.closedBall x₂ b ⊆ J := h.2.2.1.2

theorem IsBasicAssumptions.nonempty_J (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    J.Nonempty := ⟨x₂, h.closedBall_subset_J (Metric.mem_closedBall_self h.pos_b.le)⟩

theorem IsBasicAssumptions.locallyLipschitzOn_q (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    LocallyLipschitzOn I q := h.2.2.2.1.1

theorem IsBasicAssumptions.locallyLipschitzOn_beta
    (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) : LocallyLipschitzOn I β := h.2.2.2.1.2

theorem IsBasicAssumptions.continuousOn_d (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    ContinuousOn d (J ×ˢ I) := h.2.2.2.2.1.1

theorem IsBasicAssumptions.isLocallySecondLipschitzOn_d
    (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) : IsLocallySecondLipschitzOn J I d :=
  h.2.2.2.2.1.2

theorem IsBasicAssumptions.exists_lipschitzOnWith_g
    (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) : ∃ L : ℝ≥0, LipschitzOnWith L g (J ×ˢ I) :=
  h.2.2.2.2.2.1

theorem IsBasicAssumptions.differentiableAt_g_fst
    (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    ∀ x ∈ J, ∀ z ∈ I, DifferentiableAt ℝ (fun u ↦ g (u, z)) x := h.2.2.2.2.2.2.1

theorem IsBasicAssumptions.isLocallySecondLipschitzOn_partialDerivFst
    (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    IsLocallySecondLipschitzOn J I (partialDerivFst g) := h.2.2.2.2.2.2.2.1

/-- Under `IsBasicAssumptions`, `p ↦ d p - partialDerivFst g p` is locally Lipschitz in its
second component on `J ×ˢ I`. -/
theorem IsBasicAssumptions.isLocallySecondLipschitzOn_diff
    (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    IsLocallySecondLipschitzOn J I (fun p ↦ d p - partialDerivFst g p) :=
  h.isLocallySecondLipschitzOn_d.sub h.isLocallySecondLipschitzOn_partialDerivFst

theorem IsBasicAssumptions.pos_eps (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) : 0 < ε :=
  h.2.2.2.2.2.2.2.2.1.1

theorem IsBasicAssumptions.g_bounds (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    ∀ x ∈ Metric.closedBall x₂ b, ∀ y ∈ I, ε ≤ g (x, y) ∧ g (x, y) ≤ K := h.2.2.2.2.2.2.2.2.1.2

theorem IsBasicAssumptions.eps_le_g (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    {x y : ℝ} (hx : x ∈ Metric.closedBall x₂ b) (hy : y ∈ I) : ε ≤ g (x, y) :=
  (h.g_bounds x hx y hy).1

theorem IsBasicAssumptions.g_le_K (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    {x y : ℝ} (hx : x ∈ Metric.closedBall x₂ b) (hy : y ∈ I) : g (x, y) ≤ K :=
  (h.g_bounds x hx y hy).2

/-- Under `IsBasicAssumptions`, nonemptiness of `I` and `x₂ ∈ closedBall x₂ b` yield `ε ≤ K`. -/
theorem IsBasicAssumptions.eps_le_K (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) : ε ≤ K := by
  obtain ⟨y₀, hy₀⟩ := h.nonempty_I
  have hx₂ : x₂ ∈ Metric.closedBall x₂ b := Metric.mem_closedBall_self h.pos_b.le
  exact (h.eps_le_g hx₂ hy₀).trans (h.g_le_K hx₂ hy₀)

/-- Under `IsBasicAssumptions`, the upper maturation speed bound `K` is strictly positive. -/
theorem IsBasicAssumptions.pos_K (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) : 0 < K :=
  h.pos_eps.trans_le h.eps_le_K

/-- Under `IsBasicAssumptions`, the backward time horizon `maturationHorizon b K` is strictly
positive. -/
theorem IsBasicAssumptions.pos_horizon (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    0 < maturationHorizon b K := maturationHorizon_pos h.pos_b h.pos_K

theorem IsBasicAssumptions.sub_mem_Ioo (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    x₂ - x₁ ∈ Ioo 0 (maturationHorizon b K * ε) := h.2.2.2.2.2.2.2.2.2

/-- Under `IsBasicAssumptions`, initial maturity `x₁` is strictly less than full maturity `x₂`. -/
theorem IsBasicAssumptions.lt_x (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) : x₁ < x₂ :=
  sub_pos.mp h.sub_mem_Ioo.1

theorem IsBasicAssumptions.sub_lt_horizon_mul_eps
    (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) : x₂ - x₁ < maturationHorizon b K * ε :=
  h.sub_mem_Ioo.2

/-- Under `IsBasicAssumptions`, the maturity span `x₂ - x₁` is strictly smaller than `b`. -/
theorem IsBasicAssumptions.sub_lt_b (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    x₂ - x₁ < b :=
  calc
    x₂ - x₁ < maturationHorizon b K * ε := h.sub_lt_horizon_mul_eps
    _ ≤ maturationHorizon b K * K := mul_le_mul_of_nonneg_left h.eps_le_K h.pos_horizon.le
    _ = b := maturationHorizon_mul h.pos_K.ne'

/-- Under `IsBasicAssumptions`, `Icc x₁ x₂` lies inside `Metric.closedBall x₂ b`. -/
theorem IsBasicAssumptions.Icc_subset_closedBall
    (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) : Icc x₁ x₂ ⊆ Metric.closedBall x₂ b := by
  intro x ⟨hx₁, hx₂⟩
  rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx₂)]
  linarith [h.sub_lt_b]

/-- Under `IsBasicAssumptions`, the closed maturity interval `Icc x₁ x₂` is contained in `J`. -/
theorem IsBasicAssumptions.Icc_subset_J (h : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    Icc x₁ x₂ ⊆ J := h.Icc_subset_closedBall.trans h.closedBall_subset_J

end BasicProjections

/-- Global specialization of `IsBasicAssumptions` with `I = univ` and `J = univ`. -/
def IsGlobalBasicAssumptions (x₁ x₂ b ε K : ℝ) (q β : ℝ → ℝ) (d g : ℝ × ℝ → ℝ) : Prop :=
  IsBasicAssumptions univ univ x₁ x₂ b ε K q β d g

theorem isGlobalBasicAssumptions_def (x₁ x₂ b ε K : ℝ) (q β : ℝ → ℝ) (d g : ℝ × ℝ → ℝ) :
    IsGlobalBasicAssumptions x₁ x₂ b ε K q β d g =
      IsBasicAssumptions univ univ x₁ x₂ b ε K q β d g := by rfl

/-- Every `IsGlobalBasicAssumptions` hypothesis directly yields `IsBasicAssumptions univ univ`. -/
theorem IsGlobalBasicAssumptions.isBasicAssumptions {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ}
    {d g : ℝ × ℝ → ℝ} (h : IsGlobalBasicAssumptions x₁ x₂ b ε K q β d g) :
    IsBasicAssumptions univ univ x₁ x₂ b ε K q β d g := h

/-- Characterization of `IsGlobalBasicAssumptions` in terms of global `LocallyLipschitz`,
`Continuous`, and `LipschitzWith` predicates on `ℝ` and `ℝ × ℝ`. -/
theorem isGlobalBasicAssumptions_iff {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ} :
    IsGlobalBasicAssumptions x₁ x₂ b ε K q β d g ↔
      LocallyLipschitz q ∧ LocallyLipschitz β ∧ Continuous d ∧
      IsLocallySecondLipschitzOn univ univ d ∧ (∃ L : ℝ≥0, LipschitzWith L g) ∧
      (∀ x z : ℝ, DifferentiableAt ℝ (fun u ↦ g (u, z)) x) ∧
      IsLocallySecondLipschitzOn univ univ (partialDerivFst g) ∧ 0 < b ∧ 0 < ε ∧
      (∀ x ∈ Metric.closedBall x₂ b, ∀ y : ℝ, ε ≤ g (x, y) ∧ g (x, y) ≤ K) ∧
      x₂ - x₁ ∈ Ioo 0 (maturationHorizon b K * ε) := by
  simp only [isGlobalBasicAssumptions_def, isBasicAssumptions_iff, isOpen_univ, ordConnected_univ,
    univ_nonempty, subset_univ, and_true, true_and, locallyLipschitzOn_univ, univ_prod_univ,
    continuousOn_univ, lipschitzOnWith_univ, mem_univ, forall_true_left]
  tauto

/-! ### Further growth assumptions for global existence -/

/-- Additional boundedness and linear-growth hypotheses ensuring global-in-time existence of
solutions: `q` is uniformly bounded on `I`, `d - partialDerivFst g` is uniformly bounded on
`J ×ˢ I`, and `β` satisfies an affine linear growth bound on `I`. -/
def IsFurtherAssumptions (I J : Set ℝ) (q β : ℝ → ℝ) (d g : ℝ × ℝ → ℝ) : Prop :=
  (∃ M_q : ℝ, 0 ≤ M_q ∧ ∀ z ∈ I, |q z| ≤ M_q) ∧
  (∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ x ∈ J, ∀ z ∈ I, |d (x, z) - partialDerivFst g (x, z)| ≤ M_k) ∧
  (∃ C_β a_β : ℝ, 0 ≤ C_β ∧ 0 ≤ a_β ∧ ∀ z ∈ I, |β z| ≤ C_β * |z| + a_β)

theorem isFurtherAssumptions_def (I J : Set ℝ) (q β : ℝ → ℝ) (d g : ℝ × ℝ → ℝ) :
    IsFurtherAssumptions I J q β d g =
      ((∃ M_q : ℝ, 0 ≤ M_q ∧ ∀ z ∈ I, |q z| ≤ M_q) ∧
        (∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ x ∈ J, ∀ z ∈ I, |d (x, z) - partialDerivFst g (x, z)| ≤ M_k) ∧
        (∃ C_β a_β : ℝ, 0 ≤ C_β ∧ 0 ≤ a_β ∧ ∀ z ∈ I, |β z| ≤ C_β * |z| + a_β)) := by rfl

theorem isFurtherAssumptions_iff {I J : Set ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ} :
    IsFurtherAssumptions I J q β d g ↔
      (∃ M_q : ℝ, 0 ≤ M_q ∧ ∀ z ∈ I, |q z| ≤ M_q) ∧
      (∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ x ∈ J, ∀ z ∈ I, |d (x, z) - partialDerivFst g (x, z)| ≤ M_k) ∧
      (∃ C_β a_β : ℝ, 0 ≤ C_β ∧ 0 ≤ a_β ∧ ∀ z ∈ I, |β z| ≤ C_β * |z| + a_β) := Iff.rfl

theorem IsFurtherAssumptions.exists_bound_q {I J : Set ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
    (h : IsFurtherAssumptions I J q β d g) : ∃ M_q : ℝ, 0 ≤ M_q ∧ ∀ z ∈ I, |q z| ≤ M_q := h.1

theorem IsFurtherAssumptions.exists_bound_diff {I J : Set ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
    (h : IsFurtherAssumptions I J q β d g) :
    ∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ x ∈ J, ∀ z ∈ I, |d (x, z) - partialDerivFst g (x, z)| ≤ M_k := h.2.1

theorem IsFurtherAssumptions.exists_linear_growth_beta {I J : Set ℝ} {q β : ℝ → ℝ}
    {d g : ℝ × ℝ → ℝ} (h : IsFurtherAssumptions I J q β d g) :
    ∃ C_β a_β : ℝ, 0 ≤ C_β ∧ 0 ≤ a_β ∧ ∀ z ∈ I, |β z| ≤ C_β * |z| + a_β := h.2.2

/-- Monotonicity of `IsFurtherAssumptions` under shrinking `I` and `J`. -/
theorem IsFurtherAssumptions.mono {I I' J J' : Set ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
    (h : IsFurtherAssumptions I J q β d g) (hI : I' ⊆ I) (hJ : J' ⊆ J) :
    IsFurtherAssumptions I' J' q β d g := by
  obtain ⟨⟨M_q, hMq₀, hMq⟩, ⟨M_k, hMk₀, hMk⟩, ⟨C_β, a_β, hC₀, ha₀, hβ⟩⟩ := h
  exact ⟨⟨M_q, hMq₀, fun z hz ↦ hMq z (hI hz)⟩,
    ⟨M_k, hMk₀, fun x hx z hz ↦ hMk x (hJ hx) z (hI hz)⟩,
    ⟨C_β, a_β, hC₀, ha₀, fun z hz ↦ hβ z (hI hz)⟩⟩

/-- Uniform boundedness of `q`, `d - partialDerivFst g`, and `β` implies `IsFurtherAssumptions`. -/
theorem isFurtherAssumptions_of_bounded {I J : Set ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
    (hq : ∃ M_q : ℝ, ∀ z ∈ I, |q z| ≤ M_q)
    (hk : ∃ M_k : ℝ, ∀ x ∈ J, ∀ z ∈ I, |d (x, z) - partialDerivFst g (x, z)| ≤ M_k)
    (hβ : ∃ M_β : ℝ, ∀ z ∈ I, |β z| ≤ M_β) : IsFurtherAssumptions I J q β d g := by
  obtain ⟨M_q, hMq⟩ := hq; obtain ⟨M_k, hMk⟩ := hk; obtain ⟨M_β, hMβ⟩ := hβ
  refine ⟨⟨max M_q 0, le_max_right _ _, fun z hz ↦ (hMq z hz).trans (le_max_left _ _)⟩,
    ⟨max M_k 0, le_max_right _ _, fun x hx z hz ↦ (hMk x hx z hz).trans (le_max_left _ _)⟩,
    ⟨0, max M_β 0, le_rfl, le_max_right _ _, fun z hz ↦ ?_⟩⟩
  simpa only [zero_mul, zero_add] using (hMβ z hz).trans (le_max_left _ _)

/-- Global specialization of `IsFurtherAssumptions` on `I = univ` and `J = univ`. -/
def IsGlobalFurtherAssumptions (q β : ℝ → ℝ) (d g : ℝ × ℝ → ℝ) : Prop :=
  IsFurtherAssumptions univ univ q β d g

theorem isGlobalFurtherAssumptions_def (q β : ℝ → ℝ) (d g : ℝ × ℝ → ℝ) :
    IsGlobalFurtherAssumptions q β d g = IsFurtherAssumptions univ univ q β d g := by rfl

/-- Every `IsGlobalFurtherAssumptions` hypothesis yields `IsFurtherAssumptions univ univ`. -/
theorem IsGlobalFurtherAssumptions.isFurtherAssumptions {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
    (h : IsGlobalFurtherAssumptions q β d g) : IsFurtherAssumptions univ univ q β d g := h

/-- Global characterization of `IsGlobalFurtherAssumptions` over all `x, z : ℝ`. -/
theorem isGlobalFurtherAssumptions_iff {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ} :
    IsGlobalFurtherAssumptions q β d g ↔
      (∃ M_q : ℝ, 0 ≤ M_q ∧ ∀ z : ℝ, |q z| ≤ M_q) ∧
      (∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ x z : ℝ, |d (x, z) - partialDerivFst g (x, z)| ≤ M_k) ∧
      (∃ C_β a_β : ℝ, 0 ≤ C_β ∧ 0 ≤ a_β ∧ ∀ z : ℝ, |β z| ≤ C_β * |z| + a_β) := by
  simp only [isGlobalFurtherAssumptions_def, isFurtherAssumptions_iff, mem_univ, forall_true_left]

/-- Uniform global bounds on `q`, `d - partialDerivFst g`, and `β` imply
`IsGlobalFurtherAssumptions`. -/
theorem isGlobalFurtherAssumptions_of_bounded {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
    (hq : ∃ M_q : ℝ, ∀ z : ℝ, |q z| ≤ M_q)
    (hk : ∃ M_k : ℝ, ∀ x z : ℝ, |d (x, z) - partialDerivFst g (x, z)| ≤ M_k)
    (hβ : ∃ M_β : ℝ, ∀ z : ℝ, |β z| ≤ M_β) : IsGlobalFurtherAssumptions q β d g := by
  obtain ⟨M_q, hMq⟩ := hq; obtain ⟨M_k, hMk⟩ := hk; obtain ⟨M_β, hMβ⟩ := hβ
  exact isFurtherAssumptions_of_bounded ⟨M_q, fun z _ ↦ hMq z⟩ ⟨M_k, fun x _ z _ ↦ hMk x z⟩
    ⟨M_β, fun z _ ↦ hMβ z⟩

/-! ### Concrete Hill-type biological regulation model and sharpness witnesses -/

/-- Smooth bounded Hill-type stem-cell net growth rate $q(v) = 1 / (1 + v^2)$. -/
def bioGrowthRate (v : ℝ) : ℝ := 1 / (1 + v ^ 2)

theorem bioGrowthRate_def (v : ℝ) : bioGrowthRate v = 1 / (1 + v ^ 2) := by rfl

@[simp, grind =]
theorem bioGrowthRate_apply (v : ℝ) : bioGrowthRate v = 1 / (1 + v ^ 2) := by rfl

/-- Smooth bounded Hill-type progenitor maturation inflow coefficient $\beta(v) = 1 / (1 + v^2)$. -/
def bioMaturationInflow (v : ℝ) : ℝ := 1 / (1 + v ^ 2)

theorem bioMaturationInflow_def (v : ℝ) : bioMaturationInflow v = 1 / (1 + v ^ 2) := by rfl

@[simp, grind =]
theorem bioMaturationInflow_apply (v : ℝ) : bioMaturationInflow v = 1 / (1 + v ^ 2) := by rfl

/-- Smooth bounded progenitor net production rate $d(x, v) = 1 / (1 + x^2 + v^2)$. -/
def bioProgenitorNetRate (p : ℝ × ℝ) : ℝ := 1 / (1 + p.1 ^ 2 + p.2 ^ 2)

theorem bioProgenitorNetRate_def (p : ℝ × ℝ) :
    bioProgenitorNetRate p = 1 / (1 + p.1 ^ 2 + p.2 ^ 2) := by rfl

@[simp, grind =]
theorem bioProgenitorNetRate_apply (x v : ℝ) :
    bioProgenitorNetRate (x, v) = 1 / (1 + x ^ 2 + v ^ 2) := by rfl

/-- Smooth regulated progenitor maturation speed $g(x, v) = 1 + 1 / (1 + v^2) \in [1, 2]$. -/
def bioMaturationSpeed (p : ℝ × ℝ) : ℝ := 1 + 1 / (1 + p.2 ^ 2)

theorem bioMaturationSpeed_def (p : ℝ × ℝ) : bioMaturationSpeed p = 1 + 1 / (1 + p.2 ^ 2) := by rfl

@[simp, grind =]
theorem bioMaturationSpeed_apply (x v : ℝ) :
    bioMaturationSpeed (x, v) = 1 + 1 / (1 + v ^ 2) := by rfl

private lemma abs_inv_add_sq_sub_le {a z₁ z₂ : ℝ} (ha : 1 ≤ a) :
    |1 / (a + z₁ ^ 2) - 1 / (a + z₂ ^ 2)| ≤ |z₁ - z₂| := by
  have hd₁ : 0 < a + z₁ ^ 2 := by nlinarith [sq_nonneg z₁]
  have hd₂ : 0 < a + z₂ ^ 2 := by nlinarith [sq_nonneg z₂]
  have hprod_pos : 0 < (a + z₁ ^ 2) * (a + z₂ ^ 2) := mul_pos hd₁ hd₂
  have hdiff : 1 / (a + z₁ ^ 2) - 1 / (a + z₂ ^ 2) =
      (z₂ - z₁) * (z₁ + z₂) / ((a + z₁ ^ 2) * (a + z₂ ^ 2)) := by field_simp; ring
  have hsum_le : |z₁ + z₂| ≤ (a + z₁ ^ 2) * (a + z₂ ^ 2) := by
    have hge1 : (1 + z₁ ^ 2) * (1 + z₂ ^ 2) ≤ (a + z₁ ^ 2) * (a + z₂ ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by nlinarith [sq_nonneg z₁])
    refine (abs_le.mpr ⟨?_, ?_⟩).trans hge1
    · nlinarith [sq_nonneg (z₁ + 1 / 2), sq_nonneg (z₂ + 1 / 2), sq_nonneg (z₁ * z₂)]
    · nlinarith [sq_nonneg (z₁ - 1 / 2), sq_nonneg (z₂ - 1 / 2), sq_nonneg (z₁ * z₂)]
  rw [hdiff, abs_div, abs_mul, abs_of_pos hprod_pos, abs_sub_comm z₂ z₁]
  exact (div_le_iff₀ hprod_pos).mpr (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _))

private lemma lipschitzWith_bioGrowthRate : LipschitzWith 1 bioGrowthRate :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa only [bioGrowthRate_apply, NNReal.coe_one, one_mul, Real.dist_eq] using
      abs_inv_add_sq_sub_le (le_rfl : (1 : ℝ) ≤ 1)

private lemma lipschitzWith_bioProgenitorNetRate : LipschitzWith 2 bioProgenitorNetRate := by
  have h₁ : ∀ z : ℝ, LipschitzWith 1 (fun x ↦ bioProgenitorNetRate (x, z)) := fun z ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      have heq₁ : 1 + x₁ ^ 2 + z ^ 2 = (1 + z ^ 2) + x₁ ^ 2 := by ring
      have heq₂ : 1 + x₂ ^ 2 + z ^ 2 = (1 + z ^ 2) + x₂ ^ 2 := by ring
      simp only [bioProgenitorNetRate_apply, heq₁, heq₂, NNReal.coe_one, one_mul, Real.dist_eq]
      exact abs_inv_add_sq_sub_le (by nlinarith [sq_nonneg z])
  have h₂ : ∀ x : ℝ, LipschitzWith 1 (fun z ↦ bioProgenitorNetRate (x, z)) := fun x ↦
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      simp only [bioProgenitorNetRate_apply, NNReal.coe_one, one_mul, Real.dist_eq]
      exact abs_inv_add_sq_sub_le (by nlinarith [sq_nonneg x])
  have hunc : (Function.uncurry fun x z ↦ bioProgenitorNetRate (x, z)) = bioProgenitorNetRate := by
    ext ⟨x, z⟩; rfl
  simpa only [one_add_one_eq_two, hunc] using LipschitzWith.uncurry h₁ h₂

private lemma lipschitzWith_bioMaturationSpeed : LipschitzWith 1 bioMaturationSpeed :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    have hsub : bioMaturationSpeed p - bioMaturationSpeed q =
        1 / (1 + p.2 ^ 2) - 1 / (1 + q.2 ^ 2) := by simp only [bioMaturationSpeed_def]; ring
    rw [Real.dist_eq, hsub, NNReal.coe_one, one_mul, Prod.dist_eq, Real.dist_eq]
    exact (abs_inv_add_sq_sub_le (le_rfl : (1 : ℝ) ≤ 1)).trans (le_max_right _ _)

@[simp, grind =]
theorem partialDerivFst_bioMaturationSpeed (p : ℝ × ℝ) :
    partialDerivFst bioMaturationSpeed p = 0 := by
  rcases p with ⟨x, v⟩
  simp [partialDerivFst_apply]

/-- For the parameter choice `b = 4` and `K = 2`, the backward time horizon equals `2`. -/
@[simp, grind =]
theorem maturationHorizon_bio : maturationHorizon 4 2 = 2 := by norm_num [maturationHorizon_def]

/-- The Hill-type inflow rate `bioMaturationInflow` is globally bounded in magnitude by `1`. -/
theorem abs_bioMaturationInflow_le_one (v : ℝ) : |bioMaturationInflow v| ≤ 1 := by
  rw [bioMaturationInflow_apply, abs_of_pos (by positivity)]
  exact div_le_one_of_le₀ (by nlinarith [sq_nonneg v]) (by positivity)

/-- Existential global boundedness witness for `bioMaturationInflow`. -/
theorem exists_bound_bioMaturationInflow : ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ, |bioMaturationInflow v| ≤ M :=
  ⟨1, zero_le_one, abs_bioMaturationInflow_le_one⟩

/-- The smooth Hill-type cell-biology rates satisfy `IsGlobalBasicAssumptions` with maturity
interval `[0, 1]`, closed-ball radius `b = 4`, maturation speed bounds `ε = 1` and `K = 2`, and
backward time horizon `maturationHorizon 4 2 = 2`. -/
theorem isGlobalBasicAssumptions_bio :
    IsGlobalBasicAssumptions 0 1 4 1 2
      bioGrowthRate bioMaturationInflow bioProgenitorNetRate bioMaturationSpeed := by
  have hd_lip : IsLocallySecondLipschitzOn univ univ bioProgenitorNetRate :=
    isLocallySecondLipschitzOn_of_locallyLipschitzOn
      lipschitzWith_bioProgenitorNetRate.locallyLipschitz.locallyLipschitzOn
  rw [isGlobalBasicAssumptions_iff]
  refine ⟨lipschitzWith_bioGrowthRate.locallyLipschitz,
    lipschitzWith_bioGrowthRate.locallyLipschitz,
    lipschitzWith_bioProgenitorNetRate.continuous, hd_lip,
    ⟨1, lipschitzWith_bioMaturationSpeed⟩,
    fun x z ↦ differentiableAt_const (1 + 1 / (1 + z ^ 2)),
    ?_, by norm_num, by norm_num, fun x _ y ↦ ?_, ?_⟩
  · have hzero : partialDerivFst bioMaturationSpeed = fun _ ↦ 0 :=
      funext partialDerivFst_bioMaturationSpeed
    exact hzero ▸ isLocallySecondLipschitzOn_const univ univ 0
  · simp only [bioMaturationSpeed_apply]
    have hpos : 0 ≤ 1 / (1 + y ^ 2) := by positivity
    have hle : 1 / (1 + y ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith [sq_nonneg y]) (by positivity)
    exact ⟨by linarith, by linarith⟩
  · rw [maturationHorizon_bio]; norm_num

/-- The smooth Hill-type cell-biology rates satisfy `IsGlobalFurtherAssumptions`. -/
theorem isGlobalFurtherAssumptions_bio :
    IsGlobalFurtherAssumptions
      bioGrowthRate bioMaturationInflow bioProgenitorNetRate bioMaturationSpeed := by
  refine isGlobalFurtherAssumptions_of_bounded ⟨1, abs_bioMaturationInflow_le_one⟩
    ⟨1, fun x z ↦ ?_⟩ ⟨1, abs_bioMaturationInflow_le_one⟩
  rw [partialDerivFst_bioMaturationSpeed, sub_zero, bioProgenitorNetRate_apply,
    abs_of_pos (by positivity)]
  exact div_le_one_of_le₀ (by nlinarith [sq_nonneg x, sq_nonneg z]) (by positivity)

/-- Helper refuting a local Lipschitz bound at `0` for `t ↦ |t| ^ (1 / 2 : ℝ)`. -/
private lemma not_lip_abs_rpow_half_near_zero {r : ℝ} (hr : 0 < r) (L : ℝ≥0)
    (hlip : ∀ x : ℝ, 0 < x → x < r → |(|x| ^ (1 / 2 : ℝ)) - (|(0 : ℝ)| ^ (1 / 2 : ℝ))| ≤ L * x) :
    False := by
  let δ : ℝ := min (r / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hr) zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  let a : ℝ := δ / ((L : ℝ) + 2)
  have hden_pos : 0 < (L : ℝ) + 2 := by positivity
  have ha_pos : 0 < a := div_pos hδ_pos hden_pos
  have ha_mul : a * ((L : ℝ) + 2) = δ := div_mul_cancel₀ δ hden_pos.ne'
  have ha_le_δ : a ≤ δ := by nlinarith [L.coe_nonneg]
  have ha_le_one : a ≤ 1 := ha_le_δ.trans hδ_le_one
  have ha_sq_lt_r : a ^ 2 < r := by
    have hsq_le : a ^ 2 ≤ a := by nlinarith
    exact (hsq_le.trans ha_le_δ).trans_lt hδ_lt_r
  have hraw := hlip (a ^ 2) (sq_pos_of_pos ha_pos) ha_sq_lt_r
  have hval_p : |(a ^ 2 : ℝ)| ^ (1 / 2 : ℝ) = a := by
    rw [← Real.sqrt_eq_rpow, abs_of_nonneg (sq_nonneg a), Real.sqrt_sq ha_pos.le]
  have hval_0 : |(0 : ℝ)| ^ (1 / 2 : ℝ) = 0 := by
    rw [← Real.sqrt_eq_rpow, abs_zero, Real.sqrt_zero]
  rw [hval_p, hval_0, sub_zero, abs_of_pos ha_pos] at hraw
  nlinarith

/-- Positive separation witness: `p ↦ |p.1| ^ (1 / 2 : ℝ)` is locally Lipschitz in its second
component on `univ ×ˢ univ`. -/
theorem isLocallySecondLipschitzOn_abs_fst_rpow_half :
    IsLocallySecondLipschitzOn univ univ (fun p : ℝ × ℝ ↦ |p.1| ^ (1 / 2 : ℝ)) :=
  isLocallySecondLipschitzOn_fst univ univ (fun x ↦ |x| ^ (1 / 2 : ℝ))

/-- Separation witness: `p ↦ |p.1| ^ (1 / 2 : ℝ)` is not jointly locally Lipschitz on `ℝ × ℝ`,
showing that `IsLocallySecondLipschitzOn` is strictly weaker than joint `LocallyLipschitz`. -/
theorem not_locallyLipschitz_abs_fst_rpow_half :
    ¬ LocallyLipschitz (fun p : ℝ × ℝ ↦ |p.1| ^ (1 / 2 : ℝ)) := by
  intro h
  obtain ⟨L, t, ht, hLt⟩ := h (0, 0)
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp ht
  refine not_lip_abs_rpow_half_near_zero hr L fun x hx_pos hx_lt ↦ ?_
  have hx_mem : (x, (0 : ℝ)) ∈ t := hrt <| Metric.mem_ball.mpr <| by
    simpa only [dist_prod_same_right, Real.dist_eq, sub_zero, abs_of_pos hx_pos] using hx_lt
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ t := hrt (Metric.mem_ball_self hr)
  simpa only [dist_prod_same_right, Real.dist_eq, sub_zero, abs_of_pos hx_pos] using
    hLt.dist_le_mul (x, 0) hx_mem (0, 0) h0_mem

/-- Non-tautology witness for `IsLocallySecondLipschitzOn`: `p ↦ |p.2| ^ (1 / 2 : ℝ)` fails to be
locally Lipschitz in its second component on `univ ×ˢ univ`. -/
theorem not_isLocallySecondLipschitzOn_abs_snd_rpow_half :
    ¬ IsLocallySecondLipschitzOn univ univ (fun p : ℝ × ℝ ↦ |p.2| ^ (1 / 2 : ℝ)) := by
  intro h
  obtain ⟨U, hU, L, hL⟩ := h 0 (mem_univ 0) 0 (mem_univ 0)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  refine not_lip_abs_rpow_half_near_zero hr L fun z hz_pos hz_lt ↦ ?_
  have hz_mem : ((0 : ℝ), z) ∈ U ∩ (univ ×ˢ univ) := by
    refine ⟨hrU (Metric.mem_ball.mpr ?_), mem_univ _, mem_univ _⟩
    simpa only [dist_prod_same_left, Real.dist_eq, sub_zero, abs_of_pos hz_pos] using hz_lt
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ U ∩ (univ ×ˢ univ) :=
    ⟨hrU (Metric.mem_ball_self hr), mem_univ _, mem_univ _⟩
  simpa only [sub_zero, abs_of_pos hz_pos] using hL hz_mem h0_mem

/-- Non-tautology witness for `IsGlobalBasicAssumptions`: vanishing maturation speed `g = 0`
violates the strict positivity lower bound `0 < ε ≤ g(x, y)`. -/
theorem not_isGlobalBasicAssumptions_zero_speed :
    ¬ IsGlobalBasicAssumptions 0 1 4 1 2
      bioGrowthRate bioMaturationInflow bioProgenitorNetRate (fun _ ↦ 0) := by
  intro h
  have hle : (1 : ℝ) ≤ 0 :=
    h.isBasicAssumptions.eps_le_g (Metric.mem_closedBall_self (by norm_num)) (mem_univ 0)
  linarith

/-- Non-tautology witness for `IsGlobalFurtherAssumptions`: an unbounded stem-cell growth rate
`q = id` violates the global boundedness hypothesis on `q`. -/
theorem not_isGlobalFurtherAssumptions_id_growth :
    ¬ IsGlobalFurtherAssumptions
      id bioMaturationInflow bioProgenitorNetRate bioMaturationSpeed := by
  intro h
  obtain ⟨M_q, hMq_nonneg, hMq⟩ := h.isFurtherAssumptions.exists_bound_q
  have hle : |M_q + 1| ≤ M_q := hMq (M_q + 1) (mem_univ _)
  rw [abs_of_pos (by linarith)] at hle
  linarith

end Papers.arxiv_2406_06630

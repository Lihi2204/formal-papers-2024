module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Adenyo, Mireille E. Schnitzer,
   David Berger, Jason R. Guertin, Bernard Candas, and Denis Talbot, "Longitudinal efficient
   adjustment sets for time-varying treatment effect estimation in nonparametric causal
   graphical models" (arXiv metadata title: "Efficient adjustment sets for time-dependent
   treatment effect estimation in nonparametric causal graphical model"), arXiv:2410.01000v2,
   https://arxiv.org/abs/2410.01000. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01000.CausalApplications

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# Finite Discrete Product Probability Measures and `blockSigma` Conditional Expectation

Measurability, $L^2$-integrability, finite-sum integral and variance formulas, almost-everywhere
support equivalence, directed global Markov factorization, and `cylinderMarginal` conditional
expectation identities on finite discrete product spaces `(∀ v : V, 𝒳 v)` equipped with
`hp.toPMF.toMeasure`.

## Main declarations

- `Papers.«arxiv-2410.01000».measurableSpace_pi_eq_top`
- `Papers.«arxiv-2410.01000».measurable_pi_fun`
- `Papers.«arxiv-2410.01000».memLp_pi_fun`
- `Papers.«arxiv-2410.01000».integrable_pi_fun`
- `Papers.«arxiv-2410.01000».integral_pi_toMeasure`
- `Papers.«arxiv-2410.01000».asymptoticVariance_pi_toMeasure`
- `Papers.«arxiv-2410.01000».ae_iff_forall_pos_pi`
- `Papers.«arxiv-2410.01000».ae_eq_iff_forall_pos_pi`
- `Papers.«arxiv-2410.01000».isDirectedGlobalMarkov_blockCondIndep_of_hasBayesianFactorization`
- `Papers.«arxiv-2410.01000».isDirectedGlobalMarkov_blockCondIndep_of_cpt`
- `Papers.«arxiv-2410.01000».condExp_blockSigma_ae_eq`
- `Papers.«arxiv-2410.01000».condExpOnEvent_blockSigma_ae_eq`

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`), Sections 2–5: finite discrete
product measure infrastructure supporting concrete realizations of Examples 1 and 2 and the
counterexample models.
-/

public section

namespace Papers.arxiv_2410_01000

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal ProbabilityTheory

section DiscretePiMeasurable

variable {V : Type*} [Finite V] {𝒳 : V → Type*} [∀ v, Finite (𝒳 v)]
  [∀ v, MeasurableSpace (𝒳 v)] [∀ v, DiscreteMeasurableSpace (𝒳 v)]

/-- On a finite product of discrete finite measurable spaces, the product $\sigma$-algebra
`MeasurableSpace.pi` equals `⊤`. -/
theorem measurableSpace_pi_eq_top :
    (MeasurableSpace.pi : MeasurableSpace (∀ v, 𝒳 v)) = ⊤ := by
  refine le_antisymm le_top fun s _ ↦ ?_
  have hsing : ∀ x : ∀ v, 𝒳 v, MeasurableSet[MeasurableSpace.pi] ({x} : Set (∀ v, 𝒳 v)) :=
    fun x ↦ by
      have heq : ({x} : Set (∀ v, 𝒳 v)) = Set.univ.pi fun v ↦ ({x v} : Set (𝒳 v)) := by
        ext y; simp [funext_iff]
      rw [heq]
      exact MeasurableSet.univ_pi fun v ↦ DiscreteMeasurableSpace.forall_measurableSet _
  rw [← Set.biUnion_of_singleton s]
  exact MeasurableSet.biUnion s.toFinite.countable fun x _ ↦ hsing x

/-- Every function out of a finite discrete product space `(∀ v, 𝒳 v)` is measurable. -/
theorem measurable_pi_fun {β : Type*} [MeasurableSpace β] (f : (∀ v, 𝒳 v) → β) :
    Measurable f := by
  intro s _
  rw [measurableSpace_pi_eq_top]
  trivial

end DiscretePiMeasurable

section DiscretePiMeasure

variable {V : Type*} [Fintype V] [DecidableEq V] {𝒳 : V → Type*} [∀ v, Fintype (𝒳 v)]
  [∀ v, MeasurableSpace (𝒳 v)] [∀ v, DiscreteMeasurableSpace (𝒳 v)]

/-- Every real-valued function on `(∀ v, 𝒳 v)` belongs to $L^2$ under `hp.toPMF.toMeasure`. -/
theorem memLp_pi_fun {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (f : (∀ v, 𝒳 v) → ℝ) : MemLp f 2 hp.toPMF.toMeasure := by
  have _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  refine (memLp_const (∑ x : ∀ v, 𝒳 v, ‖f x‖)).mono
    (measurable_pi_fun f).stronglyMeasurable.aestronglyMeasurable ?_
  refine .of_forall fun x ↦ ?_
  calc ‖f x‖
      ≤ ∑ y : ∀ v, 𝒳 v, ‖f y‖ :=
        Finset.single_le_sum (fun y _ ↦ norm_nonneg (f y)) (Finset.mem_univ x)
    _ ≤ ‖∑ y : ∀ v, 𝒳 v, ‖f y‖‖ := Real.le_norm_self _

/-- Every real-valued function on `(∀ v, 𝒳 v)` is integrable under `hp.toPMF.toMeasure`. -/
theorem integrable_pi_fun {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (f : (∀ v, 𝒳 v) → ℝ) : Integrable f hp.toPMF.toMeasure :=
  (memLp_pi_fun hp f).integrable one_le_two

/-- Exact finite-sum formula for integrals under `hp.toPMF.toMeasure`. -/
theorem integral_pi_toMeasure {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (f : (∀ v, 𝒳 v) → ℝ) :
    ∫ x, f x ∂hp.toPMF.toMeasure = ∑ x : ∀ v, 𝒳 v, prob x * f x := by
  rw [PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hp.toReal_toPMF_apply, smul_eq_mul]

/-- Exact finite-sum formula for `asymptoticVariance` under `hp.toPMF.toMeasure`. -/
theorem asymptoticVariance_pi_toMeasure {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (f : (∀ v, 𝒳 v) → ℝ) :
    asymptoticVariance hp.toPMF.toMeasure f =
      (∑ x : ∀ v, 𝒳 v, prob x * (f x) ^ 2) - (∑ x : ∀ v, 𝒳 v, prob x * f x) ^ 2 := by
  have _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  rw [asymptoticVariance_def, variance_eq_sub (memLp_pi_fun hp f),
    integral_pi_toMeasure hp (f ^ 2), integral_pi_toMeasure hp f]
  simp only [Pi.pow_apply]

/-- A property holds a.e. under `hp.toPMF.toMeasure` iff it holds at every positive-mass
configuration `x`. -/
theorem ae_iff_forall_pos_pi {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (P : (∀ v, 𝒳 v) → Prop) :
    (∀ᵐ x ∂hp.toPMF.toMeasure, P x) ↔ ∀ x, 0 < prob x → P x := by
  have hsing : ∀ x : ∀ v, 𝒳 v, hp.toPMF.toMeasure ({x} : Set (∀ v, 𝒳 v)) =
      ENNReal.ofReal (prob x) := fun x ↦ by
    have hm : MeasurableSet[MeasurableSpace.pi] ({x} : Set (∀ v, 𝒳 v)) := by
      rw [measurableSpace_pi_eq_top]; trivial
    simpa [hp.toPMF_apply] using PMF.toMeasure_apply_singleton hp.toPMF x hm
  constructor
  · intro hae x hx
    by_contra hn
    have hle := (measure_mono (Set.singleton_subset_iff.mpr hn)).trans_eq (ae_iff.mp hae)
    rw [hsing, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    exact (lt_of_lt_of_le hx hle).false
  · intro hpos
    classical
    rw [ae_iff]
    let S : Finset (∀ v, 𝒳 v) := Finset.univ.filter fun x ↦ ¬ P x
    have heq : {x : ∀ v, 𝒳 v | ¬ P x} = ⋃ x ∈ S, ({x} : Set (∀ v, 𝒳 v)) := by
      ext x; simp [S]
    rw [heq, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun x _ ↦ by
        change MeasurableSet[MeasurableSpace.pi] ({x} : Set (∀ v, 𝒳 v))
        rw [measurableSpace_pi_eq_top]; trivial)]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hnx : ¬ P x := (Finset.mem_filter.mp hx).2
    have hle : prob x ≤ 0 := le_of_not_gt fun hgt ↦ hnx (hpos x hgt)
    rw [hsing, ENNReal.ofReal_eq_zero.mpr hle]

/-- Equivalence between `=ᵐ[hp.toPMF.toMeasure]` and equality on `{x | 0 < prob x}`. -/
theorem ae_eq_iff_forall_pos_pi {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    {β : Type*} {f g : (∀ v, 𝒳 v) → β} :
    f =ᵐ[hp.toPMF.toMeasure] g ↔ ∀ x, 0 < prob x → f x = g x :=
  ae_iff_forall_pos_pi hp fun x ↦ f x = g x

/-- On any finite discrete product space, a Bayesian network factorization over an acyclic digraph
`D` implies `IsDirectedGlobalMarkov D (blockCondIndep X hp.toPMF.toMeasure)` for the coordinate
projections `X v x = x v`. -/
theorem isDirectedGlobalMarkov_blockCondIndep_of_hasBayesianFactorization {D : Digraph V}
    (hD : D.IsAcyclic) {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (hfac : HasBayesianFactorization D prob) :
    IsDirectedGlobalMarkov D
      (blockCondIndep (fun v (x : ∀ w, 𝒳 w) ↦ x v) hp.toPMF.toMeasure) := by
  have hgm := hfac.isDirectedGlobalMarkov hp hD
  intro A B C hAB hAC hBC hsep
  exact (configCondIndep_iff_blockCondIndep hp A B C).mp (hgm hAB hAC hBC hsep)

/-- CPT-family specialization of
`isDirectedGlobalMarkov_blockCondIndep_of_hasBayesianFactorization`. -/
theorem isDirectedGlobalMarkov_blockCondIndep_of_cpt [∀ v, Nonempty (𝒳 v)]
    {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, 𝒳 w.1) → 𝒳 v → ℝ}
    (hK : IsCondProbTableFamily D K) :
    let hp := isProbDist_bayesianJointDist hD hK
    IsDirectedGlobalMarkov D
      (blockCondIndep (fun v (x : ∀ w, 𝒳 w) ↦ x v) hp.toPMF.toMeasure) :=
  isDirectedGlobalMarkov_blockCondIndep_of_hasBayesianFactorization hD
    (isProbDist_bayesianJointDist hD hK) ⟨K, hK, rfl⟩

/-- Exact conditional-expectation formula on `blockSigma (fun v x ↦ x v) S` under
`hp.toPMF.toMeasure` in terms of `cylinderMarginal`. -/
theorem condExp_blockSigma_ae_eq {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (S : Set V) (f : (∀ v, 𝒳 v) → ℝ) :
    hp.toPMF.toMeasure[f | blockSigma (fun v (x : ∀ w, 𝒳 w) ↦ x v) S] =ᵐ[hp.toPMF.toMeasure]
      fun x ↦ cylinderMarginal (fun y ↦ prob y * f y) S x / cylinderMarginal prob S x := by
  classical
  let P : Measure (∀ v, 𝒳 v) := hp.toPMF.toMeasure
  have _ : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure hp.toPMF
  let g : (∀ v, 𝒳 v) → ℝ :=
    fun x ↦ cylinderMarginal (fun y ↦ prob y * f y) S x / cylinderMarginal prob S x
  have hg_dep : DependsOn g S := fun _ _ h ↦ by
    simp only [g, dependsOn_cylinderMarginal _ S h]
  have _ : Fintype S := Fintype.ofFinite S
  have hS_top : (MeasurableSpace.pi : MeasurableSpace (∀ v : S, 𝒳 v.1)) = ⊤ :=
    measurableSpace_pi_eq_top (V := S) (𝒳 := fun v : S ↦ 𝒳 v.1)
  have hg_meas_comap :
      Measurable[MeasurableSpace.comap (S.domRestrict (π := 𝒳)) inferInstance] g := by
    have hfac : g = (fun z : ∀ v : S, 𝒳 v.1 ↦
        g (fun v ↦ if hv : v ∈ S then z ⟨v, hv⟩ else hp.nonempty.some v)) ∘
        S.domRestrict (π := 𝒳) := by
      ext x
      exact hg_dep fun v hv ↦ by simp [hv]
    rw [hfac]
    intro U _
    refine ⟨(fun z : ∀ v : S, 𝒳 v.1 ↦
      g (fun v ↦ if hv : v ∈ S then z ⟨v, hv⟩ else hp.nonempty.some v)) ⁻¹' U, ?_, rfl⟩
    rw [hS_top]
    trivial
  have hblk : blockSigma (fun v (x : ∀ w, 𝒳 w) ↦ x v) S =
      MeasurableSpace.comap (S.domRestrict (π := 𝒳)) inferInstance :=
    blockSigma_eq_comap_restrict (fun v (x : ∀ w, 𝒳 w) ↦ x v) S
  have hres_meas : Measurable (S.domRestrict (π := 𝒳)) := measurable_pi_fun _
  have _ : MeasurableSingletonClass (∀ v : S, 𝒳 v.1) := by
    refine ⟨fun z ↦ ?_⟩; rw [hS_top]; trivial
  have _ : SigmaFinite (P.trim hres_meas.comap_le) :=
    (inferInstance : IsFiniteMeasure (P.trim hres_meas.comap_le)).toSigmaFinite
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap (S.domRestrict (π := 𝒳)) inferInstance] g :=
    hg_meas_comap.stronglyMeasurable
  rw [hblk]
  refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq (μ := P)
    (X := S.domRestrict (π := 𝒳)) hres_meas (integrable_pi_fun hp f)
    (integrable_pi_fun hp g) hg_sm.aestronglyMeasurable fun z ↦ ?_).symm
  let xz : ∀ v, 𝒳 v := fun v ↦ if hv : v ∈ S then z ⟨v, hv⟩ else hp.nonempty.some v
  have hxz : ∀ y : ∀ v, 𝒳 v, S.domRestrict y = z ↔ ∀ v ∈ S, y v = xz v := fun y ↦ by
    simp only [funext_iff, Set.domRestrict_apply, Subtype.forall]
    exact forall₂_congr fun v hv ↦ by simp [xz, hv]
  have hint : ∀ h : (∀ v, 𝒳 v) → ℝ,
      ∫ y in S.domRestrict ⁻¹' {z}, h y ∂P = cylinderMarginal (fun y ↦ prob y * h y) S xz := by
    intro h
    have hpre_meas : MeasurableSet (S.domRestrict (π := 𝒳) ⁻¹' {z}) := by
      change MeasurableSet[MeasurableSpace.pi] _; rw [measurableSpace_pi_eq_top]; trivial
    rw [← integral_indicator hpre_meas, integral_pi_toMeasure hp, cylinderMarginal_eq_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : S.domRestrict y = z
    · rw [Set.indicator_of_mem (hy : y ∈ S.domRestrict ⁻¹' {z}), ite_eq_left ((hxz y).mp hy)]
    · rw [Set.indicator_of_notMem (hy : y ∉ S.domRestrict ⁻¹' {z}), mul_zero,
        ite_eq_right (mt (hxz y).mpr hy)]
  rw [hint g, hint f]
  have hsub : cylinderMarginal (fun y ↦ prob y * g y) S xz = g xz * cylinderMarginal prob S xz := by
    rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hy
    · rw [hg_dep hy, mul_comm]
    · simp
  rw [hsub]
  dsimp only [g]
  by_cases h0 : cylinderMarginal prob S xz = 0
  · have hpf0 : cylinderMarginal (fun y ↦ prob y * f y) S xz = 0 := by
      rw [cylinderMarginal_eq_sum] at h0 ⊢
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
        split_ifs; exacts [hp.nonneg y, le_rfl]).mp h0
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hy0 := hall0 y hy
      split_ifs at hy0 ⊢
      exacts [by simp [hy0], rfl]
    rw [h0, hpf0, div_zero, zero_mul]
  · exact div_mul_cancel₀ _ h0

/-- Exact finite-sum formula for `condExpOnEvent` on `blockSigma (fun v x ↦ x v) S` under
`hp.toPMF.toMeasure`. -/
theorem condExpOnEvent_blockSigma_ae_eq {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (S : Set V) (E : Set (∀ v, 𝒳 v)) [DecidablePred (· ∈ E)] (f : (∀ v, 𝒳 v) → ℝ) :
    condExpOnEvent hp.toPMF.toMeasure (blockSigma (fun v (x : ∀ w, 𝒳 w) ↦ x v) S) E f
      =ᵐ[hp.toPMF.toMeasure]
        fun x ↦ cylinderMarginal (fun y ↦ if y ∈ E then prob y * f y else 0) S x /
          cylinderMarginal (fun y ↦ if y ∈ E then prob y else 0) S x := by
  classical
  have hnum := condExp_blockSigma_ae_eq hp S (E.indicator f)
  have hden := condExp_blockSigma_ae_eq hp S (E.indicator (fun _ ↦ (1 : ℝ)))
  have hpos : ∀ᵐ x ∂hp.toPMF.toMeasure, 0 < prob x :=
    (ae_iff_forall_pos_pi hp fun x ↦ 0 < prob x).mpr fun _ hx ↦ hx
  filter_upwards [hnum, hden, hpos] with x hn hd hx
  rw [condExpOnEvent_apply, hn, hd]
  have heq_num : cylinderMarginal (fun y ↦ prob y * E.indicator f y) S x =
      cylinderMarginal (fun y ↦ if y ∈ E then prob y * f y else 0) S x := by
    rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ E <;> simp [hy]
  have heq_den : cylinderMarginal (fun y ↦ prob y * E.indicator (fun _ ↦ (1 : ℝ)) y) S x =
      cylinderMarginal (fun y ↦ if y ∈ E then prob y else 0) S x := by
    rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ E <;> simp [hy]
  have hmarg_pos : 0 < cylinderMarginal prob S x := by
    rw [cylinderMarginal_eq_sum]
    refine lt_of_lt_of_le hx ?_
    have hsingle := Finset.single_le_sum (f := fun y : ∀ v, 𝒳 v ↦
      if ∀ v ∈ S, y v = x v then prob y else 0)
      (fun y _ ↦ by split_ifs; exacts [hp.nonneg y, le_rfl]) (Finset.mem_univ x)
    simpa using hsingle
  rw [heq_num, heq_den, div_div_div_cancel_right₀ hmarg_pos.ne']

end DiscretePiMeasure

end Papers.arxiv_2410_01000

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Benjamin Weiss, "Kac's
   Lemma and countable generators for actions of countable groups", arXiv:2410.18488v2,
   https://arxiv.org/abs/2410.18488. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.OrbitEquivalence.BorelEquivalence
public import PaperLib.MeasureTheory.Measure.AtomlessTransport
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2410_18488.ClassicalKac

import PaperLib.SetTheory.Descriptive.FeldmanMoore
import Mathlib.SetTheory.Cardinal.Free
import Papers.arxiv_2410_18488.Allocation

/-!
# Kac's Lemma for Probability-Preserving Countable Borel Equivalence Relations

This module formalizes Kac's lemma for probability-preserving countable Borel equivalence relations
and its special cases under standard Lean axioms, following Meyerovitch and Weiss, *Kac's Lemma
and countable generators for actions of countable groups* (`arXiv:2410.18488v2`).

Given a countable $\mu$-preserving Borel equivalence relation $E$ on a standard Borel space
$(X, \mathcal{B}, \mu)$ and a measurable map $\tau : X \to X$ keeping every point within its
$E$-equivalence class, Feldman–Moore realization represents $E$ as the orbit equivalence relation
of a $\mu$-preserving Borel action of `FreeGroup ℕ`, turning $\tau$ into the allocation map of a
measurable allocation onto the Borel range $A = \tau(X)$. Pushing nonnegative measurable functions
$f : X \to [0, \infty]$ forward along the preimage fibers of $\tau$ via
$f_\tau(x) = \sum_{y \in \tau^{-1}(\{x\})} f(y)$ preserves Lebesgue integrals:
$$\int_X f(x) \, d\mu(x) = \int_X f_\tau(x) \, d\mu(x),$$
and on a probability space the expected preimage cardinality satisfies
$\int_X |\tau^{-1}(\{x\})| \, d\mu(x) = 1$.

When $(x, \tau(x)) \in E$ holds $\mu$-almost everywhere rather than pointwise everywhere, the exact
integral identities hold for the relation-restricted fiber sum summing over preimages $y$ with
$(y, \tau(y)) \in E$, as well as for an explicit measurable $\mu$-almost-everywhere modification
$\tau'$ of $\tau$ satisfying $(x, \tau'(x)) \in E$ everywhere. We also formalize the finite uniform
special case, measure preservation of injective maps that are almost everywhere $E$-preserving, and
the derivation of classical Kac's lemma via the backward first-hit map of an invertible ergodic
transformation.

## Main declarations

* `Papers.arxiv_2410_18488.measurePreserving_of_mem_borelFullGroup`,
  `Papers.arxiv_2410_18488.exists_measurePreserving_freeGroup_action_of_isCountableBorel`:
  full-group measure preservation and Feldman–Moore realization of $\mu$-preserving countable Borel
  equivalence relations by $\mu$-preserving `FreeGroup ℕ` actions.
* `Papers.arxiv_2410_18488.fiberPushSum`, `Papers.arxiv_2410_18488.relFiberPushSum`:
  unrestricted preimage fiber sum $f_\tau(x)$ and relation-restricted preimage fiber sum.
* `Papers.arxiv_2410_18488.measurableSet_range_of_forall_rel`,
  `Papers.arxiv_2410_18488.measurable_fiberPushSum`,
  `Papers.arxiv_2410_18488.lintegral_fiberPushSum_eq`,
  `Papers.arxiv_2410_18488.lintegral_preimage_encard_eq_one`,
  `Papers.arxiv_2410_18488.ae_finite_preimage`,
  `Papers.arxiv_2410_18488.integral_preimage_ncard_eq_one`: Kac's formula and expected preimage
  size for pointwise $E$-preserving measurable maps.
* `Papers.arxiv_2410_18488.measurable_relFiberPushSum`,
  `Papers.arxiv_2410_18488.lintegral_relFiberPushSum_eq_of_ae`,
  `Papers.arxiv_2410_18488.lintegral_relPreimage_encard_eq_one_of_ae`,
  `Papers.arxiv_2410_18488.integral_relPreimage_ncard_eq_one_of_ae`,
  `Papers.arxiv_2410_18488.exists_ae_eq_lintegral_preimage_encard_eq_one_of_ae`: sharp
  almost-everywhere formulations of Kac's formula for equivalence relations.
* `Papers.arxiv_2410_18488.isMeasurePreserving_eZero_fairCoinMeasure`,
  `Papers.arxiv_2410_18488.isErgodic_eZero_fairCoinMeasure`,
  `Papers.arxiv_2410_18488.kac_orbit_relation_ae_counterexample`: measure preservation and
  ergodicity of the dyadic tail relation `TauCeti.eZero` under `fairCoinMeasure`, and the
  counterexample to unrestricted preimage sums under an almost-everywhere relation hypothesis.
* `Papers.arxiv_2410_18488.integral_preimage_card_fintype_uniform`,
  `Papers.arxiv_2410_18488.measurePreserving_of_injective_ae_rel`,
  `Papers.arxiv_2410_18488.backwardHitMap`,
  `Papers.arxiv_2410_18488.ae_encard_preimage_backwardHitMap_eq`,
  `Papers.arxiv_2410_18488.setLIntegral_firstReturnTime_eq_one_via_orbitRel`: finite uniform
  expectation, injectivity implies measure preservation, and recovery of classical Kac's lemma from
  the backward-hit map of an invertible ergodic transformation.

## Source correspondence

* Feldman–Moore step in the proof of `\label{thm:Kac_orbit_relation}` (lines 538–552):
  `measurePreserving_of_mem_borelFullGroup`,
  `exists_measurePreserving_freeGroup_action_of_isCountableBorel`,
  `measurableSet_range_of_forall_rel`.
* `\label{thm:Kac_orbit_relation}`, `\label{eq:f_tau_def}`, `\label{eq:f_tau_Kac}`, and
  `\label{eq:preimages_exp}` (lines 266–282, 537–561): `fiberPushSum`, `relFiberPushSum`,
  `lintegral_fiberPushSum_eq`, `lintegral_preimage_encard_eq_one`, `integral_preimage_ncard_eq_one`,
  `lintegral_relFiberPushSum_eq_of_ae`, `lintegral_relPreimage_encard_eq_one_of_ae`,
  `exists_ae_eq_lintegral_preimage_encard_eq_one_of_ae`.
* Finite uniform probability space remark (line 286): `integral_preimage_card_fintype_uniform`,
  `bochnerIntegral_preimage_ncard_fintype_uniform`.
* Injective map / full-group measure-preservation remark (line 288):
  `measurePreserving_of_injective_ae_rel`.
* Backward-hit map recovering classical Kac's lemma (lines 290–298): `zpowersAction`,
  `zpowersOrbitRel`, `backwardHitMap`, `zpowersOrbitRel_backwardHitMap`,
  `ae_encard_preimage_backwardHitMap_eq`, `setLIntegral_firstReturnTime_eq_one_via_orbitRel`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2410_18488

/-! ### 1. Feldman–Moore realization for measure-preserving countable Borel relations -/

/-- Every element of the Borel full group `[E]` of a `μ`-preserving setoid `E` is itself a
`μ`-preserving transformation. -/
theorem measurePreserving_of_mem_borelFullGroup {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {E : Setoid X} (hmp : E.IsMeasurePreserving μ)
    {g : X ≃ᵐ X} (hg : g ∈ Setoid.borelFullGroup E) :
    MeasurePreserving g μ μ := by
  refine ⟨g.measurable, Measure.ext fun C hC ↦ ?_⟩
  rw [Measure.map_apply g.measurable hC]
  have hsymm_mem : g.symm ∈ Setoid.borelFullGroup E := by
    have hinv := (Setoid.borelFullGroup E).inv_mem hg
    rwa [MeasurableEquiv.inv_eq_symm] at hinv
  let θ : Setoid.PartialBorelEquiv E := Setoid.toPartialBorelEquiv ⟨g.symm, hsymm_mem⟩
  have hpre : g ⁻¹' C = θ '' C := by
    ext x
    simp only [mem_preimage, mem_image, Setoid.toPartialBorelEquiv_apply, θ]
    exact ⟨fun hx ↦ ⟨g x, hx, g.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  rw [hpre]
  exact hmp.measure_image_eq θ hC (subset_univ C)

/-- **Feldman–Moore realization for measure-preserving countable Borel equivalence relations**:
every countable Borel equivalence relation `E` preserving a measure `μ` on a standard Borel space
`X` is the orbit equivalence relation of a `μ`-preserving Borel action of `FreeGroup ℕ` by
permutations of `X`. -/
theorem exists_measurePreserving_freeGroup_action_of_isCountableBorel
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
    (E : Setoid X) [E.IsCountableBorel] (hmp : E.IsMeasurePreserving μ) :
    ∃ ρ : FreeGroup ℕ →* Equiv.Perm X,
      (∀ γ : FreeGroup ℕ, MeasurePreserving (ρ γ) μ μ) ∧
      ∀ x y : X, E x y ↔ ∃ γ : FreeGroup ℕ, ρ γ x = y := by
  obtain ⟨ρ, hρ_meas, hρ_rel⟩ := (inferInstance : E.IsCountableBorel).exists_borel_freeGroup_action
  refine ⟨ρ, fun γ ↦ ?_, hρ_rel⟩
  have hsymm : Measurable ((ρ γ).symm : X → X) := by
    have heq : ((ρ γ).symm : X → X) = (ρ γ⁻¹ : X → X) := by rw [ρ.map_inv]; rfl
    exact heq ▸ hρ_meas γ⁻¹
  let g : X ≃ᵐ X := ⟨ρ γ, hρ_meas γ, hsymm⟩
  have hg : g ∈ Setoid.borelFullGroup E :=
    Setoid.mem_borelFullGroup_iff.mpr fun x ↦ (hρ_rel x (ρ γ x)).mpr ⟨γ, rfl⟩
  exact measurePreserving_of_mem_borelFullGroup hmp hg

/-! ### 2. Preimage fiber sums and Kac's lemma for equivalence relations -/

/-- Preimage fiber pushforward sum $f_\tau(x) = \sum_{y \in \tau^{-1}(\{x\})} f(y)$ of a
nonnegative extended-real function $f$ along $\tau : X \to X$. -/
noncomputable def fiberPushSum {X : Type*} (τ : X → X) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∑' y : {y : X // τ y = x}, f y.1

/-- Unfolding formula for `fiberPushSum`. -/
theorem fiberPushSum_def {X : Type*} (τ : X → X) (f : X → ℝ≥0∞) (x : X) :
    fiberPushSum τ f x = ∑' y : {y : X // τ y = x}, f y.1 := by rfl

/-- Evaluating `fiberPushSum` at the constant function `1` yields the extended cardinality of the
preimage fiber $\tau^{-1}(\{x\})$. -/
@[simp, grind =]
theorem fiberPushSum_const_one {X : Type*} (τ : X → X) (x : X) :
    fiberPushSum τ 1 x = ((τ ⁻¹' {x}).encard : ℝ≥0∞) := by
  rw [fiberPushSum_def]
  exact ENNReal.tsum_set_one (τ ⁻¹' {x})

/-- Outside the range of $\tau$, `fiberPushSum τ f` vanishes. -/
theorem fiberPushSum_eq_zero_of_notMem_range {X : Type*} {τ : X → X} {f : X → ℝ≥0∞}
    {x : X} (hx : x ∉ Set.range τ) :
    fiberPushSum τ f x = 0 := by
  have _ : IsEmpty {y : X // τ y = x} := ⟨fun y ↦ hx ⟨y.1, y.2⟩⟩
  rw [fiberPushSum_def]
  exact tsum_empty

/-- Relation-restricted preimage fiber sum
$\sum_{y \in \tau^{-1}(\{x\}),\, (y, \tau(y)) \in E} f(y)$, summing over preimages $y$ that lie in
the same $E$-class as $\tau(y) = x$. -/
noncomputable def relFiberPushSum {X : Type*} (E : Setoid X) (τ : X → X)
    (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∑' y : {y : X // τ y = x ∧ E y (τ y)}, f y.1

/-- Unfolding formula for `relFiberPushSum`. -/
theorem relFiberPushSum_def {X : Type*} (E : Setoid X) (τ : X → X)
    (f : X → ℝ≥0∞) (x : X) :
    relFiberPushSum E τ f x = ∑' y : {y : X // τ y = x ∧ E y (τ y)}, f y.1 := by rfl

/-- Evaluating `relFiberPushSum` at the constant function `1` yields the extended cardinality of
the $E$-related preimage fiber $\{y \in X : \tau(y) = x \wedge E(y, \tau(y))\}$. -/
@[simp, grind =]
theorem relFiberPushSum_const_one {X : Type*} (E : Setoid X) (τ : X → X) (x : X) :
    relFiberPushSum E τ 1 x = ({y : X | τ y = x ∧ E y (τ y)}.encard : ℝ≥0∞) := by
  rw [relFiberPushSum_def]
  exact ENNReal.tsum_set_one {y : X | τ y = x ∧ E y (τ y)}

/-- When $\tau$ preserves $E$-classes pointwise everywhere, `relFiberPushSum` coincides with
`fiberPushSum`. -/
theorem relFiberPushSum_eq_fiberPushSum_of_forall_rel {X : Type*} {E : Setoid X} {τ : X → X}
    (hrel : ∀ y : X, E y (τ y)) (f : X → ℝ≥0∞) (x : X) :
    relFiberPushSum E τ f x = fiberPushSum τ f x := by
  rw [relFiberPushSum_def, fiberPushSum_def]
  exact (Equiv.subtypeEquivRight fun y ↦ and_iff_left (hrel y)).tsum_eq fun y ↦ f y.1

private theorem ae_finite_of_lintegral_encard_ne_top {α X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : X → Set α}
    (hmeas : Measurable fun x ↦ ((S x).encard : ℝ≥0∞))
    (hint : ∫⁻ x, ((S x).encard : ℝ≥0∞) ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, (S x).Finite :=
  (ae_lt_top hmeas hint).mono fun _ hx ↦ encard_lt_top_iff.mp (ENat.toENNReal_lt.mp hx)

private theorem integrable_ncard_of_lintegral_encard_ne_top {α X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : X → Set α}
    (hmeas : Measurable fun x ↦ ((S x).encard : ℝ≥0∞))
    (hint : ∫⁻ x, ((S x).encard : ℝ≥0∞) ∂μ ≠ ∞) :
    Integrable (fun x ↦ ((S x).ncard : ℝ)) μ := by
  refine (integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hint).congr ?_
  refine (ae_finite_of_lintegral_encard_ne_top hmeas hint).mono fun x hx ↦ ?_
  dsimp only; rw [← hx.cast_ncard_eq]; simp

private theorem integral_ncard_eq_toReal_lintegral {α X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : X → Set α}
    (hmeas : Measurable fun x ↦ ((S x).encard : ℝ≥0∞))
    (hint : ∫⁻ x, ((S x).encard : ℝ≥0∞) ∂μ ≠ ∞) :
    ∫ x, ((S x).ncard : ℝ) ∂μ = (∫⁻ x, ((S x).encard : ℝ≥0∞) ∂μ).toReal := by
  have hfin := ae_finite_of_lintegral_encard_ne_top hmeas hint
  have hae_eq : (fun x ↦ ((S x).ncard : ℝ)) =ᵐ[μ] fun x ↦ ((S x).encard : ℝ≥0∞).toReal :=
    hfin.mono fun x hx ↦ by dsimp only; rw [← hx.cast_ncard_eq]; simp
  have hae_lt : ∀ᵐ x ∂μ, ((S x).encard : ℝ≥0∞) < ∞ :=
    hfin.mono fun _ hx ↦ ENat.toENNReal_lt.mpr (encard_lt_top_iff.mpr hx)
  rw [integral_congr_ae hae_eq, integral_toReal hmeas.aemeasurable hae_lt]

/-- Measurable first-index selector representing $\tau(x) = \rho(\kappa(x))(x)$ everywhere on a
standard Borel space when $\tau$ is pointwise covered by a Borel `FreeGroup ℕ` action. -/
private theorem exists_selector_of_freeGroup_action {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (ρ : FreeGroup ℕ →* Equiv.Perm X)
    (hρ_meas : ∀ γ : FreeGroup ℕ, Measurable (ρ γ))
    {τ : X → X} (hτ_meas : Measurable τ)
    (hcov : ∀ x : X, ∃ γ : FreeGroup ℕ, ρ γ x = τ x) :
    ∃ κ : X → FreeGroup ℕ,
      (∀ γ : FreeGroup ℕ, MeasurableSet (κ ⁻¹' {γ})) ∧ ∀ x : X, ρ (κ x) x = τ x := by
  classical
  obtain ⟨g, hg⟩ := exists_surjective_nat (FreeGroup ℕ)
  have hex : ∀ x : X, ∃ n : ℕ, ρ (g n) x = τ x := fun x ↦
    let ⟨γ, hγ⟩ := hcov x; let ⟨n, hn⟩ := hg γ; ⟨n, hn ▸ hγ⟩
  let κ : X → FreeGroup ℕ := fun x ↦ g (Nat.find (hex x))
  refine ⟨κ, fun γ ↦ ?_, fun x ↦ Nat.find_spec (hex x)⟩
  let eqSet : ℕ → Set X := fun n ↦ {x : X | ρ (g n) x = τ x}
  have heq_meas : ∀ n : ℕ, MeasurableSet (eqSet n) :=
    fun n ↦ measurableSet_eq_fun (hρ_meas (g n)) hτ_meas
  let hit : ℕ → Set X := fun n ↦ eqSet n ∩ ⋂ m < n, (eqSet m)ᶜ
  have hhit_meas : ∀ n : ℕ, MeasurableSet (hit n) := fun n ↦
    (heq_meas n).inter (MeasurableSet.biInter (to_countable _) fun m _ ↦ (heq_meas m).compl)
  have hpre : κ ⁻¹' {γ} = ⋃ n ∈ {n : ℕ | g n = γ}, hit n := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [mem_preimage, mem_singleton_iff] at hx
      exact mem_biUnion hx ⟨Nat.find_spec (hex x), mem_iInter₂.mpr fun m hm ↦ Nat.find_min _ hm⟩
    · rcases mem_iUnion₂.mp hx with ⟨n, hgn, hxn, hmin⟩
      rw [mem_iInter₂] at hmin
      have hfn : Nat.find (hex x) = n :=
        le_antisymm (Nat.find_min' (hex x) hxn)
          (not_lt.mp fun hlt ↦ hmin (Nat.find (hex x)) hlt (Nat.find_spec (hex x)))
      change g (Nat.find (hex x)) = γ
      rw [hfn, hgn]
  rw [hpre]
  exact MeasurableSet.biUnion (to_countable _) fun n _ ↦ hhit_meas n

/-- If a measurable self-map $\tau : X \to X$ on a standard Borel space preserves every class of a
countable Borel equivalence relation $E$, then its range $\tau(X)$ is Borel measurable. -/
theorem measurableSet_range_of_forall_rel {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} [E.IsCountableBorel] {τ : X → X} (hτ_meas : Measurable τ)
    (hτ_rel : ∀ x : X, E x (τ x)) :
    MeasurableSet (Set.range τ) := by
  obtain ⟨ρ, hρ_meas, hρ_rel⟩ := (inferInstance : E.IsCountableBorel).exists_borel_freeGroup_action
  obtain ⟨κ, hκ_meas, hκ_eq⟩ := exists_selector_of_freeGroup_action ρ hρ_meas hτ_meas
    (fun x ↦ (hρ_rel x (τ x)).mp (hτ_rel x))
  have hrange : Set.range τ = ⋃ γ : FreeGroup ℕ, (ρ γ⁻¹) ⁻¹' (κ ⁻¹' {γ}) := by
    ext y
    simp only [mem_range, mem_iUnion, mem_preimage, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      refine ⟨κ x, ?_⟩
      rw [← hκ_eq x, ← Equiv.Perm.mul_apply, ← ρ.map_mul, inv_mul_cancel, ρ.map_one,
        Equiv.Perm.coe_one, id_eq]
    · rintro ⟨γ, hγ⟩
      refine ⟨ρ γ⁻¹ y, ?_⟩
      rw [← hκ_eq (ρ γ⁻¹ y), hγ, ← Equiv.Perm.mul_apply, ← ρ.map_mul, mul_inv_cancel, ρ.map_one,
        Equiv.Perm.coe_one, id_eq]
  rw [hrange]
  exact MeasurableSet.iUnion fun γ ↦ (hκ_meas γ).preimage (hρ_meas γ⁻¹)

/-- Measurability of `fiberPushSum τ f` when $\tau$ is measurable and pointwise preserves the
classes of a countable Borel equivalence relation $E$ on a standard Borel space. -/
theorem measurable_fiberPushSum {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} [E.IsCountableBorel] {τ : X → X} (hτ_meas : Measurable τ)
    (hτ_rel : ∀ x : X, E x (τ x)) {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fiberPushSum τ f) := by
  obtain ⟨ρ, hρ_meas, hρ_rel⟩ := (inferInstance : E.IsCountableBorel).exists_borel_freeGroup_action
  obtain ⟨κ, hκ_meas, hκ_eq⟩ := exists_selector_of_freeGroup_action ρ hρ_meas hτ_meas
    (fun x ↦ (hρ_rel x (τ x)).mp (hτ_rel x))
  let _ : MulAction (FreeGroup ℕ) X := MulAction.compHom X ρ
  have _ : MeasurableConstSMul (FreeGroup ℕ) X := ⟨fun γ ↦ hρ_meas γ⟩
  have hmap : allocationMap κ = τ := funext fun x ↦ (allocationMap_apply κ x).trans (hκ_eq x)
  have hpush : fiberPushSum τ f = allocationPushSum κ f :=
    funext fun x ↦ by rw [fiberPushSum_def, allocationPushSum_def, hmap]
  exact hpush ▸ measurable_allocationPushSum hκ_meas hf

/-- **Kac's lemma for measure-preserving equivalence relations (pointwise form)**: if $E$ is a
countable $\mu$-preserving Borel equivalence relation on a standard Borel space $X$ and
$\tau : X \to X$ is a measurable map with $(x, \tau(x)) \in E$ for all $x \in X$, then for every
measurable $f : X \to [0, \infty]$,
$$\int_X f(x) \, d\mu(x) = \int_X f_\tau(x) \, d\mu(x).$$ -/
theorem lintegral_fiberPushSum_eq {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} {E : Setoid X} [E.IsCountableBorel] (hmp : E.IsMeasurePreserving μ)
    {τ : X → X} (hτ_meas : Measurable τ) (hτ_rel : ∀ x : X, E x (τ x))
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ x, fiberPushSum τ f x ∂μ := by
  obtain ⟨ρ, hρ_mp, hρ_rel⟩ := exists_measurePreserving_freeGroup_action_of_isCountableBorel E hmp
  obtain ⟨κ, hκ_meas, hκ_eq⟩ := exists_selector_of_freeGroup_action ρ
    (fun γ ↦ (hρ_mp γ).measurable) hτ_meas (fun x ↦ (hρ_rel x (τ x)).mp (hτ_rel x))
  let _ : MulAction (FreeGroup ℕ) X := MulAction.compHom X ρ
  have _ : MeasurableConstSMul (FreeGroup ℕ) X := ⟨fun γ ↦ (hρ_mp γ).measurable⟩
  have _ : SMulInvariantMeasure (FreeGroup ℕ) X μ :=
    ⟨fun γ s hs ↦ (hρ_mp γ).measure_preimage hs.nullMeasurableSet⟩
  let A : Set X := Set.range τ
  have hA : MeasurableSet A := measurableSet_range_of_forall_rel hτ_meas hτ_rel
  have hκ_alloc : IsAllocation (FreeGroup ℕ) μ A κ :=
    isAllocation_iff.mpr ⟨hκ_meas, Eventually.of_forall fun x ↦ ⟨x, (hκ_eq x).symm⟩⟩
  have hmap : allocationMap κ = τ := funext fun x ↦ (allocationMap_apply κ x).trans (hκ_eq x)
  have hpush : allocationPushSum κ f = fiberPushSum τ f :=
    funext fun x ↦ by rw [allocationPushSum_def, fiberPushSum_def, hmap]
  have hind : A.indicator (fiberPushSum τ f) = fiberPushSum τ f := funext fun x ↦ by
    by_cases hx : x ∈ A
    · exact indicator_of_mem hx (fiberPushSum τ f)
    · rw [indicator_of_notMem hx, fiberPushSum_eq_zero_of_notMem_range hx]
  rw [← setLIntegral_allocationPushSum_eq hA hκ_alloc hf, hpush, ← lintegral_indicator hA, hind]

private theorem lintegral_preimage_encard_eq_measure_univ {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} {E : Setoid X} [E.IsCountableBorel]
    (hmp : E.IsMeasurePreserving μ) {τ : X → X} (hτ_meas : Measurable τ)
    (hτ_rel : ∀ x : X, E x (τ x)) :
    ∫⁻ x, ((τ ⁻¹' {x}).encard : ℝ≥0∞) ∂μ = μ Set.univ := by
  have heq : ∀ x, ((τ ⁻¹' {x}).encard : ℝ≥0∞) = fiberPushSum τ (fun _ ↦ 1) x :=
    fun x ↦ (fiberPushSum_const_one τ x).symm
  simp_rw [heq]
  rw [← lintegral_fiberPushSum_eq hmp hτ_meas hτ_rel measurable_const]
  simp

/-- **Expected preimage size for probability-preserving equivalence relations (`ℝ≥0∞` form)**: if
$E$ is a countable $\mu$-preserving Borel equivalence relation on a standard probability space
$(X, \mu)$ and $\tau : X \to X$ is measurable with $(x, \tau(x)) \in E$ everywhere, then
$\int_X |\tau^{-1}(\{x\})| \, d\mu(x) = 1$. -/
theorem lintegral_preimage_encard_eq_one {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {E : Setoid X} [E.IsCountableBorel]
    (hmp : E.IsMeasurePreserving μ) {τ : X → X} (hτ_meas : Measurable τ)
    (hτ_rel : ∀ x : X, E x (τ x)) :
    ∫⁻ x, ((τ ⁻¹' {x}).encard : ℝ≥0∞) ∂μ = 1 := by
  rw [lintegral_preimage_encard_eq_measure_univ hmp hτ_meas hτ_rel, measure_univ]

private theorem measurable_preimage_encard {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} [E.IsCountableBorel] {τ : X → X} (hτ_meas : Measurable τ)
    (hτ_rel : ∀ x : X, E x (τ x)) :
    Measurable (fun x : X ↦ ((τ ⁻¹' {x}).encard : ℝ≥0∞)) := by
  have heq : (fun x : X ↦ ((τ ⁻¹' {x}).encard : ℝ≥0∞)) = fiberPushSum τ 1 :=
    funext fun x ↦ (fiberPushSum_const_one τ x).symm
  exact heq ▸ measurable_fiberPushSum hτ_meas hτ_rel measurable_const

/-- On a finite measure space, the preimage fiber $\tau^{-1}(\{x\})$ of a pointwise $E$-preserving
measurable map $\tau$ is finite for $\mu$-almost every $x \in X$. -/
theorem ae_finite_preimage {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {E : Setoid X} [E.IsCountableBorel]
    (hmp : E.IsMeasurePreserving μ) {τ : X → X} (hτ_meas : Measurable τ)
    (hτ_rel : ∀ x : X, E x (τ x)) :
    ∀ᵐ x ∂μ, (τ ⁻¹' {x}).Finite := by
  refine ae_finite_of_lintegral_encard_ne_top (measurable_preimage_encard hτ_meas hτ_rel) ?_
  rw [lintegral_preimage_encard_eq_measure_univ hmp hτ_meas hτ_rel]
  exact measure_ne_top μ Set.univ

/-- Bochner integrability of the real-valued preimage cardinality $x \mapsto |\tau^{-1}(\{x\})|$ on
any finite measure space. -/
theorem integrable_preimage_ncard {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {E : Setoid X} [E.IsCountableBorel]
    (hmp : E.IsMeasurePreserving μ) {τ : X → X} (hτ_meas : Measurable τ)
    (hτ_rel : ∀ x : X, E x (τ x)) :
    Integrable (fun x : X ↦ ((τ ⁻¹' {x}).ncard : ℝ)) μ := by
  refine integrable_ncard_of_lintegral_encard_ne_top (measurable_preimage_encard hτ_meas hτ_rel) ?_
  rw [lintegral_preimage_encard_eq_measure_univ hmp hτ_meas hτ_rel]
  exact measure_ne_top μ Set.univ

/-- **Expected preimage size for probability-preserving equivalence relations (Bochner integral
form)**: $\int_X |\tau^{-1}(\{x\})| \, d\mu(x) = 1$. -/
theorem integral_preimage_ncard_eq_one {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {E : Setoid X} [E.IsCountableBorel]
    (hmp : E.IsMeasurePreserving μ) {τ : X → X} (hτ_meas : Measurable τ)
    (hτ_rel : ∀ x : X, E x (τ x)) :
    ∫ x, ((τ ⁻¹' {x}).ncard : ℝ) ∂μ = 1 := by
  have hint : ∫⁻ x, ((τ ⁻¹' {x}).encard : ℝ≥0∞) ∂μ ≠ ∞ := by
    rw [lintegral_preimage_encard_eq_one hmp hτ_meas hτ_rel]; simp
  rw [integral_ncard_eq_toReal_lintegral (measurable_preimage_encard hτ_meas hτ_rel) hint,
    lintegral_preimage_encard_eq_one hmp hτ_meas hτ_rel, ENNReal.toReal_one]

/-! ### 3. Almost-everywhere $E$-preserving maps and relation-restricted fibers -/

/-- Auxiliary clamping map sending $x$ to $\tau(x)$ when $(x, \tau(x)) \in E$ and to $x$
otherwise. -/
private noncomputable def relClamp {X : Type*} (E : Setoid X) (τ : X → X) (x : X) : X := by
  classical exact if E x (τ x) then τ x else x

private theorem measurableSet_rel_graph_preimage {X : Type*} [MeasurableSpace X]
    {E : Setoid X} [E.IsCountableBorel] {τ : X → X} (hτ_meas : Measurable τ) :
    MeasurableSet {x : X | E x (τ x)} :=
  (Setoid.IsCountableBorel.measurableSet_graph (E := E)).preimage (measurable_id.prodMk hτ_meas)

private theorem measurable_relClamp {X : Type*} [MeasurableSpace X]
    {E : Setoid X} [E.IsCountableBorel] {τ : X → X} (hτ_meas : Measurable τ) :
    Measurable (relClamp E τ) := by
  classical exact Measurable.ite (measurableSet_rel_graph_preimage hτ_meas) hτ_meas measurable_id

private theorem forall_rel_relClamp {X : Type*} (E : Setoid X) (τ : X → X) (x : X) :
    E x (relClamp E τ x) := by
  classical
  change E x (if E x (τ x) then τ x else x)
  split_ifs with hx
  · exact hx
  · exact E.refl x

private theorem relFiberPushSum_eq_fiberPushSum_relClamp {X : Type*} (E : Setoid X)
    (τ : X → X) (f : X → ℝ≥0∞) (x : X) :
    relFiberPushSum E τ f x =
      fiberPushSum (relClamp E τ) (Set.indicator {y : X | E y (τ y)} f) x := by
  classical
  let S₁ : Set X := {y : X | τ y = x ∧ E y (τ y)}
  let S₂ : Set X := {y : X | relClamp E τ y = x}
  change (∑' y : S₁, f y.1) = ∑' y : S₂, Set.indicator {y : X | E y (τ y)} f y.1
  rw [tsum_subtype S₁ f, tsum_subtype S₂ (Set.indicator {y : X | E y (τ y)} f)]
  refine tsum_congr fun y ↦ ?_
  by_cases hy : E y (τ y)
  · have hclamp : relClamp E τ y = τ y := ite_eq_left hy
    by_cases hτy : τ y = x <;> simp [S₁, S₂, Set.indicator, hy, hclamp, hτy]
  · simp [S₁, S₂, Set.indicator, hy]

/-- Measurability of the relation-restricted fiber sum `relFiberPushSum E τ f` for any measurable
map $\tau : X \to X$ and measurable $f : X \to [0, \infty]$ on a standard Borel space. -/
theorem measurable_relFiberPushSum {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} [E.IsCountableBorel] {τ : X → X} (hτ_meas : Measurable τ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable (relFiberPushSum E τ f) := by
  have heq := funext (relFiberPushSum_eq_fiberPushSum_relClamp E τ f)
  rw [heq]
  exact measurable_fiberPushSum (measurable_relClamp hτ_meas) (forall_rel_relClamp E τ)
    (hf.indicator (measurableSet_rel_graph_preimage hτ_meas))

/-- **Kac's lemma for measure-preserving equivalence relations (almost-everywhere form)**: if $E$
is a countable $\mu$-preserving Borel equivalence relation on a standard Borel space $X$ and
$\tau : X \to X$ is measurable with $(x, \tau(x)) \in E$ for $\mu$-almost every $x \in X$, then for
every measurable $f : X \to [0, \infty]$,
$$\int_X f(x) \, d\mu(x) = \int_X \sum_{\substack{y \in \tau^{-1}(\{x\}) \\ (y, \tau(y)) \in E}}
f(y) \, d\mu(x).$$ -/
theorem lintegral_relFiberPushSum_eq_of_ae {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} {E : Setoid X} [E.IsCountableBorel] (hmp : E.IsMeasurePreserving μ)
    {τ : X → X} (hτ_meas : Measurable τ) (hτ_rel : ∀ᵐ x ∂μ, E x (τ x))
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ x, relFiberPushSum E τ f x ∂μ := by
  let XE : Set X := {y : X | E y (τ y)}
  have hae_ind : Set.indicator XE f =ᵐ[μ] f := hτ_rel.mono fun y hy ↦ indicator_of_mem hy f
  rw [← lintegral_congr_ae hae_ind, funext (relFiberPushSum_eq_fiberPushSum_relClamp E τ f)]
  exact lintegral_fiberPushSum_eq hmp (measurable_relClamp hτ_meas) (forall_rel_relClamp E τ)
    (hf.indicator (measurableSet_rel_graph_preimage hτ_meas))

private theorem lintegral_relPreimage_encard_eq_measure_univ_of_ae {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} {E : Setoid X} [E.IsCountableBorel]
    (hmp : E.IsMeasurePreserving μ) {τ : X → X} (hτ_meas : Measurable τ)
    (hτ_rel : ∀ᵐ x ∂μ, E x (τ x)) :
    ∫⁻ x, ({y : X | τ y = x ∧ E y (τ y)}.encard : ℝ≥0∞) ∂μ = μ Set.univ := by
  have heq : ∀ x, ({y : X | τ y = x ∧ E y (τ y)}.encard : ℝ≥0∞) =
      relFiberPushSum E τ (fun _ ↦ 1) x := fun x ↦ (relFiberPushSum_const_one E τ x).symm
  simp_rw [heq]
  rw [← lintegral_relFiberPushSum_eq_of_ae hmp hτ_meas hτ_rel measurable_const]
  simp

/-- Expected $E$-related preimage cardinality (`ℝ≥0∞` form) under the almost-everywhere hypothesis
$(x, \tau(x)) \in E$ $\mu$-a.e.:
$\int_X |\{y \in X : \tau(y) = x \wedge (y, \tau(y)) \in E\}| \, d\mu(x) = 1$. -/
theorem lintegral_relPreimage_encard_eq_one_of_ae {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {E : Setoid X} [E.IsCountableBorel] (hmp : E.IsMeasurePreserving μ)
    {τ : X → X} (hτ_meas : Measurable τ) (hτ_rel : ∀ᵐ x ∂μ, E x (τ x)) :
    ∫⁻ x, ({y : X | τ y = x ∧ E y (τ y)}.encard : ℝ≥0∞) ∂μ = 1 := by
  rw [lintegral_relPreimage_encard_eq_measure_univ_of_ae hmp hτ_meas hτ_rel, measure_univ]

private theorem measurable_relPreimage_encard {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} [E.IsCountableBorel] {τ : X → X} (hτ_meas : Measurable τ) :
    Measurable (fun x : X ↦ ({y : X | τ y = x ∧ E y (τ y)}.encard : ℝ≥0∞)) := by
  have heq : (fun x : X ↦ ({y : X | τ y = x ∧ E y (τ y)}.encard : ℝ≥0∞)) = relFiberPushSum E τ 1 :=
    funext fun x ↦ (relFiberPushSum_const_one E τ x).symm
  exact heq ▸ measurable_relFiberPushSum hτ_meas measurable_const

/-- Almost-everywhere finiteness of $E$-related preimage fibers on any finite measure space. -/
theorem ae_finite_relPreimage_of_ae {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {E : Setoid X} [E.IsCountableBorel]
    (hmp : E.IsMeasurePreserving μ) {τ : X → X} (hτ_meas : Measurable τ)
    (hτ_rel : ∀ᵐ x ∂μ, E x (τ x)) :
    ∀ᵐ x ∂μ, {y : X | τ y = x ∧ E y (τ y)}.Finite := by
  refine ae_finite_of_lintegral_encard_ne_top (measurable_relPreimage_encard hτ_meas) ?_
  rw [lintegral_relPreimage_encard_eq_measure_univ_of_ae hmp hτ_meas hτ_rel]
  exact measure_ne_top μ Set.univ

/-- Bochner integral form of expected $E$-related preimage cardinality under $(x, \tau(x)) \in E$
$\mu$-a.e.: $\int_X |\{y \in X : \tau(y) = x \wedge (y, \tau(y)) \in E\}| \, d\mu(x) = 1$. -/
theorem integral_relPreimage_ncard_eq_one_of_ae {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {E : Setoid X} [E.IsCountableBorel] (hmp : E.IsMeasurePreserving μ)
    {τ : X → X} (hτ_meas : Measurable τ) (hτ_rel : ∀ᵐ x ∂μ, E x (τ x)) :
    ∫ x, ({y : X | τ y = x ∧ E y (τ y)}.ncard : ℝ) ∂μ = 1 := by
  have hint : ∫⁻ x, ({y : X | τ y = x ∧ E y (τ y)}.encard : ℝ≥0∞) ∂μ ≠ ∞ := by
    rw [lintegral_relPreimage_encard_eq_one_of_ae hmp hτ_meas hτ_rel]; simp
  rw [integral_ncard_eq_toReal_lintegral (measurable_relPreimage_encard hτ_meas) hint,
    lintegral_relPreimage_encard_eq_one_of_ae hmp hτ_meas hτ_rel, ENNReal.toReal_one]

/-- Null-set modification form of Kac's lemma for equivalence relations: if $\tau : X \to X$ is
measurable with $(x, \tau(x)) \in E$ $\mu$-almost everywhere on a standard probability space, then
there exists a measurable map $\tau' : X \to X$ with $\tau' =^{\mathrm{a.e.}}_{\mu} \tau$ and
$(x, \tau'(x)) \in E$ everywhere such that $\int_X |(\tau')^{-1}(\{x\})| \, d\mu(x) = 1$. -/
theorem exists_ae_eq_lintegral_preimage_encard_eq_one_of_ae {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {E : Setoid X} [E.IsCountableBorel] (hmp : E.IsMeasurePreserving μ)
    {τ : X → X} (hτ_meas : Measurable τ) (hτ_rel : ∀ᵐ x ∂μ, E x (τ x)) :
    ∃ τ' : X → X, Measurable τ' ∧ τ' =ᵐ[μ] τ ∧ (∀ x : X, E x (τ' x)) ∧
      ∫⁻ x, ((τ' ⁻¹' {x}).encard : ℝ≥0∞) ∂μ = 1 := by
  classical
  refine ⟨relClamp E τ, measurable_relClamp hτ_meas, hτ_rel.mono fun _ hx ↦ ite_eq_left hx,
    forall_rel_relClamp E τ,
    lintegral_preimage_encard_eq_one hmp (measurable_relClamp hτ_meas) (forall_rel_relClamp E τ)⟩

/-! ### 4. Dyadic tail relation `E₀` on Cantor space and errata counterexample -/

private theorem fairCoinBit_preimage_not (s : Set Bool) :
    fairCoinBit ((!·) ⁻¹' s) = fairCoinBit s := by
  have hs : s = ∅ ∨ s = {false} ∨ s = {true} ∨ s = univ := by
    by_cases hf : false ∈ s <;> by_cases ht : true ∈ s
    · exact Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun b ↦ by cases b <;> assumption)))
    · exact Or.inr (Or.inl (by ext b; cases b <;> simp [hf, ht]))
    · exact Or.inr (Or.inr (Or.inl (by ext b; cases b <;> simp [hf, ht])))
    · exact Or.inl (by ext b; cases b <;> simp [hf, ht])
  rcases hs with rfl | rfl | rfl | rfl
  · simp
  · have hpre : (!·) ⁻¹' ({false} : Set Bool) = {true} := by ext b; cases b <;> simp
    rw [hpre, fairCoinBit_singleton, fairCoinBit_singleton]
  · have hpre : (!·) ⁻¹' ({true} : Set Bool) = {false} := by ext b; cases b <;> simp
    rw [hpre, fairCoinBit_singleton, fairCoinBit_singleton]
  · rw [preimage_univ]

private theorem measurePreserving_flipAt_fairCoinMeasure (k : ℕ) :
    MeasurePreserving (PiNat.flipAt k) fairCoinMeasure fairCoinMeasure := by
  refine ⟨(PiNat.flipAt k).measurable, ?_⟩
  rw [fairCoinMeasure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (PiNat.flipAt k).measurable
    (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  have hpre : PiNat.flipAt k ⁻¹' ((s : Set ℕ).pi t) =
      (s : Set ℕ).pi (fun i ↦ if i = k then (!·) ⁻¹' (t i) else t i) := by
    ext x
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe]
    refine forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
    rcases eq_or_ne i k with rfl | hne
    · simp
    · simp [hne, PiNat.flipAt_apply_of_ne hne]
  rw [hpre, ← fairCoinMeasure_def, fairCoinMeasure_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs with hik
  · exact fairCoinBit_preimage_not (t i)
  · rfl

private def flipFreeGroupHom : FreeGroup ℕ →* Equiv.Perm (ℕ → Bool) :=
  FreeGroup.lift fun k ↦ (PiNat.flipAt k).toEquiv

private theorem measurePreserving_flipFreeGroupHom (γ : FreeGroup ℕ) :
    MeasurePreserving (flipFreeGroupHom γ) fairCoinMeasure fairCoinMeasure := by
  induction γ using FreeGroup.induction_on with
  | one => rw [flipFreeGroupHom.map_one]; exact MeasurePreserving.id fairCoinMeasure
  | of k => exact measurePreserving_flipAt_fairCoinMeasure k
  | inv_of k _ =>
    rw [flipFreeGroupHom.map_inv]
    change MeasurePreserving (PiNat.flipAt k).symm fairCoinMeasure fairCoinMeasure
    rw [PiNat.symm_flipAt]; exact measurePreserving_flipAt_fairCoinMeasure k
  | mul g₁ g₂ ih₁ ih₂ => rw [flipFreeGroupHom.map_mul, Equiv.Perm.coe_mul]; exact ih₁.comp ih₂

private theorem eZero_flipFreeGroupHom (γ : FreeGroup ℕ) (x : ℕ → Bool) :
    TauCeti.eZero x (flipFreeGroupHom γ x) := by
  induction γ using FreeGroup.induction_on generalizing x with
  | one => rw [flipFreeGroupHom.map_one]; exact TauCeti.eZero.refl x
  | of k => exact TauCeti.eZero.symm (TauCeti.eZero_flipAt k x)
  | inv_of k _ =>
    rw [flipFreeGroupHom.map_inv]
    change TauCeti.eZero x ((PiNat.flipAt k).symm x)
    rw [PiNat.symm_flipAt]; exact TauCeti.eZero.symm (TauCeti.eZero_flipAt k x)
  | mul g₁ g₂ ih₁ ih₂ =>
    rw [flipFreeGroupHom.map_mul, Equiv.Perm.mul_apply]
    exact TauCeti.eZero.trans (ih₂ x) (ih₁ (flipFreeGroupHom g₂ x))

private theorem exists_flipFreeGroupHom_of_eq_from :
    ∀ (N : ℕ) {x y : ℕ → Bool}, (∀ m ≥ N, x m = y m) →
      ∃ γ : FreeGroup ℕ, flipFreeGroupHom γ x = y
  | 0, x, y, h => ⟨1, by ext m; simpa using h m (Nat.zero_le m)⟩
  | N + 1, x, y, h => by
    let x' : ℕ → Bool := if x N = y N then x else PiNat.flipAt N x
    have hx' : ∀ m ≥ N, x' m = y m := fun m hm ↦ by
      rcases eq_or_lt_of_le hm with rfl | hlt
      · by_cases heq : x N = y N
        · simp [x', heq]
        · cases hxN : x N <;> cases hyN : y N <;> simp_all [x']
      · by_cases heq : x N = y N <;>
          simp [x', heq, PiNat.flipAt_apply_of_ne hlt.ne', h m (by omega)]
    obtain ⟨γ₂, hγ₂⟩ := exists_flipFreeGroupHom_of_eq_from N hx'
    by_cases heq : x N = y N
    · exact ⟨γ₂, by simpa [x', heq] using hγ₂⟩
    · refine ⟨γ₂ * FreeGroup.of N, ?_⟩
      rw [flipFreeGroupHom.map_mul, Equiv.Perm.mul_apply]
      simpa [x', heq, flipFreeGroupHom] using hγ₂

/-- The dyadic tail equivalence relation `TauCeti.eZero` on Cantor space `ℕ → Bool` preserves the
fair-coin product probability measure `MeasureTheory.fairCoinMeasure`. -/
theorem isMeasurePreserving_eZero_fairCoinMeasure :
    TauCeti.eZero.IsMeasurePreserving fairCoinMeasure := by
  let _ : MulAction (FreeGroup ℕ) (ℕ → Bool) := MulAction.compHom (ℕ → Bool) flipFreeGroupHom
  have _ : MeasurableConstSMul (FreeGroup ℕ) (ℕ → Bool) :=
    ⟨fun γ ↦ (measurePreserving_flipFreeGroupHom γ).measurable⟩
  have _ : SMulInvariantMeasure (FreeGroup ℕ) (ℕ → Bool) fairCoinMeasure :=
    ⟨fun γ s hs ↦ (measurePreserving_flipFreeGroupHom γ).measure_preimage hs.nullMeasurableSet⟩
  have horb : MulAction.orbitRel (FreeGroup ℕ) (ℕ → Bool) = TauCeti.eZero := by
    ext x y
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    refine ⟨?_, fun hxy ↦ ?_⟩
    · rintro ⟨γ, rfl⟩; exact TauCeti.eZero.symm (eZero_flipFreeGroupHom γ y)
    · rw [TauCeti.eZero_iff, eventually_atTop] at hxy
      obtain ⟨N, hN⟩ := hxy
      exact exists_flipFreeGroupHom_of_eq_from N fun m hm ↦ (hN m hm).symm
  exact horb ▸ Setoid.isMeasurePreserving_orbitRel fairCoinMeasure

private def swapPrefix (m : ℕ) (w : Fin m → Bool) (z : ℕ → Bool) (n : ℕ) : Bool :=
  if hn : n < m then bne (w ⟨n, hn⟩) (z n) else z n

/-- The dyadic tail equivalence relation `TauCeti.eZero` on Cantor space `ℕ → Bool` is ergodic with
respect to `MeasureTheory.fairCoinMeasure`. -/
theorem isErgodic_eZero_fairCoinMeasure :
    TauCeti.eZero.IsErgodic fairCoinMeasure := by
  rw [Setoid.isErgodic_def]
  intro A hA_meas hA_inv
  rw [or_iff_not_imp_left]
  intro hA_ne0
  have hA_ne_top : fairCoinMeasure A ≠ ∞ := measure_ne_top fairCoinMeasure A
  let ν : Measure (ℕ → Bool) := (fairCoinMeasure A)⁻¹ • fairCoinMeasure.restrict A
  have hν_univ : ν univ = 1 := by simp [ν, smul_apply, ENNReal.inv_mul_cancel hA_ne0 hA_ne_top]
  have hν_eq : ν = fairCoinMeasure := by
    rw [fairCoinMeasure_def]
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    classical
    let m : ℕ := s.sup id + 1
    have hs_lt : ∀ i ∈ s, i < m := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    let cyl : (Fin m → Bool) → Set (ℕ → Bool) := fun w ↦
      (Finset.range m : Set ℕ).pi (fun i ↦ if hi : i < m then {w ⟨i, hi⟩} else univ)
    have hcyl_meas : ∀ w, MeasurableSet (cyl w) := fun w ↦
      MeasurableSet.pi (Finset.range m).countable_toSet fun _ _ ↦ by
        split_ifs <;> [exact measurableSet_singleton _; exact MeasurableSet.univ]
    have hcyl_disj : Pairwise (Disjoint on cyl) := fun w₁ w₂ hne ↦ by
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne (funext fun ⟨i, hi⟩ ↦ ?_)
      have h1 := hz₁ i (Finset.mem_range.mpr hi)
      have h2 := hz₂ i (Finset.mem_range.mpr hi)
      simp only [hi, ↓reduceDIte, mem_singleton_iff] at h1 h2
      exact h1.symm.trans h2
    have hcyl_eq_zero : ∀ w : Fin m → Bool, ν (cyl w) = ν (cyl (fun _ ↦ false)) := fun w ↦ by
      have hsw_meas : Measurable (swapPrefix m w) := measurable_pi_iff.mpr fun n ↦ by
        by_cases hn : n < m
        · simpa [swapPrefix, hn, Function.comp_def] using
            (measurable_of_countable (bne (w ⟨n, hn⟩))).comp (measurable_pi_apply n)
        · simpa [swapPrefix, hn] using measurable_pi_apply n
      have hsw_inv : Function.Involutive (swapPrefix m w) := fun z ↦ funext fun n ↦ by
        by_cases hn : n < m
        · simp only [swapPrefix, hn, ↓reduceDIte]; cases w ⟨n, hn⟩ <;> cases z n <;> rfl
        · simp [swapPrefix, hn]
      have hsw_rel : ∀ z, TauCeti.eZero z (swapPrefix m w z) := fun z ↦
        TauCeti.eZero_iff.mpr ((eventually_ge_atTop m).mono fun n hn ↦ by
          simp [swapPrefix, not_lt.mpr hn])
      let g : (ℕ → Bool) ≃ᵐ (ℕ → Bool) := MeasurableEquiv.ofInvolutive (swapPrefix m w)
        hsw_inv hsw_meas
      have hg_mp : MeasurePreserving g fairCoinMeasure fairCoinMeasure :=
        measurePreserving_of_mem_borelFullGroup isMeasurePreserving_eZero_fairCoinMeasure
          (Setoid.mem_borelFullGroup_iff.mpr hsw_rel)
      have hpre_A : g ⁻¹' A = A := Set.ext fun z ↦
        ⟨fun hz ↦ hA_inv (TauCeti.eZero.symm (hsw_rel z)) hz, fun hz ↦ hA_inv (hsw_rel z) hz⟩
      have hpre_cyl : g ⁻¹' (cyl w) = cyl (fun _ ↦ false) := by
        ext z; simp only [cyl, mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
        refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
        change (swapPrefix m w z i ∈ if hi' : i < m then {w ⟨i, hi'⟩} else univ) ↔
          (z i ∈ if hi' : i < m then {false} else univ)
        simp only [swapPrefix, hi, ↓reduceDIte, mem_singleton_iff]
        cases w ⟨i, hi⟩ <;> cases z i <;> simp
      simp only [ν, smul_apply, Measure.restrict_apply (hcyl_meas _)]
      congr 1
      rw [← hg_mp.measure_preimage ((hcyl_meas w).inter hA_meas).nullMeasurableSet, preimage_inter,
        hpre_cyl, hpre_A]
    have hcyl_univ : (⋃ w : Fin m → Bool, cyl w) = univ :=
      eq_univ_of_forall fun z ↦ mem_iUnion.mpr ⟨fun i ↦ z i.1, fun i hi ↦ by
        rw [Finset.mem_coe, Finset.mem_range] at hi; simp [hi]⟩
    have hsum_one : ((2 : ℝ≥0∞) ^ m) * ν (cyl (fun _ ↦ false)) = 1 := by
      have hu : ν (⋃ w : Fin m → Bool, cyl w) = 1 := by rw [hcyl_univ, hν_univ]
      rw [measure_iUnion hcyl_disj hcyl_meas, tsum_fintype] at hu
      simp_rw [hcyl_eq_zero] at hu
      simpa [Finset.sum_const, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hu
    have hν0 : ν (cyl (fun _ ↦ false)) = ((2 : ℝ≥0∞) ^ m)⁻¹ := by
      have h2_ne0 : (2 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      have h2_top : (2 : ℝ≥0∞) ^ m ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      calc ν (cyl (fun _ ↦ false))
          = (((2 : ℝ≥0∞) ^ m)⁻¹ * (2 : ℝ≥0∞) ^ m) * ν (cyl (fun _ ↦ false)) := by
            rw [ENNReal.inv_mul_cancel h2_ne0 h2_top, one_mul]
        _ = ((2 : ℝ≥0∞) ^ m)⁻¹ := by rw [mul_assoc, hsum_one, mul_one]
    have hcyl_fair : ∀ w : Fin m → Bool, ν (cyl w) = fairCoinMeasure (cyl w) := fun w ↦ by
      rw [hcyl_eq_zero w, hν0, fairCoinMeasure_pi]
      have hterm : ∀ i ∈ Finset.range m,
          fairCoinBit (if hi : i < m then {w ⟨i, hi⟩} else univ) = (2 : ℝ≥0∞)⁻¹ := fun i hi ↦ by
        rw [Finset.mem_range] at hi; simp [hi, fairCoinBit_singleton]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range, ENNReal.inv_pow]
    let S : Finset (Fin m → Bool) := Finset.univ.filter fun w ↦ ∀ i : Fin m, i.1 ∈ s → w i ∈ t i.1
    have hpi_eq : (s : Set ℕ).pi t = ⋃ w ∈ S, cyl w := by
      ext z
      simp only [Set.mem_pi, Finset.mem_coe, mem_iUnion, S, Finset.mem_filter, Finset.mem_univ,
        true_and, cyl, Finset.mem_range]
      refine ⟨fun hz ↦ ⟨fun i ↦ z i.1, fun i his ↦ hz i.1 his, fun i hi ↦ by simp [hi]⟩, ?_⟩
      rintro ⟨w, hw, hzw⟩ i his
      have hlt := hs_lt i his
      have hzi : z i = w ⟨i, hlt⟩ := by simpa [hlt] using hzw i hlt
      exact hzi ▸ hw ⟨i, hlt⟩ his
    have hS_disj : (S : Set (Fin m → Bool)).PairwiseDisjoint cyl :=
      fun _ _ _ _ hne ↦ hcyl_disj hne
    rw [← fairCoinMeasure_pi, hpi_eq, measure_biUnion_finset hS_disj (fun w _ ↦ hcyl_meas w),
      measure_biUnion_finset hS_disj (fun w _ ↦ hcyl_meas w)]
    exact Finset.sum_congr rfl fun w _ ↦ hcyl_fair w
  rw [← hν_eq]
  simp [ν, smul_apply, Measure.restrict_apply hA_meas.compl]

/-- **Counterexample to unrestricted preimage sums under an almost-everywhere relation hypothesis**:
on the standard atomless probability space `(ℕ → Bool, fairCoinMeasure)` with the ergodic
`fairCoinMeasure`-preserving countable Borel equivalence relation `TauCeti.eZero`, there exist a
measurable map `τ : (ℕ → Bool) → (ℕ → Bool)` with `TauCeti.eZero x (τ x)` almost everywhere and a
measurable indicator function `f : (ℕ → Bool) → ℝ≥0∞` such that:
1. `∫⁻ z, ((τ ⁻¹' {z}).encard : ℝ≥0∞) ∂fairCoinMeasure = 2` (so `≠ 1`),
2. `∫ z, ((τ ⁻¹' {z}).ncard : ℝ) ∂fairCoinMeasure = 2` (so `≠ 1`), and
3. `∫⁻ x, f x ∂fairCoinMeasure = 0` while `∫⁻ z, fiberPushSum τ f z ∂fairCoinMeasure = 1`. -/
theorem kac_orbit_relation_ae_counterexample :
    StandardBorelSpace (ℕ → Bool) ∧
    IsProbabilityMeasure fairCoinMeasure ∧
    IsAtomless fairCoinMeasure ∧
    TauCeti.eZero.IsCountableBorel ∧
    TauCeti.eZero.IsMeasurePreserving fairCoinMeasure ∧
    TauCeti.eZero.IsErgodic fairCoinMeasure ∧
    ∃ (τ : (ℕ → Bool) → (ℕ → Bool)) (f : (ℕ → Bool) → ℝ≥0∞),
      Measurable τ ∧
      (∀ᵐ x ∂fairCoinMeasure, TauCeti.eZero x (τ x)) ∧
      Measurable f ∧
      ∫⁻ z, ((τ ⁻¹' {z}).encard : ℝ≥0∞) ∂fairCoinMeasure = 2 ∧
      ∫ z, ((τ ⁻¹' {z}).ncard : ℝ) ∂fairCoinMeasure = 2 ∧
      ∫⁻ x, f x ∂fairCoinMeasure = 0 ∧
      ∫⁻ z, fiberPushSum τ f z ∂fairCoinMeasure = 1 := by
  classical
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    isMeasurePreserving_eZero_fairCoinMeasure, isErgodic_eZero_fairCoinMeasure, ?_⟩
  let C : Set (ℕ → Bool) := {x | ∀ n : ℕ, x (2 * n) = false}
  have hC_meas : MeasurableSet C := by
    have heq : C = ⋂ n : ℕ, (fun x : ℕ → Bool ↦ x (2 * n)) ⁻¹' {false} := by ext x; simp [C]
    exact heq ▸ MeasurableSet.iInter fun n ↦
      (measurableSet_singleton false).preimage (measurable_pi_apply (2 * n))
  have hC_zero : fairCoinMeasure C = 0 := by
    have htend : Tendsto (fun m : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ m) atTop (nhds 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ≥0∞)⁻¹) (by norm_num)
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun m ↦ ?_) bot_le
    let sm : Finset ℕ := (Finset.range m).image (2 * ·)
    have hsub : C ⊆ (sm : Set ℕ).pi (fun _ ↦ {false}) := fun x hx k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨n, _, rfl⟩
      exact mem_singleton_iff.mpr (hx n)
    have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b (hab : 2 * a = 2 * b) ↦ by omega
    have hmass : fairCoinMeasure ((sm : Set ℕ).pi (fun _ ↦ {false})) = ((2 : ℝ≥0∞)⁻¹) ^ m := by
      rw [fairCoinMeasure_pi]
      simp [sm, fairCoinBit_singleton, Finset.prod_const, Finset.card_image_of_injective _ hinj]
    exact hmass ▸ measure_mono hsub
  let τ : (ℕ → Bool) → (ℕ → Bool) := fun x ↦ if x ∈ C then (fun n ↦ x (2 * n + 1)) else x
  have hτ_meas : Measurable τ :=
    Measurable.ite hC_meas (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (2 * n + 1))
      measurable_id
  have hnotC_ae : ∀ᵐ x ∂fairCoinMeasure, x ∉ C := by rw [ae_iff]; simpa using hC_zero
  have hτ_rel : ∀ᵐ x ∂fairCoinMeasure, TauCeti.eZero x (τ x) :=
    hnotC_ae.mono fun x hx ↦ by rw [show τ x = x from ite_eq_right hx]
  let w : (ℕ → Bool) → (ℕ → Bool) := fun z k ↦ if k % 2 = 0 then false else z (k / 2)
  have hw_mem : ∀ z, w z ∈ C := fun z n ↦ by
    change (if (2 * n) % 2 = 0 then false else z ((2 * n) / 2)) = false; simp
  have hτ_w : ∀ z, τ (w z) = z := fun z ↦ by
    rw [show τ (w z) = fun n ↦ w z (2 * n + 1) from ite_eq_left (hw_mem z)]
    ext n
    change (if (2 * n + 1) % 2 = 0 then false else z ((2 * n + 1) / 2)) = z n
    have hmod : ¬ (2 * n + 1) % 2 = 0 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [ite_eq_right hmod, hdiv]
  have hw_uniq : ∀ {y z}, y ∈ C → τ y = z → y = w z := fun {y z} hyC hτy ↦ by
    have hτy' : (fun n ↦ y (2 * n + 1)) = z := (ite_eq_left hyC).symm.trans hτy
    ext k
    by_cases hk : k % 2 = 0
    · have hyk : y k = false := (by omega : k = 2 * (k / 2)) ▸ hyC (k / 2)
      simp [w, hk, hyk]
    · have hk2 : k = 2 * (k / 2) + 1 := by omega
      have hyk : y k = z (k / 2) := by simpa [← hk2] using congrFun hτy' (k / 2)
      simp [w, hk, hyk]
  have hpre_off : ∀ {z}, z ∉ C → τ ⁻¹' {z} = {z, w z} := fun {z} hz ↦ by
    ext y
    simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
    refine ⟨fun hτy ↦ if hyC : y ∈ C then Or.inr (hw_uniq hyC hτy)
      else Or.inl ((ite_eq_right hyC).symm.trans hτy), ?_⟩
    rintro (rfl | rfl)
    · exact ite_eq_right hz
    · exact hτ_w z
  have hlint_two : ∫⁻ z, ((τ ⁻¹' {z}).encard : ℝ≥0∞) ∂fairCoinMeasure = 2 := by
    have hae : (fun z ↦ ((τ ⁻¹' {z}).encard : ℝ≥0∞)) =ᵐ[fairCoinMeasure] fun _ ↦ (2 : ℝ≥0∞) :=
      hnotC_ae.mono fun z hz ↦ by
        have hne : z ≠ w z := fun heq ↦ hz (heq ▸ hw_mem z)
        dsimp only; rw [hpre_off hz, encard_pair hne]; rfl
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have hint_two : ∫ z, ((τ ⁻¹' {z}).ncard : ℝ) ∂fairCoinMeasure = 2 := by
    have hae : (fun z ↦ ((τ ⁻¹' {z}).ncard : ℝ)) =ᵐ[fairCoinMeasure] fun _ ↦ (2 : ℝ) :=
      hnotC_ae.mono fun z hz ↦ by
        have hne : z ≠ w z := fun heq ↦ hz (heq ▸ hw_mem z)
        dsimp only; rw [hpre_off hz, ncard_pair hne]; norm_num
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  let f : (ℕ → Bool) → ℝ≥0∞ := Set.indicator C 1
  have hf_int : ∫⁻ x, f x ∂fairCoinMeasure = 0 :=
    (lintegral_indicator_one hC_meas).trans hC_zero
  have hpush_one : ∀ z, fiberPushSum τ f z = 1 := fun z ↦ by
    rw [fiberPushSum_def]
    refine (tsum_eq_single ⟨w z, hτ_w z⟩ ?_).trans (by simp [f, hw_mem z])
    rintro ⟨y, hyz⟩ hne
    by_cases hyC : y ∈ C
    · exact False.elim (hne (Subtype.ext (hw_uniq hyC hyz)))
    · simp [f, hyC]
  have hpush_int : ∫⁻ z, fiberPushSum τ f z ∂fairCoinMeasure = 1 := by simp_rw [hpush_one]; simp
  exact ⟨τ, f, hτ_meas, hτ_rel, measurable_const.indicator hC_meas, hlint_two, hint_two,
    hf_int, hpush_int⟩

/-! ### 5. Inline special cases: finite uniform spaces, injective maps, and classical Kac's lemma -/

/-- **Finite uniform space special case (`ℝ≥0∞` form)**: for any self-map $\tau : X \to X$ of a
nonempty finite discrete measurable space equipped with the uniform probability measure
$|X|^{-1} \cdot \mathrm{count}$, the expected number of preimages equals $1$. -/
theorem integral_preimage_card_fintype_uniform {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (τ : X → X) :
    ∫⁻ x, ((τ ⁻¹' {x}).encard : ℝ≥0∞) ∂((Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count) = 1 := by
  classical
  have hmeas_τ : Measurable τ := Measurable.of_discrete
  rw [lintegral_smul_measure, lintegral_count, tsum_fintype]
  have hfiber : ∀ x : X, ((τ ⁻¹' {x}).encard : ℝ≥0∞) =
      ((Finset.univ.filter fun y : X ↦ τ y = x).card : ℝ≥0∞) := fun x ↦ by
    have _ : MeasurableSet (τ ⁻¹' {x}) := hmeas_τ (measurableSet_singleton x)
    have hset : τ ⁻¹' {x} = ((Finset.univ.filter fun y : X ↦ τ y = x : Finset X) : Set X) := by
      ext y; simp [mem_preimage]
    rw [hset, encard_coe_eq_coe_finsetCard]; rfl
  simp_rw [hfiber]
  rw [← Nat.cast_sum]
  have hsum : (∑ x : X, (Finset.univ.filter fun y : X ↦ τ y = x).card) = Fintype.card X :=
    (Finset.card_eq_sum_card_fiberwise (f := τ) (s := Finset.univ) (t := Finset.univ)
      (fun y _ ↦ Finset.mem_univ (τ y))).symm.trans Finset.card_univ
  rw [hsum, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top (Fintype.card X))

/-- Bochner integral form of the finite uniform preimage expectation identity. -/
theorem bochnerIntegral_preimage_ncard_fintype_uniform {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (τ : X → X) :
    ∫ x, ((τ ⁻¹' {x}).ncard : ℝ) ∂((Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count) = 1 := by
  have hint : ∫⁻ x, ((τ ⁻¹' {x}).encard : ℝ≥0∞)
      ∂((Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count) ≠ ∞ := by
    rw [integral_preimage_card_fintype_uniform τ]; simp
  rw [integral_ncard_eq_toReal_lintegral Measurable.of_discrete hint,
    integral_preimage_card_fintype_uniform τ, ENNReal.toReal_one]

/-- **Injective maps in a probability-preserving equivalence relation preserve the measure**: if
$E$ is a countable $\mu$-preserving Borel equivalence relation on a standard probability space
$(X, \mu)$ and $\tau : X \to X$ is an injective measurable map with $(x, \tau(x)) \in E$
$\mu$-almost everywhere, then $\tau$ is $\mu$-preserving. -/
theorem measurePreserving_of_injective_ae_rel {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {E : Setoid X} [E.IsCountableBorel] (hmp : E.IsMeasurePreserving μ)
    {τ : X → X} (hτ_meas : Measurable τ) (hτ_inj : Function.Injective τ)
    (hτ_rel : ∀ᵐ x ∂μ, E x (τ x)) :
    MeasurePreserving τ μ μ := by
  classical
  let XE : Set X := {y : X | E y (τ y)}
  have hpush_ind : ∀ B : Set X,
      relFiberPushSum E τ (Set.indicator B 1) = Set.indicator (τ '' (B ∩ XE)) 1 := fun B ↦ by
    ext x
    rw [relFiberPushSum_def]
    by_cases hx : x ∈ τ '' (B ∩ XE)
    · rw [indicator_of_mem hx]
      rcases hx with ⟨y₀, ⟨hy₀B, hy₀E⟩, rfl⟩
      refine (tsum_eq_single ⟨y₀, rfl, hy₀E⟩ ?_).trans (by simp [hy₀B])
      rintro ⟨y, hyx, _⟩ hne
      exact False.elim (hne (Subtype.ext (hτ_inj hyx)))
    · rw [indicator_of_notMem hx]
      have hzero : ∀ y : {y : X // τ y = x ∧ E y (τ y)}, Set.indicator B (1 : X → ℝ≥0∞) y.1 = 0 :=
        fun ⟨y, hyx, hyE⟩ ↦ indicator_of_notMem (fun hyB ↦ hx ⟨y, ⟨hyB, hyE⟩, hyx⟩) 1
      simp [hzero]
  have himg_meas_and_eq : ∀ B : Set X, MeasurableSet B →
      MeasurableSet (τ '' (B ∩ XE)) ∧ μ (τ '' (B ∩ XE)) = μ B := fun B hB ↦ by
    have hm_ind : Measurable (Set.indicator B (1 : X → ℝ≥0∞)) :=
      measurable_const.indicator hB
    have hm_sum : Measurable (relFiberPushSum E τ (Set.indicator B 1)) :=
      measurable_relFiberPushSum hτ_meas hm_ind
    rw [hpush_ind B] at hm_sum
    have hm_img : MeasurableSet (τ '' (B ∩ XE)) := by
      have hpre : (Set.indicator (τ '' (B ∩ XE)) (1 : X → ℝ≥0∞)) ⁻¹' {(1 : ℝ≥0∞)} =
          τ '' (B ∩ XE) := by ext x; by_cases hx : x ∈ τ '' (B ∩ XE) <;> simp [hx]
      exact hpre ▸ hm_sum (measurableSet_singleton 1)
    have hlint := lintegral_relFiberPushSum_eq_of_ae hmp hτ_meas hτ_rel hm_ind
    rw [hpush_ind B, lintegral_indicator_one hB, lintegral_indicator_one hm_img] at hlint
    exact ⟨hm_img, hlint.symm⟩
  obtain ⟨hXE_img_meas, hXE_img_one⟩ := himg_meas_and_eq univ MeasurableSet.univ
  rw [univ_inter] at hXE_img_meas hXE_img_one
  rw [measure_univ] at hXE_img_one
  have hXE_img_compl : μ (τ '' XE)ᶜ = 0 := (prob_compl_eq_zero_iff hXE_img_meas).mpr hXE_img_one
  refine ⟨hτ_meas, Measure.ext fun C hC ↦ ?_⟩
  rw [Measure.map_apply hτ_meas hC]
  obtain ⟨_, hpre_eq⟩ := himg_meas_and_eq (τ ⁻¹' C) (hτ_meas hC)
  have himg_inter : τ '' ((τ ⁻¹' C) ∩ XE) = C ∩ τ '' XE := by
    ext x; simp only [mem_image, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨y, ⟨hyC, hyE⟩, hyx⟩ ↦ ⟨hyx ▸ hyC, y, hyE, hyx⟩,
      fun ⟨hxC, y, hyE, hyx⟩ ↦ ⟨y, ⟨hyx.symm ▸ hxC, hyE⟩, hyx⟩⟩
  rw [← hpre_eq, himg_inter]
  have hsdiff : C \ τ '' XE ⊆ (τ '' XE)ᶜ := fun _ hx ↦ hx.2
  have hnull : μ (C \ τ '' XE) = 0 := measure_mono_null hsdiff hXE_img_compl
  have hsplit := measure_inter_add_sdiff C hXE_img_meas (μ := μ)
  rwa [hnull, add_zero] at hsplit

/-- Canonical `Multiplicative ℤ`-action on `X` generated by a bijection `e : X ≃ X`, sending
`Multiplicative.ofAdd n` to `e ^ n`. -/
@[instance_reducible]
def zpowersAction {X : Type*} (e : X ≃ X) : MulAction (Multiplicative ℤ) X :=
  MulAction.compHom X (zpowersHom (Equiv.Perm X) e)

/-- The $\mathbb{Z}$-orbit equivalence relation `MulAction.orbitRel (Multiplicative ℤ) X` generated
by a measurable automorphism $e : X \simeq^{\mathrm{m}} X$. -/
def zpowersOrbitRel {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) : Setoid X :=
  @MulAction.orbitRel (Multiplicative ℤ) X _ (zpowersAction e.toEquiv)

/-- Unfolding characterization of `zpowersOrbitRel`. -/
theorem zpowersOrbitRel_def {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) :
    zpowersOrbitRel e = @MulAction.orbitRel (Multiplicative ℤ) X _ (zpowersAction e.toEquiv) := by
  rfl

/-- Two points lie in the same `zpowersOrbitRel e`-class if and only if some integer power of `e`
maps one to the other. -/
theorem zpowersOrbitRel_iff {X : Type*} [MeasurableSpace X] {e : X ≃ᵐ X} {x y : X} :
    zpowersOrbitRel e x y ↔ ∃ n : ℤ, (e.toEquiv ^ n) x = y := by
  let _ : MulAction (Multiplicative ℤ) X := zpowersAction e.toEquiv
  change MulAction.orbitRel (Multiplicative ℤ) X x y ↔ ∃ n : ℤ, (e.toEquiv ^ n) x = y
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩
    refine ⟨-Multiplicative.toAdd g, ?_⟩
    change (e.toEquiv ^ Multiplicative.toAdd g) y = x at hg
    rw [← hg, zpow_neg, Equiv.Perm.inv_def]
    exact (e.toEquiv ^ Multiplicative.toAdd g).symm_apply_apply y
  · rintro ⟨n, rfl⟩
    refine ⟨Multiplicative.ofAdd (-n), ?_⟩
    change (e.toEquiv ^ (-n)) ((e.toEquiv ^ n) x) = x
    rw [zpow_neg, Equiv.Perm.inv_def]
    exact (e.toEquiv ^ n).symm_apply_apply x

private theorem zpow_measurableEquiv_coe {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) :
    (∀ k : ℕ, ((e.toEquiv ^ (k : ℤ) : Equiv.Perm X) : X → X) = (e : X → X)^[k]) ∧
    (∀ k : ℕ, ((e.toEquiv ^ Int.negSucc k : Equiv.Perm X) : X → X) =
      (e.symm : X → X)^[k + 1]) :=
  ⟨fun k ↦ by rw [zpow_natCast, Equiv.Perm.coe_pow]; rfl,
    fun k ↦ by rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl⟩

private theorem measurable_zpow_measurableEquiv {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) (n : ℤ) : Measurable ((e.toEquiv ^ n : Equiv.Perm X) : X → X) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, (zpow_measurableEquiv_coe e).1 k]; exact e.measurable.iterate k
  | negSucc k => rw [(zpow_measurableEquiv_coe e).2 k]; exact e.symm.measurable.iterate (k + 1)

private theorem measurePreserving_zpow_measurableEquiv {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ) (n : ℤ) :
    MeasurePreserving ((e.toEquiv ^ n : Equiv.Perm X) : X → X) μ μ := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, (zpow_measurableEquiv_coe e).1 k]; exact he.iterate k
  | negSucc k => rw [(zpow_measurableEquiv_coe e).2 k]; exact (he.symm e).iterate (k + 1)

/-- On any measurable space with measurable diagonal, `zpowersOrbitRel e` is a countable Borel
equivalence relation. -/
instance instIsCountableBorelZpowersOrbitRel {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (e : X ≃ᵐ X) : (zpowersOrbitRel e).IsCountableBorel := by
  have _ : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  let _ : MulAction (Multiplicative ℤ) X := zpowersAction e.toEquiv
  have _ : MeasurableConstSMul (Multiplicative ℤ) X :=
    ⟨fun g ↦ measurable_zpow_measurableEquiv e (Multiplicative.toAdd g)⟩
  rw [zpowersOrbitRel_def]
  infer_instance

/-- If $e : X \simeq^{\mathrm{m}} X$ preserves $\mu$, then `zpowersOrbitRel e` is
$\mu$-preserving. -/
theorem isMeasurePreserving_zpowersOrbitRel {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {μ : Measure X} {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ) :
    (zpowersOrbitRel e).IsMeasurePreserving μ := by
  have _ : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  let _ : MulAction (Multiplicative ℤ) X := zpowersAction e.toEquiv
  have _ : MeasurableConstSMul (Multiplicative ℤ) X :=
    ⟨fun g ↦ measurable_zpow_measurableEquiv e (Multiplicative.toAdd g)⟩
  have _ : SMulInvariantMeasure (Multiplicative ℤ) X μ :=
    ⟨fun g s hs ↦ (measurePreserving_zpow_measurableEquiv he
      (Multiplicative.toAdd g)).measure_preimage hs.nullMeasurableSet⟩
  rw [zpowersOrbitRel_def]
  exact Setoid.isMeasurePreserving_orbitRel μ

/-- Backward first-hit map $\tau(x) = e^{-n_A(x)}(x)$ sending $x \in X$ to the first positive
backward iterate $(e^{-1})^{n_A(x)}(x) \in A$, and fixing $x$ if no positive backward iterate
visits $A$. -/
noncomputable def backwardHitMap {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X)
    (A : Set X) (x : X) : X :=
  firstReturnMap e.symm A x

/-- Unfolding formula for `backwardHitMap`. -/
theorem backwardHitMap_def {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) (A : Set X) (x : X) :
    backwardHitMap e A x = firstReturnMap e.symm A x := by rfl

/-- Explicit conditional description of `backwardHitMap`. -/
theorem backwardHitMap_eq_ite {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) (A : Set X) (x : X)
    [Decidable (∃ m ≥ 1, (e.symm^[m]) x ∈ A)] :
    backwardHitMap e A x =
      if ∃ m ≥ 1, (e.symm^[m]) x ∈ A then
        (e.symm^[firstReturnTimeNat e.symm A x]) x
      else x := by
  rw [backwardHitMap_def, firstReturnMap_def]
  split_ifs with hex
  · rfl
  · have hno : ∀ m ≥ 1, (e.symm^[m]) x ∉ A := fun m hm1 hmA ↦ hex ⟨m, hm1, hmA⟩
    rw [firstReturnTimeNat_eq_zero_iff.mpr hno]
    rfl

/-- Measurability of `backwardHitMap e A` when $A$ is measurable. -/
theorem measurable_backwardHitMap {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X)
    {A : Set X} (hA : MeasurableSet A) :
    Measurable (backwardHitMap e A) :=
  measurable_firstReturnMap e.symm.measurable hA

/-- Every point $x \in X$ lies in the same $\mathbb{Z}$-orbit as `backwardHitMap e A x`. -/
theorem zpowersOrbitRel_backwardHitMap {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X)
    (A : Set X) (x : X) :
    zpowersOrbitRel e x (backwardHitMap e A x) := by
  rw [zpowersOrbitRel_iff, backwardHitMap_def, firstReturnMap_def]
  refine ⟨-(firstReturnTimeNat e.symm A x : ℤ), ?_⟩
  rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow]; rfl

private theorem encard_Icc_enat {r : ℕ∞} (hr : (1 : ℕ∞) ≤ r) :
    {n : ℕ | 1 ≤ n ∧ (n : ℕ∞) ≤ r}.encard = r := by
  cases r with
  | top =>
    have hset : {n : ℕ | 1 ≤ n ∧ (n : ℕ∞) ≤ ⊤} = Set.Ici 1 := by ext n; simp
    exact hset ▸ Set.encard_eq_top (Set.Ici_infinite 1)
  | coe k =>
    have hk : 1 ≤ k := by exact_mod_cast hr
    have hset : {n : ℕ | 1 ≤ n ∧ (n : ℕ∞) ≤ (k : ℕ∞)} = ((Finset.Icc 1 k : Finset ℕ) : Set ℕ) := by
      ext n; simp
    rw [hset, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc]
    exact_mod_cast (by omega : k + 1 - 1 = k)

private theorem encard_preimage_backwardHitMap_of_exists_pos_symm {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) (A : Set X) {x : X} (hx_rec : ∃ m ≥ 1, (e.symm^[m]) x ∈ A) :
    ((backwardHitMap e A ⁻¹' {x}).encard : ℝ≥0∞) =
      Set.indicator A (fun z ↦ (firstReturnTime e A z : ℝ≥0∞)) x := by
  by_cases hxA : x ∈ A
  · rw [indicator_of_mem hxA]
    let S : Set ℕ := {n : ℕ | 1 ≤ n ∧ (n : ℕ∞) ≤ firstReturnTime e A x}
    have hf_mem : ∀ n : S, backwardHitMap e A ((e^[n.1]) x) = x := by
      rintro ⟨n, hn1, hnr⟩
      have hsymm_n : (e.symm^[n]) ((e^[n]) x) = x :=
        Function.LeftInverse.iterate e.symm_apply_apply n x
      have hmin : ∀ k, 1 ≤ k → k < n → (e.symm^[k]) ((e^[n]) x) ∉ A := by
        intro k hk1 hkn hkA
        let j := n - k
        have heq_iter : (e.symm^[k]) ((e^[n]) x) = (e^[j]) x := by
          rw [← (by omega : k + j = n), Function.iterate_add_apply e k j x]
          exact Function.LeftInverse.iterate e.symm_apply_apply k ((e^[j]) x)
        have hle : firstReturnTime e A x ≤ (j : ℕ∞) :=
          firstReturnTime_le_iff.mpr ⟨j, by omega, le_rfl, heq_iter ▸ hkA⟩
        exact not_lt_of_ge (hnr.trans hle) (by exact_mod_cast (by omega : j < n))
      have hr_eq : firstReturnTimeNat e.symm A ((e^[n]) x) = n :=
        (firstReturnTimeNat_eq_iff hn1).mpr ⟨hsymm_n.symm ▸ hxA, hmin⟩
      rw [backwardHitMap_def, firstReturnMap_def, hr_eq, hsymm_n]
    have hbij : Function.Bijective
        (fun n : S ↦ (⟨(e^[n.1]) x, hf_mem n⟩ : backwardHitMap e A ⁻¹' {x})) := by
      refine ⟨fun a b hab ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
      · have hval : (e^[a.1]) x = (e^[b.1]) x := congrArg Subtype.val hab
        clear hab
        by_contra hne
        have hval_ne : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
        wlog hlt : a.1 < b.1 generalizing a b
        · exact this b a hval.symm (Ne.symm hne) hval_ne.symm
            (lt_of_le_of_ne (not_lt.mp hlt) hval_ne.symm)
        have ha1 : 1 ≤ a.1 := a.2.1
        let d := b.1 - a.1
        have hd_lt_nat : d < b.1 := by omega
        rw [show b.1 = a.1 + d by omega, Function.iterate_add_apply e a.1 d x] at hval
        have hdA : (e^[d]) x ∈ A := (e.injective.iterate a.1 hval) ▸ hxA
        have hle : firstReturnTime e A x ≤ (d : ℕ∞) :=
          firstReturnTime_le_iff.mpr ⟨d, by omega, le_rfl, hdA⟩
        exact not_lt_of_ge (b.2.2.trans hle) (by exact_mod_cast hd_lt_nat)
      · rw [mem_preimage, mem_singleton_iff] at hy
        have hy_rec : ∃ m ≥ 1, (e.symm^[m]) y ∈ A := by
          by_contra hno
          have hno' : ∀ m ≥ 1, (e.symm^[m]) y ∉ A := fun m hm1 hmA ↦ hno ⟨m, hm1, hmA⟩
          rw [backwardHitMap_def, firstReturnMap_def, firstReturnTimeNat_eq_zero_iff.mpr hno',
            Function.iterate_zero_apply] at hy
          obtain ⟨m, hm1, hmA⟩ := hx_rec
          exact hno' m hm1 (hy.symm ▸ hmA)
        let n := firstReturnTimeNat e.symm A y
        obtain ⟨hn1, _⟩ := firstReturnTimeNat_mem hy_rec
        have hmin :=
          ((firstReturnTimeNat_eq_iff hn1).mp (rfl : firstReturnTimeNat e.symm A y = n)).2
        have hsymm_y : (e.symm^[n]) y = x := by
          simpa [backwardHitMap_def, firstReturnMap_def, n] using hy
        have hy_eq : (e^[n]) x = y :=
          hsymm_y ▸ Function.LeftInverse.iterate e.apply_symm_apply n y
        have hnr : (n : ℕ∞) ≤ firstReturnTime e A x := by
          by_contra hlt_not
          have hlt : firstReturnTime e A x < (n : ℕ∞) := not_le.mp hlt_not
          have hle_pred : firstReturnTime e A x ≤ ((n - 1 : ℕ) : ℕ∞) := by
            cases hr : firstReturnTime e A x with
            | top => rw [hr] at hlt; exact absurd hlt (not_top_lt)
            | coe m =>
              rw [hr] at hlt
              have hmn : m < n := by exact_mod_cast hlt
              exact_mod_cast (by omega : m ≤ n - 1)
          obtain ⟨j, hj1, hjn, hjA⟩ := firstReturnTime_le_iff.mp hle_pred
          let k := n - j
          have heq_iter : (e.symm^[k]) y = (e^[j]) x := by
            rw [← hy_eq, ← (by omega : k + j = n), Function.iterate_add_apply e k j x]
            exact Function.LeftInverse.iterate e.symm_apply_apply k ((e^[j]) x)
          exact hmin k (by omega) (by omega) (heq_iter.symm ▸ hjA)
        exact ⟨⟨n, hn1, hnr⟩, Subtype.ext hy_eq⟩
    have henc : (backwardHitMap e A ⁻¹' {x}).encard = firstReturnTime e A x :=
      (ENat.card_congr (Equiv.ofBijective _ hbij)).symm.trans
        (encard_Icc_enat (one_le_firstReturnTime e A x))
    rw [henc]
  · rw [indicator_of_notMem hxA]
    have hempty : backwardHitMap e A ⁻¹' {x} = ∅ := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro hy
      by_cases hy_rec : ∃ m ≥ 1, (e.symm^[m]) y ∈ A
      · rw [backwardHitMap_def, firstReturnMap_def] at hy
        exact hxA (hy ▸ (firstReturnTimeNat_mem hy_rec).2)
      · have hno : ∀ m ≥ 1, (e.symm^[m]) y ∉ A := fun m hm1 hmA ↦ hy_rec ⟨m, hm1, hmA⟩
        rw [backwardHitMap_def, firstReturnMap_def, firstReturnTimeNat_eq_zero_iff.mpr hno,
          Function.iterate_zero_apply] at hy
        obtain ⟨m, hm1, hmA⟩ := hx_rec
        exact hno m hm1 (hy.symm ▸ hmA)
    simp [hempty]

/-- **Preimage cardinality of the backward-hit map**: for an invertible ergodic
probability-preserving transformation $e : X \simeq^{\mathrm{m}} X$ and a measurable set $A$ with
$0 < \mu(A)$, for $\mu$-almost every $x \in X$,
$$|\tau^{-1}(\{x\})| = \begin{cases} r_A(x) & x \in A, \\ 0 & x \notin A. \end{cases}$$ -/
theorem ae_encard_preimage_backwardHitMap_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {e : X ≃ᵐ X} (he : Ergodic e μ)
    {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    ∀ᵐ x ∂μ, ((backwardHitMap e A ⁻¹' {x}).encard : ℝ≥0∞) =
      Set.indicator A (fun z ↦ (firstReturnTime e A z : ℝ≥0∞)) x := by
  let U : Set X := ⋃ (m : ℕ) (_ : 1 ≤ m), (e.symm)^[m] ⁻¹' A
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun m ↦
    MeasurableSet.iUnion fun _ ↦ e.symm.measurable.iterate m hA
  have hU_ae : ∀ᵐ x ∂μ, x ∈ U := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hU_meas).mpr
      (measure_biUnion_pos_preimage_iterate_eq_one he.symm hA hA_pos)
  exact hU_ae.mono fun x hxU ↦
    encard_preimage_backwardHitMap_of_exists_pos_symm e A (by simpa [U] using hxU)

/-- **Recovery of classical Kac's lemma from Kac's lemma for equivalence relations**: applying
`lintegral_preimage_encard_eq_one` to the $\mathbb{Z}$-orbit relation `zpowersOrbitRel e` and the
backward-hit map `backwardHitMap e A` yields $\int_A r_A(x) \, d\mu(x) = 1$. -/
theorem setLIntegral_firstReturnTime_eq_one_via_orbitRel {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {e : X ≃ᵐ X} (he : Ergodic e μ) {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    ∫⁻ x in A, (firstReturnTime e A x : ℝ≥0∞) ∂μ = 1 := by
  have hmp : (zpowersOrbitRel e).IsMeasurePreserving μ :=
    isMeasurePreserving_zpowersOrbitRel he.toMeasurePreserving
  have hlint := lintegral_preimage_encard_eq_one hmp (measurable_backwardHitMap e hA)
    (zpowersOrbitRel_backwardHitMap e A)
  rw [lintegral_congr_ae (ae_encard_preimage_backwardHitMap_eq he hA hA_pos),
    lintegral_indicator hA] at hlint
  exact hlint

end Papers.arxiv_2410_18488

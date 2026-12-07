module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottmar Cronie, "New density/likelihood
   representations for Gibbs models based on generating functionals of point processes",
   arXiv:2406.07075, https://arxiv.org/abs/2406.07075. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07075.ConjectureAndIntensityBounds
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import PaperLib.Probability.Percolation.BernoulliProduct

import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Locally Stable Discrete Random Fields and Finite Ising Models

Formalization of Section 4 (`Locally stable discrete random fields`, lines 1674–1777) from Ottmar
Cronie, *New density/likelihood representations for Gibbs models based on generating functionals of
point processes*, arXiv:2406.07075v1, under standard Lean axioms.

## Main declarations

- Finite configuration-space equivalence and discrete `σ`-algebra:
  `Papers.arxiv_2406_07075.measurableSpace_pointConfig_eq_top`,
  `Papers.arxiv_2406_07075.finite_pointConfig`,
  `Papers.arxiv_2406_07075.pointConfigBoolEquiv`.
- Discrete Janossy densities, Papangelou conditional intensities, and GNZ:
  `Papers.arxiv_2406_07075.hasLocalJanossyDensity_count`,
  `Papers.arxiv_2406_07075.discretePapangelou`,
  `Papers.arxiv_2406_07075.satisfiesGeneralGNZ_discretePapangelou`,
  `Papers.arxiv_2406_07075.isLocallyStable_discretePapangelou`,
  `Papers.arxiv_2406_07075.discretePapangelou_cocycle`,
  `Papers.arxiv_2406_07075.betschJanossy_discretePapangelou_eq`,
  `Papers.arxiv_2406_07075.sequential_likelihood_discretePapangelou`.
- Local characteristics and conditional odds:
  `Papers.arxiv_2406_07075.otherSitesMatch`,
  `Papers.arxiv_2406_07075.localCharacteristic`,
  `Papers.arxiv_2406_07075.localCharacteristicReal`,
  `Papers.arxiv_2406_07075.discretePapangelou_eq_localCharacteristic_div`,
  `Papers.arxiv_2406_07075.localCharacteristic_true_eq_div_one_add`.
- Ising Gibbs measure specialization and Section 4 formalization notes counterexamples:
  `Papers.arxiv_2406_07075.isingHamiltonian_setCoord_false_sub_true`,
  `Papers.arxiv_2406_07075.ising_discretePapangelou_real`,
  `Papers.arxiv_2406_07075.ising_localCharacteristicReal_true`,
  `Papers.arxiv_2406_07075.ising_localCharacteristicReal_true_symm`,
  `Papers.arxiv_2406_07075.ising_section4_counterexamples`.

## Source correspondence

- `main.tex` §4 (lines 1674–1777):
  - Lines 1676–1699: `pointConfigBoolEquiv`, `measurableSpace_pointConfig_eq_top`,
    `hasLocalJanossyDensity_count`, `discretePapangelou`, `satisfiesGeneralGNZ_discretePapangelou`,
    `isLocallyStable_discretePapangelou`.
  - Lines 1700–1740: `otherSitesMatch`, `localCharacteristic`, `localCharacteristicReal`,
    `isingHamiltonian_setCoord_false_sub_true`, `ising_discretePapangelou_real`,
    `ising_localCharacteristicReal_true`, `ising_localCharacteristicReal_true_symm`.
  - Lines 1742–1768: `discretePapangelou_eq_localCharacteristic_div`,
    `localCharacteristic_true_eq_div_one_add`, `betschJanossy_discretePapangelou_eq`,
    `sequential_likelihood_discretePapangelou`, and `ising_section4_counterexamples`.

## Formalization Notes

- In `main.tex` (arXiv:2406.07075v1, §4, lines 1731–1741), the
  Ising local characteristic $\tilde{\pi}_i(x_i \mid \vec{\mathbf{x}}_{-i}; \theta)$ omits the
  factor of $2$ in the exponent (since spin flips change $s(x_i) \in \{-1, +1\}$ by $\pm 2$) and
  writes a right-hand side independent of $x_i$ (valid only for $x_i = 1$). We prove the sharp
  formulas `ising_localCharacteristicReal_true` / `ising_localCharacteristicReal_true_symm` with
  the factor of $2$ and `Real.sigmoid`.
- On line 1742, the paper asserts $\tilde{\pi}_i(1 \mid \vec{\mathbf{x}}_{-i}; \theta) =
  \lambda_\theta(s_i; \cdot)$ and $\tilde{\pi}_i(0 \mid \vec{\mathbf{x}}_{-i}; \theta) =
  1 - \lambda_\theta(s_i; \cdot)$; in fact $\lambda = \tilde{\pi}_i(1) / \tilde{\pi}_i(0)$ and
  $\tilde{\pi}_i(1) = \lambda / (1 + \lambda)$ (`localCharacteristic_true_eq_div_one_add`).
- On lines 1743–1766, the sequential log-likelihood replaces $\lambda$ by $\tilde{\pi}_i(1 \mid
  \cdot)$, writes $1 \le j \le i$ (including $x_i = 1$ itself in the conditioning configuration)
  instead of $j < i$, and invokes Conjecture 1, which fails even for a $1$-site Ising Gibbs model.
  All three discrepancies are witnessed on a single $1$-site Ising Gibbs measure in
  `ising_section4_counterexamples`.
-/

public section

noncomputable section

open Bornology Finset Function MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_07075

/-! ### Finite configuration space, discrete `σ`-algebra, and Boolean equivalence -/

section DiscreteConfigSpace

/-- On a finite metric Borel space `V`, every subset of `PointConfig V` is measurable
(`instMeasurableSpacePointConfig V = ⊤`). -/
theorem measurableSpace_pointConfig_eq_top {V : Type*} [Finite V] [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V] :
    (instMeasurableSpacePointConfig V : MeasurableSpace (PointConfig V)) = ⊤ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hsing (ω : PointConfig V) : MeasurableSet ({ω} : Set (PointConfig V)) := by
    have heq : ({ω} : Set (PointConfig V)) =
        ⋂ x : V, if x ∈ ω.pts then {η : PointConfig V | η.pts ∩ {x} = ∅}ᶜ
          else {η : PointConfig V | η.pts ∩ {x} = ∅} := by
      ext η
      simp only [mem_singleton_iff, mem_iInter, PointConfig.ext_iff, Set.ext_iff]
      constructor
      · intro h x
        have h' : η = ω := PointConfig.ext (Set.ext h)
        subst h'
        by_cases hx : x ∈ η.pts
        · simp [hx]
        · simp only [ite_eq_right hx, mem_ofPred_eq, Set.mem_inter_iff,
            Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
          rintro y hy rfl
          exact hx hy
      · intro h x
        have hx := h x
        by_cases hxω : x ∈ ω.pts
        · rw [ite_eq_left hxω] at hx
          change ¬ (∀ y, y ∈ η.pts ∩ {x} ↔ y ∈ ∅) at hx
          have hxη : x ∈ η.pts := by_contra fun hnot ↦ hx fun y ↦ by
            simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false, not_and]
            rintro hy rfl
            exact hnot hy
          exact ⟨fun _ ↦ hxω, fun _ ↦ hxη⟩
        · rw [ite_eq_right hxω] at hx
          change ∀ y, y ∈ η.pts ∩ {x} ↔ y ∈ ∅ at hx
          have hxη : x ∉ η.pts := fun hη ↦ by
            have := (hx x).mp ⟨hη, rfl⟩
            exact this
          exact ⟨fun hη ↦ absurd hη hxη, fun hω ↦ absurd hω hxω⟩
    rw [heq]
    refine MeasurableSet.iInter fun x ↦ ?_
    by_cases hx : x ∈ ω.pts
    · rw [ite_eq_left hx]
      exact (measurableSet_pts_inter_eq_empty (measurableSet_singleton x)).compl
    · rw [ite_eq_right hx]
      exact measurableSet_pts_inter_eq_empty (measurableSet_singleton x)
  have hinj : Function.Injective (fun ω : PointConfig V ↦ ω.pts) :=
    fun ω₁ ω₂ h ↦ PointConfig.ext h
  have hfin : Finite (PointConfig V) := Finite.of_injective _ hinj
  exact eq_top_iff.mpr fun s _ ↦ Set.Countable.measurableSet (Set.to_countable s)

/-- On a finite bornological space `V`, `PointConfig V` is finite. -/
theorem finite_pointConfig {V : Type*} [Finite V] [Bornology V] :
    Finite (PointConfig V) :=
  Finite.of_injective (fun ω : PointConfig V ↦ ω.pts) (fun _ _ h ↦ PointConfig.ext h)

/-- Canonical measurable isomorphism `PointConfig V ≃ᵐ (V → Bool)` identifying each finite point
configuration `ω ⊆ V` with its occupancy indicator `v ↦ decide (v ∈ ω.pts)`. -/
@[expose]
def pointConfigBoolEquiv (V : Type*) [Finite V] [MetricSpace V] [MeasurableSpace V]
    [BorelSpace V] : PointConfig V ≃ᵐ (V → Bool) where
  toFun ω v := by classical exact @decide (v ∈ ω.pts) (Classical.propDecidable _)
  invFun x := ⟨{v : V | x v = true}, IsLocallyFiniteSet.of_finite (Set.toFinite _)⟩
  left_inv ω := by
    classical
    ext v
    simp
  right_inv x := by
    classical
    ext v
    cases hx : x v <;> simp [hx]
  measurable_toFun := by
    intro s _
    rw [measurableSpace_pointConfig_eq_top]
    trivial
  measurable_invFun := by
    intro s _
    rw [measurableSpace_pi_bool_eq_top]
    trivial

/-- Membership characterization for `pointConfigBoolEquiv V ω v = true`. -/
@[simp, grind =]
theorem pointConfigBoolEquiv_apply_eq_true {V : Type*} [Finite V] [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V] (ω : PointConfig V) (v : V) :
    pointConfigBoolEquiv V ω v = true ↔ v ∈ ω.pts := by
  classical
  change @decide (v ∈ ω.pts) (Classical.propDecidable _) = true ↔ v ∈ ω.pts
  simp

/-- Underlying point set of `(pointConfigBoolEquiv V).symm x`. -/
@[simp, grind =]
theorem pts_pointConfigBoolEquiv_symm {V : Type*} [Finite V] [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V] (x : V → Bool) :
    ((pointConfigBoolEquiv V).symm x).pts = {v : V | x v = true} := rfl

/-- `pointConfigBoolEquiv V` maps `PointConfig.empty` to the all-`false` field. -/
@[simp, grind =]
theorem pointConfigBoolEquiv_empty (V : Type*) [Finite V] [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V] :
    pointConfigBoolEquiv V PointConfig.empty = fun _ ↦ false := by
  classical
  ext v
  change @decide (v ∈ (PointConfig.empty : PointConfig V).pts) (Classical.propDecidable _) = false
  simp

/-- `(pointConfigBoolEquiv V).symm` maps the all-`false` field to `PointConfig.empty`. -/
@[simp, grind =]
theorem pointConfigBoolEquiv_symm_false (V : Type*) [Finite V] [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V] :
    (pointConfigBoolEquiv V).symm (fun _ ↦ false) = PointConfig.empty := by
  ext v; simp

/-- Inserting a site `i` corresponds to setting coordinate `i` to `true`. -/
@[simp]
theorem pointConfigBoolEquiv_symm_setCoord_true {V : Type*} [Finite V] [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V] (x : V → Bool) (i : V) :
    (pointConfigBoolEquiv V).symm (setCoord x i true) =
      ((pointConfigBoolEquiv V).symm x).insertPt i := by
  classical
  ext v
  by_cases hv : v = i
  · subst hv; simp [setCoord_same]
  · simp [setCoord_of_ne _ true hv, hv]

/-- Erasing a site `i` corresponds to setting coordinate `i` to `false`. -/
@[simp]
theorem pointConfigBoolEquiv_symm_setCoord_false {V : Type*} [Finite V] [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V] (x : V → Bool) (i : V) :
    (pointConfigBoolEquiv V).symm (setCoord x i false) =
      ((pointConfigBoolEquiv V).symm x).erasePt i := by
  classical
  ext v
  by_cases hv : v = i
  · subst hv; simp [setCoord_same]
  · simp [setCoord_of_ne _ false hv, hv]

end DiscreteConfigSpace

/-! ### Discrete Janossy densities, Papangelou conditional intensities, and GNZ -/

section DiscreteJanossyAndGNZ

private lemma measurableSpace_eq_top_of_discrete {V : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] : (inferInstance : MeasurableSpace V) = ⊤ :=
  eq_top_iff.mpr fun s _ ↦ Set.Countable.measurableSet (Set.to_countable s)

private lemma lintegral_pi_count_eq_tsum {V : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] :
    ∀ (m : ℕ) (f : (Fin m → V) → ℝ≥0∞),
      ∫⁻ t : Fin m → V, f t ∂Measure.pi (fun _ ↦ Measure.count) = ∑' t : Fin m → V, f t
  | 0, f => by
    have hm_top : (MeasurableSpace.pi : MeasurableSpace (Fin 0 → V)) = ⊤ :=
      eq_top_iff.mpr fun s _ ↦ Set.Countable.measurableSet (Set.to_countable s)
    have hf : Measurable f := fun s _ ↦ by rw [hm_top]; trivial
    let e := MeasurableEquiv.ofUniqueOfUnique (Fin 0 → V) Unit
    have hmp := (measurePreserving_pi_empty (fun _ : Fin 0 ↦ (Measure.count : Measure V))).symm
    have he_eq : Measure.pi (fun _ : Fin 0 ↦ (Measure.count : Measure V)) =
        Measure.dirac Fin.elim0 := by
      have hm := (measurePreserving_pi_empty (fun _ : Fin 0 ↦ (Measure.count : Measure V))).map_eq
      have hm' := congrArg (fun M ↦ M.map e.symm) hm
      rw [Measure.map_map e.symm.measurable e.measurable,
        show (e.symm : Unit → Fin 0 → V) ∘ (e : (Fin 0 → V) → Unit) = id from
          funext fun _ ↦ Subsingleton.elim _ _,
        Measure.map_id, Measure.map_dirac' e.symm.measurable] at hm'
      rw [hm', Subsingleton.elim (e.symm ()) Fin.elim0]
    rw [he_eq, lintegral_dirac' Fin.elim0 hf, tsum_eq_single Fin.elim0 fun t ht ↦
      False.elim (ht (Subsingleton.elim t Fin.elim0))]
  | m + 1, f => by
    have hm_top : (MeasurableSpace.pi : MeasurableSpace (Fin (m + 1) → V)) = ⊤ :=
      eq_top_iff.mpr fun s _ ↦ Set.Countable.measurableSet (Set.to_countable s)
    have hf : Measurable f := fun s _ ↦ by rw [hm_top]; trivial
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ V) (Fin.last m)).symm
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ (Measure.count : Measure V)) (Fin.last m)).symm
    rw [← hmp.lintegral_comp hf,
      lintegral_prod (fun p ↦ f (e p)) (hf.comp e.measurable).aemeasurable,
      lintegral_count]
    have hinner (y : V) :
        ∫⁻ x : Fin m → V, f (e (y, x)) ∂Measure.pi (fun _ ↦ Measure.count) =
          ∑' x : Fin m → V, f (e (y, x)) :=
      lintegral_pi_count_eq_tsum m (fun x ↦ f (e (y, x)))
    simp_rw [hinner]
    rw [← tsum_sigma' (fun q : Σ _ : V, Fin m → V ↦ f (e (q.1, q.2)))]
    exact ((Equiv.sigmaEquivProd V (Fin m → V)).tsum_eq
      (fun p : V × (Fin m → V) ↦ f (e p))).trans (e.toEquiv.tsum_eq f)

private lemma tsum_one_distinctTuples_of_ncard_discrete {V : Type*} [Bornology V] :
    ∀ (m : ℕ) {A : Set V}, A.Finite → A.ncard = m →
      (∑' _ : distinctTuples m A, (1 : ℝ≥0∞)) = (m.factorial : ℝ≥0∞)
  | 0, _, _, _ => by
    rw [tsum_eq_single ⟨Fin.elim0, by simp [distinctTuples_zero]⟩ fun _ hu ↦
      False.elim (hu (Subtype.ext (funext fun i ↦ Fin.elim0 i)))]; simp
  | m + 1, A, hfin, hcard => by
    let ω : PointConfig V := ⟨A, IsLocallyFiniteSet.of_finite hfin⟩
    have hinner (y : ω.pts) :
        (∑' _ : distinctTuples m (ω.erasePt y.1).pts, (1 : ℝ≥0∞)) = (m.factorial : ℝ≥0∞) := by
      rw [show (ω.erasePt y.1).pts = A \ {y.1} from PointConfig.pts_erasePt y.1 ω]
      exact tsum_one_distinctTuples_of_ncard_discrete m hfin.sdiff
        (by rw [Set.ncard_sdiff_singleton_of_mem y.2, hcard]; simp)
    rw [show (∑' _ : distinctTuples (m + 1) A, (1 : ℝ≥0∞)) =
        ∑' _ : distinctTuples (m + 1) ω.pts, (1 : ℝ≥0∞) from rfl,
      tsum_distinctTuples_succ_eq (m := m) ω (fun _ _ ↦ (1 : ℝ≥0∞))]
    simp_rw [hinner]
    rw [show (∑' _ : ω.pts, (m.factorial : ℝ≥0∞)) = ∑' _ : A, (m.factorial : ℝ≥0∞) * 1 from
        tsum_congr fun _ ↦ (mul_one _).symm, ENNReal.tsum_mul_left, ENNReal.tsum_set_one,
      ← hfin.cast_ncard_eq, hcard, ENat.toENNReal_coe, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma lintegral_pointConfig_eq_tsum {V : Type*} [Finite V] [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V] (P : Measure (PointConfig V)) (f : PointConfig V → ℝ≥0∞) :
    ∫⁻ ω : PointConfig V, f ω ∂P = ∑' ω : PointConfig V, f ω * P {ω} := by
  have hms_pc : (instMeasurableSpacePointConfig V : MeasurableSpace (PointConfig V)) = ⊤ :=
    measurableSpace_pointConfig_eq_top
  have hfin_pc : Finite (PointConfig V) := finite_pointConfig
  have hcnt_pc : Countable (PointConfig V) := Finite.to_countable
  have hf : Measurable f := fun s _ ↦ by
    rw [hms_pc]; trivial
  exact lintegral_countable' f

/-- On a finite metric Borel space `V` with counting measure `Measure.count`, every measure `P` on
`PointConfig V` has whole-space local Janossy density `ω ↦ P {ω}`. -/
theorem hasLocalJanossyDensity_count {V : Type*} [Finite V] [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V] (P : Measure (PointConfig V)) :
    HasLocalJanossyDensity (Measure.count : Measure V) P Set.univ (fun ω ↦ P {ω}) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hms_pc : (instMeasurableSpacePointConfig V : MeasurableSpace (PointConfig V)) = ⊤ :=
    measurableSpace_pointConfig_eq_top
  have hfin_pc : Finite (PointConfig V) := finite_pointConfig
  have hcnt_pc : Countable (PointConfig V) := Finite.to_countable
  have : MeasurableSingletonClass V := inferInstance
  have hdens_meas : Measurable (fun ω : PointConfig V ↦ P {ω}) := fun s _ ↦
    Eq.mpr (congrArg (fun ms : MeasurableSpace (PointConfig V) ↦ ms.MeasurableSet' _) hms_pc)
      trivial
  refine hasLocalJanossyDensity_iff.mpr ⟨hdens_meas, fun ω hω ↦
    False.elim (hω (Set.subset_univ _)), fun G hG ↦ ?_⟩
  have hwin : (fun ω : PointConfig V ↦ G (ω.window Set.univ)) = G :=
    funext fun ω ↦ by rw [PointConfig.window_univ]
  rw [hwin, lintegral_pointConfig_eq_tsum P G]
  have hterm (m : ℕ) :
      (m.factorial : ℝ≥0∞)⁻¹ *
          ∫⁻ t : Fin m → V in distinctTuples m Set.univ,
            P {configOfTuple t} * G (configOfTuple t) ∂Measure.pi (fun _ ↦ Measure.count) =
        ∑' ω : PointConfig V,
          if ω.pts.ncard = m then P {ω} * G ω else 0 := by
    have hm_dt : MeasurableSet (distinctTuples m (Set.univ : Set V)) := by
      have : (MeasurableSpace.pi : MeasurableSpace (Fin m → V)) = ⊤ :=
        eq_top_iff.mpr fun s _ ↦ Set.Countable.measurableSet (Set.to_countable s)
      rw [this]; trivial
    rw [← lintegral_indicator hm_dt, lintegral_pi_count_eq_tsum m]
    have hsplit (t : Fin m → V) :
        (distinctTuples m Set.univ).indicator
            (fun u ↦ P {configOfTuple u} * G (configOfTuple u)) t =
          ∑' ω : PointConfig V, if ω.pts.ncard = m ∧ t ∈ distinctTuples m ω.pts then
            P {ω} * G ω else 0 := by
      by_cases ht : t ∈ distinctTuples m Set.univ
      · have hinj : Function.Injective t := (mem_distinctTuples_iff.mp ht).1
        let ω₀ : PointConfig V := configOfTuple t
        have hω₀_card : ω₀.pts.ncard = m := by
          rw [pts_configOfTuple, ← image_univ, Set.ncard_image_of_injective univ hinj,
            Set.ncard_univ, Nat.card_fin]
        have hω₀_sub : Set.range t ⊆ ω₀.pts := by simp [ω₀]
        have htω₀ : t ∈ distinctTuples m ω₀.pts :=
          mem_distinctTuples_iff.mpr ⟨hinj, hω₀_sub⟩
        rw [indicator_of_mem ht, tsum_eq_single ω₀]
        · rw [ite_eq_left ⟨hω₀_card, htω₀⟩]
        · intro ω hω
          rw [ite_eq_right_iff]
          rintro ⟨hcard, htω⟩
          exfalso
          apply hω
          ext x
          have hfin : ω.pts.Finite := Set.toFinite _
          have hreq : Set.range t = ω.pts :=
            Set.eq_of_subset_of_ncard_le (mem_distinctTuples_iff.mp htω).2
              (by rw [hcard, ← image_univ, Set.ncard_image_of_injective univ hinj,
                Set.ncard_univ, Nat.card_fin]) hfin
          simp [ω₀, hreq]
      · rw [indicator_of_notMem ht]
        symm
        refine tsum_eq_zero_iff.mpr fun ω ↦ ite_eq_right_iff.mpr fun ⟨_, htω⟩ ↦ ?_
        exact False.elim (ht (distinctTuples_mono m (Set.subset_univ _) htω))
    simp_rw [hsplit]
    rw [tsum_comm]
    have homega (ω : PointConfig V) :
        (∑' t : Fin m → V, if ω.pts.ncard = m ∧ t ∈ distinctTuples m ω.pts then
            P {ω} * G ω else 0) =
          (m.factorial : ℝ≥0∞) * (if ω.pts.ncard = m then P {ω} * G ω else 0) := by
      by_cases hcard : ω.pts.ncard = m
      · rw [ite_eq_left hcard]
        have heq : (∑' t : Fin m → V, if ω.pts.ncard = m ∧ t ∈ distinctTuples m ω.pts then
            P {ω} * G ω else 0) =
            ∑' _ : distinctTuples m ω.pts, P {ω} * G ω := by
          rw [tsum_subtype (distinctTuples m ω.pts) (fun _ ↦ P {ω} * G ω)]
          exact tsum_congr fun t ↦ by by_cases ht : t ∈ distinctTuples m ω.pts <;> simp [hcard, ht]
        rw [heq, ← mul_one (P {ω} * G ω), ENNReal.tsum_mul_left,
          tsum_one_distinctTuples_of_ncard_discrete m (Set.toFinite _) hcard,
          ← mul_assoc, mul_one, mul_comm (P {ω} * G ω)]
      · simp [hcard]
    simp_rw [homega, ENNReal.tsum_mul_left, ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
        (ENNReal.natCast_ne_top _), one_mul]
  simp_rw [hterm]
  rw [tsum_comm]
  refine tsum_congr fun ω ↦ ?_
  rw [tsum_eq_single ω.pts.ncard (fun m hm ↦ ite_eq_right (Ne.symm hm)), ite_eq_left rfl, mul_comm]

/-- Canonical Papangelou conditional intensity of a discrete point process `P` on `PointConfig V`
with respect to counting measure `Measure.count`:
`λ(u; ω) = P {ω ∪ {u}} / P {ω}` for `u ∉ ω.pts`, and `0` for `u ∈ ω.pts`. -/
@[expose]
def discretePapangelou {V : Type*} [Bornology V] [MeasurableSpace V]
    (P : Measure (PointConfig V)) (u : V) (ω : PointConfig V) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (u ∉ ω.pts) (Classical.propDecidable _) (P {ω.insertPt u} / P {ω}) 0

/-- Defining equation for `discretePapangelou`. -/
theorem discretePapangelou_def {V : Type*} [Bornology V] [MeasurableSpace V]
    (P : Measure (PointConfig V)) (u : V) (ω : PointConfig V) :
    discretePapangelou P u ω =
      @ite ℝ≥0∞ (u ∉ ω.pts) (Classical.propDecidable _) (P {ω.insertPt u} / P {ω}) 0 := rfl

/-- When `u ∉ ω.pts`, `discretePapangelou P u ω = P {ω.insertPt u} / P {ω}`. -/
theorem discretePapangelou_of_notMem {V : Type*} [Bornology V] [MeasurableSpace V]
    (P : Measure (PointConfig V)) {u : V} {ω : PointConfig V} (hu : u ∉ ω.pts) :
    discretePapangelou P u ω = P {ω.insertPt u} / P {ω} := by
  rw [discretePapangelou_def, ite_eq_left hu]

/-- When `u ∈ ω.pts`, `discretePapangelou P u ω = 0`. -/
theorem discretePapangelou_of_mem {V : Type*} [Bornology V] [MeasurableSpace V]
    (P : Measure (PointConfig V)) {u : V} {ω : PointConfig V} (hu : u ∈ ω.pts) :
    discretePapangelou P u ω = 0 := by
  rw [discretePapangelou_def, ite_eq_right (not_not.mpr hu)]

/-- Under the hereditary positivity condition `u ∉ ω.pts → P {ω} = 0 → P {ω.insertPt u} = 0`,
`P` satisfies the general GNZ equation with respect to `Measure.count` and
`discretePapangelou P`. -/
theorem satisfiesGeneralGNZ_discretePapangelou {V : Type*} [Finite V] [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V] (P : Measure (PointConfig V)) [IsProbabilityMeasure P]
    (hhered : ∀ u ω, u ∉ ω.pts → P {ω} = 0 → P {ω.insertPt u} = 0) :
    SatisfiesGeneralGNZ (Measure.count : Measure V) (discretePapangelou P) P := by
  classical
  have hms_pc : (instMeasurableSpacePointConfig V : MeasurableSpace (PointConfig V)) = ⊤ :=
    measurableSpace_pointConfig_eq_top
  have hfin_pc : Finite (PointConfig V) := finite_pointConfig
  have hcnt_pc : Countable (PointConfig V) := Finite.to_countable
  have : MeasurableSingletonClass V := inferInstance
  refine satisfiesGeneralGNZ_iff.mpr ⟨inferInstance, fun h hh ↦ ?_⟩
  rw [lintegral_pointConfig_eq_tsum P (fun ω ↦ ∑' x : ω.pts, h (x.1, ω.erasePt x.1)),
    lintegral_count]
  have hrhs_inner (u : V) :
      (∫⁻ ω, h (u, ω) * discretePapangelou P u ω ∂P) =
        ∑' ω : PointConfig V,
          if u ∉ ω.pts then h (u, ω) * P {ω.insertPt u} else 0 := by
    rw [lintegral_pointConfig_eq_tsum P (fun ω ↦ h (u, ω) * discretePapangelou P u ω)]
    refine tsum_congr fun ω ↦ ?_
    by_cases hu : u ∉ ω.pts
    · rw [ite_eq_left hu, discretePapangelou_of_notMem P hu]
      by_cases h0 : P {ω} = 0
      · rw [h0, hhered u ω hu h0, mul_zero, mul_zero]
      · rw [mul_assoc, div_eq_mul_inv, mul_assoc,
          ENNReal.inv_mul_cancel h0 (measure_ne_top P _), mul_one]
    · rw [ite_eq_right hu, discretePapangelou_of_mem P (not_not.mp hu), mul_zero, zero_mul]
  simp_rw [hrhs_inner]
  have hlhs_expand :
      (∑' ω : PointConfig V, (∑' x : ω.pts, h (x.1, ω.erasePt x.1)) * P {ω}) =
        ∑' p : Σ ω : PointConfig V, {u : V // u ∈ ω.pts},
          h (p.2.1, p.1.erasePt p.2.1) * P {p.1} := by
    have hmul (ω : PointConfig V) :
        (∑' x : ω.pts, h (x.1, ω.erasePt x.1)) * P {ω} =
          ∑' x : {u : V // u ∈ ω.pts}, h (x.1, ω.erasePt x.1) * P {ω} := by
      rw [ENNReal.tsum_mul_right]
    simp_rw [hmul]
    exact (tsum_sigma' (fun p : Σ ω : PointConfig V, {u : V // u ∈ ω.pts} ↦
      h (p.2.1, p.1.erasePt p.2.1) * P {p.1})).symm
  have hrhs_expand :
      (∑' u : V, ∑' ω : PointConfig V,
          if u ∉ ω.pts then h (u, ω) * P {ω.insertPt u} else 0) =
        ∑' q : Σ u : V, {ω : PointConfig V // u ∉ ω.pts},
          h (q.1, q.2.1) * P {q.2.1.insertPt q.1} := by
    have hsub (u : V) :
        (∑' ω : PointConfig V, if u ∉ ω.pts then h (u, ω) * P {ω.insertPt u} else 0) =
          ∑' ω : {ω : PointConfig V // u ∉ ω.pts}, h (u, ω.1) * P {ω.1.insertPt u} := by
      have h' := (tsum_subtype {ω : PointConfig V | u ∉ ω.pts}
        (fun ω ↦ h (u, ω) * P {ω.insertPt u})).symm
      convert h' using 2
      ext ω
      by_cases hu : u ∉ ω.pts <;> simp [hu]
    simp_rw [hsub]
    exact (tsum_sigma' (fun q : Σ u : V, {ω : PointConfig V // u ∉ ω.pts} ↦
      h (q.1, q.2.1) * P {q.2.1.insertPt q.1})).symm
  rw [hlhs_expand, hrhs_expand]
  let e : (Σ ω : PointConfig V, {u : V // u ∈ ω.pts}) ≃
      Σ u : V, {ω : PointConfig V // u ∉ ω.pts} :=
    { toFun := fun p ↦ ⟨p.2.1, ⟨p.1.erasePt p.2.1, by simp⟩⟩
      invFun := fun q ↦ ⟨q.2.1.insertPt q.1, ⟨q.1, by simp⟩⟩
      left_inv := fun p ↦ by
        rcases p with ⟨ω, ⟨u, hu⟩⟩
        have hcfg : (ω.erasePt u).insertPt u = ω := by
          ext x
          simp only [PointConfig.pts_insertPt, PointConfig.pts_erasePt, mem_insert_iff,
            Set.mem_sdiff, mem_singleton_iff]
          by_cases hx : x = u <;> simp [hx, hu]
        exact Sigma.ext hcfg (Subtype.heq_iff_coe_eq (fun x ↦ by
          change x ∈ ((ω.erasePt u).insertPt u).pts ↔ x ∈ ω.pts; rw [hcfg]) |>.mpr rfl)
      right_inv := fun q ↦ by
        rcases q with ⟨u, ⟨ω, hu⟩⟩
        have hcfg : (ω.insertPt u).erasePt u = ω := by
          ext x
          simp only [PointConfig.pts_erasePt, PointConfig.pts_insertPt, Set.mem_sdiff,
            mem_insert_iff, mem_singleton_iff]
          by_cases hx : x = u <;> simp [hx, hu]
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hcfg)) }
  rw [← e.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  rcases p with ⟨ω, ⟨u, hu⟩⟩
  have hcfg : (ω.erasePt u).insertPt u = ω := by
    ext x
    simp only [PointConfig.pts_insertPt, PointConfig.pts_erasePt, mem_insert_iff,
      Set.mem_sdiff, mem_singleton_iff]
    by_cases hx : x = u <;> simp [hx, hu]
  change h (u, ω.erasePt u) * P {ω} = h (u, ω.erasePt u) * P {(ω.erasePt u).insertPt u}
  rw [hcfg]

/-- Local stability of `discretePapangelou P` with bound `α` whenever
`P {ω.insertPt u} ≤ α * P {ω}` for all `u ∉ ω.pts`. -/
theorem isLocallyStable_discretePapangelou {V : Type*} [Bornology V] [MeasurableSpace V]
    (P : Measure (PointConfig V)) {α : ℝ≥0}
    (hbound : ∀ u ω, u ∉ ω.pts → P {ω.insertPt u} ≤ (α : ℝ≥0∞) * P {ω}) :
    IsLocallyStable (discretePapangelou P) α := by
  classical
  refine isLocallyStable_iff.mpr fun u ω ↦ ?_
  by_cases hu : u ∉ ω.pts
  · rw [discretePapangelou_of_notMem P hu]
    exact ENNReal.div_le_of_le_mul (hbound u ω hu)
  · rw [discretePapangelou_of_mem P (not_not.mp hu)]
    exact bot_le

/-- Two-step fresh-point cocycle identity for `discretePapangelou P` under positive singleton
masses. -/
theorem discretePapangelou_cocycle {V : Type*} [Bornology V] [MeasurableSpace V]
    (P : Measure (PointConfig V)) [IsFiniteMeasure P] (hpos : ∀ ω : PointConfig V, P {ω} ≠ 0)
    {u v : V} (huv : u ≠ v) {γ : PointConfig V} (hu : u ∉ γ.pts) (hv : v ∉ γ.pts) :
    discretePapangelou P u γ * discretePapangelou P v (γ.insertPt u) =
      discretePapangelou P v γ * discretePapangelou P u (γ.insertPt v) := by
  have hu' : u ∉ (γ.insertPt v).pts := by simp [hu, huv]
  have hv' : v ∉ (γ.insertPt u).pts := by simp [hv, huv.symm]
  rw [discretePapangelou_of_notMem P hu, discretePapangelou_of_notMem P hv',
    discretePapangelou_of_notMem P hv, discretePapangelou_of_notMem P hu']
  have hcomm : (γ.insertPt u).insertPt v = (γ.insertPt v).insertPt u := by
    ext x; simp [PointConfig.pts_insertPt, insert_comm]
  rw [mul_comm (P {γ.insertPt u} / P {γ}),
    ENNReal.div_mul_div_cancel (hpos _) (measure_ne_top P _),
    mul_comm (P {γ.insertPt v} / P {γ}),
    ENNReal.div_mul_div_cancel (hpos _) (measure_ne_top P _), hcomm]

/-- Higher-order `discretePapangelou` on `PointConfig.empty` telescopes to `P {configOfTuple t} /
P {PointConfig.empty}` for any injective tuple `t : Fin m → V`. -/
theorem higherPapangelou_discretePapangelou_empty {V : Type*} [Bornology V] [MeasurableSpace V]
    (P : Measure (PointConfig V)) [IsFiniteMeasure P] (hpos : ∀ ω : PointConfig V, P {ω} ≠ 0) :
    ∀ (m : ℕ) {t : Fin m → V}, Function.Injective t →
      higherPapangelou (discretePapangelou P) m t PointConfig.empty =
        P {configOfTuple t} / P {PointConfig.empty}
  | 0, t, _ => by
    rw [higherPapangelou_zero, configOfTuple_zero, ENNReal.div_self (hpos _) (measure_ne_top P _)]
  | m + 1, t, ht => by
    have hinit : Function.Injective (Fin.init t) := fun i j h ↦ Fin.castSucc_inj.mp (ht h)
    have ih := higherPapangelou_discretePapangelou_empty P hpos m hinit
    conv_lhs => rw [← Fin.snoc_init_self t, higherPapangelou_snoc]
    have hnot : t (Fin.last m) ∉ (PointConfig.empty.union (configOfTuple (Fin.init t))).pts := by
      simp only [PointConfig.empty_union, pts_configOfTuple, Set.mem_range]
      rintro ⟨i, hi⟩
      exact Fin.castSucc_ne_last i (ht hi)
    have hins : (configOfTuple (Fin.init t)).insertPt (t (Fin.last m)) =
        configOfTuple t := by
      ext y
      simp only [PointConfig.pts_insertPt, pts_configOfTuple]
      conv_rhs => rw [← Fin.snoc_init_self t, Fin.range_snoc]
    rw [ih, discretePapangelou_of_notMem P hnot, PointConfig.empty_union, hins,
      mul_comm (P {configOfTuple (Fin.init t)} / P {PointConfig.empty}),
      ENNReal.div_mul_div_cancel (hpos _) (measure_ne_top P _)]

/-- Betsch's local Janossy density `betschJanossy (discretePapangelou P) P Set.univ ω` equals
`P {ω}` unconditionally for any positive discrete probability measure `P`. -/
theorem betschJanossy_discretePapangelou_eq {V : Type*} [Finite V] [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V] (P : Measure (PointConfig V)) [IsProbabilityMeasure P]
    (hpos : ∀ ω : PointConfig V, P {ω} ≠ 0) (ω : PointConfig V) :
    betschJanossy (discretePapangelou P) P Set.univ ω = P {ω} := by
  classical
  have hfin : ω.pts.Finite := Set.toFinite _
  obtain ⟨m, ⟨e⟩⟩ := hfin.exists_equiv_fin
  let t : Fin m → V := fun i ↦ (e.symm i).1
  have ht : Function.Injective t := fun i j hij ↦ e.symm.injective (Subtype.ext hij)
  have hcfg : configOfTuple t = ω := by
    ext x
    simp only [pts_configOfTuple, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2, fun hx ↦ ⟨e ⟨x, hx⟩, by simp [t]⟩⟩
  rw [← hcfg, betschJanossy_univ_configOfTuple_of_cocycle (discretePapangelou P)
      (fun u v γ huv hu hv ↦ discretePapangelou_cocycle P hpos huv hu hv) P ht,
    higherPapangelou_discretePapangelou_empty P hpos m ht,
    show voidProbConfig P Set.univ = P {PointConfig.empty} by
      rw [voidProbConfig_def]; congr 1; ext η; simp [PointConfig.ext_iff]]
  exact ENNReal.div_mul_cancel (hpos _) (measure_ne_top P _)

/-- Prefix configuration of sites in `e : Fin k ≃ V` strictly before index `i` where `x` is
occupied (`true`). -/
def prefixConfig {V : Type*} [Finite V] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {k : ℕ} (e : Fin k ≃ V) (x : V → Bool) (i : Fin k) : PointConfig V :=
  (pointConfigBoolEquiv V).symm (fun v ↦ if e.symm v < i then x v else false)

/-- Defining equation for `prefixConfig`. -/
theorem prefixConfig_def {V : Type*} [Finite V] [MetricSpace V] [MeasurableSpace V]
    [BorelSpace V] {k : ℕ} (e : Fin k ≃ V) (x : V → Bool) (i : Fin k) :
    prefixConfig e x i =
      (pointConfigBoolEquiv V).symm (fun v ↦ if e.symm v < i then x v else false) := by rfl

/-- Exact unconditional sequential factorization and log-likelihood identity for a positive discrete
probability measure `P` along any site enumeration `e : Fin k ≃ V`, conditioning at step `i` on the
strict prefix `{e j | j < i, x (e j) = true}` and retaining `P {PointConfig.empty}`:
`log P {x} = ∑ i, 1{x(e i) = true} * log λ(e i; prefixConfig e x i) + log P {∅}`. -/
theorem sequential_likelihood_discretePapangelou {V : Type*} [Finite V] [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V] (P : Measure (PointConfig V)) [IsProbabilityMeasure P]
    (hpos : ∀ ω : PointConfig V, P {ω} ≠ 0) {k : ℕ} (e : Fin k ≃ V) (x : V → Bool) :
    P {(pointConfigBoolEquiv V).symm x} =
        (∏ i : Fin k, if x (e i) then discretePapangelou P (e i) (prefixConfig e x i) else 1) *
          P {PointConfig.empty} ∧
      Real.log (P {(pointConfigBoolEquiv V).symm x}).toReal =
        (∑ i : Fin k, if x (e i) then
            Real.log (discretePapangelou P (e i) (prefixConfig e x i)).toReal else 0) +
          Real.log (P {PointConfig.empty}).toReal := by
  let y : Fin (k + 1) → PointConfig V := fun j ↦
    (pointConfigBoolEquiv V).symm (fun v ↦ if (e.symm v : ℕ) < j.1 then x v else false)
  have hy0 : y 0 = PointConfig.empty := by
    ext v; simp [y]
  have hyk : y (Fin.last k) = (pointConfigBoolEquiv V).symm x := by
    ext v
    simp only [y, pts_pointConfigBoolEquiv_symm, mem_ofPred_eq, Fin.val_last]
    have hlt : (e.symm v : ℕ) < k := (e.symm v).isLt
    simp [hlt]
  have hstep (i : Fin k) :
      P {y i.succ} =
        (if x (e i) then discretePapangelou P (e i) (prefixConfig e x i) else 1) *
          P {y i.castSucc} := by
    have heq_pref : y i.castSucc = prefixConfig e x i := by
      ext v
      simp only [y, prefixConfig_def, pts_pointConfigBoolEquiv_symm, mem_ofPred_eq,
        Fin.val_castSucc, Fin.lt_def]
    by_cases hxi : x (e i) = true
    · have hnot : e i ∉ (prefixConfig e x i).pts := by
        simp [prefixConfig_def]
      have hins : (prefixConfig e x i).insertPt (e i) = y i.succ := by
        ext v
        simp only [PointConfig.pts_insertPt, prefixConfig_def, pts_pointConfigBoolEquiv_symm,
          mem_insert_iff, mem_ofPred_eq, y, Fin.val_succ, Fin.lt_def]
        by_cases hv : v = e i
        · subst hv
          simp [hxi]
        · have hne : (e.symm v : ℕ) ≠ i.1 := fun h ↦ hv (by
            have : e.symm v = i := Fin.ext h
            rw [← this, Equiv.apply_symm_apply])
          have hlt_iff : (e.symm v : ℕ) < i.1 + 1 ↔ (e.symm v : ℕ) < i.1 := by omega
          simp [hv, hlt_iff]
      rw [ite_eq_left hxi, heq_pref, discretePapangelou_of_notMem P hnot, hins,
        ENNReal.div_mul_cancel (hpos _) (measure_ne_top P _)]
    · have hfalse : x (e i) = false := Bool.eq_false_iff.mpr hxi
      have heq_y : y i.succ = y i.castSucc := by
        ext v
        simp only [y, pts_pointConfigBoolEquiv_symm, mem_ofPred_eq, Fin.val_succ, Fin.val_castSucc]
        by_cases hv : v = e i
        · subst hv; simp [hfalse]
        · have hne : (e.symm v : ℕ) ≠ i.1 := fun h ↦ hv (by
            have : e.symm v = i := Fin.ext h
            rw [← this, Equiv.apply_symm_apply])
          have hlt_iff : (e.symm v : ℕ) < i.1 + 1 ↔ (e.symm v : ℕ) < i.1 := by omega
          simp [hlt_iff]
      rw [ite_eq_right hxi, one_mul, heq_y]
  have hprod :
      (∏ i : Fin k, if x (e i) then discretePapangelou P (e i) (prefixConfig e x i) else 1) *
          P {y 0} = P {y (Fin.last k)} := by
    have hrec : ∀ m (hm : m ≤ k),
        (∏ i : Fin m, if x (e ⟨i.1, i.2.trans_le hm⟩) then
            discretePapangelou P (e ⟨i.1, i.2.trans_le hm⟩)
              (prefixConfig e x ⟨i.1, i.2.trans_le hm⟩) else 1) * P {y 0} =
          P {y ⟨m, Nat.lt_succ_of_le hm⟩} := by
      intro m
      induction m with
      | zero => intro hm; simp
      | succ m ih =>
        intro hm
        have hm' : m ≤ k := Nat.le_of_succ_le hm
        rw [Fin.prod_univ_castSucc, mul_assoc]
        have h1 :
            (if x (e ⟨(Fin.last m).1, (Fin.last m).isLt.trans_le hm⟩) then
                discretePapangelou P (e ⟨(Fin.last m).1, (Fin.last m).isLt.trans_le hm⟩)
                  (prefixConfig e x ⟨(Fin.last m).1, (Fin.last m).isLt.trans_le hm⟩) else 1) =
              (if x (e ⟨m, hm⟩) then
                discretePapangelou P (e ⟨m, hm⟩) (prefixConfig e x ⟨m, hm⟩) else 1) := rfl
        have h2 :
            (∏ i : Fin m,
                if x (e ⟨i.castSucc.1, i.castSucc.isLt.trans_le hm⟩) then
                  discretePapangelou P (e ⟨i.castSucc.1, i.castSucc.isLt.trans_le hm⟩)
                    (prefixConfig e x ⟨i.castSucc.1, i.castSucc.isLt.trans_le hm⟩)
                else 1) =
              ∏ i : Fin m,
                if x (e ⟨i.1, i.isLt.trans_le hm'⟩) then
                  discretePapangelou P (e ⟨i.1, i.isLt.trans_le hm'⟩)
                    (prefixConfig e x ⟨i.1, i.isLt.trans_le hm'⟩)
                else 1 := rfl
        rw [h1, h2]
        calc
          (∏ i : Fin m,
              if x (e ⟨i.1, i.isLt.trans_le hm'⟩) then
                discretePapangelou P (e ⟨i.1, i.isLt.trans_le hm'⟩)
                  (prefixConfig e x ⟨i.1, i.isLt.trans_le hm'⟩)
              else 1) *
            ((if x (e ⟨m, hm⟩) then
                discretePapangelou P (e ⟨m, hm⟩) (prefixConfig e x ⟨m, hm⟩)
              else 1) * P {y 0})
            = (if x (e ⟨m, hm⟩) then
                  discretePapangelou P (e ⟨m, hm⟩) (prefixConfig e x ⟨m, hm⟩)
                else 1) *
              ((∏ i : Fin m,
                  if x (e ⟨i.1, i.isLt.trans_le hm'⟩) then
                    discretePapangelou P (e ⟨i.1, i.isLt.trans_le hm'⟩)
                      (prefixConfig e x ⟨i.1, i.isLt.trans_le hm'⟩)
                  else 1) * P {y 0}) := by rw [mul_left_comm]
          _ = (if x (e ⟨m, hm⟩) then
                  discretePapangelou P (e ⟨m, hm⟩) (prefixConfig e x ⟨m, hm⟩)
                else 1) * P {y ⟨m, Nat.lt_succ_of_le hm'⟩} := by rw [ih hm']
          _ = P {y ⟨m + 1, Nat.lt_succ_of_le hm⟩} := (hstep ⟨m, hm⟩).symm
    have hfin := hrec k le_rfl
    have hlast : (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k :=
      Fin.ext rfl
    simpa [hlast] using hfin
  have hprob : P {(pointConfigBoolEquiv V).symm x} =
      (∏ i : Fin k, if x (e i) then discretePapangelou P (e i) (prefixConfig e x i) else 1) *
        P {PointConfig.empty} := by
    rw [← hy0, ← hyk, hprod]
  refine ⟨hprob, ?_⟩
  have hterm_pos (i : Fin k) :
      (if x (e i) then discretePapangelou P (e i) (prefixConfig e x i) else 1) ≠ 0 ∧
        (if x (e i) then discretePapangelou P (e i) (prefixConfig e x i) else 1) ≠ ⊤ := by
    by_cases hxi : x (e i) = true
    · rw [ite_eq_left hxi, discretePapangelou_of_notMem P (by simp [prefixConfig_def])]
      exact ⟨ENNReal.div_ne_zero.mpr ⟨hpos _, measure_ne_top P _⟩,
        ENNReal.div_ne_top (measure_ne_top P _) (hpos _)⟩
    · rw [ite_eq_right hxi]; simp
  have hprod_ne0 :
      (∏ i : Fin k,
          (if x (e i) then discretePapangelou P (e i) (prefixConfig e x i) else 1).toReal) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ ENNReal.toReal_ne_zero.mpr (hterm_pos i)
  have hE_ne0 : (P {PointConfig.empty}).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hpos _, measure_ne_top P _⟩
  rw [hprob, ENNReal.toReal_mul, ENNReal.toReal_prod, Real.log_mul hprod_ne0 hE_ne0,
    Real.log_prod (fun i _ ↦ ENNReal.toReal_ne_zero.mpr (hterm_pos i))]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x (e i) = true
  · simp [hxi]
  · simp [hxi]

end DiscreteJanossyAndGNZ

/-! ### Local characteristics and conditional odds -/

section LocalCharacteristics

/-- Event of configurations agreeing with `ω` on all sites except `i`. -/
def otherSitesMatch {V : Type*} (i : V) (ω : V → Bool) : Set (V → Bool) :=
  {η : V → Bool | ∀ j, j ≠ i → η j = ω j}

/-- Defining equation for `otherSitesMatch`. -/
theorem otherSitesMatch_def {V : Type*} (i : V) (ω : V → Bool) :
    otherSitesMatch i ω = {η : V → Bool | ∀ j, j ≠ i → η j = ω j} := by rfl

/-- `otherSitesMatch i ω` is the two-element set `{setCoord ω i true, setCoord ω i false}`. -/
theorem otherSitesMatch_eq_pair {V : Type*} (i : V) (ω : V → Bool) :
    otherSitesMatch i ω = ({setCoord ω i true, setCoord ω i false} : Set (V → Bool)) := by
  ext η
  simp only [otherSitesMatch_def, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h
    cases hη : η i
    · right; ext j
      by_cases hj : j = i
      · subst hj; simp [hη]
      · simp [setCoord_of_ne _ false hj, h j hj]
    · left; ext j
      by_cases hj : j = i
      · subst hj; simp [hη]
      · simp [setCoord_of_ne _ true hj, h j hj]
  · rintro (rfl | rfl) j hj
    · exact setCoord_of_ne ω true hj
    · exact setCoord_of_ne ω false hj

/-- Measure of `otherSitesMatch i ω` splits as `Q {setCoord ω i true} + Q {setCoord ω i false}`. -/
theorem measure_otherSitesMatch {V : Type*} (Q : Measure (V → Bool))
    [MeasurableSingletonClass (V → Bool)] (i : V) (ω : V → Bool) :
    Q (otherSitesMatch i ω) = Q {setCoord ω i true} + Q {setCoord ω i false} := by
  have hne : setCoord ω i true ≠ setCoord ω i false := fun h ↦ by
    have := congrFun h i
    simp at this
  rw [otherSitesMatch_eq_pair, ← Set.union_singleton, Set.union_comm,
    measure_union (Set.disjoint_singleton.mpr hne) (measurableSet_singleton _)]

/-- Local characteristic `π̃_i(b | ω_{-i}) = Q {setCoord ω i b} / Q (otherSitesMatch i ω)` of a
Boolean random field `Q`. -/
def localCharacteristic {V : Type*} (Q : Measure (V → Bool)) (i : V) (ω : V → Bool)
    (b : Bool) : ℝ≥0∞ :=
  Q {setCoord ω i b} / Q (otherSitesMatch i ω)

/-- Real-valued local characteristic `π̃_i(b | ω_{-i})`. -/
def localCharacteristicReal {V : Type*} (Q : Measure (V → Bool)) (i : V) (ω : V → Bool)
    (b : Bool) : ℝ :=
  (localCharacteristic Q i ω b).toReal

/-- Defining equation for `localCharacteristic`. -/
theorem localCharacteristic_def {V : Type*} (Q : Measure (V → Bool)) (i : V) (ω : V → Bool)
    (b : Bool) :
    localCharacteristic Q i ω b = Q {setCoord ω i b} / Q (otherSitesMatch i ω) := by rfl

/-- Defining equation for `localCharacteristicReal`. -/
theorem localCharacteristicReal_def {V : Type*} (Q : Measure (V → Bool)) (i : V) (ω : V → Bool)
    (b : Bool) :
    localCharacteristicReal Q i ω b = (localCharacteristic Q i ω b).toReal := by rfl

/-- The two local-characteristic probabilities at site `i` sum to `1`. -/
theorem localCharacteristic_true_add_false {V : Type*} [Finite V]
    (Q : Measure (V → Bool)) [IsFiniteMeasure Q] (i : V) (ω : V → Bool)
    (hpos : Q (otherSitesMatch i ω) ≠ 0) :
    localCharacteristic Q i ω true + localCharacteristic Q i ω false = 1 := by
  have hms : (MeasurableSpace.pi : MeasurableSpace (V → Bool)) = ⊤ :=
    measurableSpace_pi_bool_eq_top
  have : MeasurableSingletonClass (V → Bool) := ⟨fun _ ↦ by rw [hms]; trivial⟩
  rw [localCharacteristic_def, localCharacteristic_def, ← ENNReal.add_div,
    ← measure_otherSitesMatch, ENNReal.div_self hpos (measure_ne_top Q _)]

/-- Real-valued sum `π̃_i(1 | ω_{-i}) + π̃_i(0 | ω_{-i}) = 1`. -/
theorem localCharacteristicReal_true_add_false {V : Type*} [Finite V]
    (Q : Measure (V → Bool)) [IsFiniteMeasure Q] (i : V) (ω : V → Bool)
    (hpos : Q (otherSitesMatch i ω) ≠ 0) :
    localCharacteristicReal Q i ω true + localCharacteristicReal Q i ω false = 1 := by
  have h1 : localCharacteristic Q i ω true ≠ ⊤ :=
    ENNReal.div_ne_top (measure_ne_top Q _) hpos
  have h2 : localCharacteristic Q i ω false ≠ ⊤ :=
    ENNReal.div_ne_top (measure_ne_top Q _) hpos
  rw [localCharacteristicReal_def, localCharacteristicReal_def,
    ← ENNReal.toReal_add h1 h2, localCharacteristic_true_add_false Q i ω hpos, ENNReal.toReal_one]

/-- **Exact Papangelou-to-local-characteristic relation**: for
`P := Q.map (pointConfigBoolEquiv V).symm` and
`ω₀ := (pointConfigBoolEquiv V).symm (setCoord ω i false)`, `discretePapangelou P i ω₀` equals
the conditional odds ratio `π̃_i(1 | ω_{-i}) / π̃_i(0 | ω_{-i})`. -/
theorem discretePapangelou_eq_localCharacteristic_div {V : Type*} [Finite V] [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V] (Q : Measure (V → Bool)) [IsFiniteMeasure Q]
    (i : V) (ω : V → Bool) (h0 : Q {setCoord ω i false} ≠ 0) :
    let P := Q.map (pointConfigBoolEquiv V).symm
    let ω₀ := (pointConfigBoolEquiv V).symm (setCoord ω i false)
    discretePapangelou P i ω₀ =
      localCharacteristic Q i ω true / localCharacteristic Q i ω false ∧
      discretePapangelou P i ω₀ = Q {setCoord ω i true} / Q {setCoord ω i false} := by
  intro P ω₀
  have hms_pc : (instMeasurableSpacePointConfig V : MeasurableSpace (PointConfig V)) = ⊤ :=
    measurableSpace_pointConfig_eq_top
  have hms_bool : (MeasurableSpace.pi : MeasurableSpace (V → Bool)) = ⊤ :=
    measurableSpace_pi_bool_eq_top
  have : MeasurableSingletonClass (V → Bool) := ⟨fun _ ↦ by rw [hms_bool]; trivial⟩
  have hnot : i ∉ ω₀.pts := by simp [ω₀]
  have hins : ω₀.insertPt i = (pointConfigBoolEquiv V).symm (setCoord ω i true) := by
    rw [show ω₀ = (pointConfigBoolEquiv V).symm (setCoord ω i false) from rfl,
      ← pointConfigBoolEquiv_symm_setCoord_true, setCoord_idem]
  have hmap_sing (b : Bool) :
      P {(pointConfigBoolEquiv V).symm (setCoord ω i b)} = Q {setCoord ω i b} := by
    dsimp only [P]
    let e := (pointConfigBoolEquiv V).symm
    have hs_meas : MeasurableSet {e (setCoord ω i b)} := by
      have : ∀ s : Set (PointConfig V), MeasurableSet s := fun s ↦ by rw [hms_pc]; trivial
      exact this _
    rw [Measure.map_apply (pointConfigBoolEquiv V).symm.measurable hs_meas]
    congr 1; ext η
    simp [e, (pointConfigBoolEquiv V).symm.injective.eq_iff]
  have hlam : discretePapangelou P i ω₀ = Q {setCoord ω i true} / Q {setCoord ω i false} := by
    rw [discretePapangelou_of_notMem P hnot, hins, hmap_sing true, hmap_sing false]
  refine ⟨?_, hlam⟩
  have hM0 : Q (otherSitesMatch i ω) ≠ 0 := by
    rw [measure_otherSitesMatch]
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr h0) le_add_self)
  have hMtop : Q (otherSitesMatch i ω) ≠ ⊤ := measure_ne_top Q _
  rw [hlam, localCharacteristic_def, localCharacteristic_def,
    div_eq_mul_inv (Q {setCoord ω i true} / Q (otherSitesMatch i ω)),
    ENNReal.inv_div (Or.inl hMtop) (Or.inr h0)]
  simp only [div_eq_mul_inv]
  rw [mul_assoc (Q {setCoord ω i true}),
    ← mul_assoc (Q (otherSitesMatch i ω))⁻¹ (Q (otherSitesMatch i ω)),
    ENNReal.inv_mul_cancel hM0 hMtop, one_mul]

/-- Exact formula expressing `π̃_i(1 | ω_{-i})` and `π̃_i(0 | ω_{-i})` in terms of the Papangelou
intensity `λ = discretePapangelou P i ω₀`: `π̃_i(1 | ω_{-i}) = λ / (1 + λ)` and
`π̃_i(0 | ω_{-i}) = (1 + λ)⁻¹`. -/
theorem localCharacteristic_true_eq_div_one_add {V : Type*} [Finite V] [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V] (Q : Measure (V → Bool)) [IsFiniteMeasure Q]
    (i : V) (ω : V → Bool) (h0 : Q {setCoord ω i false} ≠ 0) :
    let P := Q.map (pointConfigBoolEquiv V).symm
    let ω₀ := (pointConfigBoolEquiv V).symm (setCoord ω i false)
    localCharacteristic Q i ω true =
        discretePapangelou P i ω₀ / (1 + discretePapangelou P i ω₀) ∧
      localCharacteristic Q i ω false = (1 + discretePapangelou P i ω₀)⁻¹ := by
  intro P ω₀
  have hms_bool : (MeasurableSpace.pi : MeasurableSpace (V → Bool)) = ⊤ :=
    measurableSpace_pi_bool_eq_top
  have : MeasurableSingletonClass (V → Bool) := ⟨fun _ ↦ by rw [hms_bool]; trivial⟩
  have hlam := (discretePapangelou_eq_localCharacteristic_div Q i ω h0).2
  have h0top : Q {setCoord ω i false} ≠ ⊤ := measure_ne_top Q _
  have h1top : Q {setCoord ω i true} ≠ ⊤ := measure_ne_top Q _
  have hsum_top : Q {setCoord ω i false} + Q {setCoord ω i true} ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨h0top, h1top⟩
  have hone_add :
      1 + discretePapangelou P i ω₀ =
        (Q {setCoord ω i false} + Q {setCoord ω i true}) / Q {setCoord ω i false} := by
    rw [hlam, ← ENNReal.div_self h0 h0top, ENNReal.add_div]
  rw [localCharacteristic_def, localCharacteristic_def, measure_otherSitesMatch, hone_add]
  refine ⟨?_, ?_⟩
  · rw [add_comm (Q {setCoord ω i true}), hlam,
      div_eq_mul_inv (Q {setCoord ω i true} / Q {setCoord ω i false}),
      ENNReal.inv_div (Or.inl h0top) (Or.inl h0)]
    simp only [div_eq_mul_inv]
    rw [mul_assoc (Q {setCoord ω i true}),
      ← mul_assoc (Q {setCoord ω i false})⁻¹ (Q {setCoord ω i false}),
      ENNReal.inv_mul_cancel h0 h0top, one_mul]
  · rw [add_comm (Q {setCoord ω i true}),
      ENNReal.inv_div (Or.inl h0top) (Or.inl h0)]

end LocalCharacteristics

/-! ### Finite Ising Gibbs measure specialization and Section 4 formalization notes -/

section IsingSpecialization

/-- Exact Hamiltonian difference upon flipping site `i` from `false` (`-1`) to `true` (`+1`) in
`isingHamiltonian J h`: `2 * h i + ∑ y ≠ i, (J i y + J y i) * s(ω_y)`. -/
theorem isingHamiltonian_setCoord_false_sub_true {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (h : V → ℝ) (i : V) (ω : V → Bool) :
    isingHamiltonian J h (setCoord ω i false) - isingHamiltonian J h (setCoord ω i true) =
      2 * h i + ∑ y ∈ Finset.univ.erase i, (J i y + J y i) * isingSpin (ω y) := by
  simp only [isingHamiltonian_def]
  have hlin :
      (∑ x : V, h x * isingSpin (setCoord ω i true x)) -
          (∑ x : V, h x * isingSpin (setCoord ω i false x)) =
        2 * h i := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest :
        ∑ x ∈ Finset.univ.erase i,
            (h x * isingSpin (setCoord ω i true x) - h x * isingSpin (setCoord ω i false x)) =
          0 := Finset.sum_eq_zero fun x hx ↦ by
      have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
      rw [setCoord_of_ne _ true hxi, setCoord_of_ne _ false hxi, sub_self]
    rw [hrest, add_zero, setCoord_same, setCoord_same, isingSpin_true, isingSpin_false]
    ring
  have hquad_split (b : Bool) :
      (∑ x : V, ∑ y : V, J x y * isingSpin (setCoord ω i b x) * isingSpin (setCoord ω i b y)) =
        J i i * isingSpin b * isingSpin b +
          (∑ y ∈ Finset.univ.erase i, J i y * isingSpin b * isingSpin (ω y)) +
          (∑ x ∈ Finset.univ.erase i, J x i * isingSpin (ω x) * isingSpin b) +
          ∑ x ∈ Finset.univ.erase i, ∑ y ∈ Finset.univ.erase i,
            J x y * isingSpin (ω x) * isingSpin (ω y) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrow_i :
        (∑ y : V, J i y * isingSpin (setCoord ω i b i) * isingSpin (setCoord ω i b y)) =
          J i i * isingSpin b * isingSpin b +
            ∑ y ∈ Finset.univ.erase i, J i y * isingSpin b * isingSpin (ω y) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), setCoord_same]
      congr 1
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [setCoord_of_ne _ b (Finset.mem_erase.mp hy).1]
    have hother :
        (∑ x ∈ Finset.univ.erase i,
            ∑ y : V, J x y * isingSpin (setCoord ω i b x) * isingSpin (setCoord ω i b y)) =
          (∑ x ∈ Finset.univ.erase i, J x i * isingSpin (ω x) * isingSpin b) +
            ∑ x ∈ Finset.univ.erase i, ∑ y ∈ Finset.univ.erase i,
              J x y * isingSpin (ω x) * isingSpin (ω y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), setCoord_same,
        setCoord_of_ne _ b hxi]
      congr 1
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [setCoord_of_ne _ b (Finset.mem_erase.mp hy).1]
    rw [hrow_i, hother]; ring
  have hquad :
      (1 / 2 : ℝ) *
          ((∑ x : V, ∑ y : V,
              J x y * isingSpin (setCoord ω i true x) * isingSpin (setCoord ω i true y)) -
            (∑ x : V, ∑ y : V,
              J x y * isingSpin (setCoord ω i false x) * isingSpin (setCoord ω i false y))) =
        ∑ y ∈ Finset.univ.erase i, (J i y + J y i) * isingSpin (ω y) := by
    rw [hquad_split true, hquad_split false, isingSpin_true, isingSpin_false]
    have hsum1 :
        (∑ y ∈ Finset.univ.erase i, J i y * 1 * isingSpin (ω y)) -
            (∑ y ∈ Finset.univ.erase i, J i y * (-1) * isingSpin (ω y)) =
          2 * ∑ y ∈ Finset.univ.erase i, J i y * isingSpin (ω y) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    have hsum2 :
        (∑ x ∈ Finset.univ.erase i, J x i * isingSpin (ω x) * 1) -
            (∑ x ∈ Finset.univ.erase i, J x i * isingSpin (ω x) * (-1)) =
          2 * ∑ y ∈ Finset.univ.erase i, J y i * isingSpin (ω y) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    have hdiff :
        (J i i * 1 * 1 + (∑ y ∈ Finset.univ.erase i, J i y * 1 * isingSpin (ω y)) +
            (∑ x ∈ Finset.univ.erase i, J x i * isingSpin (ω x) * 1) +
            ∑ x ∈ Finset.univ.erase i, ∑ y ∈ Finset.univ.erase i,
              J x y * isingSpin (ω x) * isingSpin (ω y)) -
          (J i i * (-1) * (-1) + (∑ y ∈ Finset.univ.erase i, J i y * (-1) * isingSpin (ω y)) +
            (∑ x ∈ Finset.univ.erase i, J x i * isingSpin (ω x) * (-1)) +
            ∑ x ∈ Finset.univ.erase i, ∑ y ∈ Finset.univ.erase i,
              J x y * isingSpin (ω x) * isingSpin (ω y)) =
          ((∑ y ∈ Finset.univ.erase i, J i y * 1 * isingSpin (ω y)) -
            (∑ y ∈ Finset.univ.erase i, J i y * (-1) * isingSpin (ω y))) +
          ((∑ x ∈ Finset.univ.erase i, J x i * isingSpin (ω x) * 1) -
            (∑ x ∈ Finset.univ.erase i, J x i * isingSpin (ω x) * (-1))) := by ring
    have hsum_add :
        (∑ y ∈ Finset.univ.erase i, J i y * isingSpin (ω y)) +
            (∑ y ∈ Finset.univ.erase i, J y i * isingSpin (ω y)) =
          ∑ y ∈ Finset.univ.erase i, (J i y + J y i) * isingSpin (ω y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hdiff, hsum1, hsum2, ← mul_add, ← mul_assoc,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul, hsum_add]
  linarith

/-- Exact real-valued Papangelou conditional intensity for the Ising Gibbs measure
`isingGibbsMeasure β J h`:
`λ(i; ω_{-i}) = exp(β * (2 * h i + ∑ y ≠ i, (J i y + J y i) * s(ω_y)))`. -/
theorem ising_discretePapangelou_real {V : Type*} [Fintype V] [DecidableEq V] [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (i : V) (ω : V → Bool) :
    let P := (isingGibbsMeasure β J h).map (pointConfigBoolEquiv V).symm
    let ω₀ := (pointConfigBoolEquiv V).symm (setCoord ω i false)
    (discretePapangelou P i ω₀).toReal =
      Real.exp (β * (2 * h i +
        ∑ y ∈ Finset.univ.erase i, (J i y + J y i) * isingSpin (ω y))) := by
  intro P ω₀
  have h0 : isingGibbsMeasure β J h {setCoord ω i false} ≠ 0 := by
    rw [isingGibbsMeasure_singleton]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr
      (div_pos (isingBoltzmannWeight_pos _ _ _ _) (isingPartition_pos _ _ _)))
  have hdiv := (discretePapangelou_eq_localCharacteristic_div (isingGibbsMeasure β J h) i ω h0).2
  rw [hdiv, ENNReal.toReal_div, ← measureReal_def, ← measureReal_def,
    isingGibbsMeasure_real_singleton, isingGibbsMeasure_real_singleton,
    div_div_div_cancel_right₀ (isingPartition_pos β J h).ne',
    isingBoltzmannWeight_def, isingBoltzmannWeight_def, ← Real.exp_sub,
    show -β * isingHamiltonian J h (setCoord ω i true) -
        (-β * isingHamiltonian J h (setCoord ω i false)) =
      β * (isingHamiltonian J h (setCoord ω i false) -
        isingHamiltonian J h (setCoord ω i true)) by ring,
    isingHamiltonian_setCoord_false_sub_true]

/-- Exact Ising local characteristic `π̃_i(1 | ω_{-i})`:
`π̃_i(1 | ω_{-i}) = Real.sigmoid (β * (2 * h i + ∑ y ≠ i, (J i y + J y i) * s(ω_y)))`. -/
theorem ising_localCharacteristicReal_true {V : Type*} [Fintype V] [DecidableEq V] [MetricSpace V]
    [MeasurableSpace V] [BorelSpace V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (i : V) (ω : V → Bool) :
    localCharacteristicReal (isingGibbsMeasure β J h) i ω true =
      Real.sigmoid (β * (2 * h i +
        ∑ y ∈ Finset.univ.erase i, (J i y + J y i) * isingSpin (ω y))) := by
  have h0 : isingGibbsMeasure β J h {setCoord ω i false} ≠ 0 := by
    rw [isingGibbsMeasure_singleton]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr
      (div_pos (isingBoltzmannWeight_pos _ _ _ _) (isingPartition_pos _ _ _)))
  have hloc := (localCharacteristic_true_eq_div_one_add (isingGibbsMeasure β J h) i ω h0).1
  set P := (isingGibbsMeasure β J h).map (pointConfigBoolEquiv V).symm
  set ω₀ := (pointConfigBoolEquiv V).symm (setCoord ω i false)
  set x : ℝ := β * (2 * h i + ∑ y ∈ Finset.univ.erase i, (J i y + J y i) * isingSpin (ω y))
  have hlam_real : (discretePapangelou P i ω₀).toReal = Real.exp x :=
    ising_discretePapangelou_real β J h i ω
  have hlam_ne_top : discretePapangelou P i ω₀ ≠ ⊤ := by
    rw [(discretePapangelou_eq_localCharacteristic_div (isingGibbsMeasure β J h) i ω h0).2]
    exact ENNReal.div_ne_top (measure_ne_top _ _) h0
  rw [localCharacteristicReal_def, hloc, ENNReal.toReal_div, ENNReal.toReal_add ENNReal.one_ne_top
    hlam_ne_top, ENNReal.toReal_one, hlam_real, Real.sigmoid_def, Real.exp_neg]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  field_simp; ring

/-- Symmetric-coupling specialization of `ising_localCharacteristicReal_true`: when `J.IsSymm`,
`π̃_i(1 | ω_{-i}) = Real.sigmoid (2 * β * (h i + ∑ y ≠ i, J i y * s(ω_y)))`. -/
theorem ising_localCharacteristicReal_true_symm {V : Type*} [Fintype V] [DecidableEq V]
    [MetricSpace V] [MeasurableSpace V] [BorelSpace V] (β : ℝ) {J : Matrix V V ℝ}
    (hJ : J.IsSymm) (h : V → ℝ) (i : V) (ω : V → Bool) :
    localCharacteristicReal (isingGibbsMeasure β J h) i ω true =
      Real.sigmoid (2 * β * (h i + ∑ y ∈ Finset.univ.erase i, J i y * isingSpin (ω y))) := by
  rw [ising_localCharacteristicReal_true]
  congr 1
  have hsum : ∑ y ∈ Finset.univ.erase i, (J i y + J y i) * isingSpin (ω y) =
      2 * ∑ y ∈ Finset.univ.erase i, J i y * isingSpin (ω y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hJ.apply y i]
    ring
  rw [hsum]; ring

/-- **Consolidated counterexamples on the `1`-site Ising Gibbs measure**: taking `V = {0} ⊆ ℝ`,
`β = 1`, `J = 0`, and field `h _ = Real.log 3 / 2` (so `P {true} = 3 / 4`, `P {false} = 1 / 4`,
and `λ(s₀; ∅) = 3`):
1. `Real.sigmoid (Real.log 3 / 2) = √3 / (1 + √3) ≠ 3 / 4` (showing the spin-flip factor `2`).
2. `π̃_i(1 | x_{-i}) ≠ λ` (`3 / 4 ≠ 3`) and `π̃_i(0 | x_{-i}) ≠ 1 - λ` (`1 / 4 ≠ -2`), whereas
   `λ / (1 + λ) = 3 / 4` and `(1 + λ)⁻¹ = 1 / 4`.
3. `IsEmptyIntensityGenFun` fails (`V(V) = 1 / 4 ≠ exp(-3)`), the sequential log-likelihood
   `log(3 / 4)` differs from `log(3 / 4) - 3 / 4`, and conditioning on `{s₀}` yields
   `discretePapangelou P_cfg s₀ {s₀} = 0`. -/
theorem ising_section4_counterexamples :
    let V := ↥({(0 : ℝ)} : Finset ℝ)
    let s₀ : V := ⟨0, Finset.mem_singleton_self 0⟩
    let Q : Measure (V → Bool) :=
      isingGibbsMeasure 1 (0 : Matrix V V ℝ) (fun _ ↦ Real.log 3 / 2)
    let P_cfg : Measure (PointConfig V) := Q.map (pointConfigBoolEquiv V).symm
    let lam0 : ℝ := (discretePapangelou P_cfg s₀ PointConfig.empty).toReal
    let θ₁ : ℝ := Real.log 3 / 2
    localCharacteristicReal Q s₀ (fun _ ↦ true) true = 3 / 4 ∧
      localCharacteristicReal Q s₀ (fun _ ↦ true) false = 1 / 4 ∧
      lam0 = 3 ∧
      Real.exp θ₁ / (1 + Real.exp θ₁) ≠ localCharacteristicReal Q s₀ (fun _ ↦ true) true ∧
      localCharacteristicReal Q s₀ (fun _ ↦ true) true ≠ lam0 ∧
      localCharacteristicReal Q s₀ (fun _ ↦ true) false ≠ 1 - lam0 ∧
      ¬ IsEmptyIntensityGenFun (Measure.count : Measure V) (discretePapangelou P_cfg) P_cfg ∧
      (voidProbConfig P_cfg Set.univ).toReal ≠
        Real.exp (-∑ u : V, (discretePapangelou P_cfg u PointConfig.empty).toReal) ∧
      Real.log (P_cfg {PointConfig.singleton s₀}).toReal ≠
        Real.log (localCharacteristicReal Q s₀ (fun _ ↦ true) true) -
          localCharacteristicReal Q s₀ (fun _ ↦ false) true ∧
      discretePapangelou P_cfg s₀ (PointConfig.singleton s₀) = 0 := by
  intro V s₀ Q P_cfg lam0 θ₁
  have hsub : ∀ v : V, v = s₀ := fun v ↦ Subtype.ext (Finset.mem_singleton.mp v.2)
  have hpi_true : localCharacteristicReal Q s₀ (fun _ ↦ true) true = 3 / 4 := by
    change localCharacteristicReal (isingGibbsMeasure 1 (0 : Matrix V V ℝ)
      (fun _ ↦ Real.log 3 / 2)) s₀ (fun _ ↦ true) true = 3 / 4
    rw [ising_localCharacteristicReal_true]
    have her : (Finset.univ.erase s₀ : Finset V) = ∅ := by
      ext v; simp [hsub v]
    rw [her, Finset.sum_empty, add_zero, one_mul,
      show 2 * (Real.log 3 / 2) = Real.log 3 by ring, Real.sigmoid_def, Real.exp_neg,
      Real.exp_log (by norm_num)]
    norm_num
  have hpi_false : localCharacteristicReal Q s₀ (fun _ ↦ true) false = 1 / 4 := by
    have hpos : Q (otherSitesMatch s₀ (fun _ ↦ true)) ≠ 0 := by
      rw [measure_otherSitesMatch]
      have h1 : 0 < Q {setCoord (fun _ ↦ true) s₀ true} := by
        dsimp only [Q]
        rw [isingGibbsMeasure_singleton]
        exact ENNReal.ofReal_pos.mpr (div_pos (isingBoltzmannWeight_pos _ _ _ _)
          (isingPartition_pos _ _ _))
      exact ne_of_gt (lt_of_lt_of_le h1 le_self_add)
    have hadd := localCharacteristicReal_true_add_false Q s₀ (fun _ ↦ true) hpos
    linarith
  have hpi_false_ctx : localCharacteristicReal Q s₀ (fun _ ↦ false) true = 3 / 4 := by
    have hcoord : otherSitesMatch s₀ (fun _ ↦ false) = otherSitesMatch s₀ (fun _ ↦ true) := by
      ext η
      simp only [otherSitesMatch_def, Set.mem_ofPred_eq]
      exact ⟨fun _ j hj ↦ absurd (hsub j) hj, fun _ j hj ↦ absurd (hsub j) hj⟩
    have hset : setCoord (fun _ : V ↦ false) s₀ true = setCoord (fun _ : V ↦ true) s₀ true := by
      ext v; rw [hsub v]; simp
    rw [localCharacteristicReal_def, localCharacteristic_def, hcoord, hset]
    exact hpi_true
  have hlam0 : lam0 = 3 := by
    have hpref : (pointConfigBoolEquiv V).symm (setCoord (fun _ ↦ true) s₀ false) =
        PointConfig.empty := by
      ext v; rw [hsub v]; simp
    have hval := ising_discretePapangelou_real (V := V) 1 0 (fun _ ↦ Real.log 3 / 2) s₀
      (fun _ ↦ true)
    dsimp only at hval
    rw [hpref] at hval
    have her : (Finset.univ.erase s₀ : Finset V) = ∅ := by ext v; simp [hsub v]
    rw [her, Finset.sum_empty, add_zero, one_mul,
      show 2 * (Real.log 3 / 2) = Real.log 3 by ring, Real.exp_log (by norm_num)] at hval
    exact hval
  have hsig_ne : Real.exp θ₁ / (1 + Real.exp θ₁) ≠ 3 / 4 := by
    intro heq
    have hpos_den : 0 < 1 + Real.exp θ₁ := by positivity
    have hcross : 4 * Real.exp θ₁ = 3 * (1 + Real.exp θ₁) := by
      field_simp at heq; linarith
    have hexp3 : Real.exp θ₁ = 3 := by linarith
    have hsq : Real.exp (2 * θ₁) = Real.exp θ₁ * Real.exp θ₁ := by
      rw [two_mul, Real.exp_add]
    have h2 : 2 * θ₁ = Real.log 3 := by dsimp only [θ₁]; ring
    rw [h2, Real.exp_log (by norm_num), hexp3] at hsq
    norm_num at hsq
  have hms_pc : (instMeasurableSpacePointConfig V : MeasurableSpace (PointConfig V)) = ⊤ :=
    measurableSpace_pointConfig_eq_top
  have hother : otherSitesMatch s₀ (fun _ ↦ true) = Set.univ := by
    ext η
    simp only [otherSitesMatch_def, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro j hj; exact absurd (hsub j) hj
  have hvoid_val : (voidProbConfig P_cfg Set.univ).toReal = 1 / 4 := by
    have hE : {ω : PointConfig V | ω.pts ∩ Set.univ = ∅} = {PointConfig.empty} := by
      ext ω; simp [PointConfig.ext_iff]
    have hpre : (pointConfigBoolEquiv V).symm ⁻¹' ({PointConfig.empty} : Set (PointConfig V)) =
        {setCoord (fun _ : V ↦ true) s₀ false} := by
      ext η
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hη
        ext v; rw [hsub v, setCoord_same]
        have := congrArg (fun ω : PointConfig V ↦ s₀ ∈ ω.pts) hη
        simpa using this
      · intro hη; subst hη; ext v; rw [hsub v]; simp
    have hq_empty : (Q {setCoord (fun _ : V ↦ true) s₀ false}).toReal = 1 / 4 := by
      have hq1 : Q Set.univ = 1 := measure_univ
      have hloc := hpi_false
      rw [localCharacteristicReal_def, localCharacteristic_def, hother, hq1, div_one] at hloc
      exact hloc
    dsimp only [P_cfg]
    let e := (pointConfigBoolEquiv V).symm
    have hE_meas : MeasurableSet ({PointConfig.empty} : Set (PointConfig V)) := by
      have : ∀ s : Set (PointConfig V), MeasurableSet s := fun s ↦ by rw [hms_pc]; trivial
      exact this _
    rw [voidProbConfig_def, hE,
      Measure.map_apply (pointConfigBoolEquiv V).symm.measurable hE_meas,
      hpre, hq_empty]
  have hvoid_ne : (voidProbConfig P_cfg Set.univ).toReal ≠
      Real.exp (-∑ u : V, (discretePapangelou P_cfg u PointConfig.empty).toReal) := by
    have hsum : ∑ u : V, (discretePapangelou P_cfg u PointConfig.empty).toReal = 3 := by
      rw [Finset.sum_eq_single s₀ (fun v _ hv ↦ absurd (hsub v) hv)
        (fun h ↦ absurd (Finset.mem_univ s₀) h)]
      exact hlam0
    rw [hvoid_val, hsum]
    intro heq
    have hexp_pos : 0 < Real.exp (3 : ℝ) := Real.exp_pos 3
    have hinv : Real.exp (-3 : ℝ) = (Real.exp 3)⁻¹ := Real.exp_neg 3
    have hexp3 : Real.exp (3 : ℝ) = 4 := by
      rw [hinv] at heq
      have hinv4 : (Real.exp 3)⁻¹ = (4 : ℝ)⁻¹ := by linarith
      exact inv_inj.mp hinv4
    have hlt := Real.add_one_lt_exp (by norm_num : (3 : ℝ) ≠ 0)
    linarith
  have hnot_conj : ¬ IsEmptyIntensityGenFun (Measure.count : Measure V)
      (discretePapangelou P_cfg) P_cfg := by
    intro hconj
    have : MeasurableSingletonClass V := inferInstance
    have hV := hconj.voidProbConfig_eq_of_isBounded (Set.finite_univ.isBounded) MeasurableSet.univ
    have hVreal := congrArg ENNReal.toReal hV
    have hnot_top :
        (∫⁻ u in Set.univ, discretePapangelou P_cfg u PointConfig.empty ∂Measure.count) ≠ ⊤ := by
      rw [setLIntegral_univ, lintegral_count]
      refine ne_of_lt (lt_of_eq_of_lt ?_ (by simp : (3 : ℝ≥0∞) < ⊤))
      rw [tsum_eq_single s₀ (fun v hv ↦ absurd (hsub v) hv)]
      have h3 : (discretePapangelou P_cfg s₀ PointConfig.empty).toReal = 3 := hlam0
      have hne_top : discretePapangelou P_cfg s₀ PointConfig.empty ≠ ⊤ := by
        intro ht
        rw [ht, ENNReal.toReal_top] at h3
        norm_num at h3
      rw [← ENNReal.ofReal_toReal hne_top, h3]
      norm_num
    rw [toReal_expNegENNReal hnot_top, setLIntegral_univ, lintegral_count,
      tsum_eq_single s₀ (fun v hv ↦ absurd (hsub v) hv)] at hVreal
    rw [← show ∑ u : V, (discretePapangelou P_cfg u PointConfig.empty).toReal =
        (discretePapangelou P_cfg s₀ PointConfig.empty).toReal by
      rw [Finset.sum_eq_single s₀ (fun v _ hv ↦ absurd (hsub v) hv)
        (fun h ↦ absurd (Finset.mem_univ s₀) h)]] at hVreal
    exact hvoid_ne hVreal
  have hsing_val : (P_cfg {PointConfig.singleton s₀}).toReal = 3 / 4 := by
    have hpre : (pointConfigBoolEquiv V).symm ⁻¹'
        ({PointConfig.singleton s₀} : Set (PointConfig V)) =
        {setCoord (fun _ : V ↦ true) s₀ true} := by
      ext η
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hη
        ext v; rw [hsub v, setCoord_same]
        have := congrArg (fun ω : PointConfig V ↦ s₀ ∈ ω.pts) hη
        simpa using this
      · intro hη; subst hη; ext v; rw [hsub v]; simp
    have hq_true : (Q {setCoord (fun _ : V ↦ true) s₀ true}).toReal = 3 / 4 := by
      have hloc := hpi_true
      rw [localCharacteristicReal_def, localCharacteristic_def, hother, measure_univ, div_one]
        at hloc
      exact hloc
    dsimp only [P_cfg]
    have hs_meas : MeasurableSet ({PointConfig.singleton s₀} : Set (PointConfig V)) := by
      have : ∀ s : Set (PointConfig V), MeasurableSet s := fun s ↦ by rw [hms_pc]; trivial
      exact this _
    rw [Measure.map_apply (pointConfigBoolEquiv V).symm.measurable hs_meas,
      hpre, hq_true]
  have hll_ne : Real.log (P_cfg {PointConfig.singleton s₀}).toReal ≠
      Real.log (localCharacteristicReal Q s₀ (fun _ ↦ true) true) -
        localCharacteristicReal Q s₀ (fun _ ↦ false) true := by
    rw [hsing_val, hpi_true, hpi_false_ctx]
    intro heq
    have : (3 / 4 : ℝ) = 0 := by linarith
    norm_num at this
  have hself0 : discretePapangelou P_cfg s₀ (PointConfig.singleton s₀) = 0 :=
    discretePapangelou_of_mem P_cfg (by simp [PointConfig.pts_singleton])
  refine ⟨hpi_true, hpi_false, hlam0, ?_, ?_, ?_, hnot_conj, hvoid_ne, hll_ne, hself0⟩
  · rwa [hpi_true]
  · rw [hpi_true, hlam0]; norm_num
  · rw [hpi_false, hlam0]; norm_num

end IsingSpecialization

end Papers.arxiv_2406_07075

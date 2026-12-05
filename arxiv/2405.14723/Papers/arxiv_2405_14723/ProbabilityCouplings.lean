module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, David Sivakoff, "Competing
   deterministic growth models in two dimensions", arXiv:2405.14723,
   https://arxiv.org/abs/2405.14723v1, DOI: https://doi.org/10.1214/25-ejp1424. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.ThinningSprinkling
public import Papers.arxiv_2405_14723.CausalLocality
public import TauCeti.Probability.Independence.DisjointBlocks

import TauCeti.Probability.Independence.InfinitePi

/-!
# Initial Product Measures, Symmetries, Two-Stage & Sprinkling Couplings, and Box Tools

This module formalizes the probabilistic layer for `arxiv-2405.14723` (*Competing deterministic
growth models in two dimensions*, Janko Gravner and David Sivakoff) on top of
`Papers.arxiv-2405.14723.CausalLocality` and `PaperLib.Probability.Percolation`:

1. **Initial configuration law and tie-breaking coin measure (`InitialMeasures`)**:
   - `siteColorLaw p q`: single-site law assigning probability `p` to `.blue`, `q` to `.red`, and
     `1 - p - q` to `.empty`.
   - `initConfigMeasure p q`: `Measure.infinitePi` i.i.d. product law on `ℤ × ℤ → SiteColor`.
   - `fairCoinProb`, `fairCoinMeasure`, `growthMeasure p q`: fair Bernoulli(1/2) tie-breaking
     coins and product measure `(initConfigMeasure p q).prod fairCoinMeasure`.
2. **Lattice symmetries & color-swap measure preservation (`MeasurePreservingSymmetries`)**:
   - Generic lattice bijection invariance (`measurePreserving_reindex_growthMeasure`), translation
     (`measurePreserving_translate_growthMeasure`), axis reflections
     (`measurePreserving_reflectX_growthMeasure`, `measurePreserving_reflectY_growthMeasure`),
     and color-swap duality (`measurePreserving_colorSwap_growthMeasure`) converting `growthMeasure`
     between `(p, q)` and `(q, p)`.
3. **Red-first and flipped-blue two-stage couplings (`RedFirstCouplings`)**:
   - `redFirstCombine` and `redFirstNoBlueCombine` (which is monotone in `(βR, ηB)` for
     `blue < empty < red`), exact pushforward identifications onto `growthMeasure p q`,
     upper-set properties of `eventuallyRed` / `¬ eventuallyBlue`, and direct Harris-FKG bridge
     lemmas.
4. **Blue-first two-stage and sprinkling couplings (`BlueFirstAndSprinklingCouplings`)**:
   - `blueFirstCombine`, exact pushforward identification onto `growthMeasure p q`, and the
     sprinkling coupling (`sprinklingCouplingMeasure`, `sprinklingGrowthMap`) using
     `ThinningSprinkling.sprinklingProb` with marginal identification onto `growthMeasure p₂ q` and
     independence of the sprinkled layer.
5. **General product-measure and Bernoulli box tools (`ProbabilityBoxTools`)**:
   - `prod_measureReal_exists_mem_ge`: finite-list first-hit lower bound for product measures.
   - `one_sub_pow_le_exp_neg`, `bernoulliHomMeasure_real_forall_false_le_exp`,
     `bernoulliHomMeasure_real_exists_true`, `bernoulliHomMeasure_real_exists_true_ge`, and
     disjoint-block independence (`bernoulliHomMeasure_iIndepFun_blocks`,
     `bernoulliHomMeasure_iIndepSet_of_disjoint`).
   - `exists_growthMeasure_nontrivial_witness`: non-vacuity witness showing strict `(0, 1)`
     probabilities under `growthMeasure (1 / 3) (1 / 3)` for `eventuallyBlue`, `eventuallyRed`,
     and `foreverEmpty`.

## Source correspondence

Corresponds to `main.tex`:
- Initial configuration distribution `(eq:initial state)` and fair tie-breaking coins (Section 1,
  lines 246-256): `siteColorLaw`, `initConfigMeasure`, `fairCoinMeasure`, `growthMeasure`.
- Color-swap duality `(p, q, r) ↔ (q, p, 1/r)` (Section 4, line 1212):
  `measurePreserving_colorSwap_growthMeasure`, `growthMeasure_real_eventuallyRed_eq_colorSwap`.
- Two-stage couplings (Section 2, lines 427-428; Section 3.3, lines 983, 1000-1008):
  `redFirstCombine`, `redFirstNoBlueCombine`, `blueFirstCombine`, `sprinklingCouplingMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_14723

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

section InitialMeasures

/-- Single-site initial law assigning `p` to `.blue`, `q` to `.red`, and `1 - p - q` to
`.empty`. -/
noncomputable def siteColorLaw (p q : ℝ) : Measure SiteColor :=
  ENNReal.ofReal p • Measure.dirac .blue + ENNReal.ofReal q • Measure.dirac .red +
    ENNReal.ofReal (1 - p - q) • Measure.dirac .empty

lemma siteColorLaw_def (p q : ℝ) :
    siteColorLaw p q = ENNReal.ofReal p • Measure.dirac .blue +
      ENNReal.ofReal q • Measure.dirac .red +
      ENNReal.ofReal (1 - p - q) • Measure.dirac .empty := rfl
@[simp] lemma siteColorLaw_blue (p q : ℝ) : siteColorLaw p q {.blue} = ENNReal.ofReal p := by
  simp [siteColorLaw_def]
@[simp] lemma siteColorLaw_red (p q : ℝ) : siteColorLaw p q {.red} = ENNReal.ofReal q := by
  simp [siteColorLaw_def]
@[simp] lemma siteColorLaw_empty (p q : ℝ) :
    siteColorLaw p q {.empty} = ENNReal.ofReal (1 - p - q) := by simp [siteColorLaw_def]

lemma ext_measure_siteColor {μ ν : Measure SiteColor} (hb : μ {.blue} = ν {.blue})
    (hr : μ {.red} = ν {.red}) (he : μ {.empty} = ν {.empty}) : μ = ν := by
  classical
  ext s _
  have hs : s = ⋃ c ∈ s.toFinset, ({c} : Set SiteColor) := by ext c; simp
  rw [hs, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun c _ ↦ measurableSet_singleton c),
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun c _ ↦ measurableSet_singleton c)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; cases c <;> simp [hb, hr, he]
lemma siteColorLaw_univ {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    siteColorLaw p q Set.univ = 1 := by
  rw [siteColorLaw_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp hq, ← ENNReal.ofReal_add (add_nonneg hp hq) (by linarith)]
  rw [show p + q + (1 - p - q) = 1 from by ring, ENNReal.ofReal_one]
lemma isProbabilityMeasure_siteColorLaw {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    IsProbabilityMeasure (siteColorLaw p q) := ⟨siteColorLaw_univ hp hq hpq⟩

/-- I.i.d. product measure on `ℤ × ℤ → SiteColor` with single-site marginals `siteColorLaw p q`. -/
noncomputable def initConfigMeasure (p q : ℝ) : Measure (ℤ × ℤ → SiteColor) :=
  Measure.infinitePi fun _ ↦ siteColorLaw p q
lemma initConfigMeasure_def (p q : ℝ) :
    initConfigMeasure p q = Measure.infinitePi fun _ ↦ siteColorLaw p q := rfl
lemma isProbabilityMeasure_initConfigMeasure {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) : IsProbabilityMeasure (initConfigMeasure p q) := by
  have := isProbabilityMeasure_siteColorLaw hp hq hpq; rw [initConfigMeasure_def]; infer_instance

/-- Fair coin parameter `1 / 2` in `unitInterval`. -/
noncomputable def fairCoinProb : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
lemma fairCoinProb_def : fairCoinProb = ⟨1 / 2, by norm_num, by norm_num⟩ := rfl
@[simp] lemma coe_fairCoinProb : (fairCoinProb : ℝ) = 1 / 2 := rfl
@[simp] lemma symm_fairCoinProb : unitInterval.symm fairCoinProb = fairCoinProb := by
  ext; norm_num [unitInterval.coe_symm_eq]

/-- Independent fair Bernoulli(1/2) tie-breaking coin flips on `ℤ × ℤ`. -/
noncomputable def fairCoinMeasure : Measure (ℤ × ℤ → Bool) :=
  bernoulliHomMeasure (ℤ × ℤ) fairCoinProb
lemma fairCoinMeasure_def : fairCoinMeasure = bernoulliHomMeasure (ℤ × ℤ) fairCoinProb := rfl
instance instIsProbabilityMeasureFairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  rw [fairCoinMeasure_def]; infer_instance

/-- Joint product probability measure `(initConfigMeasure p q).prod fairCoinMeasure` on initial
configurations and tie-breaking coins. -/
noncomputable def growthMeasure (p q : ℝ) :
    Measure ((ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool)) :=
  (initConfigMeasure p q).prod fairCoinMeasure
lemma growthMeasure_def (p q : ℝ) :
    growthMeasure p q = (initConfigMeasure p q).prod fairCoinMeasure := rfl
lemma isProbabilityMeasure_growthMeasure {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    IsProbabilityMeasure (growthMeasure p q) := by
  have := isProbabilityMeasure_initConfigMeasure hp hq hpq; rw [growthMeasure_def]; infer_instance

end InitialMeasures

section MeasurePreservingSymmetries

private lemma map_reindex_initConfigMeasure {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) :
    (initConfigMeasure p q).map (fun ω z ↦ ω (e z)) = initConfigMeasure p q := by
  have := isProbabilityMeasure_siteColorLaw hp hq hpq; rw [initConfigMeasure_def]
  have heq : (fun ω : ℤ × ℤ → SiteColor ↦ fun z ↦ ω (e z)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ SiteColor) e.symm) := by
    ext ω z; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [heq]; exact Measure.infinitePi_map_piCongrLeft (fun _ ↦ siteColorLaw p q) e.symm

private lemma map_reindex_fairCoinMeasure (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) :
    fairCoinMeasure.map (fun coin z ↦ coin (e z)) = fairCoinMeasure := by
  rw [fairCoinMeasure_def, bernoulliHomMeasure_def]
  have heq : (fun coin : ℤ × ℤ → Bool ↦ fun z ↦ coin (e z)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e.symm) := by
    ext coin z; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [heq]; exact map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ fairCoinProb) e.symm

/-- Reindexing lattice coordinates along any bijection `e : (ℤ × ℤ) ≃ (ℤ × ℤ)` preserves
`growthMeasure p q`. -/
theorem measurePreserving_reindex_growthMeasure {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) :
    MeasurePreserving (fun u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) ↦
        (fun z ↦ u.1 (e z), fun z ↦ u.2 (e z)))
      (growthMeasure p q) (growthMeasure p q) := by
  have := isProbabilityMeasure_initConfigMeasure hp hq hpq
  have h1 : MeasurePreserving (fun ω : ℤ × ℤ → SiteColor ↦ fun z ↦ ω (e z))
      (initConfigMeasure p q) (initConfigMeasure p q) :=
    ⟨measurable_pi_iff.mpr fun z ↦ measurable_pi_apply (e z),
      map_reindex_initConfigMeasure hp hq hpq e⟩
  have h2 : MeasurePreserving (fun coin : ℤ × ℤ → Bool ↦ fun z ↦ coin (e z))
      fairCoinMeasure fairCoinMeasure :=
    ⟨measurable_pi_iff.mpr fun z ↦ measurable_pi_apply (e z), map_reindex_fairCoinMeasure e⟩
  rw [growthMeasure_def]; exact h1.prod h2

lemma measurePreserving_translate_growthMeasure {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) (v : ℤ × ℤ) :
    MeasurePreserving (fun u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) ↦
        (fun z ↦ u.1 (z + v), fun z ↦ u.2 (z + v)))
      (growthMeasure p q) (growthMeasure p q) :=
  measurePreserving_reindex_growthMeasure hp hq hpq (Equiv.addRight v)
lemma measurePreserving_reflectX_growthMeasure {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) :
    MeasurePreserving (fun u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) ↦
        (fun z ↦ u.1 (reflectX z), fun z ↦ u.2 (reflectX z)))
      (growthMeasure p q) (growthMeasure p q) :=
  measurePreserving_reindex_growthMeasure hp hq hpq
    ⟨reflectX, reflectX, reflectX_reflectX, reflectX_reflectX⟩
lemma measurePreserving_reflectY_growthMeasure {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) :
    MeasurePreserving (fun u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) ↦
        (fun z ↦ u.1 (reflectY z), fun z ↦ u.2 (reflectY z)))
      (growthMeasure p q) (growthMeasure p q) :=
  measurePreserving_reindex_growthMeasure hp hq hpq
    ⟨reflectY, reflectY, reflectY_reflectY, reflectY_reflectY⟩

private lemma measureReal_preimage_eq_of_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {A : Set α} {B : Set β} (hB : MeasurableSet B) (hpre : f ⁻¹' B = A) :
    μ.real A = ν.real B := by rw [← hpre, hmp.measureReal_preimage hB.nullMeasurableSet]

lemma growthMeasure_real_eventuallyBlue_translate (B R : Finset (ℤ × ℤ)) {r p q : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (x : ℤ × ℤ) :
    (growthMeasure p q).real {u | eventuallyBlue B R r u.1 u.2 x} =
      (growthMeasure p q).real {u | eventuallyBlue B R r u.1 u.2 (0, 0)} :=
  measureReal_preimage_eq_of_mp (measurePreserving_translate_growthMeasure hp hq hpq x)
    (measurableSet_eventuallyBlue B R hr (0, 0))
    (by ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, eventuallyBlue_translate_iff,
      show (0, 0) + x = x from by ext <;> simp])
lemma growthMeasure_real_eventuallyRed_translate (B R : Finset (ℤ × ℤ)) {r p q : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (x : ℤ × ℤ) :
    (growthMeasure p q).real {u | eventuallyRed B R r u.1 u.2 x} =
      (growthMeasure p q).real {u | eventuallyRed B R r u.1 u.2 (0, 0)} :=
  measureReal_preimage_eq_of_mp (measurePreserving_translate_growthMeasure hp hq hpq x)
    (measurableSet_eventuallyRed B R hr (0, 0))
    (by ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, eventuallyRed_translate_iff,
      show (0, 0) + x = x from by ext <;> simp])
lemma growthMeasure_real_foreverEmpty_translate (B R : Finset (ℤ × ℤ)) {r p q : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (x : ℤ × ℤ) :
    (growthMeasure p q).real {u | foreverEmpty B R r u.1 u.2 x} =
      (growthMeasure p q).real {u | foreverEmpty B R r u.1 u.2 (0, 0)} :=
  measureReal_preimage_eq_of_mp (measurePreserving_translate_growthMeasure hp hq hpq x)
    (measurableSet_foreverEmpty B R hr (0, 0))
    (by ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, foreverEmpty_translate_iff,
      show (0, 0) + x = x from by ext <;> simp])
lemma growthMeasure_real_eventuallyBlue_reflectX (B R : Finset (ℤ × ℤ)) {r p q : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (x : ℤ × ℤ) :
    (growthMeasure p q).real {u | eventuallyBlue (B.image reflectX) (R.image reflectX) r
        u.1 u.2 (reflectX x)} =
      (growthMeasure p q).real {u | eventuallyBlue B R r u.1 u.2 x} :=
  (measureReal_preimage_eq_of_mp (measurePreserving_reflectX_growthMeasure hp hq hpq)
    (measurableSet_eventuallyBlue (B.image reflectX) (R.image reflectX) hr (reflectX x))
    (by ext u; simp [eventuallyBlue_reflectX_iff])).symm
lemma growthMeasure_real_eventuallyRed_reflectX (B R : Finset (ℤ × ℤ)) {r p q : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (x : ℤ × ℤ) :
    (growthMeasure p q).real {u | eventuallyRed (B.image reflectX) (R.image reflectX) r
        u.1 u.2 (reflectX x)} =
      (growthMeasure p q).real {u | eventuallyRed B R r u.1 u.2 x} :=
  (measureReal_preimage_eq_of_mp (measurePreserving_reflectX_growthMeasure hp hq hpq)
    (measurableSet_eventuallyRed (B.image reflectX) (R.image reflectX) hr (reflectX x))
    (by ext u; simp [eventuallyRed_reflectX_iff])).symm
lemma growthMeasure_real_eventuallyBlue_reflectY (B R : Finset (ℤ × ℤ)) {r p q : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (x : ℤ × ℤ) :
    (growthMeasure p q).real {u | eventuallyBlue (B.image reflectY) (R.image reflectY) r
        u.1 u.2 (reflectY x)} =
      (growthMeasure p q).real {u | eventuallyBlue B R r u.1 u.2 x} :=
  (measureReal_preimage_eq_of_mp (measurePreserving_reflectY_growthMeasure hp hq hpq)
    (measurableSet_eventuallyBlue (B.image reflectY) (R.image reflectY) hr (reflectY x))
    (by ext u; simp [eventuallyBlue_reflectY_iff])).symm
lemma growthMeasure_real_eventuallyRed_reflectY (B R : Finset (ℤ × ℤ)) {r p q : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (x : ℤ × ℤ) :
    (growthMeasure p q).real {u | eventuallyRed (B.image reflectY) (R.image reflectY) r
        u.1 u.2 (reflectY x)} =
      (growthMeasure p q).real {u | eventuallyRed B R r u.1 u.2 x} :=
  (measureReal_preimage_eq_of_mp (measurePreserving_reflectY_growthMeasure hp hq hpq)
    (measurableSet_eventuallyRed (B.image reflectY) (R.image reflectY) hr (reflectY x))
    (by ext u; simp [eventuallyRed_reflectY_iff])).symm

private lemma map_swap_siteColorLaw {p q : ℝ} :
    (siteColorLaw p q).map SiteColor.swap = siteColorLaw q p := by
  refine ext_measure_siteColor ?_ ?_ ?_
  · rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton SiteColor.blue),
      show SiteColor.swap ⁻¹' {.blue} = {.red} from by ext c; cases c <;> simp]; simp
  · rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton SiteColor.red),
      show SiteColor.swap ⁻¹' {.red} = {.blue} from by ext c; cases c <;> simp]; simp
  · rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton SiteColor.empty),
      show SiteColor.swap ⁻¹' {.empty} = {.empty} from by ext c; cases c <;> simp]
    simp [sub_sub, add_comm]

/-- Color-swapping coordinates, site colors, and tie-breaking coins sends `growthMeasure p q`
measure-preservingly to `growthMeasure q p`. -/
theorem measurePreserving_colorSwap_growthMeasure {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) :
    MeasurePreserving (fun u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) ↦
        (fun z ↦ (u.1 z.swap).swap, fun z ↦ !u.2 z.swap))
      (growthMeasure p q) (growthMeasure q p) := by
  have := isProbabilityMeasure_siteColorLaw hp hq hpq
  have := isProbabilityMeasure_initConfigMeasure hp hq hpq
  have hm_cfg : Measurable (fun ω : ℤ × ℤ → SiteColor ↦ fun z : ℤ × ℤ ↦ (ω z.swap).swap) :=
    measurable_pi_iff.mpr fun z ↦
      (measurable_of_countable SiteColor.swap).comp (measurable_pi_apply z.swap)
  have hm_coin : Measurable (fun coin : ℤ × ℤ → Bool ↦ fun z : ℤ × ℤ ↦ !coin z.swap) :=
    measurable_pi_iff.mpr fun z ↦
      (measurable_of_countable Bool.not).comp (measurable_pi_apply z.swap)
  have hcfg : (initConfigMeasure p q).map (fun ω z ↦ (ω z.swap).swap) = initConfigMeasure q p := by
    have hm_sw : Measurable (fun ω : ℤ × ℤ → SiteColor ↦ fun z ↦ (ω z).swap) :=
      measurable_pi_iff.mpr fun z ↦
        (measurable_of_countable SiteColor.swap).comp (measurable_pi_apply z)
    have hm_re : Measurable (fun ω : ℤ × ℤ → SiteColor ↦ fun z : ℤ × ℤ ↦ ω z.swap) :=
      measurable_pi_iff.mpr fun z ↦ measurable_pi_apply z.swap
    rw [show (fun ω : ℤ × ℤ → SiteColor ↦ fun z : ℤ × ℤ ↦ (ω z.swap).swap) =
        (fun ω z ↦ (ω z).swap) ∘ (fun ω z ↦ ω z.swap) from rfl,
      ← Measure.map_map hm_sw hm_re,
      show (fun ω : ℤ × ℤ → SiteColor ↦ fun z : ℤ × ℤ ↦ ω z.swap) =
        fun ω z ↦ ω (Equiv.prodComm ℤ ℤ z) from rfl,
      map_reindex_initConfigMeasure hp hq hpq (Equiv.prodComm ℤ ℤ), initConfigMeasure_def,
      initConfigMeasure_def, Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_countable _)]
    congr 1; funext _; exact map_swap_siteColorLaw
  have hcoin : fairCoinMeasure.map (fun coin z ↦ !coin z.swap) = fairCoinMeasure := by
    have hm_re : Measurable (fun coin : ℤ × ℤ → Bool ↦ fun z : ℤ × ℤ ↦ coin z.swap) :=
      measurable_pi_iff.mpr fun z ↦ measurable_pi_apply z.swap
    rw [show (fun coin : ℤ × ℤ → Bool ↦ fun z : ℤ × ℤ ↦ !coin z.swap) =
        flipConfig ∘ (fun coin z ↦ coin z.swap) from by ext; simp [flipConfig_apply],
      ← Measure.map_map measurable_flipConfig hm_re,
      show (fun coin : ℤ × ℤ → Bool ↦ fun z : ℤ × ℤ ↦ coin z.swap) =
        fun coin z ↦ coin (Equiv.prodComm ℤ ℤ z) from rfl,
      map_reindex_fairCoinMeasure (Equiv.prodComm ℤ ℤ), fairCoinMeasure_def,
      map_flipConfig_bernoulliHomMeasure, symm_fairCoinProb]
  rw [growthMeasure_def]
  exact (⟨hm_cfg, hcfg⟩ : MeasurePreserving _ _ _).prod ⟨hm_coin, hcoin⟩

lemma growthMeasure_real_eventuallyRed_eq_colorSwap (B R : Finset (ℤ × ℤ)) {r p q : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (x : ℤ × ℤ) :
    (growthMeasure p q).real {u | eventuallyRed B R r u.1 u.2 x} =
      (growthMeasure q p).real {u | eventuallyBlue (R.image Prod.swap) (B.image Prod.swap)
        (1 / r) u.1 u.2 x.swap} :=
  measureReal_preimage_eq_of_mp (measurePreserving_colorSwap_growthMeasure hp hq hpq)
    (measurableSet_eventuallyBlue _ _ (one_div_pos.mpr hr) x.swap)
    (by ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      ← eventuallyRed_iff_eventuallyBlue_colorSwap hr])
lemma growthMeasure_real_eventuallyBlue_eq_colorSwap (B R : Finset (ℤ × ℤ)) {r p q : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (x : ℤ × ℤ) :
    (growthMeasure p q).real {u | eventuallyBlue B R r u.1 u.2 x} =
      (growthMeasure q p).real {u | eventuallyRed (R.image Prod.swap) (B.image Prod.swap)
        (1 / r) u.1 u.2 x.swap} :=
  measureReal_preimage_eq_of_mp (measurePreserving_colorSwap_growthMeasure hp hq hpq)
    (measurableSet_eventuallyRed _ _ (one_div_pos.mpr hr) x.swap)
    (by ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      ← eventuallyBlue_iff_eventuallyRed_colorSwap hr])
lemma growthMeasure_real_foreverEmpty_eq_colorSwap (B R : Finset (ℤ × ℤ)) {r p q : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (x : ℤ × ℤ) :
    (growthMeasure p q).real {u | foreverEmpty B R r u.1 u.2 x} =
      (growthMeasure q p).real {u | foreverEmpty (R.image Prod.swap) (B.image Prod.swap)
        (1 / r) u.1 u.2 x.swap} :=
  measureReal_preimage_eq_of_mp (measurePreserving_colorSwap_growthMeasure hp hq hpq)
    (measurableSet_foreverEmpty _ _ (one_div_pos.mpr hr) x.swap)
    (by ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      ← foreverEmpty_iff_foreverEmpty_colorSwap hr])

end MeasurePreservingSymmetries

section TwoStageInfrastructure

private lemma map_sumConfigEquiv_infinitePi {ι : Type*} (μ ν : ι → Measure Bool)
    [hμ : ∀ i, IsProbabilityMeasure (μ i)] [hν : ∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi (Sum.elim μ ν)).map
        (fun ω : ι ⊕ ι → Bool ↦ (fun i ↦ ω (Sum.inl i), fun i ↦ ω (Sum.inr i))) =
      (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  have hprob : ∀ x : ι ⊕ ι, IsProbabilityMeasure (Sum.elim μ ν x) := fun x ↦ by
    cases x with
    | inl i => exact hμ i
    | inr i => exact hν i
  have hdisj : Disjoint (Set.range (Sum.inl : ι → ι ⊕ ι)) (Set.range (Sum.inr : ι → ι ⊕ ι)) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  rw [TauCeti.Probability.infinitePi_map_pair_comp (Sum.elim μ ν) Sum.inr_injective hdisj,
    Measure.map_infinitePi_infinitePi_of_inj Sum.inl_injective]
  rfl

private lemma map_pairBool_infinitePi (μ ν : Measure Bool)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Measure.infinitePi (fun b : Bool ↦ if b then ν else μ)).map
        (fun f : Bool → Bool ↦ (f false, f true)) = μ.prod ν := by
  have hprob : ∀ b : Bool, IsProbabilityMeasure (if b then ν else μ) := fun b ↦ by
    cases b <;> infer_instance
  have hm : Measurable (fun f : Bool → Bool ↦ (f false, f true)) :=
    (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hm (hs.prod ht)]
  have hpre : (fun f : Bool → Bool ↦ (f false, f true)) ⁻¹' (s ×ˢ t) =
      ((Finset.univ : Finset Bool) : Set Bool).pi (fun b ↦ if b then t else s) := by
    ext f; simp [and_comm]
  rw [hpre, Measure.infinitePi_pi _ (fun b _ ↦ by cases b <;> assumption), Fintype.prod_bool]
  simp [mul_comm]

private lemma prod_infinitePi_eq_map_unzip {ι : Type*} (μ ν : ι → Measure Bool)
    [hμ : ∀ i, IsProbabilityMeasure (μ i)] [hν : ∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi μ).prod (Measure.infinitePi ν) =
      (Measure.infinitePi fun i ↦ (μ i).prod (ν i)).map
        (fun z : ι → Bool × Bool ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)) := by
  let eProd : (ι × Bool) ≃ (ι ⊕ ι) :=
    { toFun := fun p ↦ if p.2 then Sum.inr p.1 else Sum.inl p.1
      invFun := Sum.elim (fun i ↦ (i, false)) (fun i ↦ (i, true))
      left_inv := fun ⟨i, c⟩ ↦ by cases c <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  let μ₂ : ι → Bool → Measure Bool := fun i c ↦ if c then ν i else μ i
  have hprob₂ : ∀ i c, IsProbabilityMeasure (μ₂ i c) := fun i c ↦ by
    cases c with | false => exact hμ i | true => exact hν i
  have hprobSum : ∀ x : ι ⊕ ι, IsProbabilityMeasure (Sum.elim μ ν x) := fun x ↦ by
    cases x with | inl i => exact hμ i | inr i => exact hν i
  have hsum_eq : Measure.infinitePi (Sum.elim μ ν) =
      (Measure.infinitePi fun p : ι × Bool ↦ μ₂ p.1 p.2).map
        (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) eProd) := by
    rw [← Measure.infinitePi_map_piCongrLeft (Sum.elim μ ν) eProd]
    congr 2 with ⟨i, c⟩; cases c <;> rfl
  have hm_sum : Measurable
      (fun ω : ι ⊕ ι → Bool ↦ (fun i ↦ ω (Sum.inl i), fun i ↦ ω (Sum.inr i))) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inl i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inr i))
  have hm_unzip : Measurable (fun z : ι → Bool × Bool ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  have hm_pair : Measurable (fun g : ι → Bool → Bool ↦ fun i ↦ (g i false, g i true)) :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply false).comp (measurable_pi_apply i)).prodMk
        ((measurable_pi_apply true).comp (measurable_pi_apply i))
  have hpair_eq : (Measure.infinitePi fun i ↦ Measure.infinitePi (μ₂ i)).map
        (fun g : ι → Bool → Bool ↦ fun i ↦ (g i false, g i true)) =
      Measure.infinitePi fun i ↦ (μ i).prod (ν i) := by
    rw [Measure.infinitePi_map_pi _ (f := fun _ (f : Bool → Bool) ↦ (f false, f true))
      (fun _ ↦ (measurable_pi_apply false).prodMk (measurable_pi_apply true))]
    congr 1; funext i; exact map_pairBool_infinitePi (μ i) (ν i)
  rw [← map_sumConfigEquiv_infinitePi μ ν, hsum_eq,
    Measure.map_map hm_sum (MeasurableEquiv.measurable _), ← hpair_eq,
    ← Measure.infinitePi_map_curry μ₂, Measure.map_map hm_unzip hm_pair,
    Measure.map_map (hm_unzip.comp hm_pair) (MeasurableEquiv.measurable _)]
  congr 1

private lemma prod_bernoulliHomMeasure_eq_map_unzip {ι : Type*} (a b : unitInterval) :
    (bernoulliHomMeasure ι a).prod (bernoulliHomMeasure ι b) =
      (Measure.infinitePi fun _ : ι ↦
          (bernoulliMeasure true false a).prod (bernoulliMeasure true false b)).map
        (fun z : ι → Bool × Bool ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)) := by
  rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
    bernoulliProdMeasure_def]
  exact prod_infinitePi_eq_map_unzip (fun _ ↦ bernoulliMeasure true false a)
    (fun _ ↦ bernoulliMeasure true false b)

private lemma measurable_combine {α : Type*} [MeasurableSpace α] (f : Bool × Bool → α) :
    Measurable (fun u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) ↦ fun z ↦ f (u.1 z, u.2 z)) :=
  measurable_pi_iff.mpr fun z ↦ (measurable_of_countable f).comp
    (((measurable_pi_apply z).comp measurable_fst).prodMk
      ((measurable_pi_apply z).comp measurable_snd))

private lemma map_combine_prod_bernoulliHomMeasure (f : Bool × Bool → SiteColor)
    (a b : unitInterval) {p q : ℝ}
    (hf : ((bernoulliMeasure true false a).prod (bernoulliMeasure true false b)).map f =
      siteColorLaw p q) :
    ((bernoulliHomMeasure (ℤ × ℤ) a).prod (bernoulliHomMeasure (ℤ × ℤ) b)).map
        (fun u z ↦ f (u.1 z, u.2 z)) = initConfigMeasure p q := by
  have hm_unzip : Measurable
      (fun w : (ℤ × ℤ) → Bool × Bool ↦ (fun z ↦ (w z).1, fun z ↦ (w z).2)) :=
    (measurable_pi_iff.mpr fun z ↦ measurable_fst.comp (measurable_pi_apply z)).prodMk
      (measurable_pi_iff.mpr fun z ↦ measurable_snd.comp (measurable_pi_apply z))
  rw [prod_bernoulliHomMeasure_eq_map_unzip a b, Measure.map_map (measurable_combine f) hm_unzip]
  have hcomp : (fun u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) ↦ fun z ↦ f (u.1 z, u.2 z)) ∘
      (fun w : (ℤ × ℤ) → Bool × Bool ↦ (fun z ↦ (w z).1, fun z ↦ (w z).2)) =
      fun w z ↦ f (w z) := rfl
  rw [hcomp, Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_countable f), initConfigMeasure_def]
  congr 1; funext _; exact hf

private lemma map_prod_combine_eq_growthMeasure (f : Bool × Bool → SiteColor)
    (a b : unitInterval) {p q : ℝ}
    (hf : ((bernoulliMeasure true false a).prod (bernoulliMeasure true false b)).map f =
      siteColorLaw p q) :
    (((bernoulliHomMeasure (ℤ × ℤ) a).prod (bernoulliHomMeasure (ℤ × ℤ) b)).prod
        fairCoinMeasure).map
        (fun w : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Bool) ↦
          ((fun z ↦ f (w.1.1 z, w.1.2 z)), w.2)) = growthMeasure p q := by
  have hcomp : (fun w : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Bool) ↦
        ((fun z ↦ f (w.1.1 z, w.1.2 z)), w.2)) =
      Prod.map (fun u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) ↦ fun z ↦ f (u.1 z, u.2 z)) id := rfl
  rw [hcomp, ← Measure.map_prod_map _ _ (measurable_combine f) measurable_id, Measure.map_id,
    map_combine_prod_bernoulliHomMeasure f a b hf, growthMeasure_def]

end TwoStageInfrastructure

section RedFirstCouplings

/-- Two-stage red-first configuration map: sites with `βR z = true` are red, otherwise sites with
`βB z = true` are blue. -/
def redFirstCombine (βR βB : ℤ × ℤ → Bool) (z : ℤ × ℤ) : SiteColor :=
  if βR z then .red else if βB z then .blue else .empty
lemma redFirstCombine_def (βR βB : ℤ × ℤ → Bool) (z : ℤ × ℤ) :
    redFirstCombine βR βB z = if βR z then .red else if βB z then .blue else .empty := rfl
@[simp, grind =] lemma redFirstCombine_apply (βR βB : ℤ × ℤ → Bool) (z : ℤ × ℤ) :
    redFirstCombine βR βB z = if βR z then .red else if βB z then .blue else .empty := rfl

/-- Flipped-blue two-stage red-first map: `βR z = true` gives `.red`, `ηB z = true` forbids
`.blue` (giving `.empty` when `!βR z`), and `!βR z ∧ !ηB z` gives `.blue`. Monotone in `(βR, ηB)`
for `blue < empty < red`. -/
def redFirstNoBlueCombine (βR ηB : ℤ × ℤ → Bool) (z : ℤ × ℤ) : SiteColor :=
  if βR z then .red else if !ηB z then .blue else .empty
lemma redFirstNoBlueCombine_def (βR ηB : ℤ × ℤ → Bool) (z : ℤ × ℤ) :
    redFirstNoBlueCombine βR ηB z = if βR z then .red else if !ηB z then .blue else .empty := rfl
@[simp, grind =] lemma redFirstNoBlueCombine_apply (βR ηB : ℤ × ℤ → Bool) (z : ℤ × ℤ) :
    redFirstNoBlueCombine βR ηB z = if βR z then .red else if !ηB z then .blue else .empty := rfl

lemma redFirstNoBlueCombine_eq_redFirstCombine (βR ηB : ℤ × ℤ → Bool) :
    redFirstNoBlueCombine βR ηB = redFirstCombine βR (flipConfig ηB) := by
  ext z; simp [flipConfig_apply]

lemma redFirstNoBlueCombine_mono :
    Monotone (fun u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) ↦ redFirstNoBlueCombine u.1 u.2) := by
  intro u₁ u₂ h z
  have h1 := Bool.le_iff_imp.mp (h.1 z); have h2 := Bool.le_iff_imp.mp (h.2 z)
  cases a1 : u₁.1 z <;> cases a2 : u₂.1 z <;> cases b1 : u₁.2 z <;> cases b2 : u₂.2 z <;>
    simp_all

lemma measurable_redFirstCombine :
    Measurable (fun u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) ↦ redFirstCombine u.1 u.2) :=
  measurable_combine (α := SiteColor) fun b ↦
    if b.1 then .red else if b.2 then .blue else .empty

lemma measurable_redFirstNoBlueCombine :
    Measurable (fun u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) ↦ redFirstNoBlueCombine u.1 u.2) :=
  measurable_combine (α := SiteColor) fun b ↦
    if b.1 then .red else if !b.2 then .blue else .empty

private lemma map_redFirstSite_eq {qU p'U : unitInterval} {p q : ℝ} (hq1 : q < 1)
    (hqU : (qU : ℝ) = q) (hp'U : (p'U : ℝ) = p / (1 - q)) :
    ((bernoulliMeasure true false qU).prod (bernoulliMeasure true false p'U)).map
        (fun b : Bool × Bool ↦ if b.1 then SiteColor.red else if b.2 then .blue else .empty) =
      siteColorLaw p q := by
  let f : Bool × Bool → SiteColor := fun b ↦ if b.1 then .red else if b.2 then .blue else .empty
  have hmf : Measurable f := measurable_of_countable f
  have h1q : (1 - q) ≠ 0 := (sub_pos.mpr hq1).ne'
  refine ext_measure_siteColor ?_ ?_ ?_
  · have hpre : f ⁻¹' {.blue} = ({false} : Set Bool) ×ˢ ({true} : Set Bool) := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [f]
    rw [Measure.map_apply hmf (measurableSet_singleton SiteColor.blue), hpre, Measure.prod_prod,
      bernoulliMeasure_apply_of_notMem_of_mem qU (measurableSet_singleton false) (by simp) rfl,
      bernoulliMeasure_apply_of_mem_of_notMem p'U (measurableSet_singleton true) rfl (by simp),
      siteColorLaw_blue, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul NNReal.zero_le_coe]
    simp only [coe_toNNReal, coe_symm_eq, hqU, hp'U]; rw [mul_div_cancel₀ _ h1q]
  · have hpre : f ⁻¹' {.red} = ({true} : Set Bool) ×ˢ Set.univ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [f]
    rw [Measure.map_apply hmf (measurableSet_singleton SiteColor.red), hpre, Measure.prod_prod,
      bernoulliMeasure_apply_of_mem_of_notMem qU (measurableSet_singleton true) rfl (by simp),
      measure_univ, mul_one, siteColorLaw_red, ← ENNReal.ofReal_coe_nnreal, coe_toNNReal, hqU]
  · have hpre : f ⁻¹' {.empty} = ({false} : Set Bool) ×ˢ ({false} : Set Bool) := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [f]
    rw [Measure.map_apply hmf (measurableSet_singleton SiteColor.empty), hpre, Measure.prod_prod,
      bernoulliMeasure_apply_of_notMem_of_mem qU (measurableSet_singleton false) (by simp) rfl,
      bernoulliMeasure_apply_of_notMem_of_mem p'U (measurableSet_singleton false) (by simp) rfl,
      siteColorLaw_empty, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul NNReal.zero_le_coe]
    simp only [coe_toNNReal, coe_symm_eq, hqU, hp'U]
    rw [mul_one_sub, mul_div_cancel₀ _ h1q]; congr 1; ring

/-- Red-first two-stage coupling: `βR ~ Ber(q)` and `βB ~ Ber(p / (1 - q))` combine with
`fairCoinMeasure` to realize `growthMeasure p q`. -/
theorem map_redFirstCombine_prod_eq_growthMeasure {qU p'U : unitInterval} {p q : ℝ}
    (hq1 : q < 1) (hqU : (qU : ℝ) = q) (hp'U : (p'U : ℝ) = p / (1 - q)) :
    (((bernoulliHomMeasure (ℤ × ℤ) qU).prod (bernoulliHomMeasure (ℤ × ℤ) p'U)).prod
        fairCoinMeasure).map
        (fun w : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Bool) ↦
          (redFirstCombine w.1.1 w.1.2, w.2)) = growthMeasure p q :=
  map_prod_combine_eq_growthMeasure
    (fun b ↦ if b.1 then .red else if b.2 then .blue else .empty) qU p'U
    (map_redFirstSite_eq hq1 hqU hp'U)

/-- Monotone flipped-blue two-stage coupling: `βR ~ Ber(q)` and `ηB ~ Ber(1 - p / (1 - q))`
combine with `fairCoinMeasure` via `redFirstNoBlueCombine` to realize `growthMeasure p q`. -/
theorem map_redFirstNoBlueCombine_prod_eq_growthMeasure {qU p'U : unitInterval} {p q : ℝ}
    (hq1 : q < 1) (hqU : (qU : ℝ) = q) (hp'U : (p'U : ℝ) = p / (1 - q)) :
    (((bernoulliHomMeasure (ℤ × ℤ) qU).prod
          (bernoulliHomMeasure (ℤ × ℤ) (unitInterval.symm p'U))).prod fairCoinMeasure).map
        (fun w : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Bool) ↦
          (redFirstNoBlueCombine w.1.1 w.1.2, w.2)) = growthMeasure p q := by
  have hflip : ((bernoulliHomMeasure (ℤ × ℤ) qU).prod
        (bernoulliHomMeasure (ℤ × ℤ) (unitInterval.symm p'U))).map (Prod.map id flipConfig) =
      (bernoulliHomMeasure (ℤ × ℤ) qU).prod (bernoulliHomMeasure (ℤ × ℤ) p'U) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_flipConfig, Measure.map_id,
      map_flipConfig_bernoulliHomMeasure, unitInterval.symm_symm]
  have hcomp : (fun w : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Bool) ↦
        (redFirstNoBlueCombine w.1.1 w.1.2, w.2)) =
      Prod.map (fun u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) ↦ redFirstCombine u.1 u.2) id ∘
        Prod.map (Prod.map id flipConfig) id := by
    ext ⟨⟨a, b⟩, c⟩ <;> simp
  rw [hcomp, ← Measure.map_map (measurable_redFirstCombine.prodMap measurable_id)
      ((measurable_id.prodMap measurable_flipConfig).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (measurable_id.prodMap measurable_flipConfig) measurable_id,
    Measure.map_id, hflip]
  exact map_redFirstCombine_prod_eq_growthMeasure hq1 hqU hp'U

lemma isUpperSet_eventuallyRed_redFirstNoBlueCombine (B R : Finset (ℤ × ℤ)) (r : ℝ)
    (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    IsUpperSet {u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) |
      eventuallyRed B R r (redFirstNoBlueCombine u.1 u.2) coin x} :=
  fun _ _ hle h ↦ eventuallyRed_mono_config (redFirstNoBlueCombine_mono hle) h
lemma isUpperSet_not_eventuallyBlue_redFirstNoBlueCombine (B R : Finset (ℤ × ℤ)) (r : ℝ)
    (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    IsUpperSet {u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) |
      ¬ eventuallyBlue B R r (redFirstNoBlueCombine u.1 u.2) coin x} :=
  fun _ _ hle hn hb ↦ hn (eventuallyBlue_anti_config (redFirstNoBlueCombine_mono hle) hb)

/-- Harris-FKG inequality on the product of two homogeneous Bernoulli fields `(βR, ηB)` over
`ℤ × ℤ`. -/
theorem redFirstNoBlueCombine_fkg_real (a b : unitInterval)
    {A B : Set ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool))} (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    ((bernoulliHomMeasure (ℤ × ℤ) a).prod (bernoulliHomMeasure (ℤ × ℤ) b)).real A *
        ((bernoulliHomMeasure (ℤ × ℤ) a).prod (bernoulliHomMeasure (ℤ × ℤ) b)).real B ≤
      ((bernoulliHomMeasure (ℤ × ℤ) a).prod (bernoulliHomMeasure (ℤ × ℤ) b)).real (A ∩ B) := by
  rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_prod_real_mul_le_inter_of_isUpperSet _ _ hmA hmB hA hB

end RedFirstCouplings

section BlueFirstAndSprinklingCouplings

/-- Two-stage blue-first configuration map: sites with `βB z = true` are blue, otherwise sites
with `βR z = true` are red. -/
def blueFirstCombine (βB βR : ℤ × ℤ → Bool) (z : ℤ × ℤ) : SiteColor :=
  if βB z then .blue else if βR z then .red else .empty
lemma blueFirstCombine_def (βB βR : ℤ × ℤ → Bool) (z : ℤ × ℤ) :
    blueFirstCombine βB βR z = if βB z then .blue else if βR z then .red else .empty := rfl
@[simp, grind =] lemma blueFirstCombine_apply (βB βR : ℤ × ℤ → Bool) (z : ℤ × ℤ) :
    blueFirstCombine βB βR z = if βB z then .blue else if βR z then .red else .empty := rfl

lemma blueFirstCombine_anti_left (βR : ℤ × ℤ → Bool) :
    Antitone (fun βB ↦ blueFirstCombine βB βR) := by
  intro b₁ b₂ h z; have hz := Bool.le_iff_imp.mp (h z)
  cases hb1 : b₁ z <;> cases hb2 : b₂ z <;> cases hr : βR z <;> simp_all
lemma blueFirstCombine_mono_right (βB : ℤ × ℤ → Bool) :
    Monotone (fun βR ↦ blueFirstCombine βB βR) := by
  intro r₁ r₂ h z; have hz := Bool.le_iff_imp.mp (h z)
  cases hb : βB z <;> cases hr1 : r₁ z <;> cases hr2 : r₂ z <;> simp_all
lemma measurable_blueFirstCombine :
    Measurable (fun u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) ↦ blueFirstCombine u.1 u.2) :=
  measurable_combine (α := SiteColor) fun b ↦
    if b.1 then .blue else if b.2 then .red else .empty
private lemma map_blueFirstSite_eq {pU q'U : unitInterval} {p q : ℝ} (hp1 : p < 1)
    (hpU : (pU : ℝ) = p) (hq'U : (q'U : ℝ) = q / (1 - p)) :
    ((bernoulliMeasure true false pU).prod (bernoulliMeasure true false q'U)).map
        (fun b : Bool × Bool ↦ if b.1 then SiteColor.blue else if b.2 then .red else .empty) =
      siteColorLaw p q := by
  have hcomp : (fun b : Bool × Bool ↦
      if b.1 then SiteColor.blue else if b.2 then .red else .empty) = SiteColor.swap ∘
      (fun b : Bool × Bool ↦ if b.1 then .red else if b.2 then .blue else .empty) := by
    ext ⟨a, b⟩; cases a <;> cases b <;> rfl
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    map_redFirstSite_eq hp1 hpU hq'U, map_swap_siteColorLaw]

/-- Blue-first two-stage coupling: `βB ~ Ber(p)` and `βR ~ Ber(q / (1 - p))` combine with
`fairCoinMeasure` to realize `growthMeasure p q`. -/
theorem map_blueFirstCombine_prod_eq_growthMeasure {pU q'U : unitInterval} {p q : ℝ}
    (hp1 : p < 1) (hpU : (pU : ℝ) = p) (hq'U : (q'U : ℝ) = q / (1 - p)) :
    (((bernoulliHomMeasure (ℤ × ℤ) pU).prod (bernoulliHomMeasure (ℤ × ℤ) q'U)).prod
        fairCoinMeasure).map
        (fun w : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Bool) ↦
          (blueFirstCombine w.1.1 w.1.2, w.2)) = growthMeasure p q :=
  map_prod_combine_eq_growthMeasure
    (fun b ↦ if b.1 then .blue else if b.2 then .red else .empty) pU q'U
    (map_blueFirstSite_eq hp1 hpU hq'U)

/-- Four-factor sprinkling probability measure pairing a base blue field `Ber(p₁)`, an
independent sprinkling field `Ber(sprinklingProb p₁ p₂)`, a conditional red field `Ber(q')`, and
fair tie-breaking coins. -/
noncomputable def sprinklingCouplingMeasure (p₁ p₂ q' : unitInterval) :
    Measure (((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool))) :=
  ((bernoulliHomMeasure (ℤ × ℤ) p₁).prod
      (bernoulliHomMeasure (ℤ × ℤ) (sprinklingProb p₁ p₂))).prod
    ((bernoulliHomMeasure (ℤ × ℤ) q').prod fairCoinMeasure)
lemma sprinklingCouplingMeasure_def (p₁ p₂ q' : unitInterval) :
    sprinklingCouplingMeasure p₁ p₂ q' =
      ((bernoulliHomMeasure (ℤ × ℤ) p₁).prod
          (bernoulliHomMeasure (ℤ × ℤ) (sprinklingProb p₁ p₂))).prod
        ((bernoulliHomMeasure (ℤ × ℤ) q').prod fairCoinMeasure) := rfl
instance instIsProbabilityMeasureSprinklingCouplingMeasure (p₁ p₂ q' : unitInterval) :
    IsProbabilityMeasure (sprinklingCouplingMeasure p₁ p₂ q') := by
  rw [sprinklingCouplingMeasure_def]; infer_instance

/-- Map sending `(β_base, β_sprink, β_R, coin)` to `(blueFirstCombine (β_base ∨ β_sprink) β_R,
coin)`. -/
def sprinklingGrowthMap
    (w : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool))) :
    (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) :=
  (blueFirstCombine (fun z ↦ w.1.1 z || w.1.2 z) w.2.1, w.2.2)
lemma sprinklingGrowthMap_def
    (w : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool))) :
    sprinklingGrowthMap w = (blueFirstCombine (fun z ↦ w.1.1 z || w.1.2 z) w.2.1, w.2.2) := rfl
@[simp, grind =] lemma sprinklingGrowthMap_apply
    (w : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool))) :
    sprinklingGrowthMap w = (blueFirstCombine (fun z ↦ w.1.1 z || w.1.2 z) w.2.1, w.2.2) := rfl

private lemma measurable_boolOr :
    Measurable (fun u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) ↦ fun z ↦ u.1 z || u.2 z) :=
  measurable_combine fun b ↦ b.1 || b.2
lemma measurable_sprinklingGrowthMap : Measurable sprinklingGrowthMap :=
  (measurable_blueFirstCombine.comp
    ((measurable_boolOr.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_snd.comp measurable_snd)

/-- Sprinkling coupling pushforward: combining `β_base ~ Ber(p₁)` and
`β_sprink ~ Ber((p₂ - p₁)/(1 - p₁))` with `β_R ~ Ber(q / (1 - p₂))` and `fairCoinMeasure` produces
`growthMeasure p₂ q`. -/
theorem map_sprinklingGrowthMap_sprinklingCouplingMeasure {p₁U p₂U q'U : unitInterval}
    {p₂ q : ℝ} (hp₁₂ : p₁U ≤ p₂U) (hp₁ : (p₁U : ℝ) < 1) (hp₂_lt : p₂ < 1)
    (hp₂U : (p₂U : ℝ) = p₂) (hq'U : (q'U : ℝ) = q / (1 - p₂)) :
    (sprinklingCouplingMeasure p₁U p₂U q'U).map sprinklingGrowthMap = growthMeasure p₂ q := by
  let μR := bernoulliHomMeasure (ℤ × ℤ) q'U
  have hspr : ((bernoulliHomMeasure (ℤ × ℤ) p₁U).prod
      (bernoulliHomMeasure (ℤ × ℤ) (sprinklingProb p₁U p₂U))).map
      (fun u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) ↦ fun z ↦ u.1 z || u.2 z) =
      bernoulliHomMeasure (ℤ × ℤ) p₂U := by
    rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    exact map_snd_sprinklingMap_bernoulliProdMeasure fun _ ↦
      add_one_sub_mul_sprinklingProb hp₁₂ hp₁
  have hspr_prod : (sprinklingCouplingMeasure p₁U p₂U q'U).map
      (fun w ↦ (((fun z ↦ w.1.1 z || w.1.2 z), w.2.1), w.2.2)) =
      ((bernoulliHomMeasure (ℤ × ℤ) p₂U).prod μR).prod fairCoinMeasure := by
    rw [show (fun w : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) ↦
          (((fun z ↦ w.1.1 z || w.1.2 z), w.2.1), w.2.2)) = MeasurableEquiv.prodAssoc.symm ∘
          Prod.map (fun u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) ↦ fun z ↦ u.1 z || u.2 z) id from rfl,
      ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        (measurable_boolOr.prodMap measurable_id), sprinklingCouplingMeasure_def,
      ← Measure.map_prod_map _ _ measurable_boolOr measurable_id, Measure.map_id, hspr,
      (measurePreserving_prodAssoc (bernoulliHomMeasure (ℤ × ℤ) p₂U) μR
        fairCoinMeasure).symm.map_eq]
  have hm_pre : Measurable (fun w : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) ×
      ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) ↦ (((fun z ↦ w.1.1 z || w.1.2 z), w.2.1), w.2.2)) :=
    ((measurable_boolOr.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hm_post : Measurable (fun v : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Bool) ↦
      (blueFirstCombine v.1.1 v.1.2, v.2)) :=
    (measurable_blueFirstCombine.comp measurable_fst).prodMk measurable_snd
  rw [show sprinklingGrowthMap =
      (fun v : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Bool) ↦
        (blueFirstCombine v.1.1 v.1.2, v.2)) ∘
      (fun w ↦ (((fun z ↦ w.1.1 z || w.1.2 z), w.2.1), w.2.2)) from rfl,
    ← Measure.map_map hm_post hm_pre, hspr_prod]
  exact map_blueFirstCombine_prod_eq_growthMeasure hp₂_lt hp₂U hq'U

/-- Under `sprinklingCouplingMeasure`, the sprinkled layer `β_sprink` is independent of
`(β_base, β_R, coin)`. -/
theorem indepFun_sprinkling_sprinklingCouplingMeasure (p₁ p₂ q' : unitInterval) :
    IndepFun (fun w ↦ w.1.2) (fun w ↦ (w.1.1, w.2)) (sprinklingCouplingMeasure p₁ p₂ q') := by
  let μ₁ := bernoulliHomMeasure (ℤ × ℤ) p₁
  let μs := bernoulliHomMeasure (ℤ × ℤ) (sprinklingProb p₁ p₂)
  let ν := (bernoulliHomMeasure (ℤ × ℤ) q').prod fairCoinMeasure
  let e : (((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool))) →
      (ℤ × ℤ → Bool) × ((ℤ × ℤ → Bool) × ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool))) :=
    fun w ↦ (w.1.2, (w.1.1, w.2))
  have hm_e : Measurable e := (measurable_snd.comp measurable_fst).prodMk
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hmp1 : MeasurePreserving (Prod.map Prod.swap id) ((μ₁.prod μs).prod ν)
      ((μs.prod μ₁).prod ν) := Measure.measurePreserving_swap.prod (MeasurePreserving.id ν)
  have hmap : (sprinklingCouplingMeasure p₁ p₂ q').map e = μs.prod (μ₁.prod ν) := by
    change ((μ₁.prod μs).prod ν).map (MeasurableEquiv.prodAssoc ∘ Prod.map Prod.swap id) = _
    exact ((measurePreserving_prodAssoc μs μ₁ ν).comp hmp1).map_eq
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
  rw [show (fun w ↦ w.1.2) ⁻¹' s ∩ (fun w ↦ (w.1.1, w.2)) ⁻¹' t = e ⁻¹' (s ×ˢ t) from rfl,
    show (fun w ↦ w.1.2) ⁻¹' s = e ⁻¹' (s ×ˢ Set.univ) from by ext w; simp [e],
    show (fun w ↦ (w.1.1, w.2)) ⁻¹' t = e ⁻¹' (Set.univ ×ˢ t) from by ext w; simp [e],
    ← Measure.map_apply hm_e (hs.prod ht), ← Measure.map_apply hm_e (hs.prod MeasurableSet.univ),
    ← Measure.map_apply hm_e (MeasurableSet.univ.prod ht), hmap]
  simp only [Measure.prod_prod, measure_univ, mul_one, one_mul]

end BlueFirstAndSprinklingCouplings

section ProbabilityBoxTools

private lemma measurableSet_list_biUnion {α Ω : Type*} [MeasurableSpace Ω]
    (K : α → Set Ω) : ∀ L : List α, (∀ x ∈ L, MeasurableSet (K x)) →
      MeasurableSet (⋃ x ∈ L, K x)
  | [], _ => by simp
  | a :: r, h => by
    rw [show ⋃ x ∈ a :: r, K x = K a ∪ ⋃ x ∈ r, K x by ext ω; simp]
    exact (h a List.mem_cons_self).union
      (measurableSet_list_biUnion K r fun x hx ↦ h x (List.mem_cons_of_mem a hx))

/-- Disjointified first-hit lower bound on product measures: if `G x` has probability `≥ c` for
every `x ∈ L`, then `(μ.prod ν).real {p | p.1 ∈ S ∧ ∃ x ∈ L, p.1 ∈ F x ∧ p.2 ∈ G x}` is at least
`c * μ.real (S ∩ ⋃ x ∈ L, F x)`. -/
theorem prod_measureReal_exists_mem_ge {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (μ : Measure Ω₁) (ν : Measure Ω₂)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : α → Set Ω₁) (G : α → Set Ω₂) {c : ℝ} (hc : 0 ≤ c) :
    ∀ (L : List α) (S : Set Ω₁), MeasurableSet S →
      (∀ x ∈ L, MeasurableSet (F x)) → (∀ x ∈ L, MeasurableSet (G x)) →
      (∀ x ∈ L, c ≤ ν.real (G x)) →
      c * μ.real (S ∩ ⋃ x ∈ L, F x) ≤
        (μ.prod ν).real {p : Ω₁ × Ω₂ | p.1 ∈ S ∧ ∃ x ∈ L, p.1 ∈ F x ∧ p.2 ∈ G x}
  | [], S, _, _, _, _ => by simp
  | a :: rest, S, hS, hF, hG, hν => by
    classical
    have hFa := hF a List.mem_cons_self
    have hrest := prod_measureReal_exists_mem_ge μ ν F G hc rest (S \ F a) (hS.diff hFa)
      (fun x hx ↦ hF x (List.mem_cons_of_mem a hx)) (fun x hx ↦ hG x (List.mem_cons_of_mem a hx))
      (fun x hx ↦ hν x (List.mem_cons_of_mem a hx))
    let E₁ : Set (Ω₁ × Ω₂) := (S ∩ F a) ×ˢ G a
    let E₂ : Set (Ω₁ × Ω₂) := {p : Ω₁ × Ω₂ | p.1 ∈ S \ F a ∧ ∃ x ∈ rest, p.1 ∈ F x ∧ p.2 ∈ G x}
    have hE₂_meas : MeasurableSet E₂ := by
      rw [show E₂ = (Prod.fst ⁻¹' (S \ F a)) ∩
          ⋃ x ∈ rest, (Prod.fst ⁻¹' F x ∩ Prod.snd ⁻¹' G x) from by
        ext p; exact ⟨fun ⟨hpS, x, hx, hfx, hgx⟩ ↦ ⟨hpS, Set.mem_iUnion₂.mpr ⟨x, hx, hfx, hgx⟩⟩,
          fun ⟨hpS, hpU⟩ ↦ let ⟨x, hx, hfx, hgx⟩ := Set.mem_iUnion₂.mp hpU
            ⟨hpS, x, hx, hfx, hgx⟩⟩]
      exact ((hS.diff hFa).preimage measurable_fst).inter (measurableSet_list_biUnion _ rest
        fun x hx ↦ ((hF x (List.mem_cons_of_mem a hx)).preimage measurable_fst).inter
          ((hG x (List.mem_cons_of_mem a hx)).preimage measurable_snd))
    have hunionS : S ∩ ⋃ x ∈ a :: rest, F x = (S ∩ F a) ∪ ((S \ F a) ∩ ⋃ x ∈ rest, F x) := by
      ext ω; constructor
      · rintro ⟨hωS, hU⟩; obtain ⟨x, hx, hfx⟩ := Set.mem_iUnion₂.mp hU
        rcases List.mem_cons.mp hx with rfl | hr
        · exact Or.inl ⟨hωS, hfx⟩
        · exact if hfa : ω ∈ F a then Or.inl ⟨hωS, hfa⟩
            else Or.inr ⟨⟨hωS, hfa⟩, Set.mem_iUnion₂.mpr ⟨x, hr, hfx⟩⟩
      · rintro (⟨hωS, hfa⟩ | ⟨⟨hωS, _⟩, hU⟩)
        · exact ⟨hωS, Set.mem_iUnion₂.mpr ⟨a, List.mem_cons_self, hfa⟩⟩
        · obtain ⟨x, hr, hfx⟩ := Set.mem_iUnion₂.mp hU
          exact ⟨hωS, Set.mem_iUnion₂.mpr ⟨x, List.mem_cons_of_mem a hr, hfx⟩⟩
    have hdisjS : Disjoint (S ∩ F a) ((S \ F a) ∩ ⋃ x ∈ rest, F x) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.2
    have hrest_meas : MeasurableSet ((S \ F a) ∩ ⋃ x ∈ rest, F x) :=
      (hS.diff hFa).inter (measurableSet_list_biUnion F rest fun x hx ↦
        hF x (List.mem_cons_of_mem a hx))
    have hE₁_ge : c * μ.real (S ∩ F a) ≤ (μ.prod ν).real E₁ := by
      rw [show (μ.prod ν).real E₁ = μ.real (S ∩ F a) * ν.real (G a) by
        simp [E₁, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul], mul_comm c]
      exact mul_le_mul_of_nonneg_left (hν a List.mem_cons_self) measureReal_nonneg
    have hdisjE : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.1.2
    calc c * μ.real (S ∩ ⋃ x ∈ a :: rest, F x)
      _ = c * μ.real (S ∩ F a) + c * μ.real ((S \ F a) ∩ ⋃ x ∈ rest, F x) := by
          rw [hunionS, measureReal_union hdisjS hrest_meas, mul_add]
      _ ≤ (μ.prod ν).real E₁ + (μ.prod ν).real E₂ := add_le_add hE₁_ge hrest
      _ = (μ.prod ν).real (E₁ ∪ E₂) := (measureReal_union hdisjE hE₂_meas).symm
      _ ≤ (μ.prod ν).real {p : Ω₁ × Ω₂ | p.1 ∈ S ∧ ∃ x ∈ a :: rest, p.1 ∈ F x ∧ p.2 ∈ G x} :=
          measureReal_mono fun _ h ↦ h.elim (fun h1 ↦ ⟨h1.1.1, a, List.mem_cons_self, h1.1.2, h1.2⟩)
            (fun ⟨h1, x, hx, hfx, hgx⟩ ↦ ⟨h1.1, x, List.mem_cons_of_mem a hx, hfx, hgx⟩)

lemma one_sub_pow_le_exp_neg {p : ℝ} (hp1 : p ≤ 1) (n : ℕ) :
    (1 - p) ^ n ≤ Real.exp (-p * n) := by
  calc (1 - p) ^ n
    _ ≤ (Real.exp (-p)) ^ n :=
        pow_le_pow_left₀ (sub_nonneg.mpr hp1) (by linarith [Real.add_one_le_exp (-p)]) n
    _ = Real.exp (↑n * -p) := (Real.exp_nat_mul (-p) n).symm
    _ = Real.exp (-p * n) := by ring_nf
lemma bernoulliHomMeasure_real_forall_false_le_exp {ι : Type*} (r : unitInterval) (F : Finset ι) :
    (bernoulliHomMeasure ι r).real {τ | ∀ i ∈ F, τ i = false} ≤ Real.exp (-(r : ℝ) * F.card) := by
  rw [bernoulliHomMeasure_real_forall_false]; exact one_sub_pow_le_exp_neg r.2.2 F.card
lemma bernoulliHomMeasure_real_exists_true {ι : Type*} (r : unitInterval) (F : Finset ι) :
    (bernoulliHomMeasure ι r).real {τ | ∃ i ∈ F, τ i = true} = 1 - (1 - (r : ℝ)) ^ F.card := by
  have hm : MeasurableSet {τ : ι → Bool | ∀ i ∈ F, τ i = false} := by
    rw [show {τ : ι → Bool | ∀ i ∈ F, τ i = false} =
        ⋂ i ∈ (F : Set ι), (fun τ : ι → Bool ↦ τ i) ⁻¹' {false} by ext τ; simp]
    exact MeasurableSet.biInter F.countable_toSet fun i _ ↦
      (measurableSet_singleton false).preimage (measurable_pi_apply i)
  have hcompl : {τ : ι → Bool | ∃ i ∈ F, τ i = true} =
      ({τ : ι → Bool | ∀ i ∈ F, τ i = false})ᶜ := by ext τ; constructor <;> simp
  rw [hcompl, probReal_compl_eq_one_sub hm, bernoulliHomMeasure_real_forall_false]
lemma bernoulliHomMeasure_real_exists_true_ge {ι : Type*} (r : unitInterval) (F : Finset ι) :
    1 - Real.exp (-(r : ℝ) * F.card) ≤
      (bernoulliHomMeasure ι r).real {τ | ∃ i ∈ F, τ i = true} := by
  rw [bernoulliHomMeasure_real_exists_true]; linarith [one_sub_pow_le_exp_neg r.2.2 F.card]

private lemma bernoulliHomMeasure_biInter_blockSigma {ι κ : Type*} (θ : unitInterval)
    (S : κ → Set ι) (hS : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (A : κ → Set (ι → Bool)) : ∀ s : Finset κ,
    (∀ k ∈ s, MeasurableSet[TauCeti.Probability.blockSigma (fun i (ω : ι → Bool) ↦ ω i) (S k)]
      (A k)) →
    (bernoulliHomMeasure ι θ) (⋂ k ∈ s, A k) = ∏ k ∈ s, (bernoulliHomMeasure ι θ) (A k)
  | s, hA => by
    classical
    have hZ : iIndepFun (fun i (ω : ι → Bool) ↦ ω i) (bernoulliHomMeasure ι θ) := by
      rw [bernoulliHomMeasure_def]; exact iIndepFun_eval_bernoulliProdMeasure (fun _ ↦ θ)
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hdisj : Disjoint (S a) (⋃ k ∈ s, S k) :=
        Set.disjoint_iUnion₂_right.mpr fun k hk ↦ hS (fun heq ↦ ha (heq ▸ hk))
      have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hZ
        (fun _ ↦ measurable_pi_apply _) hdisj
      have hAs : MeasurableSet[TauCeti.Probability.blockSigma (fun i ω ↦ ω i) (⋃ k ∈ s, S k)]
          (⋂ k ∈ s, A k) :=
        MeasurableSet.biInter s.countable_toSet fun k hk ↦
          (TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hk)) _
            (hA k (Finset.mem_insert_of_mem hk))
      have hmul := (hind.indepSet_of_measurableSet (hA a (Finset.mem_insert_self a s))
        hAs).measure_inter_eq_mul
      rw [show (⋂ k ∈ insert a s, A k) = A a ∩ ⋂ k ∈ s, A k from by ext ω; simp,
        hmul, ih fun k hk ↦ hA k (Finset.mem_insert_of_mem hk), Finset.prod_insert ha]

/-- Functions measurable with respect to pairwise disjoint coordinate blocks `S k ⊆ ι` are
mutually independent under `bernoulliHomMeasure ι θ`. -/
theorem bernoulliHomMeasure_iIndepFun_blocks {ι κ : Type*} {β : κ → Type*}
    [∀ k, MeasurableSpace (β k)] (θ : unitInterval) (S : κ → Set ι)
    (hS : Pairwise fun i j ↦ Disjoint (S i) (S j)) (f : ∀ k, (ι → Bool) → β k)
    (hf : ∀ k, Measurable[TauCeti.Probability.blockSigma (fun i (ω : ι → Bool) ↦ ω i) (S k)]
      (f k)) :
    iIndepFun f (bernoulliHomMeasure ι θ) :=
  iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun _ E hE ↦
    bernoulliHomMeasure_biInter_blockSigma θ S hS (fun k ↦ (f k) ⁻¹' E k) _ fun k hk ↦
      (hf k) (hE k hk)

/-- Events measurable with respect to pairwise disjoint coordinate blocks `S k ⊆ ι` are mutually
independent under `bernoulliHomMeasure ι θ`. -/
theorem bernoulliHomMeasure_iIndepSet_of_disjoint {ι κ : Type*} (θ : unitInterval)
    (S : κ → Set ι) (hS : Pairwise fun i j ↦ Disjoint (S i) (S j)) (A : κ → Set (ι → Bool))
    (hA : ∀ k, MeasurableSet[TauCeti.Probability.blockSigma (fun i (ω : ι → Bool) ↦ ω i) (S k)]
      (A k)) :
    iIndepSet A (bernoulliHomMeasure ι θ) := by
  rw [iIndepSet_iff_meas_biInter fun k ↦
    (TauCeti.Probability.blockSigma_le (S k) fun _ _ ↦ measurable_pi_apply _) _ (hA k)]
  exact fun s ↦ bernoulliHomMeasure_biInter_blockSigma θ S hS A s fun k _ ↦ hA k

/-- Non-vacuity witness for `growthMeasure (1 / 3) (1 / 3)`: for `B = {unitE1}`, `R = {unitE2}`,
`r = 1`, all three eventual outcomes at `(0, 0)` have positive probability strictly in `(0, 1)`. -/
theorem exists_growthMeasure_nontrivial_witness :
    ∃ (B R : Finset (ℤ × ℤ)),
      0 < (growthMeasure (1 / 3) (1 / 3)).real {u | eventuallyBlue B R 1 u.1 u.2 (0, 0)} ∧
      (growthMeasure (1 / 3) (1 / 3)).real {u | eventuallyBlue B R 1 u.1 u.2 (0, 0)} < 1 ∧
      0 < (growthMeasure (1 / 3) (1 / 3)).real {u | eventuallyRed B R 1 u.1 u.2 (0, 0)} ∧
      (growthMeasure (1 / 3) (1 / 3)).real {u | eventuallyRed B R 1 u.1 u.2 (0, 0)} < 1 ∧
      0 < (growthMeasure (1 / 3) (1 / 3)).real {u | foreverEmpty B R 1 u.1 u.2 (0, 0)} ∧
      (growthMeasure (1 / 3) (1 / 3)).real {u | foreverEmpty B R 1 u.1 u.2 (0, 0)} < 1 := by
  let B : Finset (ℤ × ℤ) := {unitE1}; let R : Finset (ℤ × ℤ) := {unitE2}
  let μ := growthMeasure (1 / 3 : ℝ) (1 / 3 : ℝ)
  have := isProbabilityMeasure_siteColorLaw (p := 1 / 3) (q := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  have := isProbabilityMeasure_growthMeasure (p := 1 / 3) (q := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  have hsingle : ∀ (z : ℤ × ℤ) (c : SiteColor),
      μ.real {u | u.1 z = c} = (siteColorLaw (1 / 3) (1 / 3) {c}).toReal := fun z c ↦ by
    rw [show {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) | u.1 z = c} =
        {ω : ℤ × ℤ → SiteColor | ω z = c} ×ˢ Set.univ from by ext u; simp]
    dsimp only [μ]
    rw [measureReal_def, growthMeasure_def, Measure.prod_prod, measure_univ, mul_one,
      show {ω : ℤ × ℤ → SiteColor | ω z = c} = (fun ω ↦ ω z) ⁻¹' {c} from rfl,
      ← Measure.map_apply (measurable_pi_apply z) (measurableSet_singleton c),
      initConfigMeasure_def, Measure.infinitePi_map_eval]
  have hblue_ge : (1 / 3 : ℝ) ≤ μ.real {u | eventuallyBlue B R 1 u.1 u.2 (0, 0)} := by
    have h1 := measureReal_mono (show {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) |
        u.1 (0, 0) = .blue} ⊆ {u | eventuallyBlue B R 1 u.1 u.2 (0, 0)} from
      fun _ h ↦ eventuallyBlue_of_init h) (measure_ne_top μ _)
    rw [hsingle (0, 0) .blue, siteColorLaw_blue] at h1
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)] using h1
  have hred_ge : (1 / 3 : ℝ) ≤ μ.real {u | eventuallyRed B R 1 u.1 u.2 (0, 0)} := by
    have h1 := measureReal_mono (show {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) |
        u.1 (0, 0) = .red} ⊆ {u | eventuallyRed B R 1 u.1 u.2 (0, 0)} from
      fun _ h ↦ eventuallyRed_of_init h) (measure_ne_top μ _)
    rw [hsingle (0, 0) .red, siteColorLaw_red] at h1
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)] using h1
  have hemp_ge : (1 / 27 : ℝ) ≤ μ.real {u | foreverEmpty B R 1 u.1 u.2 (0, 0)} := by
    let F : Set (ℤ × ℤ → SiteColor) :=
      {ω | ω (0, 0) = .empty ∧ ω (1, 0) = .red ∧ ω (0, 1) = .blue}
    have hF_sub : F ×ˢ Set.univ ⊆ {u | foreverEmpty B R 1 u.1 u.2 (0, 0)} := by
      rintro ⟨ω, coin⟩ ⟨⟨h0, h1, h2⟩, _⟩ t _; dsimp only at h0 h1 h2
      by_cases ht0 : t ≤ 0
      · rw [stateAt_of_nonpos B R one_pos _ _ ht0]; exact h0
      · have hnb : stateAt B R 1 ω coin t (0, 0) ≠ .blue :=
          stateAt_ne_blue_of_forall_ne_blue one_pos (by rw [h0]; decide) fun b hb s hs0 _ ↦ by
            rw [Finset.mem_singleton] at hb; subst hb
            have h1s : stateAt B R 1 ω coin s (1, 0) = .red := by
              rw [stateAt_mono_time one_pos hs0 (by rw [stateAt_zero, h1]; decide), stateAt_zero]
              exact h1
            simp [unitE1_def, h1s]
        have hnr : stateAt B R 1 ω coin t (0, 0) ≠ .red :=
          stateAt_ne_red_of_forall_ne_red one_pos (by rw [h0]; decide) fun y hy s hs0 _ ↦ by
            rw [Finset.mem_singleton] at hy; subst hy
            have h2s : stateAt B R 1 ω coin s (0, 1) = .blue := by
              rw [stateAt_mono_time one_pos hs0 (by rw [stateAt_zero, h2]; decide), stateAt_zero]
              exact h2
            simp [unitE2_def, h2s]
        cases h : stateAt B R 1 ω coin t (0, 0) <;> simp_all
    have hF_eq : F = (({(0, 0), (1, 0), (0, 1)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).pi
        (fun z ↦ if z = (0, 0) then {.empty} else if z = (1, 0) then {.red} else {.blue}) := by
      ext ω; simp [F]
    have h1 := measureReal_mono hF_sub (measure_ne_top μ _)
    dsimp only [μ] at h1
    rw [measureReal_def, growthMeasure_def, Measure.prod_prod, measure_univ, mul_one, hF_eq,
      initConfigMeasure_def, Measure.infinitePi_pi _ (fun _ _ ↦ by
        split_ifs <;> exact measurableSet_singleton _), ENNReal.toReal_prod] at h1
    have hprod_eval : ∏ z ∈ ({(0, 0), (1, 0), (0, 1)} : Finset (ℤ × ℤ)),
        (siteColorLaw (1 / 3) (1 / 3)
          (if z = (0, 0) then {.empty} else if z = (1, 0) then {.red} else {.blue})).toReal =
        1 / 27 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      simp only [Prod.mk.injEq, one_ne_zero, zero_ne_one, and_self, ↓reduceIte,
        siteColorLaw_empty, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - 1 / 3 - 1 / 3)]
      norm_num [siteColorLaw_red, siteColorLaw_blue]
    rw [← initConfigMeasure_def, ← growthMeasure_def] at h1
    change (1 / 27 : ℝ) ≤ (growthMeasure (1 / 3) (1 / 3)).real _; linarith
  have hdisj_br : Disjoint {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) |
      eventuallyBlue B R 1 u.1 u.2 (0, 0)} {u | eventuallyRed B R 1 u.1 u.2 (0, 0)} :=
    Set.disjoint_left.mpr fun _ hb hr' ↦ not_eventuallyBlue_and_eventuallyRed one_pos ⟨hb, hr'⟩
  have hsum_br : μ.real {u | eventuallyBlue B R 1 u.1 u.2 (0, 0)} +
      μ.real {u | eventuallyRed B R 1 u.1 u.2 (0, 0)} ≤ 1 := by
    rw [← measureReal_union hdisj_br (measurableSet_eventuallyRed B R one_pos (0, 0))]
    exact measureReal_le_one
  have hdisj_eb : Disjoint {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) |
      foreverEmpty B R 1 u.1 u.2 (0, 0)} {u | eventuallyBlue B R 1 u.1 u.2 (0, 0)} :=
    Set.disjoint_left.mpr fun _ he ⟨t, ht, hb⟩ ↦ by rw [he t ht] at hb; exact absurd hb (by decide)
  have hsum_eb : μ.real {u | foreverEmpty B R 1 u.1 u.2 (0, 0)} +
      μ.real {u | eventuallyBlue B R 1 u.1 u.2 (0, 0)} ≤ 1 := by
    rw [← measureReal_union hdisj_eb (measurableSet_eventuallyBlue B R one_pos (0, 0))]
    exact measureReal_le_one
  exact ⟨B, R, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end ProbabilityBoxTools

end Papers.arxiv_2405_14723

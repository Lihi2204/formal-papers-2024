module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Regularized e-processes:
   Anytime valid inference with knowledge-based efficiency gains", arXiv:2410.01427 (v2),
   https://arxiv.org/abs/2410.01427, DOI: https://doi.org/10.3150/25-bej1939. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SublinearExpectation.Capacity
public import PaperLib.SetTheory.Ordinal.CocountableMeasure
public import Mathlib.MeasureTheory.Measure.DiracProba

import PaperLib.SetTheory.Cardinal.UlamMatrix

/-!
# Pullback Credal Sets and Induced Upper Joint Distributions

Pullback credal sets of probability measures along feature maps `f : Ω → Θ`, convexity, weak
closedness, and non-emptiness theorems, compiling Borel counterexamples for Proposition 2, and the
induced upper joint expectation and probability calculus (`arXiv:2410.01427v2`).

## Main declarations

- `Papers.arxiv_2410_01427.pullbackPriors`, `Papers.arxiv_2410_01427.pullbackProbMeasures`,
  `Papers.arxiv_2410_01427.pullbackCredal`, `Papers.arxiv_2410_01427.convex_pullbackPriors`,
  `Papers.arxiv_2410_01427.isClosed_pullbackProbMeasures`,
  `Papers.arxiv_2410_01427.isClosed_pullbackProbMeasures_of_hasOuterApproxClosed`,
  `Papers.arxiv_2410_01427.nonempty_pullbackPriors_of_section`,
  `Papers.arxiv_2410_01427.nonempty_pullbackPriors_of_countable`.
- `Papers.arxiv_2410_01427.not_isClosed_pullbackProbMeasures_sierpinskiProp`,
  `Papers.arxiv_2410_01427.pullbackPriors_cofiniteTopology_eq_empty`,
  `Papers.arxiv_2410_01427.not_nonempty_pullbackPriors_cofiniteOmega1`.
- `Papers.arxiv_2410_01427.upperJointLIntegral`, `Papers.arxiv_2410_01427.upperJointProb`,
  `Papers.arxiv_2410_01427.upperJointProbReal`,
  `Papers.arxiv_2410_01427.upperJointLIntegral_vacuous`,
  `Papers.arxiv_2410_01427.upperJointProbReal_vacuous_conj`.

## Source correspondence

Reference: `imeval.tex` (`arXiv:2410.01427v2`):
- `\label{SS:setup}`, `\eqref{eq:R.Q}`, `\label{prop:pullback}`:
  `pullbackPriors`, `pullbackProbMeasures`, `convex_pullbackPriors`,
  `isClosed_pullbackProbMeasures_of_hasOuterApproxClosed`, `nonempty_pullbackPriors_of_section`,
  `nonempty_pullbackPriors_of_countable`.
- `\eqref{eq:uuprob}`, `\eqref{eq:vac.supremum}`,
  `\label{re:vac.supremum}`: `upperJointLIntegral`, `upperJointProb`, `upperJointProbReal`,
  `upperJointLIntegral_vacuous`, `upperJointProbReal_vacuous_conj`, `pullbackCredal`.

## Formalization notes

See `Papers/arxiv_2410_01427/README.md` (`## Formalization Notes`): Borel Sierpiński `Prop`
counterexample to unqualified weak closedness and Borel discrete-to-cofinite `ω₁` Ulam/cocountable
counterexample to unqualified non-emptiness in Proposition 2, together
with the `Fin 3` convex credal set counterexample to event-only envelope recovery in Remark 2
(`\eqref{eq:credal}`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction Cardinal ENNReal NNReal Topology

namespace Papers.arxiv_2410_01427

/-! ### 1. Pullback credal sets -/

section PullbackDefs
variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]

/-- **Pullback credal set** of probability measures `R` on `Ω` with `Measure.map f R = Q`. -/
def pullbackPriors (f : Ω → Θ) (Q : Measure Θ) : Set (Measure Ω) :=
  {R | IsProbabilityMeasure R ∧ Measure.map f R = Q}
/-- Set-level unfolding of `pullbackPriors`. -/
theorem pullbackPriors_def (f : Ω → Θ) (Q : Measure Θ) :
    pullbackPriors f Q = {R | IsProbabilityMeasure R ∧ Measure.map f R = Q} := by rfl
/-- Membership characterization for `pullbackPriors`. -/
@[simp, grind =] theorem mem_pullbackPriors_iff {f : Ω → Θ} {Q : Measure Θ} {R : Measure Ω} :
    R ∈ pullbackPriors f Q ↔ IsProbabilityMeasure R ∧ Measure.map f R = Q := by rfl
/-- **Subtype pullback credal set** in `MeasureTheory.ProbabilityMeasure Ω` with `R.map f = Q`. -/
def pullbackProbMeasures (f : Ω → Θ) (Q : ProbabilityMeasure Θ) : Set (ProbabilityMeasure Ω) :=
  {R | R.map f = Q}
/-- Set-level unfolding of `pullbackProbMeasures`. -/
theorem pullbackProbMeasures_def (f : Ω → Θ) (Q : ProbabilityMeasure Θ) :
    pullbackProbMeasures f Q = {R | R.map f = Q} := by rfl
/-- Membership characterization for `pullbackProbMeasures`. -/
@[simp, grind =] theorem mem_pullbackProbMeasures_iff {f : Ω → Θ} {Q : ProbabilityMeasure Θ}
    {R : ProbabilityMeasure Ω} : R ∈ pullbackProbMeasures f Q ↔ R.map f = Q := by rfl
/-- Bridge between `pullbackProbMeasures` and `pullbackPriors`. -/
theorem coe_mem_pullbackPriors_iff {f : Ω → Θ} {Q : ProbabilityMeasure Θ}
    {R : ProbabilityMeasure Ω} :
    (R : Measure Ω) ∈ pullbackPriors f (Q : Measure Θ) ↔ R ∈ pullbackProbMeasures f Q := by
  rw [mem_pullbackPriors_iff, mem_pullbackProbMeasures_iff,
    ← ProbabilityMeasure.toMeasure_injective.eq_iff, ProbabilityMeasure.toMeasure_map]
  exact and_iff_right R.prop
/-- Coercing `pullbackProbMeasures f Q` to `Set (Measure Ω)` recovers `pullbackPriors f Q`. -/
theorem image_toMeasure_pullbackProbMeasures (f : Ω → Θ) (Q : ProbabilityMeasure Θ) :
    ((↑) : ProbabilityMeasure Ω → Measure Ω) '' pullbackProbMeasures f Q =
      pullbackPriors f (Q : Measure Θ) := by
  ext R; refine ⟨fun ⟨R', hR', h⟩ ↦ h ▸ coe_mem_pullbackPriors_iff.mpr hR', ?_⟩
  rintro ⟨hRprob, hRmap⟩; exact ⟨⟨R, hRprob⟩, ProbabilityMeasure.toMeasure_injective hRmap, rfl⟩
/-- Along `id : Ω → Ω`, the pullback credal set of a probability measure `Q` is `{Q}`. -/
theorem pullbackPriors_id {Q : Measure Ω} (hQ : IsProbabilityMeasure Q) :
    pullbackPriors (id : Ω → Ω) Q = {Q} := by
  ext R; simp only [mem_pullbackPriors_iff, Measure.map_id, mem_singleton_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hQ, h⟩⟩
/-- Along `id : Ω → Ω`, `pullbackProbMeasures id Q` is `{Q}`. -/
@[simp] theorem pullbackProbMeasures_id (Q : ProbabilityMeasure Ω) :
    pullbackProbMeasures (id : Ω → Ω) Q = {Q} := by
  ext R; rw [mem_pullbackProbMeasures_iff, mem_singleton_iff,
    ← ProbabilityMeasure.toMeasure_injective.eq_iff, ProbabilityMeasure.toMeasure_map,
    Measure.map_id, ProbabilityMeasure.toMeasure_injective.eq_iff]
/-- `Measure.dirac ω ∈ pullbackPriors f (Measure.dirac θ)` when `f` is measurable and `f ω = θ`. -/
theorem mem_pullbackPriors_dirac {f : Ω → Θ} (hf : Measurable f) {ω : Ω} {θ : Θ} (hω : f ω = θ) :
    Measure.dirac ω ∈ pullbackPriors f (Measure.dirac θ) :=
  ⟨inferInstance, Measure.ext fun s hs ↦ by
    rw [Measure.map_apply hf hs, Measure.dirac_apply' _ (hf hs), Measure.dirac_apply' _ hs, ← hω]
    rfl⟩
/-- `diracProba ω ∈ pullbackProbMeasures f (diracProba θ)` when `f` is measurable and `f ω = θ`. -/
theorem mem_pullbackProbMeasures_diracProba {f : Ω → Θ} (hf : Measurable f) {ω : Ω} {θ : Θ}
    (hω : f ω = θ) : diracProba ω ∈ pullbackProbMeasures f (diracProba θ) :=
  coe_mem_pullbackPriors_iff.mp (mem_pullbackPriors_dirac hf hω)
/-- **Lifted pullback credal set** `⋃ Q ∈ 𝒬, pullbackPriors f Q` on `Ω`. -/
def pullbackCredal (f : Ω → Θ) (𝒬 : Set (Measure Θ)) : Set (Measure Ω) :=
  ⋃ Q ∈ 𝒬, pullbackPriors f Q
/-- Set-level unfolding of `pullbackCredal`. -/
theorem pullbackCredal_def (f : Ω → Θ) (𝒬 : Set (Measure Θ)) :
    pullbackCredal f 𝒬 = ⋃ Q ∈ 𝒬, pullbackPriors f Q := by rfl
/-- Membership characterization for `pullbackCredal`. -/
@[simp, grind =] theorem mem_pullbackCredal_iff {f : Ω → Θ} {𝒬 : Set (Measure Θ)} {R : Measure Ω} :
    R ∈ pullbackCredal f 𝒬 ↔ ∃ Q ∈ 𝒬, R ∈ pullbackPriors f Q := by
  simp only [pullbackCredal, mem_iUnion, exists_prop]

end PullbackDefs

/-! ### 2. Convexity, sharp repaired weak closedness, and sharp repaired non-emptiness -/

section ConvexityAndSection
variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] {f : Ω → Θ}

/-- **Mixture closure of `pullbackPriors`** for `τ ∈ Set.Icc (0 : ℝ) 1` and measurable `f`. -/
theorem smul_add_mem_pullbackPriors (hf : Measurable f) {Q : Measure Θ} {R₁ R₂ : Measure Ω}
    (hR₁ : R₁ ∈ pullbackPriors f Q) (hR₂ : R₂ ∈ pullbackPriors f Q) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - τ) • R₁ + ENNReal.ofReal τ • R₂ ∈ pullbackPriors f Q := by
  rcases hR₁ with ⟨_, hmap₁⟩; rcases hR₂ with ⟨_, hmap₂⟩
  have hsum : ENNReal.ofReal (1 - τ) + ENNReal.ofReal τ = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hτ.2) hτ.1, sub_add_cancel, ENNReal.ofReal_one]
  refine ⟨⟨by simp [measure_univ, hsum]⟩, ?_⟩
  rw [Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, hmap₁, hmap₂, ← add_smul, hsum, one_smul]
/-- `ℝ≥0`-convex combination closure of `pullbackPriors f Q` for measurable `f : Ω → Θ`. -/
theorem nnreal_smul_add_mem_pullbackPriors (hf : Measurable f) {Q : Measure Θ} {R₁ R₂ : Measure Ω}
    (hR₁ : R₁ ∈ pullbackPriors f Q) (hR₂ : R₂ ∈ pullbackPriors f Q) {a b : ℝ≥0} (hab : a + b = 1) :
    a • R₁ + b • R₂ ∈ pullbackPriors f Q := by
  rcases hR₁ with ⟨_, hmap₁⟩; rcases hR₂ with ⟨_, hmap₂⟩
  refine ⟨⟨by simp [measure_univ, ← ENNReal.coe_add, hab]⟩, ?_⟩
  rw [Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, hmap₁, hmap₂, ← add_smul, hab, one_smul]
/-- **Unconditional `ℝ≥0`-convexity of `pullbackPriors`** for measurable `f : Ω → Θ`. -/
theorem convex_pullbackPriors (hf : Measurable f) (Q : Measure Θ) :
    Convex ℝ≥0 (pullbackPriors f Q) :=
  fun _ hR₁ _ hR₂ _ _ _ _ hab ↦ nnreal_smul_add_mem_pullbackPriors hf hR₁ hR₂ hab
/-- Pushing `Q` forward along an a.e. measurable right-inverse lands in `pullbackPriors f Q`. -/
theorem map_section_mem_pullbackPriors_ae (hf : Measurable f) (Q : Measure Θ)
    [IsProbabilityMeasure Q] {s : Θ → Ω} (hs : AEMeasurable s Q) (hfs : ∀ᵐ θ ∂Q, f (s θ) = θ) :
    Measure.map s Q ∈ pullbackPriors f Q :=
  ⟨inferInstance, Measure.ext fun B hB ↦ by
    rw [Measure.map_apply hf hB, Measure.map_apply_of_aemeasurable hs (hf hB)]
    exact measure_congr (hfs.mono fun θ hθ ↦ by simp [hθ])⟩
/-- Pushing `Q` forward along a measurable right-inverse `s` lands in `pullbackPriors f Q`. -/
theorem map_section_mem_pullbackPriors (hf : Measurable f) (Q : Measure Θ)
    [IsProbabilityMeasure Q] {s : Θ → Ω} (hs : Measurable s) (hfs : ∀ θ, f (s θ) = θ) :
    Measure.map s Q ∈ pullbackPriors f Q :=
  map_section_mem_pullbackPriors_ae hf Q hs.aemeasurable (Eventually.of_forall hfs)
/-- **Non-emptiness of `pullbackPriors` from an a.e. measurable section**. -/
theorem nonempty_pullbackPriors_of_section_ae (hf : Measurable f) (Q : Measure Θ)
    [IsProbabilityMeasure Q] (hsec : ∃ s : Θ → Ω, AEMeasurable s Q ∧ ∀ᵐ θ ∂Q, f (s θ) = θ) :
    (pullbackPriors f Q).Nonempty :=
  let ⟨s, hs, hfs⟩ := hsec; ⟨Measure.map s Q, map_section_mem_pullbackPriors_ae hf Q hs hfs⟩
/-- **Non-emptiness of `pullbackPriors` from a measurable section**. -/
theorem nonempty_pullbackPriors_of_section (hf : Measurable f) (Q : Measure Θ)
    [IsProbabilityMeasure Q] (hsec : ∃ s : Θ → Ω, Measurable s ∧ ∀ θ, f (s θ) = θ) :
    (pullbackPriors f Q).Nonempty :=
  let ⟨s, hs, hfs⟩ := hsec; ⟨Measure.map s Q, map_section_mem_pullbackPriors hf Q hs hfs⟩
/-- **Non-emptiness of `pullbackPriors` over countable codomains** for surjective measurable `f`. -/
theorem nonempty_pullbackPriors_of_countable [Countable Θ] [MeasurableSingletonClass Θ]
    (hf : Measurable f) (hsurj : Function.Surjective f) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    (pullbackPriors f Q).Nonempty :=
  nonempty_pullbackPriors_of_section hf Q
    ⟨Function.surjInv hsurj, measurable_of_countable _, Function.rightInverse_surjInv hsurj⟩

end ConvexityAndSection

section WeakClosedness
variable {Ω Θ : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  [MeasurableSpace Θ] [TopologicalSpace Θ] [BorelSpace Θ] {f : Ω → Θ}

/-- **Sharp weak closedness of `pullbackProbMeasures`** when `{Q}` is weakly closed and `f` is
continuous. -/
theorem isClosed_pullbackProbMeasures (hf : Continuous f) {Q : ProbabilityMeasure Θ}
    (hQ : IsClosed ({Q} : Set (ProbabilityMeasure Θ))) : IsClosed (pullbackProbMeasures f Q) :=
  hQ.preimage (ProbabilityMeasure.continuous_map hf)
/-- Weak closedness of `pullbackProbMeasures` when `ProbabilityMeasure Θ` is `T₁`. -/
theorem isClosed_pullbackProbMeasures_of_t1Space [T1Space (ProbabilityMeasure Θ)]
    (hf : Continuous f) (Q : ProbabilityMeasure Θ) : IsClosed (pullbackProbMeasures f Q) :=
  isClosed_pullbackProbMeasures hf isClosed_singleton
/-- **Weak closedness under `HasOuterApproxClosed`** (covering pseudometrizable and Polish `Θ`). -/
theorem isClosed_pullbackProbMeasures_of_hasOuterApproxClosed [HasOuterApproxClosed Θ]
    (hf : Continuous f) (Q : ProbabilityMeasure Θ) : IsClosed (pullbackProbMeasures f Q) :=
  isClosed_pullbackProbMeasures_of_t1Space hf Q

end WeakClosedness

/-! ### 3. Erratum B: compiling counterexamples to unqualified weak closedness and non-emptiness -/

section CounterexampleWeakClosedness

private lemma t0Space_sierpinskiProp : T0Space Prop :=
  ⟨fun _ _ h ↦ propext (by simpa using h.mem_open_iff isOpen_singleton_true)⟩

private lemma borel_sierpinskiProp_eq_top : borel Prop = (⊤ : MeasurableSpace Prop) := by
  refine top_unique fun s _ ↦ ?_
  have htrue : MeasurableSet[borel Prop] ({True} : Set Prop) :=
    MeasurableSpace.measurableSet_generateFrom isOpen_singleton_true
  by_cases ht : True ∈ s <;> by_cases hf : False ∈ s
  · convert @MeasurableSet.univ Prop (borel Prop)
    ext p; by_cases hp : p
    · exact iff_of_true (eq_true hp ▸ ht) trivial
    · exact iff_of_true (eq_false hp ▸ hf) trivial
  · convert htrue
    ext p; by_cases hp : p
    · exact iff_of_true (eq_true hp ▸ ht) (eq_true hp)
    · exact iff_of_false (eq_false hp ▸ hf) (fun h ↦ hp (h ▸ trivial))
  · convert htrue.compl
    ext p; by_cases hp : p
    · exact iff_of_false (eq_true hp ▸ ht) (fun h ↦ h (eq_true hp))
    · exact iff_of_true (eq_false hp ▸ hf) (fun h ↦ hp (h ▸ trivial))
  · convert @MeasurableSet.empty Prop (borel Prop)
    ext p; by_cases hp : p
    · exact iff_of_false (eq_true hp ▸ ht) False.elim
    · exact iff_of_false (eq_false hp ▸ hf) False.elim

/-- Local Borel space instance on `Prop` (`sierpinskiSpace` generates `⊤`). -/
local instance instBorelSpaceSierpinskiProp : BorelSpace Prop :=
  ⟨borel_sierpinskiProp_eq_top.symm⟩

private lemma continuous_apply_eq_true_of_t1Space {α : Type*} [TopologicalSpace α] [T1Space α]
    {g : Prop → α} (hg : Continuous g) (p : Prop) : g p = g True := by
  by_cases hp : p
  · simp [hp]
  · by_contra hne
    have hnhds : g ⁻¹' {g True}ᶜ ∈ 𝓝 False :=
      (isOpen_compl_singleton.preimage hg).mem_nhds (by simpa [hp] using hne)
    rw [nhds_false, Filter.mem_top] at hnhds
    exact (hnhds ▸ mem_univ True : True ∈ g ⁻¹' {g True}ᶜ) rfl

private lemma tendsto_const_diracProba_sierpinskiProp :
    Tendsto (fun _ : ℕ ↦ diracProba True) atTop (𝓝 (diracProba False)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]; intro f
  have hconst : ∀ p : Prop, (f p : ℝ≥0∞) = f True := fun p ↦ by
    rw [continuous_apply_eq_true_of_t1Space f.continuous p]
  simp only [diracProba, ProbabilityMeasure.coe_mk, lintegral_dirac, hconst]
  exact tendsto_const_nhds

/-- **Counterexample B1 (Weak Closedness Failure)** on `Prop` equipped with `sierpinskiSpace` and
its Borel `σ`-algebra (`⊤`). -/
theorem not_isClosed_pullbackProbMeasures_sierpinskiProp :
    ¬ IsClosed (pullbackProbMeasures (id : Prop → Prop) (diracProba True)) := by
  intro hclosed
  have hmem := hclosed.mem_of_tendsto tendsto_const_diracProba_sierpinskiProp
    (Eventually.of_forall fun _ ↦ by simp)
  rw [pullbackProbMeasures_id, mem_singleton_iff] at hmem
  have hval := congrArg (fun μ : ProbabilityMeasure Prop ↦ (μ : Measure Prop) {True}) hmem
  simp [diracProba] at hval

/-- Packaged counterexample refuting unqualified weak closedness of `pullbackProbMeasures`. -/
theorem exists_borel_continuous_surjective_not_isClosed_pullbackProbMeasures :
    ∃ (Ω Θ : Type) (τΩ : TopologicalSpace Ω) (mΩ : MeasurableSpace Ω)
      (τΘ : TopologicalSpace Θ) (mΘ : MeasurableSpace Θ)
      (f : Ω → Θ) (Q : ProbabilityMeasure Θ) (hBΩ : @BorelSpace Ω τΩ mΩ),
      have : OpensMeasurableSpace Ω := hBΩ.opensMeasurable
      @T0Space Ω τΩ ∧ @BorelSpace Θ τΘ mΘ ∧ @T0Space Θ τΘ ∧
        Continuous f ∧ Function.Surjective f ∧ ¬ IsClosed (pullbackProbMeasures f Q) :=
  ⟨Prop, Prop, sierpinskiSpace, inferInstance, sierpinskiSpace, inferInstance,
    id, diracProba True, instBorelSpaceSierpinskiProp, t0Space_sierpinskiProp,
    instBorelSpaceSierpinskiProp, t0Space_sierpinskiProp, continuous_id, Function.surjective_id,
    not_isClosed_pullbackProbMeasures_sierpinskiProp⟩

end CounterexampleWeakClosedness

section CounterexampleNonemptiness

/-- Local uncountability instance on `(Ordinal.omega 1).ToType` transported from
`Set.Iio (Ordinal.omega 1)`. -/
local instance instUncountableOmega1ToType :
    Uncountable (Ordinal.omega (1 : Ordinal.{0})).ToType :=
  Uncountable.of_equiv (Set.Iio (Ordinal.omega (1 : Ordinal.{0}))) Ordinal.ToType.mk.toEquiv

private lemma borel_cofiniteTopology_eq_countableCocountable (α : Type*) :
    borel (CofiniteTopology α) = MeasurableSpace.countableCocountable (CofiniteTopology α) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun U hU ↦ ?_)
    (MeasurableSpace.countableCocountable_le_borel (CofiniteTopology α))
  rcases CofiniteTopology.isOpen_iff'.mp hU with rfl | hfin
  · exact MeasurableSpace.measurableSet_countableCocountable_of_countable countable_empty
  · exact MeasurableSpace.measurableSet_countableCocountable_of_countable_compl hfin.countable

private lemma measurable_cofiniteTopology_of_countableCocountable (α : Type*) :
    @Measurable α (CofiniteTopology α) (MeasurableSpace.countableCocountable α)
      (borel (CofiniteTopology α)) CofiniteTopology.of := by
  rw [borel_cofiniteTopology_eq_countableCocountable]
  exact MeasurableSpace.measurable_countableCocountable_of_injective CofiniteTopology.of.injective

/-- **Counterexample B2 (General `≤ ℵ₁` Cofinite Pullback Obstruction)**: on any uncountable
type `α` with `#α ≤ ℵ₁`, pushing `cocountableMeasure α` forward along `CofiniteTopology.of` to
`borel (CofiniteTopology α)` yields an empty Borel pullback credal set from `(α, borel ⊥)`. -/
theorem pullbackPriors_cofiniteTopology_eq_empty {α : Type*} [Uncountable α]
    (hcard : #α ≤ ℵ₁) :
    @pullbackPriors α (CofiniteTopology α) (@borel α ⊥) (borel (CofiniteTopology α))
      CofiniteTopology.of
      (@Measure.map α (CofiniteTopology α) (MeasurableSpace.countableCocountable α)
        (borel (CofiniteTopology α)) CofiniteTopology.of (cocountableMeasure α)) = ∅ := by
  let _ : TopologicalSpace α := ⊥
  have hdisc : DiscreteTopology α := ⟨rfl⟩
  let mΩ : MeasurableSpace α := borel α
  let mΘ : MeasurableSpace (CofiniteTopology α) := borel (CofiniteTopology α)
  have hBΘ : BorelSpace (CofiniteTopology α) := ⟨rfl⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro R ⟨hRprob, hRmap⟩
  have hf_meas : @Measurable α (CofiniteTopology α) mΩ mΘ CofiniteTopology.of :=
    continuous_of_discreteTopology.borel_measurable
  have hSigma : ∀ S : Set α, MeasurableSet[mΩ] S := fun S ↦
    MeasurableSpace.measurableSet_generateFrom (isOpen_discrete S)
  have hsingle : ∀ x : α, R {x} = 0 := fun x ↦ by
    have hms : MeasurableSet[mΘ] {CofiniteTopology.of x} := isClosed_singleton.measurableSet
    have hpre : CofiniteTopology.of ⁻¹' ({CofiniteTopology.of x} : Set (CofiniteTopology α)) =
        {x} := by ext y; simp
    calc
      R {x} = R (CofiniteTopology.of ⁻¹' {CofiniteTopology.of x}) := by rw [hpre]
      _ = (@Measure.map α (CofiniteTopology α) mΩ mΘ CofiniteTopology.of R)
            {CofiniteTopology.of x} :=
          (@Measure.map_apply α (CofiniteTopology α) mΩ mΘ R CofiniteTopology.of
            hf_meas _ hms).symm
      _ = (@Measure.map α (CofiniteTopology α) (MeasurableSpace.countableCocountable α) mΘ
            CofiniteTopology.of (cocountableMeasure α)) {CofiniteTopology.of x} := by rw [hRmap]
      _ = cocountableMeasure α {x} := by
          rw [@Measure.map_apply α (CofiniteTopology α) (MeasurableSpace.countableCocountable α)
            mΘ (cocountableMeasure α) CofiniteTopology.of
            (measurable_cofiniteTopology_of_countableCocountable α) _ hms, hpre]
      _ = 0 := cocountableMeasure_apply_of_countable (countable_singleton x)
  exact @Measure.not_isProbabilityMeasure_of_card_le_aleph_one α mΩ hcard hSigma R hsingle hRprob

/-- **Counterexample B2 on `ω₁` (`pullbackPriors = ∅`)**: along `CofiniteTopology.of` from
discrete `(Ordinal.omega 1).ToType` to `CofiniteTopology (Ordinal.omega 1).ToType`, the Borel
cocountable probability measure has empty pullback credal set. -/
theorem pullbackPriors_cofiniteOmega1_eq_empty :
    @pullbackPriors (Ordinal.omega (1 : Ordinal.{0})).ToType
      (CofiniteTopology (Ordinal.omega (1 : Ordinal.{0})).ToType)
      (@borel _ ⊥) (borel _) CofiniteTopology.of
      (@Measure.map _ _ (MeasurableSpace.countableCocountable _) (borel _)
        CofiniteTopology.of (cocountableMeasure _)) = ∅ :=
  pullbackPriors_cofiniteTopology_eq_empty (by rw [Cardinal.mk_toType, Ordinal.card_omega])

/-- **Counterexample B2 on `ω₁` (`¬ Nonempty`)**: the Borel pullback credal set along
`CofiniteTopology.of` on `(Ordinal.omega 1).ToType` is not nonempty. -/
theorem not_nonempty_pullbackPriors_cofiniteOmega1 :
    ¬ (@pullbackPriors (Ordinal.omega (1 : Ordinal.{0})).ToType
      (CofiniteTopology (Ordinal.omega (1 : Ordinal.{0})).ToType)
      (@borel _ ⊥) (borel _) CofiniteTopology.of
      (@Measure.map _ _ (MeasurableSpace.countableCocountable _) (borel _)
        CofiniteTopology.of (cocountableMeasure _))).Nonempty := by
  simp [pullbackPriors_cofiniteOmega1_eq_empty]

/-- Packaged counterexample refuting unqualified non-emptiness of `pullbackPriors`. -/
theorem exists_borel_continuous_surjective_not_nonempty_pullbackPriors :
    ∃ (Ω Θ : Type) (τΩ : TopologicalSpace Ω) (mΩ : MeasurableSpace Ω)
      (τΘ : TopologicalSpace Θ) (mΘ : MeasurableSpace Θ) (f : Ω → Θ) (Q : Measure Θ),
      @BorelSpace Ω τΩ mΩ ∧ @T2Space Ω τΩ ∧ @BorelSpace Θ τΘ mΘ ∧ @T1Space Θ τΘ ∧
        Continuous f ∧ Function.Surjective f ∧ IsProbabilityMeasure Q ∧
        ¬ (pullbackPriors f Q).Nonempty := by
  let Ω : Type := (Ordinal.omega (1 : Ordinal.{0})).ToType
  let Θ : Type := CofiniteTopology Ω
  let _ : TopologicalSpace Ω := ⊥
  have hdisc : DiscreteTopology Ω := ⟨rfl⟩
  let mΩ : MeasurableSpace Ω := borel Ω
  let mΘ : MeasurableSpace Θ := borel Θ
  refine ⟨Ω, Θ, ⊥, mΩ, inferInstance, mΘ, CofiniteTopology.of,
    @Measure.map Ω Θ (MeasurableSpace.countableCocountable Ω) mΘ
      CofiniteTopology.of (cocountableMeasure Ω),
    ⟨rfl⟩, inferInstance, ⟨rfl⟩, inferInstance,
    continuous_of_discreteTopology, CofiniteTopology.of.surjective, ?_,
    not_nonempty_pullbackPriors_cofiniteOmega1⟩
  exact (@Measure.isProbabilityMeasure_map_iff Ω Θ (MeasurableSpace.countableCocountable Ω) mΘ
    (cocountableMeasure Ω) CofiniteTopology.of
    (measurable_cofiniteTopology_of_countableCocountable Ω).aemeasurable).mpr inferInstance

end CounterexampleNonemptiness

/-! ### 4. Induced upper joint expectation and probability -/

section UpperJoint
variable {S Ω Θ : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Θ]

section UpperJointDefs
variable (P : Ω → Measure S) (f : Ω → Θ) (𝒬 : Set (Measure Θ))

/-- **Induced upper joint `ℝ≥0∞`-expectation** of `g : S → Ω → ℝ≥0∞`. -/
noncomputable def upperJointLIntegral (g : S → Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ Q ∈ 𝒬, ⨆ R ∈ pullbackPriors f Q, ∫⁻ ω, (∫⁻ z, g z ω ∂(P ω)) ∂R
/-- Function-level unfolding of `upperJointLIntegral`. -/
theorem upperJointLIntegral_def : upperJointLIntegral P f 𝒬 =
    fun g ↦ ⨆ Q ∈ 𝒬, ⨆ R ∈ pullbackPriors f Q, ∫⁻ ω, (∫⁻ z, g z ω ∂(P ω)) ∂R := by rfl
/-- Pointwise evaluation of `upperJointLIntegral`. -/
@[simp, grind =] theorem upperJointLIntegral_apply (g : S → Ω → ℝ≥0∞) :
    upperJointLIntegral P f 𝒬 g =
      ⨆ Q ∈ 𝒬, ⨆ R ∈ pullbackPriors f Q, ∫⁻ ω, (∫⁻ z, g z ω ∂(P ω)) ∂R := by rfl
/-- **Induced upper joint `ℝ≥0∞`-probability** of `E : Set (S × Ω)`. -/
noncomputable def upperJointProb (E : Set (S × Ω)) : ℝ≥0∞ :=
  upperJointLIntegral P f 𝒬 (fun z ω ↦ E.indicator 1 (z, ω))
/-- Function-level unfolding of `upperJointProb`. -/
theorem upperJointProb_def : upperJointProb P f 𝒬 =
    fun E ↦ upperJointLIntegral P f 𝒬 (fun z ω ↦ E.indicator 1 (z, ω)) := by rfl
/-- Pointwise evaluation of `upperJointProb`. -/
@[simp, grind =] theorem upperJointProb_apply (E : Set (S × Ω)) :
    upperJointProb P f 𝒬 E = upperJointLIntegral P f 𝒬 (fun z ω ↦ E.indicator 1 (z, ω)) := by rfl
/-- **Real-valued induced upper joint probability** `(upperJointProb P f 𝒬 E).toReal`. -/
noncomputable def upperJointProbReal (E : Set (S × Ω)) : ℝ := (upperJointProb P f 𝒬 E).toReal
/-- Function-level unfolding of `upperJointProbReal`. -/
theorem upperJointProbReal_def :
    upperJointProbReal P f 𝒬 = fun E ↦ (upperJointProb P f 𝒬 E).toReal := by rfl
/-- Pointwise evaluation of `upperJointProbReal`. -/
@[simp, grind =] theorem upperJointProbReal_apply (E : Set (S × Ω)) :
    upperJointProbReal P f 𝒬 E = (upperJointProb P f 𝒬 E).toReal := by rfl

end UpperJointDefs

section UpperJointCalculus
variable {P : Ω → Measure S} {f : Ω → Θ} {𝒬 : Set (Measure Θ)}

/-- Lower bound on `upperJointLIntegral` from any `Q ∈ 𝒬` and `R ∈ pullbackPriors f Q`. -/
theorem le_upperJointLIntegral_of_mem {Q : Measure Θ} (hQ : Q ∈ 𝒬) {R : Measure Ω}
    (hR : R ∈ pullbackPriors f Q) (g : S → Ω → ℝ≥0∞) :
    (∫⁻ ω, (∫⁻ z, g z ω ∂(P ω)) ∂R) ≤ upperJointLIntegral P f 𝒬 g :=
  le_biSup (fun R' ↦ ∫⁻ ω, (∫⁻ z, g z ω ∂(P ω)) ∂R') hR |>.trans
    (le_biSup (fun Q' ↦ ⨆ R' ∈ pullbackPriors f Q', ∫⁻ ω, (∫⁻ z, g z ω ∂(P ω)) ∂R') hQ)
/-- Universal upper-bound characterization of `upperJointLIntegral`. -/
theorem upperJointLIntegral_le_iff {g : S → Ω → ℝ≥0∞} {c : ℝ≥0∞} : upperJointLIntegral P f 𝒬 g ≤ c ↔
    ∀ Q ∈ 𝒬, ∀ R ∈ pullbackPriors f Q, (∫⁻ ω, (∫⁻ z, g z ω ∂(P ω)) ∂R) ≤ c := by
  simp [upperJointLIntegral_apply]
/-- Pointwise monotonicity of `upperJointLIntegral` in `g`. -/
theorem upperJointLIntegral_mono_fun {g₁ g₂ : S → Ω → ℝ≥0∞} (hle : ∀ z ω, g₁ z ω ≤ g₂ z ω) :
    upperJointLIntegral P f 𝒬 g₁ ≤ upperJointLIntegral P f 𝒬 g₂ :=
  upperJointLIntegral_le_iff.mpr fun _ hQ _ hR ↦
    (lintegral_mono fun ω ↦ lintegral_mono fun z ↦ hle z ω).trans
      (le_upperJointLIntegral_of_mem hQ hR g₂)
/-- Monotonicity of `upperJointLIntegral` in `𝒬`. -/
theorem upperJointLIntegral_mono_credal {𝒬₁ 𝒬₂ : Set (Measure Θ)} (hsub : 𝒬₁ ⊆ 𝒬₂)
    (g : S → Ω → ℝ≥0∞) : upperJointLIntegral P f 𝒬₁ g ≤ upperJointLIntegral P f 𝒬₂ g :=
  upperJointLIntegral_le_iff.mpr fun _ hQ _ hR ↦ le_upperJointLIntegral_of_mem (hsub hQ) hR g
/-- `upperJointLIntegral` is bounded above by the frequentist supremum `⨆ ω, ∫⁻ z, g z ω ∂(P ω)`. -/
theorem upperJointLIntegral_le_iSup (P : Ω → Measure S) (f : Ω → Θ) (𝒬 : Set (Measure Θ))
    (g : S → Ω → ℝ≥0∞) : upperJointLIntegral P f 𝒬 g ≤ ⨆ ω : Ω, ∫⁻ z, g z ω ∂(P ω) := by
  rw [upperJointLIntegral_le_iff]; intro _ _ R hR; have := hR.1
  exact (lintegral_mono fun ω ↦ le_iSup (fun ω' : Ω ↦ ∫⁻ z, g z ω' ∂(P ω')) ω).trans_eq (by simp)
/-- The induced upper joint probability of the empty event vanishes. -/
theorem upperJointProb_empty_event (P : Ω → Measure S) (f : Ω → Θ) (𝒬 : Set (Measure Θ)) :
    upperJointProb P f 𝒬 ∅ = 0 := by simp [upperJointProb_apply]
/-- Set monotonicity of `upperJointProb`. -/
theorem upperJointProb_mono_set {E₁ E₂ : Set (S × Ω)} (hsub : E₁ ⊆ E₂) :
    upperJointProb P f 𝒬 E₁ ≤ upperJointProb P f 𝒬 E₂ :=
  upperJointLIntegral_mono_fun fun z ω ↦ Set.indicator_le_indicator_of_subset hsub (by simp) (z, ω)
/-- Credal monotonicity of `upperJointProb`. -/
theorem upperJointProb_mono_credal {𝒬₁ 𝒬₂ : Set (Measure Θ)} (hsub : 𝒬₁ ⊆ 𝒬₂) (E : Set (S × Ω)) :
    upperJointProb P f 𝒬₁ E ≤ upperJointProb P f 𝒬₂ E := upperJointLIntegral_mono_credal hsub _
/-- When every `P ω` is a probability measure, `upperJointProb P f 𝒬 E ≤ 1`. -/
theorem upperJointProb_le_one (hP : ∀ ω, IsProbabilityMeasure (P ω)) (f : Ω → Θ)
    (𝒬 : Set (Measure Θ)) (E : Set (S × Ω)) : upperJointProb P f 𝒬 E ≤ 1 := by
  rw [upperJointProb_apply]
  refine (upperJointLIntegral_le_iSup P f 𝒬
      (fun z ω ↦ E.indicator (1 : S × Ω → ℝ≥0∞) (z, ω))).trans (iSup_le fun ω ↦ ?_)
  have := hP ω
  have hind : ∀ z : S, E.indicator (1 : S × Ω → ℝ≥0∞) (z, ω) ≤ 1 := fun z ↦ by
    by_cases hz : (z, ω) ∈ E <;> simp [hz]
  exact (lintegral_mono hind).trans_eq (by simp)
/-- Nonnegativity of `upperJointProbReal`. -/
theorem upperJointProbReal_nonneg (P : Ω → Measure S) (f : Ω → Θ) (𝒬 : Set (Measure Θ))
    (E : Set (S × Ω)) : 0 ≤ upperJointProbReal P f 𝒬 E := ENNReal.toReal_nonneg
/-- Upper bound `upperJointProbReal P f 𝒬 E ≤ 1` when every `P ω` is a probability measure. -/
theorem upperJointProbReal_le_one (hP : ∀ ω, IsProbabilityMeasure (P ω)) (f : Ω → Θ)
    (𝒬 : Set (Measure Θ)) (E : Set (S × Ω)) : upperJointProbReal P f 𝒬 E ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using upperJointProb_le_one hP f 𝒬 E)
/-- Set monotonicity of `upperJointProbReal` when every `P ω` is a probability measure. -/
theorem upperJointProbReal_mono_set (hP : ∀ ω, IsProbabilityMeasure (P ω)) {E₁ E₂ : Set (S × Ω)}
    (hsub : E₁ ⊆ E₂) : upperJointProbReal P f 𝒬 E₁ ≤ upperJointProbReal P f 𝒬 E₂ :=
  ENNReal.toReal_mono ((upperJointProb_le_one hP f 𝒬 E₂).trans_lt ENNReal.one_lt_top).ne
    (upperJointProb_mono_set hsub)
/-- Credal monotonicity of `upperJointProbReal` when every `P ω` is a probability measure. -/
theorem upperJointProbReal_mono_credal (hP : ∀ ω, IsProbabilityMeasure (P ω))
    {𝒬₁ 𝒬₂ : Set (Measure Θ)} (hsub : 𝒬₁ ⊆ 𝒬₂) (E : Set (S × Ω)) :
    upperJointProbReal P f 𝒬₁ E ≤ upperJointProbReal P f 𝒬₂ E :=
  ENNReal.toReal_mono ((upperJointProb_le_one hP f 𝒬₂ E).trans_lt ENNReal.one_lt_top).ne
    (upperJointProb_mono_credal hsub E)

/-- **Imprecise Joint Markov Inequality (`≥` form)** for arbitrary `c : ℝ≥0∞` and `g`. -/
theorem mul_upperJointProb_ge_le (P : Ω → Measure S) (f : Ω → Θ) (𝒬 : Set (Measure Θ))
    (g : S → Ω → ℝ≥0∞) (c : ℝ≥0∞) :
    c * upperJointProb P f 𝒬 {p | c ≤ g p.1 p.2} ≤ upperJointLIntegral P f 𝒬 g := by
  rw [upperJointProb_apply, upperJointLIntegral_apply]; simp_rw [ENNReal.mul_iSup]
  refine iSup₂_le fun Q hQ ↦ iSup₂_le fun R hR ↦ ?_
  let ind : S × Ω → ℝ≥0∞ := ({p : S × Ω | c ≤ g p.1 p.2}).indicator 1
  have hind : ∀ z ω, c * ind (z, ω) ≤ g z ω := fun z ω ↦ by
    by_cases h : (z, ω) ∈ {p : S × Ω | c ≤ g p.1 p.2}
    · rw [show ind (z, ω) = 1 from Set.indicator_of_mem h 1, mul_one]; exact h
    · rw [show ind (z, ω) = 0 from Set.indicator_of_notMem h 1, mul_zero]; exact zero_le
  calc
    c * ∫⁻ ω, (∫⁻ z, ind (z, ω) ∂(P ω)) ∂R
      ≤ ∫⁻ ω, c * (∫⁻ z, ind (z, ω) ∂(P ω)) ∂R := lintegral_const_mul_le c _
    _ ≤ ∫⁻ ω, (∫⁻ z, c * ind (z, ω) ∂(P ω)) ∂R := lintegral_mono fun _ ↦ lintegral_const_mul_le c _
    _ ≤ ∫⁻ ω, (∫⁻ z, g z ω ∂(P ω)) ∂R := lintegral_mono fun ω ↦ lintegral_mono fun z ↦ hind z ω
    _ ≤ upperJointLIntegral P f 𝒬 g := le_upperJointLIntegral_of_mem hQ hR g
/-- **Imprecise Joint Markov Inequality (`>` form)** for arbitrary `c : ℝ≥0∞` and `g`. -/
theorem mul_upperJointProb_gt_le (P : Ω → Measure S) (f : Ω → Θ) (𝒬 : Set (Measure Θ))
    (g : S → Ω → ℝ≥0∞) (c : ℝ≥0∞) :
    c * upperJointProb P f 𝒬 {p | c < g p.1 p.2} ≤ upperJointLIntegral P f 𝒬 g := by
  have hsub : {p : S × Ω | c < g p.1 p.2} ⊆ {p : S × Ω | c ≤ g p.1 p.2} := by
    intro p hp; rw [mem_ofPred_eq] at hp ⊢; exact le_of_lt hp
  exact (mul_le_mul_right (upperJointProb_mono_set hsub) c).trans
    (mul_upperJointProb_ge_le P f 𝒬 g c)
/-- Reciprocal-threshold `ℝ≥0∞` Markov bound (`≥`) under `upperJointLIntegral ≤ 1` for `0 ≤ α`. -/
theorem upperJointProb_inv_le_of_upperJointLIntegral_le_one {g : S → Ω → ℝ≥0∞}
    (hbound : upperJointLIntegral P f 𝒬 g ≤ 1) {α : ℝ} (hα : 0 ≤ α) :
    upperJointProb P f 𝒬 {p | (ENNReal.ofReal α)⁻¹ ≤ g p.1 p.2} ≤ ENNReal.ofReal α := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · have hmarkov := (mul_upperJointProb_ge_le P f 𝒬 g ⊤).trans hbound
    simp only [ENNReal.ofReal_zero, ENNReal.inv_zero, nonpos_iff_eq_zero]; by_contra hne
    rw [ENNReal.top_mul hne, top_le_iff] at hmarkov; exact ENNReal.one_ne_top hmarkov
  · have hne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    have hmarkov := (mul_upperJointProb_ge_le P f 𝒬 g (ENNReal.ofReal α)⁻¹).trans hbound
    calc
      upperJointProb P f 𝒬 {p | (ENNReal.ofReal α)⁻¹ ≤ g p.1 p.2}
        = (ENNReal.ofReal α * (ENNReal.ofReal α)⁻¹) *
            upperJointProb P f 𝒬 {p | (ENNReal.ofReal α)⁻¹ ≤ g p.1 p.2} := by
          rw [ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
      _ = ENNReal.ofReal α * ((ENNReal.ofReal α)⁻¹ *
            upperJointProb P f 𝒬 {p | (ENNReal.ofReal α)⁻¹ ≤ g p.1 p.2}) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal α * 1 := mul_le_mul_right hmarkov _
      _ = ENNReal.ofReal α := mul_one _
/-- Strict-exceedance (`>`) reciprocal-threshold `ℝ≥0∞` Markov bound for `0 ≤ α`. -/
theorem upperJointProb_gt_inv_le_of_upperJointLIntegral_le_one {g : S → Ω → ℝ≥0∞}
    (hbound : upperJointLIntegral P f 𝒬 g ≤ 1) {α : ℝ} (hα : 0 ≤ α) :
    upperJointProb P f 𝒬 {p | (ENNReal.ofReal α)⁻¹ < g p.1 p.2} ≤ ENNReal.ofReal α := by
  have hsub : {p : S × Ω | (ENNReal.ofReal α)⁻¹ < g p.1 p.2} ⊆
      {p : S × Ω | (ENNReal.ofReal α)⁻¹ ≤ g p.1 p.2} := by
    intro p hp; rw [mem_ofPred_eq] at hp ⊢; exact le_of_lt hp
  exact (upperJointProb_mono_set hsub).trans
    (upperJointProb_inv_le_of_upperJointLIntegral_le_one hbound hα)
/-- **Real-valued reciprocal-threshold Markov bound (`≥` form)** for all `0 ≤ α`. -/
theorem upperJointProbReal_inv_le_of_upperJointLIntegral_le_one {g : S → Ω → ℝ≥0∞}
    (hbound : upperJointLIntegral P f 𝒬 g ≤ 1) {α : ℝ} (hα : 0 ≤ α) :
    upperJointProbReal P f 𝒬 {p | (ENNReal.ofReal α)⁻¹ ≤ g p.1 p.2} ≤ α :=
  ENNReal.toReal_le_of_le_ofReal hα (upperJointProb_inv_le_of_upperJointLIntegral_le_one hbound hα)
/-- **Real-valued strict-exceedance Markov bound (`>` form)** for all `0 ≤ α`. -/
theorem upperJointProbReal_gt_inv_le_of_upperJointLIntegral_le_one {g : S → Ω → ℝ≥0∞}
    (hbound : upperJointLIntegral P f 𝒬 g ≤ 1) {α : ℝ} (hα : 0 ≤ α) :
    upperJointProbReal P f 𝒬 {p | (ENNReal.ofReal α)⁻¹ < g p.1 p.2} ≤ α :=
  ENNReal.toReal_le_of_le_ofReal hα
    (upperJointProb_gt_inv_le_of_upperJointLIntegral_le_one hbound hα)

/-- **Factorized Kernel-Prior Bound**: if `∫⁻ z, e z (f ω) ∂(P ω) ≤ 1` for every `ω`, then
`upperJointLIntegral P f 𝒬 (fun z ω ↦ ρ (f ω) * e z (f ω)) ≤ ⨆ Q ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q`. -/
theorem upperJointLIntegral_factorized_le (hf : Measurable f) (𝒬 : Set (Measure Θ))
    {ρ : Θ → ℝ≥0∞} (hρ : Measurable ρ) {e : S → Θ → ℝ≥0∞}
    (he : ∀ ω : Ω, ∫⁻ z, e z (f ω) ∂(P ω) ≤ 1) :
    upperJointLIntegral P f 𝒬 (fun z ω ↦ ρ (f ω) * e z (f ω)) ≤ ⨆ Q ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q := by
  rw [upperJointLIntegral_le_iff]; intro Q hQ R hR
  have hinner : ∀ ω : Ω, (∫⁻ z, ρ (f ω) * e z (f ω) ∂(P ω)) ≤ ρ (f ω) := fun ω ↦ by
    by_cases htop : ρ (f ω) = ⊤
    · rw [htop]; exact le_top
    · rw [lintegral_const_mul' (ρ (f ω)) _ htop]
      exact (mul_le_mul_right (he ω) (ρ (f ω))).trans_eq (mul_one _)
  calc
    (∫⁻ ω, (∫⁻ z, ρ (f ω) * e z (f ω) ∂(P ω)) ∂R)
      ≤ ∫⁻ ω, ρ (f ω) ∂R := lintegral_mono hinner
    _ = ∫⁻ θ, ρ θ ∂(Measure.map f R) := (lintegral_map hρ hf).symm
    _ = ∫⁻ θ, ρ θ ∂Q := by rw [hR.2]
    _ ≤ ⨆ Q' ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q' := le_biSup (fun Q' ↦ ∫⁻ θ, ρ θ ∂Q') hQ
/-- **Unit Regularized Upper Joint Expectation** when `∀ Q ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q ≤ 1`. -/
theorem upperJointLIntegral_factorized_le_one (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : Measurable ρ) (hρ_le : ∀ Q ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q ≤ 1) {e : S → Θ → ℝ≥0∞}
    (he : ∀ ω : Ω, ∫⁻ z, e z (f ω) ∂(P ω) ≤ 1) :
    upperJointLIntegral P f 𝒬 (fun z ω ↦ ρ (f ω) * e z (f ω)) ≤ 1 :=
  (upperJointLIntegral_factorized_le hf 𝒬 hρ he).trans (iSup₂_le hρ_le)
/-- **Prior Upper-Probability Dominance**: `upperJointProbReal P f 𝒬 {p | f p.2 ∈ H}` is at most
`upperProb 𝒬 H`. -/
theorem upperJointProbReal_preimage_le_upperProb (hP : ∀ ω, IsProbabilityMeasure (P ω))
    (hf : Measurable f) (hne : 𝒬.Nonempty) (hQprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q)
    {H : Set Θ} (hH : MeasurableSet H) :
    upperJointProbReal P f 𝒬 {p | f p.2 ∈ H} ≤ upperProb 𝒬 H := by
  have hle_enn : upperJointProb P f 𝒬 {p | f p.2 ∈ H} ≤ ENNReal.ofReal (upperProb 𝒬 H) := by
    rw [upperJointProb_apply, upperJointLIntegral_le_iff]; intro Q hQ R hR; have := hQprob Q hQ
    have hinner : (fun ω : Ω ↦
        ∫⁻ z, ({p : S × Ω | f p.2 ∈ H}).indicator (1 : S × Ω → ℝ≥0∞) (z, ω) ∂(P ω)) =
        (f ⁻¹' H).indicator (1 : Ω → ℝ≥0∞) := by
      ext ω; have := hP ω; by_cases hω : f ω ∈ H <;> simp [hω]
    rw [hinner, lintegral_indicator_one (hf hH), ← Measure.map_apply hf hH, hR.2,
      ← ofReal_measureReal (measure_ne_top Q H)]
    exact ENNReal.ofReal_le_ofReal (le_upperProb_of_mem hQprob hQ H)
  exact ENNReal.toReal_le_of_le_ofReal (upperProb_nonneg hne hQprob H) hle_enn

/-- **Discontinuous Feature Lifting (`upperJointLIntegral`)** via `pullbackCredal f 𝒬` and `id`. -/
theorem upperJointLIntegral_id_pullbackCredal (P : Ω → Measure S) (f : Ω → Θ)
    (𝒬 : Set (Measure Θ)) (g : S → Ω → ℝ≥0∞) :
    upperJointLIntegral P (id : Ω → Ω) (pullbackCredal f 𝒬) g = upperJointLIntegral P f 𝒬 g := by
  apply le_antisymm
  · rw [upperJointLIntegral_le_iff]; intro R hR R' hR'
    rcases mem_pullbackCredal_iff.mp hR with ⟨Q, hQ, hRQ⟩
    rw [pullbackPriors_id hRQ.1, mem_singleton_iff] at hR'; subst hR'
    exact le_upperJointLIntegral_of_mem hQ hRQ g
  · rw [upperJointLIntegral_le_iff]; intro Q hQ R hR
    have hRid : R ∈ pullbackPriors (id : Ω → Ω) R := by
      rw [pullbackPriors_id hR.1]; exact mem_singleton R
    exact le_upperJointLIntegral_of_mem (mem_pullbackCredal_iff.mpr ⟨Q, hQ, hR⟩) hRid g
/-- **Discontinuous Feature Lifting (`upperJointProb`)** via `pullbackCredal f 𝒬` and `id`. -/
theorem upperJointProb_id_pullbackCredal (P : Ω → Measure S) (f : Ω → Θ)
    (𝒬 : Set (Measure Θ)) (E : Set (S × Ω)) :
    upperJointProb P (id : Ω → Ω) (pullbackCredal f 𝒬) E = upperJointProb P f 𝒬 E :=
  upperJointLIntegral_id_pullbackCredal P f 𝒬 _
/-- **Discontinuous Feature Lifting (`upperJointProbReal`)** via `pullbackCredal f 𝒬` and `id`. -/
theorem upperJointProbReal_id_pullbackCredal (P : Ω → Measure S) (f : Ω → Θ)
    (𝒬 : Set (Measure Θ)) (E : Set (S × Ω)) :
    upperJointProbReal P (id : Ω → Ω) (pullbackCredal f 𝒬) E = upperJointProbReal P f 𝒬 E := by
  rw [upperJointProbReal_apply, upperJointProbReal_apply, upperJointProb_id_pullbackCredal]

end UpperJointCalculus

section VacuousReduction
variable [MeasurableSingletonClass Ω] {P : Ω → Measure S} {f : Ω → Θ} {𝒬 : Set (Measure Θ)}

/-- **Vacuous-Prior Point-Mass Reduction (`ℝ≥0∞` expectation)** when
`∀ ω, Measure.dirac (f ω) ∈ 𝒬`. -/
theorem upperJointLIntegral_vacuous (hf : Measurable f)
    (hvac : ∀ ω : Ω, Measure.dirac (f ω) ∈ 𝒬) (g : S → Ω → ℝ≥0∞) :
    upperJointLIntegral P f 𝒬 g = ⨆ ω : Ω, ∫⁻ z, g z ω ∂(P ω) :=
  le_antisymm (upperJointLIntegral_le_iSup P f 𝒬 g) (iSup_le fun ω ↦ by
    simpa [lintegral_dirac] using
      le_upperJointLIntegral_of_mem (hvac ω) (mem_pullbackPriors_dirac hf rfl) g)
/-- **Vacuous-Prior Point-Mass Reduction (`ℝ≥0∞` joint conjunction probability)**. -/
theorem upperJointProb_vacuous_conj (hf : Measurable f)
    (hvac : ∀ ω : Ω, Measure.dirac (f ω) ∈ 𝒬) (H : Set Θ) {Φ : S → Prop}
    (hΦ : MeasurableSet {z : S | Φ z}) : upperJointProb P f 𝒬 {p | f p.2 ∈ H ∧ Φ p.1} =
      ⨆ ω ∈ {ω : Ω | f ω ∈ H}, P ω {z : S | Φ z} := by
  rw [upperJointProb_apply, upperJointLIntegral_vacuous hf hvac]; refine iSup_congr fun ω ↦ ?_
  by_cases hω : f ω ∈ H
  · have hind : (fun z : S ↦
        ({p : S × Ω | f p.2 ∈ H ∧ Φ p.1}).indicator (1 : S × Ω → ℝ≥0∞) (z, ω)) =
        ({z : S | Φ z}).indicator (1 : S → ℝ≥0∞) := by
      ext z; by_cases hz : Φ z
      · rw [Set.indicator_of_mem (show (z, ω) ∈ {p | f p.2 ∈ H ∧ Φ p.1} from ⟨hω, hz⟩),
          Set.indicator_of_mem (show z ∈ {z | Φ z} from hz)]; rfl
      · rw [Set.indicator_of_notMem (show (z, ω) ∉ {p | f p.2 ∈ H ∧ Φ p.1} from fun h ↦ hz h.2),
          Set.indicator_of_notMem (show z ∉ {z | Φ z} from hz)]
    rw [hind, lintegral_indicator_one hΦ, mem_ofPred_eq, ciSup_pos hω]
  · have h0 : ∀ z : S,
        ({p : S × Ω | f p.2 ∈ H ∧ Φ p.1}).indicator (1 : S × Ω → ℝ≥0∞) (z, ω) = 0 := fun z ↦
      Set.indicator_of_notMem (show (z, ω) ∉ {p | f p.2 ∈ H ∧ Φ p.1} from fun h ↦ hω h.1) _
    simp_rw [h0]; simp [hω]
/-- **Vacuous-Prior Frequentist Supremum-Over-the-Null (`ℝ` probability)**. -/
theorem upperJointProbReal_vacuous_conj (hP : ∀ ω, IsProbabilityMeasure (P ω)) (hf : Measurable f)
    (hvac : ∀ ω : Ω, Measure.dirac (f ω) ∈ 𝒬) (H : Set Θ) {Φ : S → Prop}
    (hΦ : MeasurableSet {z : S | Φ z}) : upperJointProbReal P f 𝒬 {p | f p.2 ∈ H ∧ Φ p.1} =
      ⨆ ω ∈ {ω : Ω | f ω ∈ H}, (P ω).real {z : S | Φ z} := by
  rw [upperJointProbReal_apply, upperJointProb_vacuous_conj hf hvac H hΦ]
  let φ : Ω → ℝ := fun ω ↦ ⨆ (_ : ω ∈ {ω' : Ω | f ω' ∈ H}), (P ω).real {z : S | Φ z}
  have hφ_nonneg : ∀ ω : Ω, 0 ≤ φ ω := fun ω ↦ by
    by_cases hω : f ω ∈ H <;> simp [φ, hω, measureReal_nonneg]
  have hφ_le_one : ∀ ω : Ω, φ ω ≤ 1 := fun ω ↦ by
    have := hP ω; by_cases hω : f ω ∈ H
    · simp only [φ, mem_ofPred_eq, ciSup_pos hω]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    · simp [φ, hω]
  have hφ_bdd : BddAbove (Set.range φ) := ⟨1, by rintro _ ⟨ω, rfl⟩; exact hφ_le_one ω⟩
  have hterm : ∀ ω : Ω, (⨆ (_ : ω ∈ {ω' : Ω | f ω' ∈ H}), P ω {z : S | Φ z}) =
      ENNReal.ofReal (φ ω) := fun ω ↦ by
    have := hP ω; by_cases hω : f ω ∈ H
    · simp [φ, hω, ofReal_measureReal (measure_ne_top (P ω) _)]
    · simp [φ, hω]
  simp_rw [hterm]; rcases isEmpty_or_nonempty Ω with _ | _
  · simp [φ]
  · refine le_antisymm
      (ENNReal.toReal_le_of_le_ofReal (Real.iSup_nonneg hφ_nonneg)
        (iSup_le fun ω ↦ ENNReal.ofReal_le_ofReal (le_ciSup hφ_bdd ω)))
      (ciSup_le fun ω ↦ ?_)
    have htop : (⨆ ω' : Ω, ENNReal.ofReal (φ ω')) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (iSup_le fun ω' ↦ by simpa using ENNReal.ofReal_le_ofReal (hφ_le_one ω'))
    exact (ENNReal.toReal_ofReal (hφ_nonneg ω)).symm.trans_le
      (ENNReal.toReal_mono htop (le_iSup (fun ω' : Ω ↦ ENNReal.ofReal (φ ω')) ω))
end VacuousReduction

end UpperJoint

/-! ### 5. Domain-authentic `[Nontrivial]` witnesses on `Bool` -/

section BoolWitnesses

/-- Positive and negative membership witnesses for `pullbackPriors` on `Bool`. -/
theorem exists_mem_and_notMem_pullbackPriors_bool :
    ∃ R₁ R₂ : Measure Bool, IsProbabilityMeasure R₁ ∧ IsProbabilityMeasure R₂ ∧
      R₁ ∈ pullbackPriors (id : Bool → Bool) (Measure.dirac true) ∧
      R₂ ∉ pullbackPriors (id : Bool → Bool) (Measure.dirac true) := by
  refine ⟨Measure.dirac true, Measure.dirac false, inferInstance, inferInstance,
    mem_pullbackPriors_dirac measurable_id rfl, ?_⟩
  rw [pullbackPriors_id inferInstance, mem_singleton_iff]; intro heq
  have hval := congrArg (fun μ : Measure Bool ↦ μ {true}) heq; simp at hval
/-- Non-uniqueness witness on `Bool` for the non-injective map `fun _ : Bool ↦ true`. -/
theorem exists_two_distinct_mem_pullbackPriors_bool : ∃ R₁ R₂ : Measure Bool, R₁ ≠ R₂ ∧
    R₁ ∈ pullbackPriors (fun _ : Bool ↦ true) (Measure.dirac true) ∧
    R₂ ∈ pullbackPriors (fun _ : Bool ↦ true) (Measure.dirac true) := by
  refine ⟨Measure.dirac true, Measure.dirac false, ?_,
    mem_pullbackPriors_dirac measurable_const rfl, mem_pullbackPriors_dirac measurable_const rfl⟩
  intro heq; have hval := congrArg (fun μ : Measure Bool ↦ μ {true}) heq; simp at hval
/-- Strict pullback ambiguity witness on `Bool` separating `0` and `1` for `upperJointProbReal`. -/
theorem exists_strict_lt_upperJointProbReal_bool :
    upperJointProbReal (fun ω : Bool ↦ Measure.dirac ω) (id : Bool → Bool)
      {Measure.dirac false} {p : Bool × Bool | p.1 = true} = 0 ∧
    upperJointProbReal (fun ω : Bool ↦ Measure.dirac ω) (fun _ : Bool ↦ true)
      {Measure.dirac true} {p : Bool × Bool | p.1 = true} = 1 := by
  constructor
  · have hzero : upperJointProb (fun ω : Bool ↦ Measure.dirac ω) (id : Bool → Bool)
        {Measure.dirac false} {p : Bool × Bool | p.1 = true} = 0 := by
      rw [upperJointProb_apply, upperJointLIntegral_apply, iSup_singleton,
        pullbackPriors_id inferInstance, iSup_singleton]; simp
    rw [upperJointProbReal_apply, hzero, ENNReal.toReal_zero]
  · have hone : upperJointProb (fun ω : Bool ↦ Measure.dirac ω) (fun _ : Bool ↦ true)
        {Measure.dirac true} {p : Bool × Bool | p.1 = true} = 1 := by
      refine le_antisymm (upperJointProb_le_one (fun _ ↦ inferInstance) _ _ _) ?_
      have hmem := mem_pullbackPriors_dirac (f := fun _ : Bool ↦ true) measurable_const
        (ω := true) rfl
      have hval : (∫⁻ ω : Bool, (∫⁻ z : Bool,
          ({p : Bool × Bool | p.1 = true}).indicator (1 : Bool × Bool → ℝ≥0∞) (z, ω)
            ∂(Measure.dirac ω)) ∂(Measure.dirac true)) = 1 := by simp
      exact hval ▸ le_upperJointLIntegral_of_mem (Set.mem_singleton _) hmem _
    rw [upperJointProbReal_apply, hone, ENNReal.toReal_one]

/-- **Credal Event-Envelope Inclusion**: every probability credal family `𝒬`
is contained in `{Q | IsProbabilityMeasure Q ∧ ∀ H, Q.real H ≤ upperProb 𝒬 H}`. -/
theorem credal_subset_setOf_measureReal_le_upperProb {Θ : Type*} [MeasurableSpace Θ]
    {𝒬 : Set (Measure Θ)} (hQprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) :
    𝒬 ⊆ {Q : Measure Θ | IsProbabilityMeasure Q ∧ ∀ H : Set Θ, Q.real H ≤ upperProb 𝒬 H} :=
  fun Q hQ ↦ ⟨hQprob Q hQ, fun H ↦ le_upperProb_of_mem hQprob hQ H⟩

/-- **Refutation of Event-Only Credal Recovery (`\eqref{eq:credal}`) and Gamble Separation**: on
`Fin 3`, for the closed convex credal set `𝒬 = conv{δ_0, (1/2) δ_1 + (1/2) δ_2}`, the probability
measure `P = (1/2) δ_0 + (1/2) δ_1` satisfies `P.real H ≤ upperProb 𝒬 H` on every event
`H : Set (Fin 3)` yet `P ∉ 𝒬`, while a bounded gamble `g : Fin 3 → ℝ` strictly separates `P` from
`𝒬` via upper expectation. -/
theorem exists_finThree_notMem_credal_forall_measureReal_le_upperProb :
    let Q₁ : Measure (Fin 3) := Measure.dirac 0
    let Q₂ : Measure (Fin 3) :=
      ENNReal.ofReal (1 / 2) • Measure.dirac 1 + ENNReal.ofReal (1 / 2) • Measure.dirac 2
    let 𝒬 : Set (Measure (Fin 3)) :=
      {Q | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        Q = ENNReal.ofReal (1 - t) • Q₁ + ENNReal.ofReal t • Q₂}
    let P : Measure (Fin 3) :=
      ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 1
    𝒬.Nonempty ∧ (∀ Q ∈ 𝒬, IsProbabilityMeasure Q) ∧ Convex ℝ≥0 𝒬 ∧
      IsProbabilityMeasure P ∧ (∀ H : Set (Fin 3), P.real H ≤ upperProb 𝒬 H) ∧ P ∉ 𝒬 ∧
      ∃ g : Fin 3 → ℝ, (⨆ Q ∈ 𝒬, ∫ x, g x ∂Q) < ∫ x, g x ∂P := by
  intro Q₁ Q₂ 𝒬 P
  have hQ₁_prob : IsProbabilityMeasure Q₁ := inferInstance
  have hQ₂_prob : IsProbabilityMeasure Q₂ := ⟨by
    simp only [Q₂, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hQ₁_mem : Q₁ ∈ 𝒬 := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [Q₁]⟩
  have hQ₂_mem : Q₂ ∈ 𝒬 := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [Q₂]⟩
  have h𝒬_prob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q := by
    rintro Q ⟨t, ht, rfl⟩; refine ⟨?_⟩
    simp only [Q₁, Q₂, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]
  have h𝒬_conv : Convex ℝ≥0 𝒬 := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b _ _ hab
    have habr : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    refine ⟨(a : ℝ) * t₁ + (b : ℝ) * t₂,
      ⟨add_nonneg (mul_nonneg a.coe_nonneg ht₁.1) (mul_nonneg b.coe_nonneg ht₂.1),
        by nlinarith [ht₁.2, ht₂.2, a.coe_nonneg, b.coe_nonneg]⟩, Measure.ext fun s _ ↦ ?_⟩
    simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      show 1 - ((a : ℝ) * t₁ + (b : ℝ) * t₂) = (a : ℝ) * (1 - t₁) + (b : ℝ) * (1 - t₂) by linarith,
      ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (sub_nonneg.mpr ht₁.2))
        (mul_nonneg b.coe_nonneg (sub_nonneg.mpr ht₂.2)),
      ENNReal.ofReal_add (mul_nonneg a.coe_nonneg ht₁.1) (mul_nonneg b.coe_nonneg ht₂.1),
      ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
      ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg]
    ring
  have hdom : ∀ H : Set (Fin 3), P.real H ≤ upperProb 𝒬 H := fun H ↦ by
    by_cases h0 : (0 : Fin 3) ∈ H
    · have hQ₁H : Q₁.real H = 1 := by simp [Q₁, Measure.real, h0]
      have hP1 : P.real H ≤ 1 := by have := hP_prob; exact measureReal_le_one
      exact hP1.trans (hQ₁H ▸ le_upperProb_of_mem h𝒬_prob hQ₁_mem H)
    · by_cases h1 : (1 : Fin 3) ∈ H
      · have hPH : P.real H = 1 / 2 := by
          simp [P, Measure.real, Set.indicator_of_notMem h0, Set.indicator_of_mem h1]
        have hQ₂H : 1 / 2 ≤ Q₂.real H := by
          by_cases h2 : (2 : Fin 3) ∈ H
          · have hQ₂H_enn : Q₂ H = 1 := by
              simp only [Q₂, add_apply, smul_apply, Measure.dirac_apply' _ (.of_discrete),
                Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, smul_eq_mul,
                mul_one]
              rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
            rw [Measure.real, hQ₂H_enn]; norm_num
          · simp [Q₂, Measure.real, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
        exact (hPH.symm ▸ hQ₂H).trans (le_upperProb_of_mem h𝒬_prob hQ₂_mem H)
      · have hPH : P.real H = 0 := by
          simp [P, Measure.real, Set.indicator_of_notMem h0, Set.indicator_of_notMem h1]
        exact hPH ▸ upperProb_nonneg ⟨Q₁, hQ₁_mem⟩ h𝒬_prob H
  have hnotMem : P ∉ 𝒬 := by
    rintro ⟨t, _, heq⟩
    have h1 := congrArg (fun μ : Measure (Fin 3) ↦ μ {(1 : Fin 3)}) heq
    have h2 := congrArg (fun μ : Measure (Fin 3) ↦ μ {(2 : Fin 3)}) heq
    simp only [P, Q₁, Q₂, add_apply, smul_apply, Measure.dirac_apply' _ (.of_discrete),
      Set.mem_singleton_iff, Fin.reduceEq, not_false_eq_true, Set.indicator_of_notMem,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
      at h1 h2
    exact absurd (h1.trans h2.symm) (by norm_num)
  have hsep : ∃ g : Fin 3 → ℝ, (⨆ Q ∈ 𝒬, ∫ x, g x ∂Q) < ∫ x, g x ∂P := by
    let g : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 else if i = 2 then -1 else 0
    refine ⟨g, ?_⟩
    have hQ_zero : ∀ Q ∈ 𝒬, ∫ x, g x ∂Q = 0 := by
      intro Q hQ
      have := h𝒬_prob Q hQ
      rcases hQ with ⟨t, ht, rfl⟩
      rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
      simp only [Q₁, Q₂, g, add_apply, smul_apply, Measure.dirac_apply' _ (.of_discrete),
        Set.mem_singleton_iff, Fin.isValue, Fin.reduceEq, ↓reduceIte, not_false_eq_true,
        Set.indicator_of_mem, Set.indicator_of_notMem, Pi.one_apply, smul_eq_mul, mul_zero,
        mul_one, add_zero, zero_add, Measure.real, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    have hsup0 : (⨆ Q ∈ 𝒬, ∫ x, g x ∂Q) ≤ 0 := by
      refine ciSup_le fun Q ↦ ?_
      by_cases hQ : Q ∈ 𝒬
      · simp [hQ, hQ_zero Q hQ]
      · simp [hQ]
    have hPg : ∫ x, g x ∂P = 1 / 2 := by
      rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
      simp only [P, g, add_apply, smul_apply, Measure.dirac_apply' _ (.of_discrete),
        Set.mem_singleton_iff, Fin.isValue, Fin.reduceEq, ↓reduceIte, not_false_eq_true,
        Set.indicator_of_mem, Set.indicator_of_notMem, Pi.one_apply, smul_eq_mul, mul_zero,
        mul_one, add_zero, zero_add, Measure.real]
      norm_num
    linarith
  exact ⟨⟨Q₁, hQ₁_mem⟩, h𝒬_prob, h𝒬_conv, hP_prob, hdom, hnotMem, hsep⟩

end BoolWitnesses

end Papers.arxiv_2410_01427

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Gołębiowski, "Remetrizing
   dynamical systems to control distances of points in time", arXiv:2412.03711,
   https://arxiv.org/abs/2412.03711. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Papers.arxiv_2412_03711.Defs

/-!
# Compatible Metrics, Finite Equicontinuity, and Metric Composition

Compatible metric API, maps and families admitting moduli of continuity, composition powers `𝓕^n`,
generated semigroups `⟨𝓕⟩`, finite equicontinuity, and metric composition `ω ∘ ρ` for
Krzysztof Gołębiowski, *Remetrizing dynamical systems to control distances of points in time*
(`arXiv:2412.03711`, 2025-03-19), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03711.IsCompatibleMetric`: compatibility of a `MetricSpace X` structure
  with a given `TopologicalSpace X`.
* `Papers.arxiv_2412_03711.AdmitsModulus`, `Papers.arxiv_2412_03711.FamilyAdmitsModulus`:
  maps and families admitting a modulus of continuity.
* `Papers.arxiv_2412_03711.familyPow`, `Papers.arxiv_2412_03711.semigroupGenerated`,
  `Papers.arxiv_2412_03711.IsFinitelyEquicontinuous`: composition powers `𝓕^n`, generated
  semigroup `⟨𝓕⟩`, and finite equicontinuity.
* `Papers.arxiv_2412_03711.equicontinuous_of_uniformContinuous_id`,
  `Papers.arxiv_2412_03711.ModulusOfContinuity.compMetricSpace`,
  `Papers.arxiv_2412_03711.equicontinuous_compMetricSpace`: equicontinuity pushforward and
  metric composition `ω ∘ ρ`.

## Source correspondence

* Notation and terminology (`main.tex`, lines 94–102):
  `AdmitsModulus`, `FamilyAdmitsModulus`, `equicontinuous_iff_ediam`, `familyPow`.
* `\label{rownosc a modul}` (`main.tex`, lines 104–107):
  `equicontinuous_of_uniformContinuous_id`, `ModulusOfContinuity.compMetricSpace`,
  `equicontinuous_compMetricSpace`.
* `\label{skladanie}` (`main.tex`, lines 166–175):
  `IsFinitelyEquicontinuous`, `uniformEquicontinuous_familyPow`,
  `isFinitelyEquicontinuous_of_uniformEquicontinuous`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2412_03711

open Filter Set Topology
open scoped NNReal ENNReal Uniformity

/-! ### Compatible metrics on topological spaces -/

/-- A metric space structure `d` on `X` is compatible with `[tX : TopologicalSpace X]` when the
topology induced by `d` agrees with `tX`. -/
def IsCompatibleMetric {X : Type*} [tX : TopologicalSpace X] (d : MetricSpace X) : Prop :=
  d.toUniformSpace.toTopologicalSpace = tX

theorem isCompatibleMetric_def {X : Type*} [tX : TopologicalSpace X] (d : MetricSpace X) :
    IsCompatibleMetric d = (d.toUniformSpace.toTopologicalSpace = tX) := by
  rfl

@[simp, grind =]
theorem isCompatibleMetric_iff {X : Type*} [tX : TopologicalSpace X] (d : MetricSpace X) :
    IsCompatibleMetric d ↔ d.toUniformSpace.toTopologicalSpace = tX := by
  rfl

/-- Every metrizable space carries a canonical compatible metric. -/
theorem isCompatibleMetric_metrizableSpaceMetric (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] :
    IsCompatibleMetric (TopologicalSpace.metrizableSpaceMetric X) := by
  rfl

theorem IsCompatibleMetric.nhds_eq {X : Type*} [tX : TopologicalSpace X] {d : MetricSpace X}
    (hd : IsCompatibleMetric d) (x : X) :
    @nhds X d.toUniformSpace.toTopologicalSpace x = @nhds X tX x := by
  rw [isCompatibleMetric_iff] at hd
  rw [hd]

theorem IsCompatibleMetric.isOpen_iff {X : Type*} [tX : TopologicalSpace X] {d : MetricSpace X}
    (hd : IsCompatibleMetric d) (s : Set X) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d.dist y x < ε → y ∈ s := by
  rw [isCompatibleMetric_iff] at hd
  rw [← hd]
  exact @Metric.isOpen_iff X d.toPseudoMetricSpace s

theorem IsCompatibleMetric.tendsto_nhds_iff {X ι : Type*} [tX : TopologicalSpace X]
    {d : MetricSpace X} (hd : IsCompatibleMetric d) {l : Filter ι} {u : ι → X} {x : X} :
    Tendsto u l (𝓝 x) ↔ Tendsto (fun i ↦ d.dist (u i) x) l (𝓝 0) := by
  rw [isCompatibleMetric_iff] at hd
  rw [← hd]
  exact @tendsto_iff_dist_tendsto_zero X ι d.toPseudoMetricSpace u l x

/-! ### Admitting a modulus of continuity, compositions, and equicontinuity -/

/-- A function `f : X → Y` between metric spaces `(X, d)` and `(Y, ρ)` admits the modulus of
continuity `ω` if `ρ(f(x), f(y)) ≤ ω(d(x, y))` for all `x, y ∈ X`. -/
def AdmitsModulus {X Y : Type*} (d : MetricSpace X) (ρ : MetricSpace Y) (f : X → Y)
    (ω : ModulusOfContinuity) : Prop :=
  ∀ x y : X, @nndist Y ρ.toNNDist (f x) (f y) ≤ ω (@nndist X d.toNNDist x y)

theorem admitsModulus_def {X Y : Type*} (d : MetricSpace X) (ρ : MetricSpace Y) (f : X → Y)
    (ω : ModulusOfContinuity) :
    AdmitsModulus d ρ f ω =
      (∀ x y : X, @nndist Y ρ.toNNDist (f x) (f y) ≤ ω (@nndist X d.toNNDist x y)) := by
  rfl

@[simp, grind =]
theorem admitsModulus_iff {X Y : Type*} {d : MetricSpace X} {ρ : MetricSpace Y} {f : X → Y}
    {ω : ModulusOfContinuity} :
    AdmitsModulus d ρ f ω ↔
      ∀ x y : X, @nndist Y ρ.toNNDist (f x) (f y) ≤ ω (@nndist X d.toNNDist x y) := by
  rfl

theorem admitsModulus_iff_dist {X Y : Type*} {d : MetricSpace X} {ρ : MetricSpace Y} {f : X → Y}
    {ω : ModulusOfContinuity} :
    AdmitsModulus d ρ f ω ↔
      ∀ x y : X, ρ.dist (f x) (f y) ≤ (ω (@nndist X d.toNNDist x y) : ℝ) := by
  let _ : MetricSpace X := d
  let _ : MetricSpace Y := ρ
  simp only [admitsModulus_iff, ← NNReal.coe_le_coe]
  rfl

/-- Admitting the linear modulus `t ↦ K t` is equivalent to `LipschitzWith K`. -/
theorem admitsModulus_linearModulus_iff_lipschitzWith {X Y : Type*} (d : MetricSpace X)
    (ρ : MetricSpace Y) (f : X → Y) (K : ℝ≥0) :
    AdmitsModulus d ρ f (ModulusOfContinuity.linearModulus K) ↔
      @LipschitzWith X Y d.toPseudoEMetricSpace ρ.toPseudoEMetricSpace K f := by
  let _ : MetricSpace X := d
  let _ : MetricSpace Y := ρ
  simp only [admitsModulus_iff, ModulusOfContinuity.linearModulus_apply,
    lipschitzWith_iff_dist_le_mul]
  constructor <;> intro h x y
  · exact_mod_cast h x y
  · exact_mod_cast h x y

theorem AdmitsModulus.mono {X Y : Type*} {d : MetricSpace X} {ρ : MetricSpace Y} {f : X → Y}
    {ω₁ ω₂ : ModulusOfContinuity} (hf : AdmitsModulus d ρ f ω₁) (hω : ω₁ ≤ ω₂) :
    AdmitsModulus d ρ f ω₂ :=
  fun x y ↦ (hf x y).trans (hω _)

/-- Any map admitting a modulus of continuity is uniformly continuous. -/
theorem AdmitsModulus.uniformContinuous {X Y : Type*} {d : MetricSpace X} {ρ : MetricSpace Y}
    {f : X → Y} {ω : ModulusOfContinuity} (hf : AdmitsModulus d ρ f ω) :
    @UniformContinuous X Y d.toUniformSpace ρ.toUniformSpace f := by
  let _ : MetricSpace X := d
  let _ : MetricSpace Y := ρ
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hlim : Tendsto (fun t : ℝ≥0 ↦ (ω t : ℝ)) (𝓝 0) (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp ω.tendsto_zero
  rcases (Metric.tendsto_nhds_nhds.mp hlim) ε hε with ⟨δ, hδ, hωδ⟩
  refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩
  have hnnd : dist (nndist x y) (0 : ℝ≥0) < δ := by
    simpa [NNReal.dist_eq, ← dist_nndist] using hxy
  have hlt := hωδ hnnd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ω _).coe_nonneg] at hlt
  exact (NNReal.coe_le_coe.mpr (hf x y)).trans_lt hlt

/-- A family `𝓕 ⊆ Y^X` admits the modulus `ω` when every `f ∈ 𝓕` admits `ω`. -/
def FamilyAdmitsModulus {X Y : Type*} (d : MetricSpace X) (ρ : MetricSpace Y) (F : Set (X → Y))
    (ω : ModulusOfContinuity) : Prop :=
  ∀ f ∈ F, AdmitsModulus d ρ f ω

theorem familyAdmitsModulus_def {X Y : Type*} (d : MetricSpace X) (ρ : MetricSpace Y)
    (F : Set (X → Y)) (ω : ModulusOfContinuity) :
    FamilyAdmitsModulus d ρ F ω = ∀ f ∈ F, AdmitsModulus d ρ f ω := by
  rfl

@[simp, grind =]
theorem familyAdmitsModulus_iff {X Y : Type*} {d : MetricSpace X} {ρ : MetricSpace Y}
    {F : Set (X → Y)} {ω : ModulusOfContinuity} :
    FamilyAdmitsModulus d ρ F ω ↔ ∀ f ∈ F, AdmitsModulus d ρ f ω := by
  rfl

/-- Any family admitting a modulus of continuity is uniformly equicontinuous. -/
theorem FamilyAdmitsModulus.uniformEquicontinuous {X Y : Type*} {d : MetricSpace X}
    {ρ : MetricSpace Y} {F : Set (X → Y)} {ω : ModulusOfContinuity}
    (hF : FamilyAdmitsModulus d ρ F ω) :
    @Set.UniformEquicontinuous Y X ρ.toUniformSpace d.toUniformSpace F := by
  let _ : MetricSpace X := d
  let _ : MetricSpace Y := ρ
  rw [Set.UniformEquicontinuous, Metric.uniformEquicontinuous_iff]
  intro ε hε
  have hlim : Tendsto (fun t : ℝ≥0 ↦ (ω t : ℝ)) (𝓝 0) (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp ω.tendsto_zero
  rcases (Metric.tendsto_nhds_nhds.mp hlim) ε hε with ⟨δ, hδ, hωδ⟩
  refine ⟨δ, hδ, fun x y hxy ⟨f, hfF⟩ ↦ ?_⟩
  have hnnd : dist (nndist x y) (0 : ℝ≥0) < δ := by
    simpa [NNReal.dist_eq, ← dist_nndist] using hxy
  have hlt := hωδ hnnd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ω _).coe_nonneg] at hlt
  exact (NNReal.coe_le_coe.mpr (hF f hfF x y)).trans_lt hlt

/-- Equivalence between `Set.Equicontinuous` and the neighbourhood image-diameter formulation
`∀ x, ∀ ε > 0, ∃ U ∈ 𝓝 x, ∀ f ∈ 𝓕, diam_ρ(f(U)) ≤ ε` (stated via `Metric.ediam` to avoid
unbounded-diameter junk values). -/
theorem equicontinuous_iff_ediam {X Y : Type*} [TopologicalSpace X] (ρ : MetricSpace Y)
    (F : Set (X → Y)) :
    @Set.Equicontinuous X Y ‹TopologicalSpace X› ρ.toUniformSpace F ↔
      ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 x, ∀ f ∈ F,
        @Metric.ediam Y ρ.toEDist (f '' U) ≤ ENNReal.ofReal ε := by
  let _ : MetricSpace Y := ρ
  constructor
  · intro hF x ε hε
    have hx := (Metric.equicontinuousAt_iff_pair.mp (hF x)) ε hε
    rcases hx with ⟨U, hU, hpair⟩
    refine ⟨U, hU, fun f hf ↦ Metric.ediam_le fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    rcases hy₁ with ⟨a, ha, rfl⟩
    rcases hy₂ with ⟨b, hb, rfl⟩
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hpair a ha b hb ⟨f, hf⟩).le
  · intro hF x
    rw [Metric.equicontinuousAt_iff_pair]
    intro ε hε
    rcases hF x (ε / 2) (half_pos hε) with ⟨U, hU, hdiam⟩
    refine ⟨U, hU, fun a ha b hb ⟨f, hf⟩ ↦ ?_⟩
    have ha_mem : f a ∈ f '' U := ⟨a, ha, rfl⟩
    have hb_mem : f b ∈ f '' U := ⟨b, hb, rfl⟩
    have hed : edist (f a) (f b) ≤ ENNReal.ofReal (ε / 2) :=
      (Metric.edist_le_ediam_of_mem ha_mem hb_mem).trans (hdiam f hf)
    have hd : dist (f a) (f b) ≤ ε / 2 := by
      rw [dist_edist]
      exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hed
    linarith

/-- Union of two equicontinuous families is equicontinuous. -/
theorem equicontinuous_union {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {F₁ F₂ : Set (X → Y)} (h₁ : F₁.Equicontinuous) (h₂ : F₂.Equicontinuous) :
    (F₁ ∪ F₂).Equicontinuous := by
  intro x U hU
  filter_upwards [h₁ x U hU, h₂ x U hU] with y hy₁ hy₂ ⟨f, hf⟩
  rcases hf with hf | hf
  · exact hy₁ ⟨f, hf⟩
  · exact hy₂ ⟨f, hf⟩

/-- Finite indexed union of equicontinuous families is equicontinuous. -/
theorem equicontinuous_biUnion_finset {X Y ι : Type*} [TopologicalSpace X] [UniformSpace Y]
    (s : Finset ι) {F : ι → Set (X → Y)} (hF : ∀ i ∈ s, (F i).Equicontinuous) :
    (⋃ i ∈ s, F i).Equicontinuous := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x U _
    exact Filter.Eventually.of_forall fun _ ⟨_, hf⟩ ↦ by simp at hf
  | @insert a s _ ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    exact equicontinuous_union (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Union of two uniformly equicontinuous families is uniformly equicontinuous. -/
theorem uniformEquicontinuous_union {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {F₁ F₂ : Set (X → Y)} (h₁ : F₁.UniformEquicontinuous) (h₂ : F₂.UniformEquicontinuous) :
    (F₁ ∪ F₂).UniformEquicontinuous := by
  intro U hU
  filter_upwards [h₁ U hU, h₂ U hU] with p hp₁ hp₂ ⟨f, hf⟩
  rcases hf with hf | hf
  · exact hp₁ ⟨f, hf⟩
  · exact hp₂ ⟨f, hf⟩

/-- Finite indexed union of uniformly equicontinuous families is uniformly equicontinuous. -/
theorem uniformEquicontinuous_biUnion_finset {X Y ι : Type*} [UniformSpace X] [UniformSpace Y]
    (s : Finset ι) {F : ι → Set (X → Y)} (hF : ∀ i ∈ s, (F i).UniformEquicontinuous) :
    (⋃ i ∈ s, F i).UniformEquicontinuous := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro U _
    exact Filter.Eventually.of_forall fun _ ⟨_, hf⟩ ↦ by simp at hf
  | @insert a s _ ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    exact uniformEquicontinuous_union (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- `n`-fold composition power `𝓕^n` of a family `𝓕 ⊆ X^X`, with `𝓕^0 = {id}`. -/
def familyPow {X : Type*} (F : Set (X → X)) : ℕ → Set (X → X)
  | 0 => {id}
  | n + 1 => Set.image2 Function.comp F (familyPow F n)

@[simp, grind =]
theorem familyPow_zero {X : Type*} (F : Set (X → X)) : familyPow F 0 = {id} := by
  rfl

@[simp, grind =]
theorem familyPow_succ {X : Type*} (F : Set (X → X)) (n : ℕ) :
    familyPow F (n + 1) = Set.image2 Function.comp F (familyPow F n) := by
  rfl

theorem familyPow_one {X : Type*} (F : Set (X → X)) : familyPow F 1 = F := by
  ext f
  simp

theorem comp_mem_familyPow_add {X : Type*} {F : Set (X → X)} {m n : ℕ} {g f : X → X}
    (hg : g ∈ familyPow F m) (hf : f ∈ familyPow F n) :
    g ∘ f ∈ familyPow F (m + n) := by
  induction m generalizing g with
  | zero =>
    rw [familyPow_zero, mem_singleton_iff] at hg
    subst hg
    simpa using hf
  | succ m ih =>
    rw [familyPow_succ] at hg
    rcases hg with ⟨h₁, hh₁, h₂, hh₂, rfl⟩
    rw [Nat.succ_add, familyPow_succ]
    exact ⟨h₁, hh₁, h₂ ∘ f, ih hh₂, Function.comp_assoc h₁ h₂ f⟩

theorem familyPow_add {X : Type*} (F : Set (X → X)) (m n : ℕ) :
    familyPow F (m + n) = Set.image2 Function.comp (familyPow F m) (familyPow F n) := by
  ext h
  constructor
  · intro hh
    induction m generalizing h with
    | zero =>
      exact ⟨id, by simp, h, by simpa using hh, rfl⟩
    | succ m ih =>
      rw [Nat.succ_add, familyPow_succ] at hh
      rcases hh with ⟨f₁, hf₁, g, hg, rfl⟩
      rcases ih g hg with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
      exact ⟨f₁ ∘ g₁, ⟨f₁, hf₁, g₁, hg₁, rfl⟩, g₂, hg₂, (Function.comp_assoc f₁ g₁ g₂).symm⟩
  · rintro ⟨g, hg, f, hf, rfl⟩
    exact comp_mem_familyPow_add hg hf

theorem familyPow_mono {X : Type*} {F₁ F₂ : Set (X → X)} (h : F₁ ⊆ F₂) (n : ℕ) :
    familyPow F₁ n ⊆ familyPow F₂ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [familyPow_succ, familyPow_succ]
    rintro _ ⟨f, hf, g, hg, rfl⟩
    exact ⟨f, h hf, g, ih hg, rfl⟩

@[simp]
theorem familyPow_singleton {X : Type*} (f : X → X) (n : ℕ) :
    familyPow {f} n = {f^[n]} := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext g
    simp only [familyPow_succ, ih, image2_singleton_left, image_singleton, mem_singleton_iff]
    rw [Function.iterate_succ, (Function.Commute.iterate_self f n).comp_eq]

theorem finite_familyPow {X : Type*} {F : Set (X → X)} (hF : F.Finite) (n : ℕ) :
    (familyPow F n).Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [familyPow_succ]
    exact hF.image2 Function.comp ih

theorem continuous_of_mem_familyPow {X : Type*} [TopologicalSpace X] {F : Set (X → X)}
    (hF : ∀ f ∈ F, Continuous f) {n : ℕ} {g : X → X} (hg : g ∈ familyPow F n) :
    Continuous g := by
  induction n generalizing g with
  | zero =>
    rw [familyPow_zero, mem_singleton_iff] at hg
    subst hg
    exact continuous_id
  | succ n ih =>
    rw [familyPow_succ] at hg
    rcases hg with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    exact (hF f₁ hf₁).comp (ih hf₂)

/-- The transformation semigroup `⟨𝓕⟩ = ⋃_{n > 0} 𝓕^n` generated by `𝓕 ⊆ X^X`. -/
def semigroupGenerated {X : Type*} (F : Set (X → X)) : Set (X → X) :=
  ⋃ n > 0, familyPow F n

theorem semigroupGenerated_def {X : Type*} (F : Set (X → X)) :
    semigroupGenerated F = ⋃ n > 0, familyPow F n := by
  rfl

@[simp, grind =]
theorem mem_semigroupGenerated_iff {X : Type*} {F : Set (X → X)} {g : X → X} :
    g ∈ semigroupGenerated F ↔ ∃ n > 0, g ∈ familyPow F n := by
  simp [semigroupGenerated]

/-- A family `𝓕 ⊆ X^X` on `(X, d)` is *finitely equicontinuous* iff `𝓕^n` is equicontinuous for
every `n > 0`. -/
def IsFinitelyEquicontinuous {X : Type*} [TopologicalSpace X] (d : MetricSpace X)
    (F : Set (X → X)) : Prop :=
  ∀ n > 0, @Set.Equicontinuous X X ‹TopologicalSpace X› d.toUniformSpace (familyPow F n)

theorem isFinitelyEquicontinuous_def {X : Type*} [TopologicalSpace X] (d : MetricSpace X)
    (F : Set (X → X)) :
    IsFinitelyEquicontinuous d F =
      (∀ n > 0, @Set.Equicontinuous X X ‹TopologicalSpace X› d.toUniformSpace (familyPow F n)) := by
  rfl

@[simp, grind =]
theorem isFinitelyEquicontinuous_iff {X : Type*} [TopologicalSpace X] {d : MetricSpace X}
    {F : Set (X → X)} :
    IsFinitelyEquicontinuous d F ↔
      ∀ n > 0, @Set.Equicontinuous X X ‹TopologicalSpace X› d.toUniformSpace (familyPow F n) := by
  rfl

/-- If `𝓕 ⊆ X^X` is uniformly equicontinuous on `(X, d)`, then `𝓕^n` is uniformly equicontinuous
for every `n > 0`. -/
theorem uniformEquicontinuous_familyPow {X : Type*} (d : MetricSpace X) {F : Set (X → X)}
    (hF : @Set.UniformEquicontinuous X X d.toUniformSpace d.toUniformSpace F) {n : ℕ}
    (hn : 0 < n) :
    @Set.UniformEquicontinuous X X d.toUniformSpace d.toUniformSpace (familyPow F n) := by
  let _ : MetricSpace X := d
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    have hk : 0 < k + 1 := Nat.succ_pos k
    have ihk := ih hk
    rw [Set.UniformEquicontinuous, Metric.uniformEquicontinuous_iff] at hF ihk ⊢
    intro ε hε
    rcases ihk ε hε with ⟨δ₁, hδ₁, h₁⟩
    rcases hF δ₁ hδ₁ with ⟨δ₂, hδ₂, h₂⟩
    refine ⟨δ₂, hδ₂, fun x y hxy ⟨g, hg⟩ ↦ ?_⟩
    have hg' : g ∈ Set.image2 Function.comp (familyPow F (k + 1)) (familyPow F 1) := by
      rwa [← familyPow_add]
    rw [familyPow_one] at hg'
    rcases hg' with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    exact h₁ (f₂ x) (f₂ y) (h₂ x y hxy ⟨f₂, hf₂⟩) ⟨f₁, hf₁⟩

/-- Every uniformly equicontinuous family on `(X, d)` is finitely equicontinuous. -/
theorem isFinitelyEquicontinuous_of_uniformEquicontinuous {X : Type*} [TopologicalSpace X]
    {d : MetricSpace X} (hd : IsCompatibleMetric d) {F : Set (X → X)}
    (hF : @Set.UniformEquicontinuous X X d.toUniformSpace d.toUniformSpace F) :
    IsFinitelyEquicontinuous d F := by
  rw [isCompatibleMetric_iff] at hd
  intro n hn
  rw [← hd]
  exact @UniformEquicontinuous.equicontinuous _ _ _ d.toUniformSpace d.toUniformSpace _
    (uniformEquicontinuous_familyPow d hF hn)

/-! ### Pushforward of equicontinuity and metric composition `ω ∘ ρ` -/

/-- If `𝓕 ⊆ Y^X` is equicontinuous with respect to `ρ` and `id_Y : (Y, ρ) → (Y, d)` is uniformly
continuous, then `𝓕` is equicontinuous with respect to `d`. -/
theorem equicontinuous_of_uniformContinuous_id {X Y : Type*} [TopologicalSpace X]
    (ρ d : MetricSpace Y)
    (huc : @UniformContinuous Y Y ρ.toUniformSpace d.toUniformSpace id)
    {F : Set (X → Y)}
    (hF : @Set.Equicontinuous X Y ‹TopologicalSpace X› ρ.toUniformSpace F) :
    @Set.Equicontinuous X Y ‹TopologicalSpace X› d.toUniformSpace F := by
  intro x U hU
  have hU' : U ∈ @uniformity Y ρ.toUniformSpace := by
    simpa using mem_map.mp (huc hU)
  exact hF x U hU'

/-- For any nonzero modulus of continuity `ω` and metric space `(Y, ρ)`, `ω ∘ ρ` defines a metric
space structure on `Y` inducing the exact same topology as `ρ`. -/
@[instance_reducible]
noncomputable def ModulusOfContinuity.compMetricSpace {Y : Type*} {ω : ModulusOfContinuity}
    (hω : ω ≠ 0) (ρ : MetricSpace Y) : MetricSpace Y :=
  @MetricSpace.ofDistTopology Y ρ.toUniformSpace.toTopologicalSpace
    (fun x y ↦ (ω (@nndist Y ρ.toNNDist x y) : ℝ))
    (fun x ↦ by
      let _ : MetricSpace Y := ρ
      simp)
    (fun x y ↦ by
      let _ : MetricSpace Y := ρ
      rw [nndist_comm])
    (fun x y z ↦ by
      let _ : MetricSpace Y := ρ
      exact NNReal.coe_le_coe.mpr
        ((ω.monotone (nndist_triangle x y z)).trans (ω.map_add_le _ _)))
    (fun s ↦ by
      let _ : MetricSpace Y := ρ
      rw [Metric.isOpen_iff]
      constructor
      · intro hs x hx
        rcases hs x hx with ⟨r, hr, hball⟩
        set r_nn : ℝ≥0 := Real.toNNReal r
        have hr_nn : 0 < r_nn := Real.toNNReal_pos.mpr hr
        refine ⟨(ω r_nn : ℝ), NNReal.coe_pos.mpr (ω.pos_of_ne_zero hω hr_nn), fun y hy ↦ ?_⟩
        apply hball
        rw [Metric.mem_ball, dist_comm, dist_nndist, ← Real.coe_toNNReal r hr.le,
          NNReal.coe_lt_coe]
        by_contra hge
        have hle : ω r_nn ≤ ω (nndist x y) := ω.monotone (not_lt.mp hge)
        exact not_lt_of_ge (NNReal.coe_le_coe.mpr hle) hy
      · intro hs x hx
        rcases hs x hx with ⟨ε, hε, hball⟩
        have hlim : Tendsto (fun t : ℝ≥0 ↦ (ω t : ℝ)) (𝓝 0) (𝓝 0) :=
          (NNReal.continuous_coe.tendsto 0).comp ω.tendsto_zero
        rcases (Metric.tendsto_nhds_nhds.mp hlim) ε hε with ⟨δ, hδ, hωδ⟩
        refine ⟨δ, hδ, fun y hy ↦ hball y ?_⟩
        rw [Metric.mem_ball, dist_comm] at hy
        have hnnd : dist (nndist x y) (0 : ℝ≥0) < δ := by
          simpa [NNReal.dist_eq, ← dist_nndist] using hy
        have hlt := hωδ hnnd
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (ω _).coe_nonneg] at hlt)
    (fun x y hxy ↦ by
      let _ : MetricSpace Y := ρ
      have h0 : ω (nndist x y) = 0 := NNReal.coe_eq_zero.mp hxy
      exact eq_of_nndist_eq_zero ((ω.apply_eq_zero_iff_of_ne_zero hω).mp h0))

theorem ModulusOfContinuity.compMetricSpace_dist {Y : Type*} {ω : ModulusOfContinuity}
    (hω : ω ≠ 0) (ρ : MetricSpace Y) (x y : Y) :
    (ω.compMetricSpace hω ρ).dist x y = (ω (@nndist Y ρ.toNNDist x y) : ℝ) := by
  rfl

theorem ModulusOfContinuity.compMetricSpace_toTopologicalSpace {Y : Type*}
    {ω : ModulusOfContinuity} (hω : ω ≠ 0) (ρ : MetricSpace Y) :
    (ω.compMetricSpace hω ρ).toUniformSpace.toTopologicalSpace =
      ρ.toUniformSpace.toTopologicalSpace := by
  rfl

theorem ModulusOfContinuity.isCompatibleMetric_compMetricSpace {Y : Type*} [TopologicalSpace Y]
    {ω : ModulusOfContinuity} (hω : ω ≠ 0) {ρ : MetricSpace Y} (hρ : IsCompatibleMetric ρ) :
    IsCompatibleMetric (ω.compMetricSpace hω ρ) :=
  hρ

/-- The identity map `(Y, ρ) → (Y, ω ∘ ρ)` is uniformly continuous for any nonzero `ω ∈ MC`. -/
theorem ModulusOfContinuity.uniformContinuous_id_compMetricSpace {Y : Type*}
    {ω : ModulusOfContinuity} (hω : ω ≠ 0) (ρ : MetricSpace Y) :
    @UniformContinuous Y Y ρ.toUniformSpace (ω.compMetricSpace hω ρ).toUniformSpace id := by
  rw [@Metric.uniformContinuous_iff Y Y ρ.toPseudoMetricSpace
    (ω.compMetricSpace hω ρ).toPseudoMetricSpace]
  intro ε hε
  let _ : MetricSpace Y := ρ
  have hlim : Tendsto (fun t : ℝ≥0 ↦ (ω t : ℝ)) (𝓝 0) (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp ω.tendsto_zero
  rcases (Metric.tendsto_nhds_nhds.mp hlim) ε hε with ⟨δ, hδ, hωδ⟩
  refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩
  have hnnd : dist (nndist x y) (0 : ℝ≥0) < δ := by
    simpa [NNReal.dist_eq, ← dist_nndist] using hxy
  have hlt := hωδ hnnd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ω _).coe_nonneg] at hlt
  exact hlt

/-- Diameter bound `diam_{ω ∘ ρ}(Y) ≤ sup ω` in `ℝ≥0∞`. -/
theorem ModulusOfContinuity.ediam_univ_compMetricSpace_le_supVal {Y : Type*}
    {ω : ModulusOfContinuity} (hω : ω ≠ 0) (ρ : MetricSpace Y) :
    @Metric.ediam Y (ω.compMetricSpace hω ρ).toEDist univ ≤ ω.supVal := by
  let _ : MetricSpace Y := ω.compMetricSpace hω ρ
  refine Metric.ediam_le fun x _ y _ ↦ ?_
  rw [edist_dist, ModulusOfContinuity.compMetricSpace_dist, ENNReal.ofReal_coe_nnreal]
  exact ω.coe_apply_le_supVal _

/-- If `𝓕 ⊆ Y^X` is equicontinuous with respect to `ρ`, then `𝓕` is equicontinuous with respect
to `ω ∘ ρ` for any nonzero `ω ∈ MC`. -/
theorem equicontinuous_compMetricSpace {X Y : Type*} [TopologicalSpace X]
    {ω : ModulusOfContinuity} (hω : ω ≠ 0) (ρ : MetricSpace Y) {F : Set (X → Y)}
    (hF : @Set.Equicontinuous X Y ‹TopologicalSpace X› ρ.toUniformSpace F) :
    @Set.Equicontinuous X Y ‹TopologicalSpace X› (ω.compMetricSpace hω ρ).toUniformSpace F :=
  equicontinuous_of_uniformContinuous_id ρ (ω.compMetricSpace hω ρ)
    (ω.uniformContinuous_id_compMetricSpace hω ρ) hF

end Papers.arxiv_2412_03711

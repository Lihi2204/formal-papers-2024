module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, Liuhong Chen, "Stochastic
   variance reduced gradient method for linear ill-posed inverse problems", arXiv:2403.12460
   (v1), https://arxiv.org/abs/2403.12460, DOI: https://doi.org/10.1088/1361-6420/add04b.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

/-!
# Canonical Sample Space, Filtrations, and Conditional Expectation for SVRG

Probabilistic sample-path, filtration, Bochner integrability, and conditional-expectation
foundations for Qinian Jin and Liuhong Chen, *"Stochastic variance reduced gradient method for
linear ill-posed inverse problems"* (`main.tex`,
`arXiv:2403.12460v1`), formalized under standard Lean axioms without separability assumptions on
the ambient Banach or Hilbert spaces.

## Main declarations

- **Sample space and uniform product measure**: `SamplePath`, `sampleMeasure`, `sampleMeasure_def`,
  `instIsProbabilityMeasureSampleMeasure`.
- **SVRG schedule filtrations**: `pastPairs`, `pastPairs_def`, `mem_pastPairs`,
  `notMem_pastPairs_self`, `pastPairs_zero_zero`, `pastPairs_succ_right`,
  `pastPairs_subset_succ_right`, `pastPairs_at_freq`, `stepFiltration`, `epochFiltration`,
  `stepFiltration_def`, `epochFiltration_def`, `epochFiltration_zero`, `stepFiltration_le`,
  `epochFiltration_le`, `epochFiltration_le_stepFiltration`, `stepFiltration_mono_right`,
  `stepFiltration_at_freq`, `epochFiltration_mono`, `instSigmaFiniteTrimStepFiltration`,
  `instSigmaFiniteTrimEpochFiltration`.
- **Finite-coordinate dependence and conditional expectation**: `DependsOnFinset`,
  `dependsOnFinset_def`, `DependsOnFinset.const`, `DependsOnFinset.coord`, `DependsOnFinset.mono`,
  `DependsOnFinset.comp`, `DependsOnFinset.comp₂`, `DependsOnFinset.prodMk`,
  `DependsOnFinset.step_coord`, `DependsOnFinset.stronglyMeasurable_stepFiltration`,
  `DependsOnFinset.stronglyMeasurable_epochFiltration`, `DependsOnFinset.stronglyMeasurable`,
  `DependsOnFinset.integrable`, `DependsOnFinset.condExp_stepFiltration_eq`,
  `DependsOnFinset.condExp_epochFiltration_eq`, `DependsOnFinset.condExp_epochFiltration_mul`,
  `DependsOnFinset.condExp_stepFiltration_coord`.

## Source correspondence

- Section 1 (lines 265–271): uniform random index path $\{i_{n, k}\}$, inner-step filtration
  $\mathcal{F}_{n, k}$, epoch filtration $\mathcal{F}_n$, and tower property of conditional
  expectation.

## Formalization Notes

- **Epoch filtration index (Section 1, line 267)**: the source text sets
  $\mathcal{F}_n := \mathcal{F}_{n-1, m-1}$ for $n \ge 1$, leaving $\mathcal{F}_0$ undefined and
  omitting the final random index $i_{n-1, m-1}$ of epoch $n - 1$ on which $x_n = x_{n-1, m}$
  depends. Here `epochFiltration N m n := stepFiltration N m n 0` ($\mathcal{F}_{n, 0}$, generated
  by $\{(n', k') \mid n' < n,\; k' < m\}$ with $\mathcal{F}_0 = \perp$); see
  `README.md#formalization-notes` and
  `Counterexamples.lean`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2403_12460

/-- Canonical sample path space `ℕ × ℕ → Fin N` indexing random component selections $i_{n, k}$. -/
abbrev SamplePath (N : ℕ) : Type := ℕ × ℕ → Fin N

/-- Infinite product probability measure on `SamplePath N` with uniform marginals on `Fin N`. -/
noncomputable def sampleMeasure (N : ℕ) : Measure (SamplePath N) :=
  Measure.infinitePi (fun _ : ℕ × ℕ ↦ uniformOn Set.univ)

theorem sampleMeasure_def (N : ℕ) :
    sampleMeasure N = Measure.infinitePi (fun _ : ℕ × ℕ ↦ uniformOn Set.univ) := by rfl

/-- For `N ≠ 0`, `sampleMeasure N` is a probability measure on `SamplePath N`. -/
instance instIsProbabilityMeasureSampleMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (sampleMeasure N) := by rw [sampleMeasure_def]; infer_instance

/-- Finite set of index pairs `(n', k')` strictly preceding `(n, k)` in the SVRG schedule with
update frequency `m`: `{(n', k') | n' < n ∧ k' < m} ∪ {(n, k') | k' < k}`. -/
def pastPairs (m n k : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Iio n ×ˢ Finset.Iio m ∪ {n} ×ˢ Finset.Iio k

theorem pastPairs_def (m n k : ℕ) :
    pastPairs m n k = Finset.Iio n ×ˢ Finset.Iio m ∪ {n} ×ˢ Finset.Iio k := by rfl

@[simp, grind =]
theorem mem_pastPairs {m n k : ℕ} {p : ℕ × ℕ} :
    p ∈ pastPairs m n k ↔ (p.1 < n ∧ p.2 < m) ∨ (p.1 = n ∧ p.2 < k) := by
  rcases p with ⟨a, b⟩
  simp only [pastPairs, Finset.mem_union, Finset.mem_product, Finset.mem_Iio, Finset.mem_singleton]

/-- The current index pair `(n, k)` does not belong to `pastPairs m n k`. -/
theorem notMem_pastPairs_self (m n k : ℕ) : (n, k) ∉ pastPairs m n k := by simp

@[simp, grind =]
theorem pastPairs_zero_zero (m : ℕ) : pastPairs m 0 0 = ∅ := by ext p; simp

/-- Advancing the inner index from `k` to `k + 1` inserts `(n, k)` into `pastPairs m n k`. -/
theorem pastPairs_succ_right (m n k : ℕ) :
    pastPairs m n (k + 1) = insert (n, k) (pastPairs m n k) := by
  ext ⟨a, b⟩; simp only [mem_pastPairs, Finset.mem_insert, Prod.mk.injEq]; omega

/-- Monotonicity of `pastPairs m n k` under `k ↦ k + 1`. -/
theorem pastPairs_subset_succ_right (m n k : ℕ) :
    pastPairs m n k ⊆ pastPairs m n (k + 1) := by
  rw [pastPairs_succ_right]; exact Finset.subset_insert _ _

@[simp, grind =]
theorem pastPairs_at_freq (m n : ℕ) : pastPairs m n m = pastPairs m (n + 1) 0 := by
  ext ⟨a, b⟩; simp only [mem_pastPairs]; omega

/-- Natural inner-step $\sigma$-algebra $\mathcal{F}_{n, k}$ generated by `pastPairs m n k`. -/
@[instance_reducible]
def stepFiltration (N m n k : ℕ) : MeasurableSpace (SamplePath N) :=
  ⨆ p ∈ pastPairs m n k, MeasurableSpace.comap (fun ω : SamplePath N ↦ ω p) inferInstance

/-- Outer-epoch $\sigma$-algebra $\mathcal{F}_n := \mathcal{F}_{n, 0}$. -/
@[instance_reducible]
def epochFiltration (N m n : ℕ) : MeasurableSpace (SamplePath N) :=
  stepFiltration N m n 0

theorem stepFiltration_def (N m n k : ℕ) :
    stepFiltration N m n k =
      ⨆ p ∈ pastPairs m n k,
        MeasurableSpace.comap (fun ω : SamplePath N ↦ ω p) inferInstance := by rfl

theorem epochFiltration_def (N m n : ℕ) :
    epochFiltration N m n = stepFiltration N m n 0 := by rfl

@[simp, grind =]
theorem epochFiltration_zero (N m : ℕ) : epochFiltration N m 0 = ⊥ := by
  simp [epochFiltration, stepFiltration]

/-- `stepFiltration N m n k` is a sub-$\sigma$-algebra of the product $\sigma$-algebra. -/
theorem stepFiltration_le (N m n k : ℕ) :
    stepFiltration N m n k ≤ (inferInstance : MeasurableSpace (SamplePath N)) := by
  exact iSup₂_le fun p _ ↦ (measurable_pi_apply p).comap_le

/-- `epochFiltration N m n` is a sub-$\sigma$-algebra of the product $\sigma$-algebra. -/
theorem epochFiltration_le (N m n : ℕ) :
    epochFiltration N m n ≤ (inferInstance : MeasurableSpace (SamplePath N)) := by
  exact stepFiltration_le N m n 0

/-- Monotonicity of `stepFiltration N m n k` in the inner index `k`. -/
theorem stepFiltration_mono_right {N m n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    stepFiltration N m n k₁ ≤ stepFiltration N m n k₂ := by
  refine biSup_mono fun p hp ↦ ?_; simp only [mem_pastPairs] at hp ⊢; omega

/-- `epochFiltration N m n` is contained in `stepFiltration N m n k`. -/
theorem epochFiltration_le_stepFiltration (N m n k : ℕ) :
    epochFiltration N m n ≤ stepFiltration N m n k := by
  exact stepFiltration_mono_right (Nat.zero_le k)

@[simp, grind =]
theorem stepFiltration_at_freq (N m n : ℕ) :
    stepFiltration N m n m = epochFiltration N m (n + 1) := by
  simp [epochFiltration, stepFiltration]

/-- Monotonicity of `epochFiltration N m n` in the outer epoch index `n`. -/
theorem epochFiltration_mono {N m n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    epochFiltration N m n₁ ≤ epochFiltration N m n₂ := by
  refine biSup_mono fun p hp ↦ ?_; simp only [mem_pastPairs] at hp ⊢; omega

/-- The trimmed measure on `stepFiltration N m n k` is $\sigma$-finite when `N ≠ 0`. -/
instance instSigmaFiniteTrimStepFiltration (N m n k : ℕ) [NeZero N] :
    SigmaFinite ((sampleMeasure N).trim (stepFiltration_le N m n k)) := inferInstance

/-- The trimmed measure on `epochFiltration N m n` is $\sigma$-finite when `N ≠ 0`. -/
instance instSigmaFiniteTrimEpochFiltration (N m n : ℕ) [NeZero N] :
    SigmaFinite ((sampleMeasure N).trim (epochFiltration_le N m n)) := inferInstance

/-- A map `f : SamplePath N → α` depends only on `s` if it factors through `s.restrict`. -/
def DependsOnFinset {N : ℕ} {α : Type*} (s : Finset (ℕ × ℕ)) (f : SamplePath N → α) : Prop :=
  ∃ g : (s → Fin N) → α, ∀ ω, f ω = g (s.restrict ω)

theorem dependsOnFinset_def {N : ℕ} {α : Type*} (s : Finset (ℕ × ℕ)) (f : SamplePath N → α) :
    DependsOnFinset s f ↔ ∃ g : (s → Fin N) → α, ∀ ω, f ω = g (s.restrict ω) := by rfl

/-- Constant functions depend only on any finite coordinate set `s`. -/
theorem DependsOnFinset.const {N : ℕ} {α : Type*} (s : Finset (ℕ × ℕ)) (c : α) :
    DependsOnFinset s (fun _ : SamplePath N ↦ c) := by exact ⟨fun _ ↦ c, fun _ ↦ rfl⟩

/-- Evaluation at coordinate `p ∈ s` depends only on `s`. -/
theorem DependsOnFinset.coord {N : ℕ} {s : Finset (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ s) :
    DependsOnFinset s (fun ω : SamplePath N ↦ ω p) := by exact ⟨fun x ↦ x ⟨p, hp⟩, fun _ ↦ rfl⟩

/-- Monotonicity of `DependsOnFinset` under `s₁ ⊆ s₂`. -/
theorem DependsOnFinset.mono {N : ℕ} {α : Type*} {s₁ s₂ : Finset (ℕ × ℕ)} (hs : s₁ ⊆ s₂)
    {f : SamplePath N → α} (hf : DependsOnFinset s₁ f) : DependsOnFinset s₂ f := by
  obtain ⟨g, hg⟩ := hf; exact ⟨fun x ↦ g (fun p ↦ x ⟨p.1, hs p.2⟩), fun ω ↦ hg ω⟩

/-- Post-composition preserves `DependsOnFinset s`. -/
theorem DependsOnFinset.comp {N : ℕ} {α β : Type*} {s : Finset (ℕ × ℕ)} {f : SamplePath N → α}
    (hf : DependsOnFinset s f) (φ : α → β) : DependsOnFinset s (fun ω ↦ φ (f ω)) := by
  obtain ⟨g, hg⟩ := hf; exact ⟨fun x ↦ φ (g x), fun ω ↦ congrArg φ (hg ω)⟩

/-- Binary composition preserves `DependsOnFinset s`. -/
theorem DependsOnFinset.comp₂ {N : ℕ} {α β γ : Type*} {s : Finset (ℕ × ℕ)}
    {f₁ : SamplePath N → α} {f₂ : SamplePath N → β}
    (hf₁ : DependsOnFinset s f₁) (hf₂ : DependsOnFinset s f₂) (φ : α → β → γ) :
    DependsOnFinset s (fun ω ↦ φ (f₁ ω) (f₂ ω)) := by
  obtain ⟨g₁, hg₁⟩ := hf₁; obtain ⟨g₂, hg₂⟩ := hf₂
  exact ⟨fun x ↦ φ (g₁ x) (g₂ x), fun ω ↦ by dsimp only; rw [hg₁ ω, hg₂ ω]⟩

/-- Pairing two `DependsOnFinset s` maps yields a `DependsOnFinset s` map. -/
theorem DependsOnFinset.prodMk {N : ℕ} {α β : Type*} {s : Finset (ℕ × ℕ)}
    {f₁ : SamplePath N → α} {f₂ : SamplePath N → β}
    (hf₁ : DependsOnFinset s f₁) (hf₂ : DependsOnFinset s f₂) :
    DependsOnFinset s (fun ω ↦ (f₁ ω, f₂ ω)) := hf₁.comp₂ hf₂ Prod.mk

/-- Combining a `pastPairs m n k`-dependent state `u` with `ω (n, k)` depends on
`pastPairs m n (k + 1)`. -/
theorem DependsOnFinset.step_coord {N m n k : ℕ} {α β : Type*} {u : SamplePath N → α}
    (hu : DependsOnFinset (pastPairs m n k) u) (ψ : α → Fin N → β) :
    DependsOnFinset (pastPairs m n (k + 1)) (fun ω ↦ ψ (u ω) (ω (n, k))) :=
  (hu.mono (pastPairs_subset_succ_right m n k)).comp₂
    (DependsOnFinset.coord (by simp [pastPairs_succ_right])) ψ

@[instance_reducible]
private def coordSigma (N : ℕ) (s : Finset (ℕ × ℕ)) : MeasurableSpace (SamplePath N) :=
  ⨆ p ∈ s, MeasurableSpace.comap (fun ω : SamplePath N ↦ ω p) inferInstance

private lemma coordSigma_le (N : ℕ) (s : Finset (ℕ × ℕ)) :
    coordSigma N s ≤ (inferInstance : MeasurableSpace (SamplePath N)) :=
  iSup₂_le fun p _ ↦ (measurable_pi_apply p).comap_le

private def cylinderAtom {N : ℕ} (s : Finset (ℕ × ℕ)) (a : s → Fin N) : Set (SamplePath N) :=
  {ω | s.restrict ω = a}

private lemma cylinderAtom_eq_pi {N : ℕ} (s : Finset (ℕ × ℕ)) (a : s → Fin N) :
    cylinderAtom s a =
      (s : Set (ℕ × ℕ)).pi (fun p ↦ if hp : p ∈ s then {a ⟨p, hp⟩} else Set.univ) := by
  ext ω
  simp only [cylinderAtom, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, funext_iff,
    Subtype.forall, Finset.restrict_def]
  exact forall₂_congr fun p hp ↦ by simp [hp]

private lemma measurableSet_cylinderAtom_coordSigma {N : ℕ} (s : Finset (ℕ × ℕ)) (a : s → Fin N) :
    MeasurableSet[coordSigma N s] (cylinderAtom s a) := by
  have heq : cylinderAtom s a = ⋂ p : s, (fun ω : SamplePath N ↦ ω p.1) ⁻¹' {a p} := by
    ext ω; simp [cylinderAtom, funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun p ↦ le_iSup₂ (f := fun q (_ : q ∈ s) ↦
    MeasurableSpace.comap (fun ω : SamplePath N ↦ ω q) inferInstance) p.1 p.2 _
    ⟨{a p}, measurableSet_singleton _, rfl⟩

private lemma coordSigma_eq_comap_restrict {N : ℕ} (s : Finset (ℕ × ℕ)) :
    coordSigma N s = MeasurableSpace.comap s.restrict (⊤ : MeasurableSpace (s → Fin N)) := by
  apply le_antisymm
  · refine iSup₂_le fun p hp ↦ ?_
    rintro _ ⟨t, _, rfl⟩
    exact ⟨(fun x : s → Fin N ↦ x ⟨p, hp⟩) ⁻¹' t, trivial, rfl⟩
  · rintro _ ⟨T, _, rfl⟩
    classical
    have hT : s.restrict ⁻¹' T = ⋃ a ∈ (Set.toFinite T).toFinset, cylinderAtom s a := by
      ext ω; simp [cylinderAtom]
    rw [hT]
    exact Finset.measurableSet_biUnion _ fun a _ ↦ measurableSet_cylinderAtom_coordSigma s a

private lemma sum_indicator_cylinderAtom {N : ℕ} {E : Type*} [AddCommMonoid E]
    (s : Finset (ℕ × ℕ)) (g : (s → Fin N) → E) (ω : SamplePath N) :
    (∑ a : (s → Fin N), (cylinderAtom s a).indicator (fun _ : SamplePath N ↦ g a) ω) =
      g (s.restrict ω) := by
  rw [Finset.sum_eq_single (s.restrict ω)]
  · simp [cylinderAtom]
  · intro a _ ha; exact Set.indicator_of_notMem (by simp [cylinderAtom, Ne.symm ha]) _
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

section MeasurableAndIntegrable

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]

private lemma DependsOnFinset.stronglyMeasurable_coordSigma {s : Finset (ℕ × ℕ)}
    {f : SamplePath N → E} (hf : DependsOnFinset s f) :
    StronglyMeasurable[coordSigma N s] f := by
  obtain ⟨g, hg⟩ := hf
  have hfeq : f = ∑ a : (s → Fin N), (cylinderAtom s a).indicator (fun _ : SamplePath N ↦ g a) := by
    ext ω; rw [Finset.sum_apply, hg ω, sum_indicator_cylinderAtom]
  rw [hfeq]
  exact Finset.stronglyMeasurable_sum Finset.univ fun a _ ↦
    (stronglyMeasurable_const : StronglyMeasurable[coordSigma N s]
      (fun _ : SamplePath N ↦ g a)).indicator (measurableSet_cylinderAtom_coordSigma s a)

/-- Normed-group-valued maps depending on `pastPairs m n k` are `stepFiltration`-strongly
measurable without separability hypotheses on `E`. -/
theorem DependsOnFinset.stronglyMeasurable_stepFiltration {m n k : ℕ} {f : SamplePath N → E}
    (hf : DependsOnFinset (pastPairs m n k) f) :
    StronglyMeasurable[stepFiltration N m n k] f := hf.stronglyMeasurable_coordSigma

/-- Normed-group-valued maps depending on `pastPairs m n 0` are `epochFiltration`-strongly
measurable without separability hypotheses on `E`. -/
theorem DependsOnFinset.stronglyMeasurable_epochFiltration {m n : ℕ} {f : SamplePath N → E}
    (hf : DependsOnFinset (pastPairs m n 0) f) :
    StronglyMeasurable[epochFiltration N m n] f := hf.stronglyMeasurable_coordSigma

/-- Normed-group-valued maps depending on a finite set `s` are strongly measurable. -/
theorem DependsOnFinset.stronglyMeasurable {s : Finset (ℕ × ℕ)} {f : SamplePath N → E}
    (hf : DependsOnFinset s f) : StronglyMeasurable f :=
  hf.stronglyMeasurable_coordSigma.mono (coordSigma_le N s)

/-- Normed-group-valued maps depending on a finite set `s` are Bochner integrable under
`sampleMeasure N` when `N ≠ 0`. -/
theorem DependsOnFinset.integrable [NeZero N] {s : Finset (ℕ × ℕ)} {f : SamplePath N → E}
    (hf : DependsOnFinset s f) : Integrable f (sampleMeasure N) := by
  obtain ⟨g, hg⟩ := hf
  have hfeq : f = fun ω ↦ ∑ a : (s → Fin N),
      (cylinderAtom s a).indicator (fun _ : SamplePath N ↦ g a) ω := by
    ext ω; rw [hg ω, sum_indicator_cylinderAtom]
  rw [hfeq]
  exact integrable_finsetSum Finset.univ fun a _ ↦
    (integrable_const (g a)).indicator
      (coordSigma_le N s _ (measurableSet_cylinderAtom_coordSigma s a))

end MeasurableAndIntegrable

section CondExp

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conditional expectation given `stepFiltration N m n k` fixes `pastPairs m n k`-dependent
functions identically. -/
theorem DependsOnFinset.condExp_stepFiltration_eq [NeZero N] {m n k : ℕ}
    {f : SamplePath N → E} (hf : DependsOnFinset (pastPairs m n k) f) :
    (sampleMeasure N)[f | stepFiltration N m n k] = f :=
  condExp_of_stronglyMeasurable (stepFiltration_le N m n k)
    (DependsOnFinset.stronglyMeasurable_stepFiltration hf) (DependsOnFinset.integrable hf)

/-- Conditional expectation given `epochFiltration N m n` fixes `pastPairs m n 0`-dependent
functions identically. -/
theorem DependsOnFinset.condExp_epochFiltration_eq [NeZero N] {m n : ℕ}
    {f : SamplePath N → E} (hf : DependsOnFinset (pastPairs m n 0) f) :
    (sampleMeasure N)[f | epochFiltration N m n] = f :=
  DependsOnFinset.condExp_stepFiltration_eq hf

end CondExp

/-- Pull-out property for real-valued factors depending on `pastPairs m n 0` under
conditional expectation given `epochFiltration N m n`. -/
theorem DependsOnFinset.condExp_epochFiltration_mul {N m n : ℕ} [NeZero N]
    {u v : SamplePath N → ℝ} (hu : DependsOnFinset (pastPairs m n 0) u)
    (hv : Integrable v (sampleMeasure N)) :
    (sampleMeasure N)[fun ω ↦ u ω * v ω | epochFiltration N m n]
      =ᵐ[sampleMeasure N] fun ω ↦ u ω * (sampleMeasure N)[v | epochFiltration N m n] ω := by
  have hsm : StronglyMeasurable[epochFiltration N m n] u :=
    DependsOnFinset.stronglyMeasurable_epochFiltration hu
  obtain ⟨g, hg⟩ := hu
  refine condExp_stronglyMeasurable_mul_of_bound (epochFiltration_le N m n) hsm hv
    (∑ a : (pastPairs m n 0 → Fin N), ‖g a‖) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [hg ω]
  exact Finset.single_le_sum (fun a _ ↦ norm_nonneg (g a)) (Finset.mem_univ _)

private lemma uniformOn_univ_singleton_fin (N : ℕ) (i : Fin N) :
    uniformOn (Set.univ : Set (Fin N)) ({i} : Set (Fin N)) = (N : ℝ≥0∞)⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]

private lemma sampleMeasure_cylinderAtom_inter_coord {N : ℕ} [NeZero N] {s : Finset (ℕ × ℕ)}
    {q : ℕ × ℕ} (hq : q ∉ s) (a : s → Fin N) (i : Fin N) :
    (sampleMeasure N).real (cylinderAtom s a ∩ {ω | ω q = i}) =
      (N : ℝ)⁻¹ * (sampleMeasure N).real (cylinderAtom s a) := by
  let t : ℕ × ℕ → Set (Fin N) :=
    fun p ↦ if p = q then {i} else if hps : p ∈ s then {a ⟨p, hps⟩} else Set.univ
  have ht_meas (p : ℕ × ℕ) : MeasurableSet (t p) := by dsimp only [t]; split_ifs <;> simp
  have hmeas_cyl : cylinderAtom s a ∩ {ω | ω q = i} =
      ((insert q s : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).pi t := by
    ext ω
    simp only [cylinderAtom, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
      Finset.mem_insert, funext_iff, Subtype.forall, Finset.restrict_def, t]
    constructor
    · rintro ⟨ha, hqω⟩ p (rfl | hps)
      · simp [hqω]
      · have hpq : p ≠ q := fun hpq ↦ hq (hpq ▸ hps)
        simp [hpq, hps, ha p hps]
    · intro h
      refine ⟨fun p hps ↦ ?_, by simpa using h q (Or.inl rfl)⟩
      have hpq : p ≠ q := fun hpq ↦ hq (hpq ▸ hps)
      simpa [hpq, hps] using h p (Or.inr hps)
  have hpi₁ : sampleMeasure N (cylinderAtom s a ∩ {ω | ω q = i}) =
      uniformOn Set.univ ({i} : Set (Fin N)) * sampleMeasure N (cylinderAtom s a) := by
    rw [hmeas_cyl, cylinderAtom_eq_pi, sampleMeasure_def,
      Measure.infinitePi_pi _ (fun p _ ↦ ht_meas p),
      Measure.infinitePi_pi _ (fun p hp ↦ by simp [hp]),
      Finset.prod_insert hq]
    simp only [t, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun p hps ↦ ?_
    have hpq : p ≠ q := fun hpq ↦ hq (hpq ▸ hps)
    simp [hpq, hps]
  rw [measureReal_def, measureReal_def, hpi₁, uniformOn_univ_singleton_fin, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Master one-step conditional expectation formula: if `u` depends only on `pastPairs m n k`, then
conditioning `ω ↦ ψ (u ω) (ω (n, k))` on `stepFiltration N m n k` averages uniformly over
`i ∈ Fin N`. -/
theorem DependsOnFinset.condExp_stepFiltration_coord {N : ℕ} [NeZero N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m n k : ℕ} {α : Type*} {u : SamplePath N → α}
    (hu : DependsOnFinset (pastPairs m n k) u) (ψ : α → Fin N → E) :
    (sampleMeasure N)[fun ω ↦ ψ (u ω) (ω (n, k)) | stepFiltration N m n k]
      =ᵐ[sampleMeasure N] fun ω ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, ψ (u ω) i := by
  set s := pastPairs m n k
  set μ := sampleMeasure N
  let F : SamplePath N → E := fun ω ↦ ψ (u ω) (ω (n, k))
  let G : SamplePath N → E := fun ω ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, ψ (u ω) i
  have hF_int : Integrable F μ := DependsOnFinset.integrable (hu.step_coord ψ)
  have hG_dep : DependsOnFinset s G := hu.comp (fun x ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, ψ x i)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (stepFiltration_le N m n k) hF_int
    (fun _ _ _ ↦ (DependsOnFinset.integrable hG_dep).integrableOn) ?_
    (DependsOnFinset.stronglyMeasurable_stepFiltration hG_dep).aestronglyMeasurable).symm
  obtain ⟨g, hg⟩ := hu
  have hatom (a : s → Fin N) :
      ∫ ω in cylinderAtom s a, G ω ∂μ = ∫ ω in cylinderAtom s a, F ω ∂μ := by
    have hCa_meas : MeasurableSet (cylinderAtom s a) :=
      coordSigma_le N s _ (measurableSet_cylinderAtom_coordSigma s a)
    have hG_eq : Set.EqOn G (fun _ ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, ψ (g a) i) (cylinderAtom s a) :=
      fun ω hω ↦ by dsimp only [G]; rw [hg ω, hω]
    have hF_eq : Set.EqOn F
        (fun ω ↦ ∑ i : Fin N, ({ω' : SamplePath N | ω' (n, k) = i}).indicator
          (fun _ ↦ ψ (g a) i) ω) (cylinderAtom s a) := by
      intro ω hω; dsimp only [F]; rw [hg ω, hω, Finset.sum_eq_single (ω (n, k))]
      · simp
      · intro i _ hi; exact Set.indicator_of_notMem (by simp [Ne.symm hi]) _
      · intro hi; exact absurd (Finset.mem_univ _) hi
    rw [setIntegral_congr_fun hCa_meas hG_eq, setIntegral_const,
      setIntegral_congr_fun hCa_meas hF_eq]
    have hmeas_coord (i : Fin N) : MeasurableSet {ω' : SamplePath N | ω' (n, k) = i} := by
      change MeasurableSet ((fun ω' : SamplePath N ↦ ω' (n, k)) ⁻¹' {i})
      exact measurable_pi_apply (n, k) (measurableSet_singleton i)
    have hint_ind (i : Fin N) : IntegrableOn
        (({ω' : SamplePath N | ω' (n, k) = i}).indicator (fun _ ↦ ψ (g a) i))
        (cylinderAtom s a) μ :=
      ((integrable_const (ψ (g a) i)).indicator (hmeas_coord i)).integrableOn
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hint_ind i)]
    have heach (i : Fin N) :
        ∫ ω in cylinderAtom s a,
          ({ω' : SamplePath N | ω' (n, k) = i}).indicator (fun _ ↦ ψ (g a) i) ω ∂μ =
          ((N : ℝ)⁻¹ * μ.real (cylinderAtom s a)) • ψ (g a) i := by
      rw [setIntegral_indicator (hmeas_coord i), setIntegral_const]
      dsimp only [μ, s]
      rw [sampleMeasure_cylinderAtom_inter_coord (notMem_pastPairs_self m n k) a i]
    simp_rw [heach, mul_comm (N : ℝ)⁻¹ _, ← smul_smul]
    rw [← Finset.smul_sum, ← Finset.smul_sum]
  intro A hA _
  have hA_comap : MeasurableSet[coordSigma N s] A := hA
  rw [coordSigma_eq_comap_restrict s] at hA_comap
  rcases hA_comap with ⟨T, _, rfl⟩
  classical
  let Tfin : Finset (s → Fin N) := (Set.toFinite T).toFinset
  have hdecomp : s.restrict ⁻¹' T = ⋃ a ∈ Tfin, cylinderAtom s a := by
    ext ω; simp [cylinderAtom, Tfin]
  have hdisj : Set.Pairwise (Tfin : Set (s → Fin N))
      (Function.onFun Disjoint (cylinderAtom s)) := by
    intro a₁ _ a₂ _ hne
    refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
    change s.restrict ω = a₁ at h₁
    change s.restrict ω = a₂ at h₂
    exact h₁.symm.trans h₂
  have hmeas_atom : ∀ a ∈ Tfin, MeasurableSet (cylinderAtom s a) :=
    fun a _ ↦ coordSigma_le N s _ (measurableSet_cylinderAtom_coordSigma s a)
  rw [hdecomp,
    integral_biUnion_finset Tfin hmeas_atom hdisj
      (fun _ _ ↦ (DependsOnFinset.integrable hG_dep).integrableOn),
    integral_biUnion_finset Tfin hmeas_atom hdisj (fun _ _ ↦ hF_int.integrableOn)]
  exact Finset.sum_congr rfl fun a _ ↦ hatom a

end Papers.arxiv_2403_12460

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananya Chakraborty, Sahil Gopalkrishna
   Naik, Samrat Sen, Ram Krishna Patra, Pratik Ghosal, Mir Alimuddin, Manik Banik, "Asymptotic
   Birkhoff-Violation in Operational Theories: Thermodynamic Implications and Information
   Processing", arXiv:2406.08803 (v1), https://arxiv.org/abs/2406.08803. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Data.Fintype.Option

/-!
# Mathematical Framework of General Probabilistic Theories (GPTs)

This module formalizes the finite-dimensional framework of general probabilistic theories (GPTs):
normalized state spaces, effect spaces, positive state and effect cones, measurements,
perfectly distinguishable state families, refinements, fine-grained measurements, operational
purity, Short-Wehner operational measurement entropy, channels, reversible and random reversible
(`RaRe`) transformations, bistochastic (`BiSto`) transformations, and resource monotones.

## Main declarations

- `Papers.«arxiv-2406.08803».GPT`: convex-compact normalized state space, unit effect, and
  convex effect space closed under complementation.
- `Papers.«arxiv-2406.08803».GPT.IsMeasurement`, `GPT.IsDistinguishable`: finite operational
  measurements and perfectly distinguishable state ensembles.
- `Papers.«arxiv-2406.08803».GPT.IsRayExtreme`, `GPT.IsRefinement`, `GPT.IsFineGrained`,
  `GPT.isFineGrained_iff_all_rayExtreme`: non-refinable measurements and their characterization via
  ray-extreme effects under the no-restriction hypothesis.
- `Papers.«arxiv-2406.08803».GPT.IsPureState`: operational purity via deterministic filtering by an
  effect of a fine-grained measurement.
- `Papers.«arxiv-2406.08803».GPT.measurementEntropy`: operational measurement entropy defined as
  the infimum of outcome Shannon entropy over fine-grained measurements.
- `Papers.«arxiv-2406.08803».GPT.channels`, `GPT.reversibleChannels`, `GPT.raReChannels`,
  `GPT.biStoChannels`, `GPT.IsNonDecreasingMonotone`, `GPT.IsNonIncreasingMonotone`: channel
  classes and state-transformation monotones.

## Source correspondence

- `Manuscript.tex` (`arXiv:2406.08803v1`), Section "Framework of
  GPT", Section "Thermodynamic Implications" (monotone definition, line 224), Section "Entropy of a
  GPT State" (operational purity definition, lines 238--240), and Appendix A (`app-a`,
  lines 1055--1061).
-/

public section

namespace Papers.arxiv_2406_08803

/-- A general probabilistic theory (GPT) embedded in a real topological vector space `V`,
specified by a nonempty convex-compact normalized state space `states`, a linear normalization
functional `unitEffect`, and a convex effect space `effects` assigning probabilities in `[0, 1]`
to normalized states and closed under complementation `u - e`. -/
structure GPT (V : Type*) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] where
  /-- The set of normalized states `S ⊆ V`. -/
  states : Set V
  /-- The state space is convex. -/
  convex_states : Convex ℝ states
  /-- The state space is compact. -/
  compact_states : IsCompact states
  /-- The state space is nonempty. -/
  nonempty_states : states.Nonempty
  /-- The unit effect `u : V →ₗ[ℝ] ℝ` specifying normalization of states. -/
  unitEffect : Module.Dual ℝ V
  /-- Every normalized state has unit normalization `u(ω) = 1`. -/
  unitEffect_eq_one : ∀ ω ∈ states, unitEffect ω = 1
  /-- The set of allowed effects `E ⊆ V*`. -/
  effects : Set (Module.Dual ℝ V)
  /-- The effect space is convex. -/
  convex_effects : Convex ℝ effects
  /-- The zero effect is allowed. -/
  zero_mem_effects : (0 : Module.Dual ℝ V) ∈ effects
  /-- The unit effect is allowed. -/
  unitEffect_mem_effects : unitEffect ∈ effects
  /-- Every effect assigns probabilities in `[0, 1]` to normalized states. -/
  effect_mem_Icc : ∀ e ∈ effects, ∀ ω ∈ states, e ω ∈ Set.Icc (0 : ℝ) 1
  /-- The effect space is closed under taking complementary effects `u - e`. -/
  sub_mem_effects : ∀ e ∈ effects, unitEffect - e ∈ effects

section TrivialRefinement

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A refinement `(M', π)` of `M` is trivial when every refined effect is a positive scalar
multiple of the coarse-grained effect it refines. -/
def GPT.IsTrivialRefinement {ι κ : Type*} (M : ι → Module.Dual ℝ V) (M' : κ → Module.Dual ℝ V)
    (π : κ → ι) : Prop :=
  ∀ j, ∃ c : ℝ, 0 < c ∧ M' j = c • M (π j)

@[simp]
lemma GPT.isTrivialRefinement_iff {ι κ : Type*} {M : ι → Module.Dual ℝ V}
    {M' : κ → Module.Dual ℝ V} {π : κ → ι} :
    GPT.IsTrivialRefinement M M' π ↔ ∀ j, ∃ c : ℝ, 0 < c ∧ M' j = c • M (π j) := by
  rfl

end TrivialRefinement

section GeneralGPT

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- A GPT satisfies the no-restriction hypothesis when its effect space consists of all linear
functionals evaluating into `[0, 1]` on normalized states. -/
def GPT.IsNoRestriction (G : GPT V) : Prop :=
  ∀ e : Module.Dual ℝ V, e ∈ G.effects ↔ ∀ ω ∈ G.states, e ω ∈ Set.Icc (0 : ℝ) 1

/-- Unfolding characterization of `GPT.IsNoRestriction`. -/
theorem GPT.isNoRestriction_iff (G : GPT V) :
    G.IsNoRestriction ↔
      ∀ e : Module.Dual ℝ V, e ∈ G.effects ↔ ∀ ω ∈ G.states, e ω ∈ Set.Icc (0 : ℝ) 1 := by
  rfl

/-- The positive state cone `V₊ := {r • ω | r ≥ 0, ω ∈ S}` generated by normalized states. -/
def GPT.stateCone (G : GPT V) : Set V :=
  {v | ∃ r : ℝ, 0 ≤ r ∧ ∃ ω ∈ G.states, v = r • ω}

/-- The dual positive effect cone `V₊* := {f ∈ V* | ∀ ω ∈ S, 0 ≤ f ω}`. -/
def GPT.dualEffectCone (G : GPT V) : Set (Module.Dual ℝ V) :=
  {f | ∀ ω ∈ G.states, 0 ≤ f ω}

/-- The positive cone generated by the allowed effects `E`. -/
def GPT.effectCone (G : GPT V) : Set (Module.Dual ℝ V) :=
  {f | ∃ r : ℝ, 0 ≤ r ∧ ∃ e ∈ G.effects, f = r • e}

@[simp]
lemma GPT.mem_stateCone_iff (G : GPT V) {v : V} :
    v ∈ G.stateCone ↔ ∃ r : ℝ, 0 ≤ r ∧ ∃ ω ∈ G.states, v = r • ω := by
  rfl

@[simp]
lemma GPT.mem_dualEffectCone_iff (G : GPT V) {f : Module.Dual ℝ V} :
    f ∈ G.dualEffectCone ↔ ∀ ω ∈ G.states, 0 ≤ f ω := by
  rfl

@[simp]
lemma GPT.mem_effectCone_iff (G : GPT V) {f : Module.Dual ℝ V} :
    f ∈ G.effectCone ↔ ∃ r : ℝ, 0 ≤ r ∧ ∃ e ∈ G.effects, f = r • e := by
  rfl

/-- The zero functional belongs to the positive effect cone. -/
lemma GPT.zero_mem_effectCone (G : GPT V) : (0 : Module.Dual ℝ V) ∈ G.effectCone :=
  ⟨0, le_rfl, 0, G.zero_mem_effects, by simp⟩

/-- Every allowed effect belongs to the positive effect cone. -/
lemma GPT.effects_subset_effectCone (G : GPT V) : G.effects ⊆ G.effectCone :=
  fun e he ↦ ⟨1, zero_le_one, e, he, by simp⟩

/-- Every element of the effect cone is nonnegative on normalized states. -/
lemma GPT.effectCone_subset_dualEffectCone (G : GPT V) : G.effectCone ⊆ G.dualEffectCone := by
  rintro f ⟨r, hr, e, he, rfl⟩ ω hω
  exact mul_nonneg hr (G.effect_mem_Icc e he ω hω).1

/-- The effect cone of a GPT is closed under addition. -/
lemma GPT.effectCone_add_mem (G : GPT V) {f g : Module.Dual ℝ V}
    (hf : f ∈ G.effectCone) (hg : g ∈ G.effectCone) : f + g ∈ G.effectCone := by
  rcases hf with ⟨r₁, hr₁, e₁, he₁, rfl⟩
  rcases hg with ⟨r₂, hr₂, e₂, he₂, rfl⟩
  by_cases hsum : r₁ + r₂ = 0
  · have h1 : r₁ = 0 := by linarith
    have h2 : r₂ = 0 := by linarith
    subst h1; subst h2
    simpa using G.zero_mem_effectCone
  · have hpos : 0 < r₁ + r₂ := lt_of_le_of_ne (add_nonneg hr₁ hr₂) (Ne.symm hsum)
    refine ⟨r₁ + r₂, le_of_lt hpos, (r₁ / (r₁ + r₂)) • e₁ + (r₂ / (r₁ + r₂)) • e₂, ?_, ?_⟩
    · exact G.convex_effects he₁ he₂ (div_nonneg hr₁ (le_of_lt hpos))
        (div_nonneg hr₂ (le_of_lt hpos)) (by field_simp)
    · ext x
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp

/-- The effect cone of a GPT is closed under finite sums. -/
lemma GPT.effectCone_sum_mem (G : GPT V) {ι : Type*} (s : Finset ι)
    (f : ι → Module.Dual ℝ V) (hf : ∀ i ∈ s, f i ∈ G.effectCone) :
    ∑ i ∈ s, f i ∈ G.effectCone := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.zero_mem_effectCone
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact G.effectCone_add_mem (hf a (Finset.mem_insert_self a t))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- A finite measurement in a GPT is a family of allowed effects summing to the unit effect. -/
def GPT.IsMeasurement {ι : Type*} [Fintype ι] (G : GPT V) (M : ι → Module.Dual ℝ V) : Prop :=
  (∀ i, M i ∈ G.effects) ∧ ∑ i, M i = G.unitEffect

@[simp]
lemma GPT.isMeasurement_iff {ι : Type*} [Fintype ι] (G : GPT V) {M : ι → Module.Dual ℝ V} :
    G.IsMeasurement M ↔ (∀ i, M i ∈ G.effects) ∧ ∑ i, M i = G.unitEffect := by
  rfl

/-- A family of states is perfectly distinguishable if there exists a measurement whose outcome
probabilities form the Kronecker delta on the family. -/
def GPT.IsDistinguishable {ι : Type*} [Fintype ι] [DecidableEq ι] (G : GPT V) (ω : ι → V) :
    Prop :=
  (∀ i, ω i ∈ G.states) ∧ ∃ M : ι → Module.Dual ℝ V,
    G.IsMeasurement M ∧ ∀ i j, M i (ω j) = if i = j then 1 else 0

@[simp]
lemma GPT.isDistinguishable_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (G : GPT V)
    {ω : ι → V} :
    G.IsDistinguishable ω ↔ (∀ i, ω i ∈ G.states) ∧ ∃ M : ι → Module.Dual ℝ V,
      G.IsMeasurement M ∧ ∀ i j, M i (ω j) = if i = j then 1 else 0 := by
  rfl

/-- A nonzero allowed effect lies on an extreme ray of the effect cone when every decomposition
into two elements of the effect cone consists solely of nonnegative scalar multiples of it. -/
def GPT.IsRayExtreme (G : GPT V) (e : Module.Dual ℝ V) : Prop :=
  e ∈ G.effects ∧ e ≠ 0 ∧ ∀ f ∈ G.effectCone, ∀ g ∈ G.effectCone, e = f + g →
    (∃ c : ℝ, 0 ≤ c ∧ f = c • e) ∧ (∃ d : ℝ, 0 ≤ d ∧ g = d • e)

@[simp]
lemma GPT.isRayExtreme_iff (G : GPT V) {e : Module.Dual ℝ V} :
    G.IsRayExtreme e ↔
      e ∈ G.effects ∧ e ≠ 0 ∧ ∀ f ∈ G.effectCone, ∀ g ∈ G.effectCone, e = f + g →
        (∃ c : ℝ, 0 ≤ c ∧ f = c • e) ∧ (∃ d : ℝ, 0 ≤ d ∧ g = d • e) := by
  rfl

/-- A measurement `M'` refines `M` via a surjection `π` when both consist of nonzero effects
and grouping `M'` along fibers of `π` recovers every effect of `M`. -/
def GPT.IsRefinement {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (G : GPT V)
    (M : ι → Module.Dual ℝ V) (M' : κ → Module.Dual ℝ V) (π : κ → ι) : Prop :=
  G.IsMeasurement M ∧ G.IsMeasurement M' ∧ (∀ i, M i ≠ 0) ∧ (∀ j, M' j ≠ 0) ∧
    Function.Surjective π ∧ ∀ i, M i = ∑ j ∈ Finset.univ.filter (fun j ↦ π j = i), M' j

@[simp]
lemma GPT.isRefinement_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (G : GPT V)
    {M : ι → Module.Dual ℝ V} {M' : κ → Module.Dual ℝ V} {π : κ → ι} :
    G.IsRefinement M M' π ↔
      G.IsMeasurement M ∧ G.IsMeasurement M' ∧ (∀ i, M i ≠ 0) ∧ (∀ j, M' j ≠ 0) ∧
        Function.Surjective π ∧ ∀ i, M i = ∑ j ∈ Finset.univ.filter (fun j ↦ π j = i), M' j := by
  rfl

/-- A measurement consisting of nonzero effects is fine-grained if it admits no nontrivial
finite refinement. -/
def GPT.IsFineGrained {ι : Type*} [Fintype ι] [DecidableEq ι] (G : GPT V)
    (M : ι → Module.Dual ℝ V) : Prop :=
  G.IsMeasurement M ∧ (∀ i, M i ≠ 0) ∧
    ∀ (m : ℕ) (M' : Fin m → Module.Dual ℝ V) (π : Fin m → ι),
      G.IsRefinement M M' π → GPT.IsTrivialRefinement M M' π

@[simp]
lemma GPT.isFineGrained_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (G : GPT V)
    {M : ι → Module.Dual ℝ V} :
    G.IsFineGrained M ↔
      G.IsMeasurement M ∧ (∀ i, M i ≠ 0) ∧
        ∀ (m : ℕ) (M' : Fin m → Module.Dual ℝ V) (π : Fin m → ι),
          G.IsRefinement M M' π → GPT.IsTrivialRefinement M M' π := by
  rfl

/-- Under the no-restriction hypothesis, a measurement of nonzero effects is fine-grained if and
only if every effect in it is ray-extreme. -/
theorem GPT.isFineGrained_iff_all_rayExtreme {ι : Type*} [Fintype ι] [DecidableEq ι] (G : GPT V)
    (hnr : G.IsNoRestriction) {M : ι → Module.Dual ℝ V} :
    G.IsFineGrained M ↔ G.IsMeasurement M ∧ ∀ i, G.IsRayExtreme (M i) := by
  classical
  constructor
  · rintro ⟨hM, hne, hfg⟩
    refine ⟨hM, fun i ↦ ⟨hM.1 i, hne i, fun f hf g hg hsum ↦ ?_⟩⟩
    have hf_eff : f ∈ G.effects := by
      rw [hnr]
      intro ω hω
      have hf0 : 0 ≤ f ω := G.effectCone_subset_dualEffectCone hf ω hω
      have hg0 : 0 ≤ g ω := G.effectCone_subset_dualEffectCone hg ω hω
      have hle : M i ω ≤ 1 := (G.effect_mem_Icc (M i) (hM.1 i) ω hω).2
      have heq : f ω + g ω = M i ω := by simpa using congrArg (fun φ ↦ φ ω) hsum.symm
      exact ⟨hf0, by linarith⟩
    have hg_eff : g ∈ G.effects := by
      rw [hnr]
      intro ω hω
      have hf0 : 0 ≤ f ω := G.effectCone_subset_dualEffectCone hf ω hω
      have hg0 : 0 ≤ g ω := G.effectCone_subset_dualEffectCone hg ω hω
      have hle : M i ω ≤ 1 := (G.effect_mem_Icc (M i) (hM.1 i) ω hω).2
      have heq : f ω + g ω = M i ω := by simpa using congrArg (fun φ ↦ φ ω) hsum.symm
      exact ⟨hg0, by linarith⟩
    by_cases hf0 : f = 0
    · refine ⟨⟨0, le_rfl, by simp [hf0]⟩, ⟨1, zero_le_one, ?_⟩⟩
      simpa [hf0] using hsum.symm
    · by_cases hg0 : g = 0
      · refine ⟨⟨1, zero_le_one, ?_⟩, ⟨0, le_rfl, by simp [hg0]⟩⟩
        simpa [hg0] using hsum.symm
      · let N : Option ι → Module.Dual ℝ V := fun o ↦
          match o with
          | none => g
          | some j => if j = i then f else M j
        let ρ : Option ι → ι := fun o ↦
          match o with
          | none => i
          | some j => j
        have hN_sum : ∑ o : Option ι, N o = G.unitEffect := by
          rw [Fintype.sum_option]
          dsimp [N]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have herase : ∑ x ∈ Finset.univ.erase i, (if x = i then f else M x) =
              ∑ x ∈ Finset.univ.erase i, M x :=
            Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
          rw [herase, ← add_assoc, add_comm g f, ← hsum,
            Finset.add_sum_erase _ _ (Finset.mem_univ i), hM.2]
        have hN_fiber : ∀ k : ι, M k = ∑ o ∈ Finset.univ.filter (fun o ↦ ρ o = k), N o := by
          intro k
          by_cases hk : k = i
          · subst hk
            have hfilt : Finset.univ.filter (fun o : Option ι ↦ ρ o = k) = {none, some k} := by
              ext o
              cases o <;> simp [ρ]
            rw [hfilt, Finset.sum_pair (by simp)]
            simp [N, hsum, add_comm]
          · have hfilt : Finset.univ.filter (fun o : Option ι ↦ ρ o = k) = {some k} := by
              ext o
              cases o with
              | none => simp [ρ, Ne.symm hk]
              | some j => simp [ρ]
            rw [hfilt, Finset.sum_singleton]
            simp [N, hk]
        let eqv : Fin (Fintype.card (Option ι)) ≃ Option ι := (Fintype.equivFin (Option ι)).symm
        let M' : Fin (Fintype.card (Option ι)) → Module.Dual ℝ V := N ∘ eqv
        let π : Fin (Fintype.card (Option ι)) → ι := ρ ∘ eqv
        have href : G.IsRefinement M M' π := by
          refine ⟨hM, ⟨?_, ?_⟩, hne, ?_, ?_, ?_⟩
          · intro j
            cases h : eqv j with
            | none => simpa [M', N, h] using hg_eff
            | some x =>
                dsimp [M', N]
                rw [h]
                dsimp
                split_ifs
                · exact hf_eff
                · exact hM.1 x
          · dsimp [M']
            rw [Equiv.sum_comp eqv N, hN_sum]
          · intro j
            cases h : eqv j with
            | none => simpa [M', N, h] using hg0
            | some x =>
                dsimp [M', N]
                rw [h]
                dsimp
                split_ifs
                · exact hf0
                · exact hne x
          · intro k
            refine ⟨eqv.symm (some k), ?_⟩
            simp [π, ρ]
          · intro k
            rw [hN_fiber k]
            symm
            refine Finset.sum_bij (fun j _ ↦ eqv j) ?_ ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, π, Function.comp_apply]
                at hj ⊢
              exact hj
            · intro j₁ _ j₂ _ heq
              exact eqv.injective heq
            · intro o ho
              refine ⟨eqv.symm o, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
              simpa [π] using ho
            · intro j _; rfl
        have htriv := hfg _ M' π href
        obtain ⟨c, hc, hcf⟩ := htriv (eqv.symm (some i))
        obtain ⟨d, hd, hdg⟩ := htriv (eqv.symm none)
        have hcf' : f = c • M i := by simpa [M', π, N, ρ] using hcf
        have hdg' : g = d • M i := by simpa [M', π, N, ρ] using hdg
        exact ⟨⟨c, le_of_lt hc, hcf'⟩, ⟨d, le_of_lt hd, hdg'⟩⟩
  · rintro ⟨hM, hray⟩
    refine ⟨hM, fun i ↦ (hray i).2.1, fun m M' π href j ↦ ?_⟩
    have hEq := href.2.2.2.2.2 (π j)
    let S := Finset.univ.filter (fun j' : Fin m ↦ π j' = π j)
    have hjS : j ∈ S := by simp [S]
    have hsplit : M (π j) = M' j + ∑ j' ∈ S.erase j, M' j' := by
      rw [hEq, ← Finset.add_sum_erase _ _ hjS]
    have h1 : M' j ∈ G.effectCone := G.effects_subset_effectCone (href.2.1.1 j)
    have h2 : ∑ j' ∈ S.erase j, M' j' ∈ G.effectCone :=
      G.effectCone_sum_mem _ _ fun j' _ ↦ G.effects_subset_effectCone (href.2.1.1 j')
    obtain ⟨⟨c, hc, hcf⟩, _⟩ := (hray (π j)).2.2 (M' j) h1 _ h2 hsplit
    have hc_ne : c ≠ 0 := by
      rintro rfl
      exact href.2.2.2.1 j (by simpa using hcf)
    exact ⟨c, lt_of_le_of_ne hc (Ne.symm hc_ne), hcf⟩

/-- Operational purity: a normalized state `ω ∈ S` is pure if there exists at least one
fine-grained measurement `M = {eᵢ}` containing an effect `eᵢ⋆` that filters `ω` deterministically,
i.e., `eᵢ⋆(ω) = 1`. -/
def GPT.IsPureState (G : GPT V) (ω : V) : Prop :=
  ω ∈ G.states ∧ ∃ (k : ℕ) (M : Fin k → Module.Dual ℝ V),
    G.IsFineGrained M ∧ ∃ i : Fin k, M i ω = 1

@[simp]
lemma GPT.isPureState_iff (G : GPT V) {ω : V} :
    G.IsPureState ω ↔
      ω ∈ G.states ∧ ∃ (k : ℕ) (M : Fin k → Module.Dual ℝ V),
        G.IsFineGrained M ∧ ∃ i : Fin k, M i ω = 1 := by
  rfl

/-- The set of outcome Shannon entropies `∑ i, Real.negMulLog (M i ω)` attained by fine-grained
measurements `M` on a state `ω`. -/
def GPT.fineGrainedOutcomeEntropies (G : GPT V) (ω : V) : Set ℝ :=
  {s | ∃ (k : ℕ) (M : Fin k → Module.Dual ℝ V),
    G.IsFineGrained M ∧ s = ∑ i : Fin k, Real.negMulLog (M i ω)}

@[simp]
lemma GPT.mem_fineGrainedOutcomeEntropies_iff (G : GPT V) {ω : V} {s : ℝ} :
    s ∈ G.fineGrainedOutcomeEntropies ω ↔
      ∃ (k : ℕ) (M : Fin k → Module.Dual ℝ V),
        G.IsFineGrained M ∧ s = ∑ i : Fin k, Real.negMulLog (M i ω) := by
  rfl

/-- Operational measurement entropy of a GPT state `ω` (Short and Wehner), defined as the infimum
of the Shannon entropy of outcome probabilities over all fine-grained measurements. -/
noncomputable def GPT.measurementEntropy (G : GPT V) (ω : V) : ℝ :=
  sInf (G.fineGrainedOutcomeEntropies ω)

/-- Unfolding equation for `GPT.measurementEntropy`. -/
theorem GPT.measurementEntropy_def (G : GPT V) (ω : V) :
    G.measurementEntropy ω = sInf (G.fineGrainedOutcomeEntropies ω) := by
  rfl

/-- Every outcome entropy of a fine-grained measurement on a normalized state is nonnegative. -/
lemma GPT.nonneg_of_mem_fineGrainedOutcomeEntropies (G : GPT V) {ω : V} (hω : ω ∈ G.states)
    {s : ℝ} (hs : s ∈ G.fineGrainedOutcomeEntropies ω) : 0 ≤ s := by
  rcases hs with ⟨k, M, hfg, rfl⟩
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hmem := G.effect_mem_Icc (M i) (hfg.1.1 i) ω hω
  exact Real.negMulLog_nonneg hmem.1 hmem.2

/-- On any normalized state `ω ∈ G.states`, the set of outcome entropies of fine-grained
measurements is bounded below by `0`. -/
lemma GPT.bddBelow_fineGrainedOutcomeEntropies (G : GPT V) {ω : V} (hω : ω ∈ G.states) :
    BddBelow (G.fineGrainedOutcomeEntropies ω) :=
  ⟨0, fun _ hs ↦ G.nonneg_of_mem_fineGrainedOutcomeEntropies hω hs⟩

/-- Every operationally pure state has operational measurement entropy `0`. -/
theorem GPT.IsPureState.measurementEntropy_eq_zero {G : GPT V} {ω : V}
    (hpure : G.IsPureState ω) : G.measurementEntropy ω = 0 := by
  rcases hpure with ⟨hω, k, M, hfg, i₀, hi₀⟩
  have hsum_zero : ∑ i : Fin k, Real.negMulLog (M i ω) = 0 := by
    have hsum_one : ∑ i : Fin k, M i ω = 1 := by
      calc ∑ i : Fin k, M i ω = (∑ i : Fin k, M i) ω := by simp
        _ = G.unitEffect ω := by rw [hfg.1.2]
        _ = 1 := G.unitEffect_eq_one ω hω
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀] at hsum_one
    have hrem : ∑ i ∈ Finset.univ.erase i₀, M i ω = 0 := by linarith
    have hzero_other : ∀ i ∈ Finset.univ.erase i₀, M i ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        (G.effect_mem_Icc (M i) (hfg.1.1 i) ω hω).1).mp hrem
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, Real.negMulLog_one, zero_add]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hzero_other i hi, Real.negMulLog_zero]
  have hmem : (0 : ℝ) ∈ G.fineGrainedOutcomeEntropies ω := ⟨k, M, hfg, hsum_zero.symm⟩
  rw [GPT.measurementEntropy_def]
  exact le_antisymm (csInf_le (G.bddBelow_fineGrainedOutcomeEntropies hω) hmem)
    (le_csInf ⟨0, hmem⟩ fun s hs ↦ G.nonneg_of_mem_fineGrainedOutcomeEntropies hω hs)

/-- The set of allowed linear channels mapping `G.states` into `G.states`. -/
def GPT.channels (G : GPT V) : Set (V →ₗ[ℝ] V) :=
  {T | Set.MapsTo T G.states G.states}

@[simp]
lemma GPT.mem_channels_iff (G : GPT V) {T : V →ₗ[ℝ] V} :
    T ∈ G.channels ↔ Set.MapsTo T G.states G.states := by
  rfl

/-- The set of reversible channels: linear automorphisms `e : V ≃ₗ[ℝ] V` such that both `e`
and `e.symm` map `G.states` into `G.states`. -/
def GPT.reversibleChannels (G : GPT V) : Set (V →ₗ[ℝ] V) :=
  {T | ∃ e : V ≃ₗ[ℝ] V, e.toLinearMap = T ∧
    Set.MapsTo e G.states G.states ∧ Set.MapsTo e.symm G.states G.states}

@[simp]
lemma GPT.mem_reversibleChannels_iff (G : GPT V) {T : V →ₗ[ℝ] V} :
    T ∈ G.reversibleChannels ↔ ∃ e : V ≃ₗ[ℝ] V, e.toLinearMap = T ∧
      Set.MapsTo e G.states G.states ∧ Set.MapsTo e.symm G.states G.states := by
  rfl

/-- Every reversible channel is an allowed channel. -/
lemma GPT.reversibleChannels_subset_channels (G : GPT V) :
    G.reversibleChannels ⊆ G.channels := by
  rintro T ⟨e, rfl, he, _⟩
  exact he

/-- Every reversible channel is injective as a linear map. -/
lemma GPT.injective_of_mem_reversibleChannels {G : GPT V} {T : V →ₗ[ℝ] V}
    (hT : T ∈ G.reversibleChannels) : Function.Injective T := by
  rcases hT with ⟨e, rfl, _, _⟩
  exact e.injective

/-- The set of random reversible (`RaRe`) channels, defined as the convex hull of reversible
channels. -/
def GPT.raReChannels (G : GPT V) : Set (V →ₗ[ℝ] V) :=
  convexHull ℝ G.reversibleChannels

/-- Unfolding equation for `GPT.raReChannels`. -/
theorem GPT.raReChannels_def (G : GPT V) :
    G.raReChannels = convexHull ℝ G.reversibleChannels := by
  rfl

/-- The set of bistochastic (`BiSto`) channels with respect to a completely mixed state `ωm`:
channels leaving `ωm` invariant. -/
def GPT.biStoChannels (G : GPT V) (ωm : V) : Set (V →ₗ[ℝ] V) :=
  {T ∈ G.channels | T ωm = ωm}

@[simp]
lemma GPT.mem_biStoChannels_iff (G : GPT V) {ωm : V} {T : V →ₗ[ℝ] V} :
    T ∈ G.biStoChannels ωm ↔ T ∈ G.channels ∧ T ωm = ωm := by
  rfl

/-- The set of allowed channels of a GPT is convex. -/
lemma GPT.convex_channels (G : GPT V) : Convex ℝ G.channels := by
  intro T₁ hT₁ T₂ hT₂ a b ha hb hab ω hω
  change a • T₁ ω + b • T₂ ω ∈ G.states
  exact G.convex_states (hT₁ hω) (hT₂ hω) ha hb hab

/-- The set of random reversible channels is convex. -/
lemma GPT.convex_raReChannels (G : GPT V) : Convex ℝ G.raReChannels :=
  convex_convexHull ℝ G.reversibleChannels

/-- Every random reversible channel is an allowed channel. -/
lemma GPT.raReChannels_subset_channels (G : GPT V) : G.raReChannels ⊆ G.channels :=
  convexHull_min G.reversibleChannels_subset_channels G.convex_channels

/-- The set of bistochastic channels with respect to `ωm` is convex. -/
lemma GPT.convex_biStoChannels (G : GPT V) (ωm : V) : Convex ℝ (G.biStoChannels ωm) := by
  intro T₁ hT₁ T₂ hT₂ a b ha hb hab
  refine ⟨G.convex_channels hT₁.1 hT₂.1 ha hb hab, ?_⟩
  change a • T₁ ωm + b • T₂ ωm = ωm
  rw [hT₁.2, hT₂.2, ← add_smul, hab, one_smul]

/-- If every reversible channel fixes `ωm`, then `RaRe ⊆ BiSto`. -/
lemma GPT.raReChannels_subset_biStoChannels (G : GPT V) {ωm : V}
    (hfix : ∀ R ∈ G.reversibleChannels, R ωm = ωm) :
    G.raReChannels ⊆ G.biStoChannels ωm :=
  convexHull_min (fun R hR ↦ ⟨G.reversibleChannels_subset_channels hR, hfix R hR⟩)
    (G.convex_biStoChannels ωm)

/-- When the normalized state space spans the ambient vector space `V`, every channel preserves
the unit effect identically on `V`. -/
lemma GPT.unitEffect_comp_channel_eq {G : GPT V} (hspan : Submodule.span ℝ G.states = ⊤)
    {T : V →ₗ[ℝ] V} (hT : T ∈ G.channels) :
    G.unitEffect.comp T = G.unitEffect := by
  ext x
  have hx : x ∈ Submodule.span ℝ G.states := by rw [hspan]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro ω hω
    simp [G.unitEffect_eq_one (T ω) (hT hω), G.unitEffect_eq_one ω hω]
  · simp
  · intro u v _ _ hu hv
    simp only [LinearMap.comp_apply] at hu hv ⊢
    rw [map_add, map_add, map_add, hu, hv]
  · intro c u _ hu
    simp only [LinearMap.comp_apply] at hu ⊢
    rw [map_smul, map_smul, map_smul, hu]

/-- Under the no-restriction hypothesis on a spanning state space, reversible channels preserve
perfect distinguishability of state families. -/
theorem GPT.IsDistinguishable.map_reversible {ι : Type*} [Fintype ι] [DecidableEq ι] {G : GPT V}
    (hnr : G.IsNoRestriction) (hspan : Submodule.span ℝ G.states = ⊤)
    {ω : ι → V} (hω : G.IsDistinguishable ω)
    {R : V →ₗ[ℝ] V} (hR : R ∈ G.reversibleChannels) :
    G.IsDistinguishable (fun i ↦ R (ω i)) := by
  rcases hω with ⟨hmem, M, hM, hdelta⟩
  rcases hR with ⟨e, rfl, he, he_symm⟩
  have hcomp : G.unitEffect.comp e.symm.toLinearMap = G.unitEffect :=
    G.unitEffect_comp_channel_eq hspan he_symm
  refine ⟨fun i ↦ he (hmem i), fun i ↦ (M i).comp e.symm.toLinearMap, ⟨?_, ?_⟩, ?_⟩
  · intro i
    rw [hnr]
    intro σ hσ
    exact G.effect_mem_Icc (M i) (hM.1 i) (e.symm σ) (he_symm hσ)
  · ext σ
    have hsum : (∑ i : ι, (M i).comp e.symm.toLinearMap) σ = ∑ i : ι, M i (e.symm σ) := by simp
    have hsum' : (∑ i : ι, M i) (e.symm σ) = ∑ i : ι, M i (e.symm σ) := by simp
    rw [hsum, ← hsum', hM.2]
    exact LinearMap.congr_fun hcomp σ
  · intro i j
    simpa using hdelta i j

/-- A real-valued state functional `f` is a non-decreasing monotone under a subset of channels
`T'` if every transformation `ω ↦ T ω = ω'` with `T ∈ T'` satisfies `f ω ≤ f ω'`. -/
def GPT.IsNonDecreasingMonotone (G : GPT V) (T' : Set (V →ₗ[ℝ] V)) (f : V → ℝ) : Prop :=
  ∀ ω ∈ G.states, ∀ ω' ∈ G.states, (∃ T ∈ T', T ω = ω') → f ω ≤ f ω'

@[simp]
lemma GPT.isNonDecreasingMonotone_iff (G : GPT V) {T' : Set (V →ₗ[ℝ] V)} {f : V → ℝ} :
    G.IsNonDecreasingMonotone T' f ↔
      ∀ ω ∈ G.states, ∀ ω' ∈ G.states, (∃ T ∈ T', T ω = ω') → f ω ≤ f ω' := by
  rfl

/-- A real-valued state functional `f` is a non-increasing monotone under a subset of channels
`T'` if every transformation `ω ↦ T ω = ω'` with `T ∈ T'` satisfies `f ω' ≤ f ω`. -/
def GPT.IsNonIncreasingMonotone (G : GPT V) (T' : Set (V →ₗ[ℝ] V)) (f : V → ℝ) : Prop :=
  ∀ ω ∈ G.states, ∀ ω' ∈ G.states, (∃ T ∈ T', T ω = ω') → f ω' ≤ f ω

@[simp]
lemma GPT.isNonIncreasingMonotone_iff (G : GPT V) {T' : Set (V →ₗ[ℝ] V)} {f : V → ℝ} :
    G.IsNonIncreasingMonotone T' f ↔
      ∀ ω ∈ G.states, ∀ ω' ∈ G.states, (∃ T ∈ T', T ω = ω') → f ω' ≤ f ω := by
  rfl

end GeneralGPT

end Papers.arxiv_2406_08803

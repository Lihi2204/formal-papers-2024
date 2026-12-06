module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Debnath, Sayan Goswami, Sourav Kanti
   Patra, "Dynamical characterization of central sets in adequate partial semigroups",
   arXiv:2406.16918v1, https://arxiv.org/abs/2406.16918. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.BetaSemigroup.DeltaSemigroup
public import PaperLib.Topology.Algebra.BetaSemigroup.Ultralimit

/-!
# Topological Dynamics of Partial Semigroup Actions and Iterated Ultralimits

This module formalizes topological dynamical systems for partial semigroup actions, proximal and
uniformly recurrent points, dynamically central sets, and iterated ultralimit formulas from
Sections 1.1 and 2 of Debnath, Goswami, and Patra (`arXiv:2406.16918v1`):

1. **Dynamical systems for partial semigroup actions (`PartialDynamicalSystem`)**:
   Definition 2.1, continuous actions `act : S → X → X` on a topological space `X` satisfying
   `act s (act t x) = act (s · t) x` whenever `t ∈ phi s` (with compactness and Hausdorff
   separation assumed where needed on ultralimit actions and theorems), the induced ultrafilter
   action `PartialDynamicalSystem.ultralimitAction`, and the embedding of semigroup dynamical
   systems (`SemigroupDynamicalSystem`, Definition 1.1).
2. **Uniform recurrence, proximality, and dynamically central sets**:
   Definition 2.8 (`IsUniformlyRecurrent`, `AreProximal`) and
   Definition 2.9 (`IsDynamicallyCentral`).
3. **Ultrafilter characterization of proximality
   (`areProximal_iff_exists_delta_ultralimitAction_eq`)**: Lemma 2.12 showing
   `AreProximal DS x y ↔ ∃ p ∈ delta S, DS.ultralimitAction p x = DS.ultralimitAction p y`.
4. **Iterated ultralimit formulas (`betaMulDelta_eq_pLim_restrict`, `pLim_betaMulDelta`,
   `ultralimitAction_betaMulDelta`)**: Lemma 2.15, Theorem 2.16, and Corollary 2.17
   showing `DS.ultralimitAction (betaMulDelta p q) x =
   DS.ultralimitAction p (DS.ultralimitAction q.1 x)`.

## Main declarations

- `Papers.arxiv_2406_16918.PartialDynamicalSystem`,
  `Papers.arxiv_2406_16918.PartialDynamicalSystem.ultralimitAction`,
  `Papers.arxiv_2406_16918.SemigroupDynamicalSystem`,
  `Papers.arxiv_2406_16918.SemigroupDynamicalSystem.toPartialDynamicalSystem`.
- `Papers.arxiv_2406_16918.IsUniformlyRecurrent`,
  `Papers.arxiv_2406_16918.AreProximal`,
  `Papers.arxiv_2406_16918.IsDynamicallyCentral`.
- `Papers.arxiv_2406_16918.areProximal_iff_exists_delta_ultralimitAction_eq`.
- `Papers.arxiv_2406_16918.betaMulDelta_eq_pLim_restrict`,
  `Papers.arxiv_2406_16918.pLim_betaMulDelta`,
  `Papers.arxiv_2406_16918.ultralimitAction_betaMulDelta`.

## Source correspondence

- `main.tex` (`arXiv:2406.16918v1`):
  - Definition 1.1 (`main.tex:82-89`): `Papers.arxiv_2406_16918.SemigroupDynamicalSystem`
  - Definition 2.1 (`main.tex:246-253`): `Papers.arxiv_2406_16918.PartialDynamicalSystem`
  - Definition 2.8 (`main.tex:293-300`): `Papers.arxiv_2406_16918.IsUniformlyRecurrent`,
    `Papers.arxiv_2406_16918.AreProximal`
  - Definition 2.9 (`main.tex:303-312`): `Papers.arxiv_2406_16918.IsDynamicallyCentral`
  - Lemma 2.12 (`main.tex:328-330`):
    `Papers.arxiv_2406_16918.areProximal_iff_exists_delta_ultralimitAction_eq`
  - Lemma 2.15 (`main.tex:356-359`): `Papers.arxiv_2406_16918.betaMulDelta_eq_pLim_restrict`
  - Theorem 2.16 (`main.tex:361-363`): `Papers.arxiv_2406_16918.pLim_betaMulDelta`
  - Corollary 2.17 (`main.tex:379-381`): `Papers.arxiv_2406_16918.ultralimitAction_betaMulDelta`
-/

public section

open Filter Set Topology PaperLib PaperLib.Ultrafilter

namespace Papers.arxiv_2406_16918

/-! ### 1. Dynamical Systems for Semigroup and Partial Semigroup Actions -/

/-- A topological dynamical system `(X, ⟨T_s⟩_{s ∈ S})` for a semigroup `S` on a topological
space `X` (compactness and Hausdorff separation are assumed where needed on actions and theorems):
each `T_s : X → X` is continuous and `T_s (T_t x) = T_{st} x` for all `s, t ∈ S`. -/
@[ext]
structure SemigroupDynamicalSystem (S X : Type*) [Semigroup S] [TopologicalSpace X] where
  /-- Continuous transition maps `T_s : X → X`. -/
  act : S → X → X
  /-- Continuity of each transition map `act s`. -/
  continuous_act : ∀ s : S, Continuous (act s)
  /-- Semigroup action compatibility `act s (act t x) = act (s * t) x`. -/
  act_mul : ∀ (s t : S) (x : X), act s (act t x) = act (s * t) x

/-- A topological dynamical system `(X, ⟨T_s⟩_{s ∈ S})` for a partial semigroup `S` on a topological
space `X` (compactness and Hausdorff separation are assumed where needed on actions and theorems):
each `T_s : X → X` is continuous and `T_s (T_t x) = T_{st} x` whenever `t ∈ PartialSemigroup.phi s`.
-/
@[ext]
structure PartialDynamicalSystem (S X : Type*) [PartialSemigroup S] [TopologicalSpace X] where
  /-- Continuous transition maps `T_s : X → X`. -/
  act : S → X → X
  /-- Continuity of each transition map `act s`. -/
  continuous_act : ∀ s : S, Continuous (act s)
  /-- Partial action compatibility `act s (act t x) = act (s · t) x` whenever `t ∈ phi s`. -/
  act_mul : ∀ {s t : S} (h : t ∈ PartialSemigroup.phi s) (x : X),
    act s (act t x) = act (PartialSemigroup.pmulOfMemPhi h) x

section SemigroupBridge

open scoped PaperLib.BetaSemigroup

/-- Viewing a total semigroup `S` as a partial semigroup via `PartialSemigroup.instOfSemigroup S`,
every `SemigroupDynamicalSystem S X` induces a `PartialDynamicalSystem S X`. -/
def SemigroupDynamicalSystem.toPartialDynamicalSystem {S X : Type*} [Semigroup S]
    [TopologicalSpace X] (DS : SemigroupDynamicalSystem S X) : PartialDynamicalSystem S X where
  act := DS.act
  continuous_act := DS.continuous_act
  act_mul {s t} _ x := DS.act_mul s t x

end SemigroupBridge

namespace PartialDynamicalSystem

variable {S X : Type*} [PartialSemigroup S] [TopologicalSpace X]

/-- The ultrafilter action `T_p(x) := p-lim_{s ∈ S} T_s(x)` of `p : Ultrafilter S` on `x : X` when
`X` is compact. -/
@[expose] noncomputable def ultralimitAction [CompactSpace X] (DS : PartialDynamicalSystem S X)
    (p : Ultrafilter S) (x : X) : X :=
  pLim p (fun s ↦ DS.act s x)

/-- Definitional unfolding of `PartialDynamicalSystem.ultralimitAction`. -/
theorem ultralimitAction_def [CompactSpace X] (DS : PartialDynamicalSystem S X)
    (p : Ultrafilter S) (x : X) :
    DS.ultralimitAction p x = pLim p (fun s ↦ DS.act s x) := rfl

/-- At a principal ultrafilter `pure s`, `DS.ultralimitAction (pure s) x = DS.act s x`. -/
@[simp]
theorem ultralimitAction_pure [CompactSpace X] [T2Space X] (DS : PartialDynamicalSystem S X)
    (s : S) (x : X) :
    DS.ultralimitAction (pure s) x = DS.act s x :=
  Ultrafilter.pLim_pure s (fun t ↦ DS.act t x)

/-- For fixed `x : X`, the orbit map `p ↦ DS.ultralimitAction p x` is continuous on
`Ultrafilter S`. -/
@[continuity, fun_prop]
theorem continuous_ultralimitAction [CompactSpace X] [T2Space X]
    (DS : PartialDynamicalSystem S X) (x : X) :
    Continuous (fun p : Ultrafilter S ↦ DS.ultralimitAction p x) :=
  Ultrafilter.continuous_pLim (fun s ↦ DS.act s x)

end PartialDynamicalSystem

/-! ### 2. Uniform Recurrence, Proximality, and Dynamically Central Sets -/

section DynamicalNotions

variable {S X : Type*} [PartialSemigroup S] [TopologicalSpace X]

/-- A point `y : X` is *uniformly recurrent* for `DS : PartialDynamicalSystem S X` if for every
neighborhood `U` of `y`, the return-time set `{s : S | DS.act s y ∈ U}` is syndetic. -/
@[expose] def IsUniformlyRecurrent (DS : PartialDynamicalSystem S X) (y : X) : Prop :=
  ∀ U ∈ nhds y, PartialSemigroup.IsSyndetic {s : S | DS.act s y ∈ U}

/-- Definitional unfolding of `IsUniformlyRecurrent`. -/
theorem isUniformlyRecurrent_def (DS : PartialDynamicalSystem S X) (y : X) :
    IsUniformlyRecurrent DS y =
      (∀ U ∈ nhds y, PartialSemigroup.IsSyndetic {s : S | DS.act s y ∈ U}) := rfl

/-- Equivalence characterization of `IsUniformlyRecurrent`. -/
@[simp, grind =]
theorem isUniformlyRecurrent_iff {DS : PartialDynamicalSystem S X} {y : X} :
    IsUniformlyRecurrent DS y ↔
      ∀ U ∈ nhds y, PartialSemigroup.IsSyndetic {s : S | DS.act s y ∈ U} := Iff.rfl

/-- Two points `x, y : X` are *proximal* for `DS : PartialDynamicalSystem S X` if for every
neighborhood `U` of the diagonal in `X × X` and every nonempty finite subset `H : Finset S`, there
exists `s ∈ PartialSemigroup.sigma H` such that `(DS.act s x, DS.act s y) ∈ U`. -/
@[expose] def AreProximal (DS : PartialDynamicalSystem S X) (x y : X) : Prop :=
  ∀ U ∈ nhdsSet (Set.diagonal X), ∀ H : Finset S, H.Nonempty →
    ∃ s ∈ PartialSemigroup.sigma H, (DS.act s x, DS.act s y) ∈ U

/-- Definitional unfolding of `AreProximal`. -/
theorem areProximal_def (DS : PartialDynamicalSystem S X) (x y : X) :
    AreProximal DS x y =
      (∀ U ∈ nhdsSet (Set.diagonal X), ∀ H : Finset S, H.Nonempty →
        ∃ s ∈ PartialSemigroup.sigma H, (DS.act s x, DS.act s y) ∈ U) := rfl

/-- Equivalence characterization of `AreProximal`. -/
@[simp, grind =]
theorem areProximal_iff {DS : PartialDynamicalSystem S X} {x y : X} :
    AreProximal DS x y ↔
      ∀ U ∈ nhdsSet (Set.diagonal X), ∀ H : Finset S, H.Nonempty →
        ∃ s ∈ PartialSemigroup.sigma H, (DS.act s x, DS.act s y) ∈ U := Iff.rfl

end DynamicalNotions

universe u

/-- A subset `C : Set S` of a partial semigroup `S` is *dynamically central* if there exist a
compact Hausdorff space `X`, a dynamical system `DS : PartialDynamicalSystem S X`,
points `x, y : X`, and a neighborhood `U` of `y` such that `y` is uniformly recurrent, `x` and `y`
are proximal, and `C = {s : S | DS.act s x ∈ U}`. -/
@[expose] def IsDynamicallyCentral {S : Type u} [PartialSemigroup S] (C : Set S) : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
    (DS : PartialDynamicalSystem S X) (x y : X) (U : Set X),
    U ∈ nhds y ∧ IsUniformlyRecurrent DS y ∧ AreProximal DS x y ∧ C = {s : S | DS.act s x ∈ U}

/-- Definitional unfolding of `IsDynamicallyCentral`. -/
theorem isDynamicallyCentral_def {S : Type u} [PartialSemigroup S] (C : Set S) :
    IsDynamicallyCentral C =
      (∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
        (DS : PartialDynamicalSystem S X) (x y : X) (U : Set X),
        U ∈ nhds y ∧ IsUniformlyRecurrent DS y ∧ AreProximal DS x y ∧
          C = {s : S | DS.act s x ∈ U}) := rfl

/-- Equivalence characterization of `IsDynamicallyCentral`. -/
@[simp, grind =]
theorem isDynamicallyCentral_iff {S : Type u} [PartialSemigroup S] {C : Set S} :
    IsDynamicallyCentral C ↔
      ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
        (DS : PartialDynamicalSystem S X) (x y : X) (U : Set X),
        U ∈ nhds y ∧ IsUniformlyRecurrent DS y ∧ AreProximal DS x y ∧
          C = {s : S | DS.act s x ∈ U} := by rfl

/-! ### 3. Ultrafilter Characterization of Proximality -/

section ProximalityCharacterization

variable {S X : Type*} [PartialSemigroup S] [PartialSemigroup.IsAdequate S]
  [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- **Ultrafilter characterization of proximal points**: in a dynamical system over an adequate
partial semigroup `S`, points `x, y : X` are proximal if and only if there exists
`p ∈ PartialSemigroup.delta S` such that `DS.ultralimitAction p x = DS.ultralimitAction p y`. -/
theorem areProximal_iff_exists_delta_ultralimitAction_eq
    (DS : PartialDynamicalSystem S X) {x y : X} :
    AreProximal DS x y ↔
      ∃ p ∈ PartialSemigroup.delta S, DS.ultralimitAction p x = DS.ultralimitAction p y := by
  classical
  have _ : Nonempty S := PartialSemigroup.IsAdequate.nonempty S
  constructor
  · intro hprox
    let 𝒩 : Set (Set (X × X)) := {U : Set (X × X) | U ∈ nhdsSet (Set.diagonal X)}
    let diagSet : Set (X × X) → Set S := fun U ↦ {s : S | (DS.act s x, DS.act s y) ∈ U}
    let ℱ₁ : Set (Set S) := {B : Set S | ∃ U ∈ 𝒩, B = diagSet U}
    let ℱ₂ : Set (Set S) :=
      {B : Set S | ∃ H : Finset S, H.Nonempty ∧ B = PartialSemigroup.sigma H}
    have hFIP : (ℱ₁ ∪ ℱ₂).HasFiniteIntersectionProp := by
      intro T _ hT
      let T₁ : Finset (Set S) := T.filter (· ∈ ℱ₁)
      let T₂ : Finset (Set S) := T.filter (· ∈ ℱ₂)
      let pickU : Set S → Set (X × X) := fun B ↦
        if hB : B ∈ ℱ₁ then Classical.choose hB else Set.univ
      let pickH : Set S → Finset S := fun B ↦
        if hB : B ∈ ℱ₂ then Classical.choose hB else ∅
      let U₀ : Set (X × X) := ⋂ B ∈ T₁, pickU B
      have hU₀ : U₀ ∈ nhdsSet (Set.diagonal X) := by
        refine (Filter.biInter_finset_mem T₁).mpr fun B hBT₁ ↦ ?_
        have hB : B ∈ ℱ₁ := (Finset.mem_filter.mp hBT₁).2
        have hpick : pickU B = Classical.choose hB := by dsimp only [pickU]; split_ifs; rfl
        rw [hpick]
        exact (Classical.choose_spec hB).1
      obtain ⟨s₀⟩ := ‹Nonempty S›
      let H₀ : Finset S := if T₂.Nonempty then T₂.biUnion pickH else {s₀}
      have hH₀ne : H₀.Nonempty := by
        dsimp only [H₀]
        split_ifs with hT₂
        · obtain ⟨B, hBT₂⟩ := hT₂
          have hB : B ∈ ℱ₂ := (Finset.mem_filter.mp hBT₂).2
          obtain ⟨hKne, _⟩ := Classical.choose_spec hB
          have hpick : pickH B = Classical.choose hB := by dsimp only [pickH]; split_ifs; rfl
          obtain ⟨t, ht⟩ := hKne
          exact ⟨t, Finset.mem_biUnion.mpr ⟨B, hBT₂, hpick ▸ ht⟩⟩
        · exact Finset.singleton_nonempty s₀
      obtain ⟨s, hsH₀, hsU₀⟩ := hprox U₀ hU₀ H₀ hH₀ne
      refine ⟨s, Set.mem_sInter.mpr fun B hBT ↦ ?_⟩
      rcases hT hBT with hB₁ | hB₂
      · have hBT₁ : B ∈ T₁ := Finset.mem_filter.mpr ⟨hBT, hB₁⟩
        obtain ⟨_, hBeq⟩ := Classical.choose_spec hB₁
        have hpick : pickU B = Classical.choose hB₁ := by dsimp only [pickU]; split_ifs; rfl
        rw [hBeq]
        have hsPick := Set.mem_iInter₂.mp hsU₀ B hBT₁
        rwa [hpick] at hsPick
      · have hBT₂ : B ∈ T₂ := Finset.mem_filter.mpr ⟨hBT, hB₂⟩
        obtain ⟨_, hBeq⟩ := Classical.choose_spec hB₂
        have hpick : pickH B = Classical.choose hB₂ := by dsimp only [pickH]; split_ifs; rfl
        have hsub : Classical.choose hB₂ ⊆ H₀ := by
          dsimp only [H₀]
          split_ifs with hne
          · rw [← hpick]
            exact Finset.subset_biUnion_of_mem pickH hBT₂
          · exact absurd ⟨B, hBT₂⟩ hne
        rw [hBeq]
        exact PartialSemigroup.sigma_antitone hsub hsH₀
    obtain ⟨p, hp⟩ := Ultrafilter.exists_mem_of_hasFiniteIntersectionProp hFIP
    have hp_delta : p ∈ PartialSemigroup.delta S := by
      intro s
      have hmem := hp (PartialSemigroup.sigma {s})
        (Or.inr ⟨{s}, Finset.singleton_nonempty s, rfl⟩)
      rwa [PartialSemigroup.sigma_singleton] at hmem
    refine ⟨p, hp_delta, ?_⟩
    set z : X := DS.ultralimitAction p x
    symm
    rw [PartialDynamicalSystem.ultralimitAction_def, Ultrafilter.pLim_eq_iff,
      Ultrafilter.hasPLimit_iff_tendsto, nhds_basis_opens z |>.tendsto_right_iff]
    rintro V ⟨hzV, hVopen⟩
    obtain ⟨V₁, V₂, hV₁o, hV₂o, hzV₁, hVcV₂, hdisj⟩ :=
      normal_separation isClosed_singleton hVopen.isClosed_compl
        (Set.disjoint_singleton_left.mpr (Set.notMem_compl_iff.mpr hzV))
    let U : Set (X × X) := (V ×ˢ V) ∪ (V₂ ×ˢ Set.univ)
    have hUo : IsOpen U := (hVopen.prod hVopen).union (hV₂o.prod isOpen_univ)
    have hdiag : Set.diagonal X ⊆ U := by
      rintro ⟨a, b⟩ hab
      rw [Set.mem_diagonal_iff] at hab
      dsimp only at hab
      subst hab
      by_cases haV : a ∈ V
      · exact Or.inl ⟨haV, haV⟩
      · exact Or.inr ⟨hVcV₂ haV, trivial⟩
    have hU_nhds : U ∈ nhdsSet (Set.diagonal X) := hUo.mem_nhdsSet.mpr hdiag
    have hE : {s : S | DS.act s x ∈ V₁} ∈ p :=
      Ultrafilter.hasPLimit_pLim p (fun s ↦ DS.act s x) V₁
        (hV₁o.mem_nhds (hzV₁ (Set.mem_singleton z)))
    have hF : diagSet U ∈ p := hp (diagSet U) (Or.inl ⟨U, hU_nhds, rfl⟩)
    refine Filter.mem_of_superset (Filter.inter_mem hE hF) fun s ⟨hsE, hsF⟩ ↦ ?_
    rcases hsF with ⟨_, hsVy⟩ | ⟨hsV₂, _⟩
    · exact hsVy
    · exact absurd hsV₂ (Set.disjoint_left.mp hdisj hsE)
  · rintro ⟨p, hp_delta, heq⟩ U hU H hHne
    set z : X := DS.ultralimitAction p x
    have hUzz : U ∈ nhds (z, z) := mem_nhdsSet_iff_forall.mp hU (z, z) (Set.mem_diagonal z)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hUzz
    obtain ⟨V₁, hV₁, V₂, hV₂, hsub⟩ := hUzz
    let V : Set X := V₁ ∩ V₂
    have hV : V ∈ nhds z := Filter.inter_mem hV₁ hV₂
    have hxV : {s : S | DS.act s x ∈ V} ∈ p :=
      Ultrafilter.hasPLimit_pLim p (fun s ↦ DS.act s x) V hV
    have hyV : {s : S | DS.act s y ∈ V} ∈ p := by
      have hyz : DS.ultralimitAction p y = z := heq.symm
      have hVy : V ∈ nhds (Ultrafilter.pLim p (fun s ↦ DS.act s y)) := by
        change V ∈ nhds (DS.ultralimitAction p y)
        rw [hyz]
        exact hV
      exact Ultrafilter.hasPLimit_pLim p (fun s ↦ DS.act s y) V hVy
    have hsig : PartialSemigroup.sigma H ∈ p := by
      rw [PartialSemigroup.sigma_def]
      exact (Filter.biInter_finset_mem H).mpr fun s _ ↦ hp_delta s
    obtain ⟨s, ⟨hsx, hsy⟩, hsH⟩ :=
      Ultrafilter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem hxV hyV) hsig)
    exact ⟨s, hsH, hsub ⟨hsx.1, hsy.2⟩⟩

end ProximalityCharacterization

/-! ### 4. Iterated Ultralimit Formulas in Adequate Partial Semigroups -/

section IteratedUltralimits

variable {S : Type*} [PartialSemigroup S]

/-- **Iterated ultrafilter product identity**: for `p : Ultrafilter S` and
`q : PartialSemigroup.delta S`,
`betaMulDelta p q = p-lim_{s ∈ S} (q|_{phi s})-lim_{t ∈ phi s} pure (s · t)`. -/
theorem betaMulDelta_eq_pLim_restrict (p : Ultrafilter S) (q : PartialSemigroup.delta S) :
    PartialSemigroup.betaMulDelta p q =
      Ultrafilter.pLim p (fun s : S ↦
        Ultrafilter.pLim (Ultrafilter.restrict q.1 (q.2 s))
          (fun t : PartialSemigroup.phi s ↦
            (pure (PartialSemigroup.pmulOfMemPhi t.2) : Ultrafilter S))) := by
  have hinner : ∀ s : S,
      Ultrafilter.pLim (Ultrafilter.restrict q.1 (q.2 s))
          (fun t : PartialSemigroup.phi s ↦
            (pure (PartialSemigroup.pmulOfMemPhi t.2) : Ultrafilter S)) =
        PartialSemigroup.smulUltrafilter s q.1 (q.2 s) := by
    intro s
    rw [Ultrafilter.pLim_eq_iff]
    let g : {u : Ultrafilter S | PartialSemigroup.phi s ∈ u} → Ultrafilter S :=
      fun u ↦ PartialSemigroup.smulUltrafilter s u.1 u.2
    let f : PartialSemigroup.phi s → {u : Ultrafilter S | PartialSemigroup.phi s ∈ u} :=
      fun t ↦ ⟨pure t.1, Ultrafilter.mem_pure.mpr t.2⟩
    let u₀ : {u : Ultrafilter S | PartialSemigroup.phi s ∈ u} := ⟨q.1, q.2 s⟩
    have hf : Ultrafilter.HasPLimit (Ultrafilter.restrict q.1 (q.2 s)) f u₀ := by
      rw [Ultrafilter.hasPLimit_iff_tendsto, nhds_induced, Filter.tendsto_comap_iff]
      intro V hV
      rw [Filter.mem_map]
      change Subtype.val ⁻¹' ((pure : S → Ultrafilter S) ⁻¹' V) ∈
        Ultrafilter.restrict q.1 (q.2 s)
      rw [Ultrafilter.preimage_mem_restrict_iff (q.2 s)]
      exact Ultrafilter.tendsto_pure_self q.1 hV
    have hmap := hf.map_continuous (PartialSemigroup.continuous_smulUltrafilter s)
    have hfun : (fun t : PartialSemigroup.phi s ↦ g (f t)) =
        fun t : PartialSemigroup.phi s ↦
          (pure (PartialSemigroup.pmulOfMemPhi t.2) : Ultrafilter S) := by
      funext t
      exact PartialSemigroup.extendOp_pure_pure t.2
    rwa [hfun] at hmap
  have houter : (fun s : S ↦
      Ultrafilter.pLim (Ultrafilter.restrict q.1 (q.2 s))
        (fun t : PartialSemigroup.phi s ↦
          (pure (PartialSemigroup.pmulOfMemPhi t.2) : Ultrafilter S))) =
      fun s : S ↦ PartialSemigroup.betaMulDelta (pure s) q := by
    funext s
    rw [hinner s, PartialSemigroup.pure_betaMulDelta]
  rw [houter,
    ← Continuous.map_pLim (PartialSemigroup.continuous_betaMulDelta_left q) p pure,
    Ultrafilter.pLim_pure_ultrafilter]

/-- **Iterated `p`-limit theorem for partial semigroups**: for any family `x : S → X` into a compact
Hausdorff space `X`, `p : Ultrafilter S`, and `q : PartialSemigroup.delta S`,
`pLim (betaMulDelta p q) x = pLim p (fun s ↦ pLim (q|_{phi s}) (fun t ↦ x (s · t)))`. -/
theorem pLim_betaMulDelta {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (p : Ultrafilter S) (q : PartialSemigroup.delta S) (x : S → X) :
    Ultrafilter.pLim (PartialSemigroup.betaMulDelta p q) x =
      Ultrafilter.pLim p (fun s : S ↦
        Ultrafilter.pLim (Ultrafilter.restrict q.1 (q.2 s))
          (fun t : PartialSemigroup.phi s ↦ x (PartialSemigroup.pmulOfMemPhi t.2))) := by
  let extX : Ultrafilter S → X := fun u ↦ Ultrafilter.pLim u x
  have hext_cont : Continuous extX := Ultrafilter.continuous_pLim x
  calc
    Ultrafilter.pLim (PartialSemigroup.betaMulDelta p q) x
        = extX (PartialSemigroup.betaMulDelta p q) := rfl
    _ = extX (Ultrafilter.pLim p (fun s : S ↦
          Ultrafilter.pLim (Ultrafilter.restrict q.1 (q.2 s))
            (fun t : PartialSemigroup.phi s ↦
              (pure (PartialSemigroup.pmulOfMemPhi t.2) : Ultrafilter S)))) := by
          rw [betaMulDelta_eq_pLim_restrict p q]
    _ = Ultrafilter.pLim p (fun s : S ↦
          extX (Ultrafilter.pLim (Ultrafilter.restrict q.1 (q.2 s))
            (fun t : PartialSemigroup.phi s ↦
              (pure (PartialSemigroup.pmulOfMemPhi t.2) : Ultrafilter S)))) :=
          Continuous.map_pLim hext_cont p _
    _ = Ultrafilter.pLim p (fun s : S ↦
          Ultrafilter.pLim (Ultrafilter.restrict q.1 (q.2 s))
            (fun t : PartialSemigroup.phi s ↦
              extX (pure (PartialSemigroup.pmulOfMemPhi t.2)))) := by
          congr 1
          funext s
          exact Continuous.map_pLim hext_cont (Ultrafilter.restrict q.1 (q.2 s)) _
    _ = Ultrafilter.pLim p (fun s : S ↦
          Ultrafilter.pLim (Ultrafilter.restrict q.1 (q.2 s))
            (fun t : PartialSemigroup.phi s ↦ x (PartialSemigroup.pmulOfMemPhi t.2))) := by
          congr 1
          funext s
          congr 1
          funext t
          exact Ultrafilter.pLim_pure (PartialSemigroup.pmulOfMemPhi t.2) x

/-- **Action of `betaMulDelta` on dynamical systems**: for `p : Ultrafilter S`,
`q : PartialSemigroup.delta S`, and `x : X`,
`DS.ultralimitAction (betaMulDelta p q) x = DS.ultralimitAction p (DS.ultralimitAction q.1 x)`. -/
theorem ultralimitAction_betaMulDelta {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (DS : PartialDynamicalSystem S X) (p : Ultrafilter S)
    (q : PartialSemigroup.delta S) (x : X) :
    DS.ultralimitAction (PartialSemigroup.betaMulDelta p q) x =
      DS.ultralimitAction p (DS.ultralimitAction q.1 x) := by
  rw [PartialDynamicalSystem.ultralimitAction_def, pLim_betaMulDelta]
  congr 1
  funext s
  have hact : (fun t : PartialSemigroup.phi s ↦ DS.act (PartialSemigroup.pmulOfMemPhi t.2) x) =
      fun t : PartialSemigroup.phi s ↦ DS.act s (DS.act t.1 x) := by
    funext t
    exact (DS.act_mul t.2 x).symm
  rw [hact, ← Continuous.map_pLim (DS.continuous_act s) (Ultrafilter.restrict q.1 (q.2 s))
    (fun t : PartialSemigroup.phi s ↦ DS.act t.1 x),
    Ultrafilter.pLim_restrict q.1 (q.2 s) (fun t : S ↦ DS.act t x),
    ← PartialDynamicalSystem.ultralimitAction_def]

end IteratedUltralimits

end Papers.arxiv_2406_16918

end

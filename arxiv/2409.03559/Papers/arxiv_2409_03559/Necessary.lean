module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Julien M. Hendrickx,
   "Nonlinear identifiability of directed acyclic graphs with partial excitation and
   measurement", arXiv:2409.03559, https://arxiv.org/abs/2409.03559. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03559.Model

import PaperLib.Combinatorics.Digraph.Connectivity

/-!
# Necessary Conditions for Partial-Excitation and Partial-Measurement Identifiability

This module formalizes Section 3 of `arXiv:2409.03559` (Renato Vizuete and Julien M. Hendrickx,
"Nonlinear identifiability of directed acyclic graphs with partial excitation and measurement"),
establishing necessary graph-pattern conditions for identifiability of weakly connected DAGs in the
pure nonlinear class `\mathcal{F}_{Z,NL}`:

1. **Neighbor existence in weakly connected DAGs**: every sink in a nontrivial weakly connected
   digraph has at least one in-neighbor (`exists_inNeighbor_of_isSink`), every source has at least
   one out-neighbor (`exists_outNeighbor_of_isSource`), and no vertex is simultaneously a source
   and a sink (`not_isSource_and_isSink`).
2. **Sinks and sources**: unmeasured sinks fail identifiability on every incoming arc
   (`sink_not_measured_not_edgeIdentifiableAt`) and unexcited sources fail identifiability on every
   outgoing arc (`source_not_excited_not_edgeIdentifiableAt`), so every identifiable pattern on a
   nontrivial weakly connected DAG must measure all sinks and excite all sources
   (`lemma_sinks_sources_at`, `lemma_sinks_sources`).
3. **Every node excited or measured and action lower bound**: scaling incoming edges of an
   unexcited, unmeasured node `i` by `2` and dividing inputs to outgoing edges from `i` by `2`
   preserves all measured input–output maps (`measuredFunctions`), showing that internal unexcited
   unmeasured nodes fail identifiability on both incoming and outgoing edges
   (`nonSource_nonSink_not_excited_not_measured_not_identifiableAt`). Hence every vertex must be
   excited or measured (`prop_excite_measure_at`, `prop_excite_measure`), requiring at least
   `Fintype.card V ≤ P.numActions` (`card_le_numActions_of_networkIdentifiable`), illustrated by
   positive and negative witnesses on the `Fin 3` directed chain
   (`finThree_chain_necessary_patterns_witness`).

## Main declarations

* `exists_inNeighbor_of_isSink`, `exists_outNeighbor_of_isSource`, `not_isSource_and_isSink`.
* `sink_not_measured_not_edgeIdentifiableAt`, `sink_mem_measured_of_networkIdentifiableAt`,
  `sink_mem_measured_of_networkIdentifiable`.
* `source_not_excited_not_edgeIdentifiableAt`, `source_mem_excited_of_networkIdentifiableAt`,
  `source_mem_excited_of_networkIdentifiable`, `lemma_sinks_sources_at`, `lemma_sinks_sources`.
* `not_edgeIdentifiableAt_in_of_notMem`, `not_edgeIdentifiableAt_out_of_notMem`,
  `nonSource_nonSink_not_excited_not_measured_edges_not_identifiableAt`,
  `nonSource_nonSink_not_excited_not_measured_not_identifiableAt`,
  `nonSource_nonSink_not_excited_not_measured_not_identifiable`.
* `prop_excite_measure_at`, `prop_excite_measure`,
  `card_le_numActions_of_networkIdentifiableAt`, `card_le_numActions_of_networkIdentifiable`,
  `necessary_pattern_conditions_of_networkIdentifiableAt`,
  `necessary_pattern_conditions_of_networkIdentifiable`,
  `finThree_chain_necessary_patterns_witness`.

## Source correspondence

* `arXiv.tex` (`arXiv:2409.03559v1`, Section 3):
  - Lemma 1 (`lemma:sinks_sources`, including `[Vizuete-Hendrickx 2023, Prop. 1]` proved with
    standard axioms): `sink_not_measured_not_edgeIdentifiableAt`,
    `sink_mem_measured_of_networkIdentifiableAt`, `sink_mem_measured_of_networkIdentifiable`,
    `source_not_excited_not_edgeIdentifiableAt`, `source_mem_excited_of_networkIdentifiableAt`,
    `source_mem_excited_of_networkIdentifiable`, `lemma_sinks_sources_at`, `lemma_sinks_sources`.
  - Proposition 1 (`prop:excite_measure`):
    `nonSource_nonSink_not_excited_not_measured_edges_not_identifiableAt`,
    `nonSource_nonSink_not_excited_not_measured_not_identifiableAt`,
    `nonSource_nonSink_not_excited_not_measured_not_identifiable`, `prop_excite_measure_at`,
    `prop_excite_measure`.
  - Action-count lower bound `N^{m,e} ≥ n`: `card_le_numActions_of_networkIdentifiableAt`,
    `card_le_numActions_of_networkIdentifiable`,
    `necessary_pattern_conditions_of_networkIdentifiable`.

## Formalization Notes

None.
-/

public section

open Filter Finset Set

namespace Papers.arxiv_2409_03559

/-! ### 1. Neighbor Existence in Weakly Connected Digraphs -/

section ConnectivityHelpers

/-- In a nontrivial weakly connected digraph, every sink has at least one in-neighbor. -/
theorem exists_inNeighbor_of_isSink {V : Type*} [Nontrivial V] {G : Digraph V}
    (hconn : G.toSimpleGraphInclusive.Connected) {s : V} (hs : G.IsSink s) :
    ∃ j : V, G.Adj j s := by
  obtain ⟨w, hw⟩ := exists_ne s
  have hnu : ({s} : Set V) ≠ Set.univ := fun h ↦ by
    have hmem : w ∈ ({s} : Set V) := h ▸ Set.mem_univ w
    exact hw (Set.mem_singleton_iff.mp hmem)
  obtain ⟨u, hu, v, -, hdisj⟩ :=
    Digraph.exists_adj_mem_notMem_of_preconnected hconn.preconnected (Set.singleton_nonempty s) hnu
  rcases Set.mem_singleton_iff.mp hu with rfl
  rcases hdisj with hadj | hadj
  · exact (hs v hadj).elim
  · exact ⟨v, hadj⟩

/-- In a nontrivial weakly connected digraph, every source has at least one out-neighbor. -/
theorem exists_outNeighbor_of_isSource {V : Type*} [Nontrivial V] {G : Digraph V}
    (hconn : G.toSimpleGraphInclusive.Connected) {i : V} (hi : G.IsSource i) :
    ∃ j : V, G.Adj i j := by
  have hrev : G.reverse.toSimpleGraphInclusive.Connected := by
    rwa [Digraph.toSimpleGraphInclusive_reverse]
  exact exists_inNeighbor_of_isSink hrev (Digraph.isSink_reverse_iff.mpr hi)

/-- In a nontrivial weakly connected digraph, no vertex is both a source and a sink. -/
theorem not_isSource_and_isSink {V : Type*} [Nontrivial V] {G : Digraph V}
    (hconn : G.toSimpleGraphInclusive.Connected) : ∀ v : V, ¬ (G.IsSource v ∧ G.IsSink v) := by
  intro v ⟨hsrc, hsnk⟩
  obtain ⟨j, hj⟩ := exists_outNeighbor_of_isSource hconn hsrc
  exact hsnk j hj

end ConnectivityHelpers

/-! ### 2. Necessity of Measuring Sinks and Exciting Sources -/

section SinksAndSources

/-- An incoming edge `j → s` into an unmeasured sink `s` is never identifiable at any pure
nonlinear edge-function family `f`. -/
theorem sink_not_measured_not_edgeIdentifiableAt {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (P : IdentificationPattern V) {f : V → V → ℝ → ℝ}
    {s j : V} (hs : G.IsSink s) (hns : s ∉ P.measured) (hjs : G.Adj j s)
    (hf : EdgeInClass G PureNonlinear f) :
    ¬ EdgeIdentifiableAt hG m P PureNonlinear f s j := by
  classical
  let f' : V → V → ℝ → ℝ := fun a b x ↦ if a = s ∧ b = j then 2 * f a b x else f a b x
  have hf' : EdgeInClass G PureNonlinear f' := by
    rw [edgeInClass_iff]
    intro a b hab
    dsimp only [f']
    split_ifs with h
    · exact (hf hab).const_mul two_ne_zero
    · exact hf hab
  have hm : measuredFunctions hG m f P = measuredFunctions hG m f' P := by
    rw [measuredFunctions_eq_iff]
    intro q hq
    funext u
    refine ioMap_congr_reach hG m P.excited q (fun a b haq _ ↦ ?_) u
    have hnot : ¬ (a = s ∧ b = j) := by
      rintro ⟨rfl, rfl⟩
      have hqs : q = a := hs.eq_of_reflTransGen haq
      exact hns (hqs ▸ hq)
    ext x
    dsimp only [f']
    split_ifs
    rfl
  rw [edgeIdentifiableAt_iff]
  intro hid
  have heq : f s j = f' s j := hid f' hf' ((measuredFunctions_eq_iff hG m P).mp hm)
  apply (hf hjs).ne_zero
  ext x
  have hx : f s j x = f' s j x := congrFun heq x
  dsimp only [f'] at hx
  split_ifs at hx with h
  · change f s j x = 0
    linarith
  · exact absurd ⟨rfl, rfl⟩ h

/-- If a network is identifiable at `f ∈ PureNonlinear`, every sink must be measured. -/
theorem sink_mem_measured_of_networkIdentifiableAt {V : Type*} [Fintype V] [Nontrivial V]
    {G : Digraph V} {hG : G.IsAcyclic} {m : V → V → ℕ+} {P : IdentificationPattern V}
    {f : V → V → ℝ → ℝ} (hconn : G.toSimpleGraphInclusive.Connected)
    (hf : EdgeInClass G PureNonlinear f)
    (hident : NetworkIdentifiableAt hG m P PureNonlinear f) {s : V} (hs : G.IsSink s) :
    s ∈ P.measured := by
  by_contra hns
  obtain ⟨j, hj⟩ := exists_inNeighbor_of_isSink hconn hs
  exact sink_not_measured_not_edgeIdentifiableAt hG m P hs hns hj hf (hident hj)

/-- Under uniform network identifiability in `PureNonlinear`, every sink must be measured. -/
theorem sink_mem_measured_of_networkIdentifiable {V : Type*} [Fintype V] [Nontrivial V]
    {G : Digraph V} {hG : G.IsAcyclic} {m : V → V → ℕ+} {P : IdentificationPattern V}
    (hconn : G.toSimpleGraphInclusive.Connected)
    (hident : NetworkIdentifiable hG m P PureNonlinear) {s : V} (hs : G.IsSink s) :
    s ∈ P.measured :=
  sink_mem_measured_of_networkIdentifiableAt hconn (fun _ _ _ ↦ pureNonlinear_pow_three)
    (hident _ fun _ _ _ ↦ pureNonlinear_pow_three) hs

/-- An outgoing edge `i → j` from an unexcited source `i` is never identifiable at any pure
nonlinear edge-function family `f`. -/
theorem source_not_excited_not_edgeIdentifiableAt {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (P : IdentificationPattern V) {f : V → V → ℝ → ℝ}
    {i j : V} (hi : G.IsSource i) (hni : i ∉ P.excited) (hij : G.Adj i j)
    (hf : EdgeInClass G PureNonlinear f) :
    ¬ EdgeIdentifiableAt hG m P PureNonlinear f j i := by
  classical
  let f' : V → V → ℝ → ℝ := fun a b x ↦ if a = j ∧ b = i then 2 * f a b x else f a b x
  have hf' : EdgeInClass G PureNonlinear f' := by
    rw [edgeInClass_iff]
    intro a b hab
    dsimp only [f']
    split_ifs with h
    · exact (hf hab).const_mul two_ne_zero
    · exact hf hab
  have hm : ∀ q ∈ P.measured, ioMap hG m f P.excited q = ioMap hG m f' P.excited q := by
    intro q _
    funext u
    refine ioMap_congr_on_outputs hG m P.excited u (fun a b d hab ↦ ?_) q
    dsimp only [f']
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      have hzero : evalOutput hG m f (excSignal P.excited u) b d = 0 :=
        evalOutput_eq_zero_of_isSource_of_notMem hG m f u hi hni d
      rw [hzero, (hf hab).map_zero, mul_zero]
    · rfl
  rw [edgeIdentifiableAt_iff]
  intro hid
  have heq : f j i = f' j i := hid f' hf' hm
  apply (hf hij).ne_zero
  ext x
  have hx : f j i x = f' j i x := congrFun heq x
  dsimp only [f'] at hx
  split_ifs at hx with h
  · change f j i x = 0
    linarith
  · exact absurd ⟨rfl, rfl⟩ h

/-- If a network is identifiable at `f ∈ PureNonlinear`, every source must be excited. -/
theorem source_mem_excited_of_networkIdentifiableAt {V : Type*} [Fintype V] [Nontrivial V]
    {G : Digraph V} {hG : G.IsAcyclic} {m : V → V → ℕ+} {P : IdentificationPattern V}
    {f : V → V → ℝ → ℝ} (hconn : G.toSimpleGraphInclusive.Connected)
    (hf : EdgeInClass G PureNonlinear f)
    (hident : NetworkIdentifiableAt hG m P PureNonlinear f) {i : V} (hi : G.IsSource i) :
    i ∈ P.excited := by
  by_contra hni
  obtain ⟨j, hj⟩ := exists_outNeighbor_of_isSource hconn hi
  exact source_not_excited_not_edgeIdentifiableAt hG m P hi hni hj hf (hident hj)

/-- Under uniform network identifiability in `PureNonlinear`, every source must be excited. -/
theorem source_mem_excited_of_networkIdentifiable {V : Type*} [Fintype V] [Nontrivial V]
    {G : Digraph V} {hG : G.IsAcyclic} {m : V → V → ℕ+} {P : IdentificationPattern V}
    (hconn : G.toSimpleGraphInclusive.Connected)
    (hident : NetworkIdentifiable hG m P PureNonlinear) {i : V} (hi : G.IsSource i) :
    i ∈ P.excited :=
  source_mem_excited_of_networkIdentifiableAt hconn (fun _ _ _ ↦ pureNonlinear_pow_three)
    (hident _ fun _ _ _ ↦ pureNonlinear_pow_three) hi

/-- If a nontrivial weakly connected DAG is identifiable at `f ∈ PureNonlinear`, then all sources
are excited and all sinks are measured. -/
theorem lemma_sinks_sources_at {V : Type*} [Fintype V] [Nontrivial V] {G : Digraph V}
    {hG : G.IsAcyclic} {m : V → V → ℕ+} {P : IdentificationPattern V} {f : V → V → ℝ → ℝ}
    (hconn : G.toSimpleGraphInclusive.Connected) (hf : EdgeInClass G PureNonlinear f)
    (hident : NetworkIdentifiableAt hG m P PureNonlinear f) :
    (∀ v : V, G.IsSource v → v ∈ P.excited) ∧ (∀ v : V, G.IsSink v → v ∈ P.measured) :=
  ⟨fun _ hv ↦ source_mem_excited_of_networkIdentifiableAt hconn hf hident hv,
    fun _ hv ↦ sink_mem_measured_of_networkIdentifiableAt hconn hf hident hv⟩

/-- If a nontrivial weakly connected DAG is uniformly identifiable in `PureNonlinear`, then all
sources are excited and all sinks are measured. -/
theorem lemma_sinks_sources {V : Type*} [Fintype V] [Nontrivial V] {G : Digraph V}
    {hG : G.IsAcyclic} {m : V → V → ℕ+} {P : IdentificationPattern V}
    (hconn : G.toSimpleGraphInclusive.Connected)
    (hident : NetworkIdentifiable hG m P PureNonlinear) :
    (∀ v : V, G.IsSource v → v ∈ P.excited) ∧ (∀ v : V, G.IsSink v → v ∈ P.measured) :=
  ⟨fun _ hv ↦ source_mem_excited_of_networkIdentifiable hconn hident hv,
    fun _ hv ↦ sink_mem_measured_of_networkIdentifiable hconn hident hv⟩

end SinksAndSources

/-! ### 3. Necessity of Exciting or Measuring Every Node -/

section ExciteOrMeasure

private noncomputable def scaleNodePerturb {V : Type*} (G : Digraph V) (f : V → V → ℝ → ℝ)
    (i a b : V) (x : ℝ) : ℝ := by
  classical
  exact if a = i ∧ G.Adj b a then 2 * f a b x
    else if G.Adj i a ∧ b = i then f a b (x / 2)
    else f a b x

private lemma scaleNodePerturb_def {V : Type*} (G : Digraph V) (f : V → V → ℝ → ℝ)
    (i a b : V) (x : ℝ) :
    scaleNodePerturb G f i a b x = by
      classical
      exact if a = i ∧ G.Adj b a then 2 * f a b x
        else if G.Adj i a ∧ b = i then f a b (x / 2)
        else f a b x :=
  rfl

private lemma scaleNodePerturb_eq_two_mul {V : Type*} {G : Digraph V} (f : V → V → ℝ → ℝ)
    {i k : V} (hki : G.Adj k i) :
    scaleNodePerturb G f i i k = fun x ↦ 2 * f i k x := by
  ext x
  rw [scaleNodePerturb_def]
  split_ifs with h
  · rfl
  all_goals exact absurd ⟨rfl, hki⟩ h

private lemma scaleNodePerturb_eq_div_two {V : Type*} {G : Digraph V} (hG : G.IsAcyclic)
    (f : V → V → ℝ → ℝ) {i q : V} (hiq : G.Adj i q) :
    scaleNodePerturb G f i q i = fun x ↦ f q i (x / 2) := by
  ext x
  have hne : q ≠ i := (hG.isLoopless.ne_of_adj hiq).symm
  rw [scaleNodePerturb_def]
  split_ifs with h₁ h₂
  · exact absurd h₁.1 hne
  · rfl
  · exact absurd ⟨hiq, rfl⟩ h₂

private lemma scaleNodePerturb_eq_self {V : Type*} {G : Digraph V} (f : V → V → ℝ → ℝ)
    {i q k : V} (hq : q ≠ i) (hk : k ≠ i) :
    scaleNodePerturb G f i q k = f q k := by
  ext x
  rw [scaleNodePerturb_def]
  split_ifs with h₁ h₂
  · exact absurd h₁.1 hq
  · exact absurd h₂.2 hk
  · rfl

private lemma scaleNodePerturb_edgeInClass {V : Type*} {G : Digraph V} (hG : G.IsAcyclic)
    {f : V → V → ℝ → ℝ} (i : V) (hf : EdgeInClass G PureNonlinear f) :
    EdgeInClass G PureNonlinear (scaleNodePerturb G f i) := by
  rw [edgeInClass_iff]
  intro a b hab
  by_cases ha : a = i
  · subst ha
    rw [scaleNodePerturb_eq_two_mul f hab]
    exact (hf hab).const_mul two_ne_zero
  · by_cases hb : b = i
    · subst hb
      rw [scaleNodePerturb_eq_div_two hG f hab]
      exact (hf hab).comp_div_const two_ne_zero
    · rw [scaleNodePerturb_eq_self f ha hb]
      exact hf hab

private lemma evalOutput_scaleNodePerturb {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) {P : IdentificationPattern V}
    {i : V} (hni : i ∉ P.excited) (u : V → ℕ → ℝ) (q : V) (d : ℕ) :
    (q = i → evalOutput hG m (scaleNodePerturb G f i) (excSignal P.excited u) q d =
      2 * evalOutput hG m f (excSignal P.excited u) q d) ∧
    (q ≠ i → evalOutput hG m (scaleNodePerturb G f i) (excSignal P.excited u) q d =
      evalOutput hG m f (excSignal P.excited u) q d) := by
  induction q using (wellFounded_transGen_adj hG).induction generalizing d with
  | h q ih =>
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [evalOutput_eq, evalOutput_eq, excSignal_apply_of_notMem hni, add_zero, add_zero,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkq : G.Adj k q := mem_inNeighbors_iff.mp hk
      have hne : k ≠ q := hG.isLoopless.ne_of_adj hkq
      rw [scaleNodePerturb_eq_two_mul f hkq, (ih k (.single hkq) (d + m q k)).2 hne]
    · intro hq
      rw [evalOutput_eq, evalOutput_eq]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkq : G.Adj k q := mem_inNeighbors_iff.mp hk
      by_cases hk_eq : k = i
      · subst hk_eq
        rw [scaleNodePerturb_eq_div_two hG f hkq, (ih k (.single hkq) (d + m q k)).1 rfl]
        dsimp only
        rw [mul_div_cancel_left₀ _ two_ne_zero]
      · rw [scaleNodePerturb_eq_self f hq hk_eq, (ih k (.single hkq) (d + m q k)).2 hk_eq]

private lemma ioMap_scaleNodePerturb {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) {P : IdentificationPattern V} {i : V}
    (hni_exc : i ∉ P.excited) (hni_meas : i ∉ P.measured) :
    ∀ q ∈ P.measured,
      ioMap hG m f P.excited q = ioMap hG m (scaleNodePerturb G f i) P.excited q := by
  intro q hq
  funext u
  have hne : q ≠ i := fun heq ↦ hni_meas (heq ▸ hq)
  have hev := (evalOutput_scaleNodePerturb hG m f hni_exc u q 0).2 hne
  rw [evalOutput_zero_eq, evalOutput_zero_eq] at hev
  exact (add_left_cancel hev).symm

private lemma eq_zero_of_forall_eq_div_two {g : ℝ → ℝ} (hcont : Continuous g) (hg0 : g 0 = 0)
    (heq : ∀ x : ℝ, g x = g (x / 2)) : g = 0 := by
  ext x
  have hpow : ∀ n : ℕ, g (x * (1 / 2 : ℝ) ^ n) = g x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hdiv : x * (1 / 2 : ℝ) ^ (n + 1) = (x * (1 / 2 : ℝ) ^ n) / 2 := by ring
      rw [hdiv, ← heq, ih]
  have htend : Tendsto (fun n : ℕ ↦ x * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have hlim : Tendsto (fun n : ℕ ↦ g (x * (1 / 2 : ℝ) ^ n)) atTop (nhds (g 0)) :=
    (hcont.tendsto 0).comp htend
  have hconst : Tendsto (fun _ : ℕ ↦ g x) atTop (nhds (g 0)) := by
    simpa only [hpow] using hlim
  exact (tendsto_nhds_unique tendsto_const_nhds hconst).trans hg0

/-- An incoming edge `l → i` into an unexcited, unmeasured node `i` is not identifiable at any
pure nonlinear edge-function family `f`. -/
theorem not_edgeIdentifiableAt_in_of_notMem {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (P : IdentificationPattern V) {f : V → V → ℝ → ℝ}
    {i l : V} (hni_exc : i ∉ P.excited) (hni_meas : i ∉ P.measured) (hli : G.Adj l i)
    (hf : EdgeInClass G PureNonlinear f) :
    ¬ EdgeIdentifiableAt hG m P PureNonlinear f i l := by
  rw [edgeIdentifiableAt_iff]
  intro hid
  have heq : f i l = scaleNodePerturb G f i i l :=
    hid (scaleNodePerturb G f i) (scaleNodePerturb_edgeInClass hG i hf)
      (ioMap_scaleNodePerturb hG m f hni_exc hni_meas)
  apply (hf hli).ne_zero
  ext x
  have hx : f i l x = 2 * f i l x := by
    simpa only [scaleNodePerturb_eq_two_mul f hli] using congrFun heq x
  change f i l x = 0
  linarith

/-- An outgoing edge `i → j` from an unexcited, unmeasured node `i` is not identifiable at any
pure nonlinear edge-function family `f`. -/
theorem not_edgeIdentifiableAt_out_of_notMem {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (P : IdentificationPattern V) {f : V → V → ℝ → ℝ}
    {i j : V} (hni_exc : i ∉ P.excited) (hni_meas : i ∉ P.measured) (hij : G.Adj i j)
    (hf : EdgeInClass G PureNonlinear f) :
    ¬ EdgeIdentifiableAt hG m P PureNonlinear f j i := by
  rw [edgeIdentifiableAt_iff]
  intro hid
  have heq : f j i = scaleNodePerturb G f i j i :=
    hid (scaleNodePerturb G f i) (scaleNodePerturb_edgeInClass hG i hf)
      (ioMap_scaleNodePerturb hG m f hni_exc hni_meas)
  apply (hf hij).ne_zero
  refine eq_zero_of_forall_eq_div_two (hf hij).continuous (hf hij).map_zero fun x ↦ ?_
  simpa only [scaleNodePerturb_eq_div_two hG f hij] using congrFun heq x

/-- For an internal node `i` that is neither excited nor measured, both an incoming edge `l → i`
and an outgoing edge `i → j` fail identifiability at `f ∈ PureNonlinear`. -/
theorem nonSource_nonSink_not_excited_not_measured_edges_not_identifiableAt
    {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic) (m : V → V → ℕ+)
    (P : IdentificationPattern V) {f : V → V → ℝ → ℝ} {i : V} (hnsrc : ¬ G.IsSource i)
    (hnsnk : ¬ G.IsSink i) (hni_exc : i ∉ P.excited) (hni_meas : i ∉ P.measured)
    (hf : EdgeInClass G PureNonlinear f) :
    (∃ l : V, G.Adj l i ∧ ¬ EdgeIdentifiableAt hG m P PureNonlinear f i l) ∧
      (∃ j : V, G.Adj i j ∧ ¬ EdgeIdentifiableAt hG m P PureNonlinear f j i) := by
  rw [Digraph.isSource_iff] at hnsrc
  rw [Digraph.isSink_iff] at hnsnk
  push Not at hnsrc hnsnk
  obtain ⟨l, hli⟩ := hnsrc
  obtain ⟨j, hij⟩ := hnsnk
  exact ⟨⟨l, hli, not_edgeIdentifiableAt_in_of_notMem hG m P hni_exc hni_meas hli hf⟩,
    ⟨j, hij, not_edgeIdentifiableAt_out_of_notMem hG m P hni_exc hni_meas hij hf⟩⟩

/-- If an internal node `i` is neither excited nor measured, the network is not identifiable at
`f ∈ PureNonlinear`. -/
theorem nonSource_nonSink_not_excited_not_measured_not_identifiableAt
    {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic) (m : V → V → ℕ+)
    (P : IdentificationPattern V) {f : V → V → ℝ → ℝ} {i : V} (hnsrc : ¬ G.IsSource i)
    (hnsnk : ¬ G.IsSink i) (hni_exc : i ∉ P.excited) (hni_meas : i ∉ P.measured)
    (hf : EdgeInClass G PureNonlinear f) :
    ¬ NetworkIdentifiableAt hG m P PureNonlinear f := by
  obtain ⟨⟨l, hli, hnotl⟩, -⟩ :=
    nonSource_nonSink_not_excited_not_measured_edges_not_identifiableAt hG m P hnsrc hnsnk
      hni_exc hni_meas hf
  exact fun hident ↦ hnotl (hident hli)

/-- If an internal node `i` is neither excited nor measured, the network is not uniformly
identifiable in `PureNonlinear`. -/
theorem nonSource_nonSink_not_excited_not_measured_not_identifiable
    {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic) (m : V → V → ℕ+)
    (P : IdentificationPattern V) {i : V} (hnsrc : ¬ G.IsSource i) (hnsnk : ¬ G.IsSink i)
    (hni_exc : i ∉ P.excited) (hni_meas : i ∉ P.measured) :
    ¬ NetworkIdentifiable hG m P PureNonlinear :=
  fun hident ↦ nonSource_nonSink_not_excited_not_measured_not_identifiableAt hG m P hnsrc hnsnk
    hni_exc hni_meas (fun _ _ _ ↦ pureNonlinear_pow_three)
    (hident _ fun _ _ _ ↦ pureNonlinear_pow_three)

/-- If a nontrivial weakly connected DAG is identifiable at `f ∈ PureNonlinear`, every vertex
must be either excited or measured. -/
theorem prop_excite_measure_at {V : Type*} [Fintype V] [Nontrivial V] {G : Digraph V}
    {hG : G.IsAcyclic} {m : V → V → ℕ+} {P : IdentificationPattern V} {f : V → V → ℝ → ℝ}
    (hconn : G.toSimpleGraphInclusive.Connected) (hf : EdgeInClass G PureNonlinear f)
    (hident : NetworkIdentifiableAt hG m P PureNonlinear f) :
    ∀ v : V, v ∈ P.excited ∨ v ∈ P.measured := by
  intro v
  by_cases hsrc : G.IsSource v
  · exact Or.inl (source_mem_excited_of_networkIdentifiableAt hconn hf hident hsrc)
  · by_cases hsnk : G.IsSink v
    · exact Or.inr (sink_mem_measured_of_networkIdentifiableAt hconn hf hident hsnk)
    · by_contra hneither
      rw [not_or] at hneither
      exact nonSource_nonSink_not_excited_not_measured_not_identifiableAt hG m P hsrc hsnk
        hneither.1 hneither.2 hf hident

/-- Under uniform identifiability of a nontrivial weakly connected DAG in `PureNonlinear`, every
vertex must be either excited or measured. -/
theorem prop_excite_measure {V : Type*} [Fintype V] [Nontrivial V] {G : Digraph V}
    {hG : G.IsAcyclic} {m : V → V → ℕ+} {P : IdentificationPattern V}
    (hconn : G.toSimpleGraphInclusive.Connected)
    (hident : NetworkIdentifiable hG m P PureNonlinear) :
    ∀ v : V, v ∈ P.excited ∨ v ∈ P.measured :=
  prop_excite_measure_at hconn (fun _ _ _ ↦ pureNonlinear_pow_three)
    (hident _ fun _ _ _ ↦ pureNonlinear_pow_three)

/-- If a nontrivial weakly connected DAG is identifiable at `f ∈ PureNonlinear`, the number of
identification actions is at least the number of vertices. -/
theorem card_le_numActions_of_networkIdentifiableAt {V : Type*} [Fintype V] [Nontrivial V]
    {G : Digraph V} {hG : G.IsAcyclic} {m : V → V → ℕ+} {P : IdentificationPattern V}
    {f : V → V → ℝ → ℝ} (hconn : G.toSimpleGraphInclusive.Connected)
    (hf : EdgeInClass G PureNonlinear f)
    (hident : NetworkIdentifiableAt hG m P PureNonlinear f) :
    Fintype.card V ≤ P.numActions :=
  IdentificationPattern.card_le_numActions_of_forall_mem
    (prop_excite_measure_at hconn hf hident)

/-- Under uniform identifiability of a nontrivial weakly connected DAG in `PureNonlinear`, the
number of identification actions is at least the number of vertices. -/
theorem card_le_numActions_of_networkIdentifiable {V : Type*} [Fintype V] [Nontrivial V]
    {G : Digraph V} {hG : G.IsAcyclic} {m : V → V → ℕ+} {P : IdentificationPattern V}
    (hconn : G.toSimpleGraphInclusive.Connected)
    (hident : NetworkIdentifiable hG m P PureNonlinear) :
    Fintype.card V ≤ P.numActions :=
  IdentificationPattern.card_le_numActions_of_forall_mem (prop_excite_measure hconn hident)

/-- Combined necessary conditions for identifiability at `f ∈ PureNonlinear` on a nontrivial weakly
connected DAG: all sources are excited, all sinks are measured, every vertex is excited or measured,
and `Fintype.card V ≤ P.numActions`. -/
theorem necessary_pattern_conditions_of_networkIdentifiableAt {V : Type*} [Fintype V] [Nontrivial V]
    {G : Digraph V} {hG : G.IsAcyclic} {m : V → V → ℕ+} {P : IdentificationPattern V}
    {f : V → V → ℝ → ℝ} (hconn : G.toSimpleGraphInclusive.Connected)
    (hf : EdgeInClass G PureNonlinear f)
    (hident : NetworkIdentifiableAt hG m P PureNonlinear f) :
    (∀ v : V, G.IsSource v → v ∈ P.excited) ∧
      (∀ v : V, G.IsSink v → v ∈ P.measured) ∧
      (∀ v : V, v ∈ P.excited ∨ v ∈ P.measured) ∧
      Fintype.card V ≤ P.numActions :=
  ⟨fun _ hv ↦ source_mem_excited_of_networkIdentifiableAt hconn hf hident hv,
    fun _ hv ↦ sink_mem_measured_of_networkIdentifiableAt hconn hf hident hv,
    prop_excite_measure_at hconn hf hident,
    card_le_numActions_of_networkIdentifiableAt hconn hf hident⟩

/-- Combined necessary conditions for uniform identifiability in `PureNonlinear` on a nontrivial
weakly connected DAG: all sources are excited, all sinks are measured, every vertex is excited or
measured, and `Fintype.card V ≤ P.numActions`. -/
theorem necessary_pattern_conditions_of_networkIdentifiable {V : Type*} [Fintype V] [Nontrivial V]
    {G : Digraph V} {hG : G.IsAcyclic} {m : V → V → ℕ+} {P : IdentificationPattern V}
    (hconn : G.toSimpleGraphInclusive.Connected)
    (hident : NetworkIdentifiable hG m P PureNonlinear) :
    (∀ v : V, G.IsSource v → v ∈ P.excited) ∧
      (∀ v : V, G.IsSink v → v ∈ P.measured) ∧
      (∀ v : V, v ∈ P.excited ∨ v ∈ P.measured) ∧
      Fintype.card V ≤ P.numActions :=
  ⟨fun _ hv ↦ source_mem_excited_of_networkIdentifiable hconn hident hv,
    fun _ hv ↦ sink_mem_measured_of_networkIdentifiable hconn hident hv,
    prop_excite_measure hconn hident,
    card_le_numActions_of_networkIdentifiable hconn hident⟩

end ExciteOrMeasure

/-! ### 4. Positive and Negative Witnesses on the `Fin 3` Directed Chain -/

section Witnesses

/-- Nontrivial positive and negative witnesses on the 3-vertex directed chain `0 → 1 → 2` with unit
delays and cubic edge functions: `({0}, {1, 2})` is uniformly identifiable, whereas leaving sink `2`
unmeasured, leaving source `0` unexcited, or leaving internal vertex `1` neither excited nor
measured breaks identifiability both at `x ↦ x ^ 3` and uniformly. -/
theorem finThree_chain_necessary_patterns_witness :
    let G : Digraph (Fin 3) := ⟨fun u v ↦ u.1 + 1 = v.1⟩
    let m : Fin 3 → Fin 3 → ℕ+ := fun _ _ ↦ 1
    let f : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ x ↦ x ^ 3
    let P_pos : IdentificationPattern (Fin 3) := ⟨{0}, {1, 2}⟩
    let P_unmeasSink : IdentificationPattern (Fin 3) := ⟨{0, 2}, {1}⟩
    let P_unexcSource : IdentificationPattern (Fin 3) := ⟨{1}, {0, 2}⟩
    let P_unactMid : IdentificationPattern (Fin 3) := ⟨{0}, {2}⟩
    ∃ hG : G.IsAcyclic,
      G.toSimpleGraphInclusive.Connected ∧
      EdgeInClass G PureNonlinear f ∧
      NetworkIdentifiable hG m P_pos PureNonlinear ∧
      ¬ NetworkIdentifiableAt hG m P_unmeasSink PureNonlinear f ∧
      ¬ NetworkIdentifiable hG m P_unmeasSink PureNonlinear ∧
      ¬ NetworkIdentifiableAt hG m P_unexcSource PureNonlinear f ∧
      ¬ NetworkIdentifiable hG m P_unexcSource PureNonlinear ∧
      ¬ NetworkIdentifiableAt hG m P_unactMid PureNonlinear f ∧
      ¬ NetworkIdentifiable hG m P_unactMid PureNonlinear := by
  intro G m f P_pos P_unmeasSink P_unexcSource P_unactMid
  obtain ⟨hG, hconn, -, hf, hident⟩ := finThree_chain_networkIdentifiable_witness
  have hsrc0 : G.IsSource 0 := fun u hu ↦ by change u.1 + 1 = 0 at hu; omega
  have hsnk2 : G.IsSink 2 := fun w hw ↦ by
    change 2 + 1 = w.1 at hw
    have hwlt := w.isLt
    omega
  have hnsrc1 : ¬ G.IsSource 1 := fun h ↦ h 0 (by decide)
  have hnsnk1 : ¬ G.IsSink 1 := fun h ↦ h 2 (by decide)
  have hunmeasAt : ¬ NetworkIdentifiableAt hG m P_unmeasSink PureNonlinear f := fun h ↦
    (by decide : (2 : Fin 3) ∉ P_unmeasSink.measured)
      (sink_mem_measured_of_networkIdentifiableAt hconn hf h hsnk2)
  have hunmeas : ¬ NetworkIdentifiable hG m P_unmeasSink PureNonlinear := fun h ↦
    hunmeasAt (h f hf)
  have hunexcAt : ¬ NetworkIdentifiableAt hG m P_unexcSource PureNonlinear f := fun h ↦
    (by decide : (0 : Fin 3) ∉ P_unexcSource.excited)
      (source_mem_excited_of_networkIdentifiableAt hconn hf h hsrc0)
  have hunexc : ¬ NetworkIdentifiable hG m P_unexcSource PureNonlinear := fun h ↦
    hunexcAt (h f hf)
  have hunactAt : ¬ NetworkIdentifiableAt hG m P_unactMid PureNonlinear f :=
    nonSource_nonSink_not_excited_not_measured_not_identifiableAt hG m P_unactMid hnsrc1 hnsnk1
      (by decide) (by decide) hf
  have hunact : ¬ NetworkIdentifiable hG m P_unactMid PureNonlinear := fun h ↦
    hunactAt (h f hf)
  exact ⟨hG, hconn, hf, hident, hunmeasAt, hunmeas, hunexcAt, hunexc, hunactAt, hunact⟩

end Witnesses

end Papers.arxiv_2409_03559
